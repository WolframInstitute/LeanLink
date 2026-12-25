"""python3 merge_slices.py OUT.wxf SLICE.wxf ...           one slice with every declaration of the given slices of leanexport
python3 merge_slices.py --extra OUT.wxf BASE.wxf SLICE.wxf    what SLICE has and BASE has not, to import over BASE's store
python3 merge_slices.py --rename OUT.wxf SLICE.wxf OLD=NEW ...    SLICE with its own declarations OLD and OLD.* called NEW and NEW.*

The first slice is copied whole, and from each other one the declarations not there yet are added, in its order, so that every
declaration comes after those it uses. Nothing is merged by name alone: a name that two slices give different contents stops the
run (compare_slices.py says what counts). ISOLATE, names with commas between them, keeps those out of the merged slice, from every
slice, with all that use them, which are listed: --extra then has them for the slice that needs them. The result is checked as
any slice is, by importing it: a mistake here can only make that fail."""
import os, re, struct, sys
from array import array
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from compare_slices import Reader, digests, fieldCount, members

def varint(n):
    out = bytearray()
    while n > 127: out.append(n & 127 | 128); n >>= 7
    out.append(n); return bytes(out)
def text(s): b = s.encode(); return b'S' + varint(len(b)) + b
def head(n): return b'f' + varint(n) + b's\x04List'
def integer(n):
    for tag, form, bits in ((b'C', '<b', 7), (b'j', '<h', 15), (b'i', '<i', 31), (b'L', '<q', 63)):
        if -(1 << bits) <= n < 1 << bits: return tag + struct.pack(form, n)
    d = str(n).encode(); return b'I' + varint(len(d)) + d
def value(x): return text(x) if isinstance(x, str) else integer(x) if isinstance(x, int) else head(len(x)) + b''.join(map(value, x))
def packed(numbers, *dimensions): return b'\xc1\x02' + varint(len(dimensions)) + b''.join(map(varint, dimensions)) + numbers.tobytes()

def write(out, order, constants, inductives, T):
    with open(out, 'xb') as f:
        f.write(b'8:A' + varint(4) + b'-' + text('Order') + value(order) + b'-' + text('Constants') + b'A' + varint(len(constants)))
        for n, c in constants.items(): f.write(b'-' + text(n) + value(c))
        f.write(b'-' + text('Inductives') + b'A' + varint(len(inductives)))
        for n, c in inductives.items(): f.write(b'-' + text(n) + value(c))
        f.write(b'-' + text('Table') + b'A' + varint(8))
        n = len(T['Depths'])
        for key, content in [('Nodes', packed(T['Nodes'], n, 5)), ('Depths', packed(T['Depths'], n)), ('Names', value(T['Names'])), ('Levels', packed(T['Levels'], len(T['Levels']) // 3, 3)),
                             ('LevelLists', value(T['LevelLists'])), ('Naturals', value(T['Naturals'])), ('Strings', value(T['Strings'])), ('Roots', packed(T['Roots'], len(T['Roots']) // 2, 2))]:
            f.write(b'-' + text(key) + content)

# Two slices can have different declarations of one name, which one store cannot: the names of one of them change then, everywhere
# but in Lean's own string literals. This was for slices made before PureMath's a7a5f957f gave these helpers names of their own in the
# Lean source; a new export needs none of it.
if sys.argv[1] == '--rename':
    s = Reader(open(sys.argv[3], 'rb').read()).value(); new = {}
    for old, name in (x.split('=') for x in sys.argv[4:]):
        found = {n: name + n[len(old):] for n in s['Order'] if n == old or n.startswith(old + '.')}
        if old not in found: sys.exit(f'{old} is not a declaration of {sys.argv[3]}')
        new.update(found)
    if len(set(new.values())) < len(new) or set(new.values()) & (set(s['Constants']) | set(s['Table']['Names'])): sys.exit('a new name is there already')
    named = lambda x: new.get(x, x) if isinstance(x, str) else [named(y) for y in x] if isinstance(x, list) else {named(k): named(v) for k, v in x.items()} if isinstance(x, dict) else x
    s['Table']['Names'] = named(s['Table']['Names'])
    write(sys.argv[2], named(s['Order']), named(s['Constants']), named(s['Inductives']), s['Table'])
    print('renamed', new); sys.exit()

extra = sys.argv[1] == '--extra'
out, *paths = sys.argv[2:] if extra else sys.argv[1:]
isolated = set(filter(None, os.environ.get('ISOLATE', '').split(',')))
if extra and (len(paths) != 2 or isolated): sys.exit(__doc__)
order, constants, inductives, known = [], {}, {}, {}
T = {'Nodes': array('i'), 'Depths': array('i'), 'Names': [], 'Levels': array('i'), 'LevelLists': [], 'Naturals': [], 'Strings': [], 'Roots': array('i')}

if extra: known = digests(open(paths.pop(0), 'rb').read(), False)
for path in paths:
    data = open(path, 'rb').read(); digest = digests(data, False); s = Reader(data).value(); del data
    t, nodes, roots = s['Table'], s['Table']['Nodes'], s['Table']['Roots']
    other = sorted(n for n in digest if n in known and known[n] != digest[n])
    if other: sys.exit(f'{path}: other contents for {other}')
    # a table's rows are copied when first used, at their new positions, and None marks one not copied yet
    names, levels, lists, terms, naturals, strings = ([0] + [None] * n for n in (len(t['Names']), len(t['Levels']) // 3, len(t['LevelLists']), len(nodes) // 5, len(t['Naturals']), len(t['Strings'])))
    def leaf(kind, map_, i):
        if map_[i] is None: T[kind].append(t[kind][i - 1]); map_[i] = len(T[kind])
        return map_[i]
    def level(i):
        if levels[i] is None:
            k, a, b = t['Levels'][3 * i - 3:3 * i]
            row = (k, level(a) if k in (1, 2, 3) else leaf('Names', names, a) if k in (4, 5) else 0, level(b) if k in (2, 3) else 0)
            T['Levels'].extend(row); levels[i] = len(T['Levels']) // 3
        return levels[i]
    def levelList(i):
        if i and lists[i] is None: new = [level(j) for j in t['LevelLists'][i - 1]]; T['LevelLists'].append(new); lists[i] = len(T['LevelLists'])
        return lists[i]
    parts = {3: (1, 2), 4: (2, 3), 5: (2, 3), 6: (2, 3, 4), 9: (3,)}
    def term(root):
        stack = [root]
        while stack:
            i = stack[-1]
            if terms[i] is not None: stack.pop(); continue
            row = list(nodes[5 * i - 5:5 * i]); k = row[0]
            wait = [row[j] for j in parts.get(k, ()) if terms[row[j]] is None]
            if wait: stack.extend(reversed(wait)); continue
            for j in parts.get(k, ()): row[j] = terms[row[j]]
            if k in (2, 4, 5, 6, 9): row[1] = leaf('Names', names, row[1])
            if k == 1: row[1] = level(row[1])
            if k == 2: row[2] = levelList(row[2])
            if k == 7: row[1] = leaf('Naturals', naturals, row[1])
            if k == 8: row[1] = leaf('Strings', strings, row[1])
            T['Nodes'].extend(row); T['Depths'].append(t['Depths'][i - 1]); terms[i] = len(T['Depths']); stack.pop()
        return terms[root]
    # the isolated declarations and those that use them, by the constants their terms name
    bad, at, added, left = isolated & set(digest), 0, 0, []
    owner = {m: n for n in s['Order'] for m in members(s, n)}
    uses = {}
    def mentions(root):
        found, stack, seen = set(), [root], set()
        while stack:
            i = stack.pop()
            if i == 0 or i in seen: continue
            seen.add(i); row = nodes[5 * i - 5:5 * i]
            if row[0] in (2, 9): found.add(owner.get(t['Names'][row[1] - 1]))
            stack.extend(row[j] for j in parts.get(row[0], ()))
        return found
    for name in s['Order']:
        fields = roots[2 * at:2 * (at + fieldCount(s, name))]; at += fieldCount(s, name)
        if name in known: continue
        if bad and (name in bad or any(mentions(r) & bad for r in fields)): bad.add(name); left.append(name); continue
        T['Roots'].extend(term(r) for r in fields); order.append(name); known[name] = digest[name]; added += 1
        for m in members(s, name):
            constants[m] = s['Constants'][m]
            if m in s['Inductives']: inductives[m] = s['Inductives'][m]
    # names a term mentions besides, and the recursors of the types here, X.rec and X.rec_k, which an importer looks up
    mentioned = set(T['Names'])
    for n, c in s['Constants'].items():
        if not extra or n in mentioned or re.sub(r'\.rec(_\d+)?$', '', n) in inductives: constants.setdefault(n, c)
    print(path.split('/')[-1], 'added', added, 'of', len(s['Order']), *(['left out', left] if left else []), flush=True)

write(out, order, constants, inductives, T)
print('merged', len(order), 'declarations,', len(constants), 'constants,', len(T['Depths']), 'nodes')
