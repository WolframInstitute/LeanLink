"""Whether the Lean declarations that slices share are the same declarations, not only the same names.

python3 compare_slices.py digest SLICE.wxf OUT.json    a digest of every declaration of a slice of leanexport
python3 compare_slices.py compare OUT.json ...         the names whose digests differ, and how many are shared

A digest is of what the slice says of a declaration: its kind, universe parameters, types, value or proof, and for an
inductive type its block, constructors and recursors, but not the names of bound variables, which are no part of a term's
meaning: Lean's export shares terms that differ only in them, and so gives a term the names of whichever it met first. The
second count leaves out which arguments are implicit too, which the same sharing mixes up: Lean's kernel does not look at
that either, but a WL proof that applies the theorem does, since it leaves the implicit arguments out. A term's digest is made from its parts', so two are
equal exactly when the whole terms are, up to a collision of BLAKE2b with 128 bits. A theorem without its proof, as in a slice
of statements, differs from the same theorem with it."""
import collections, hashlib, json, sys
from array import array

class Reader:
    def __init__(self, data):
        self.data, self.at = data, 2
        assert data[:2] == b'8:'
    def size(self):
        value = shift = 0
        while True:
            byte = self.data[self.at]; self.at += 1
            value |= (byte & 127) << shift; shift += 7
            if byte < 128: return value
    def take(self, n):
        self.at += n
        return self.data[self.at - n:self.at]
    def value(self):
        tag = self.take(1)
        if tag == b'S': return str(self.take(self.size()), 'utf-8')
        if tag in b'CjiL': return int.from_bytes(self.take({67: 1, 106: 2, 105: 4, 76: 8}[tag[0]]), 'little', signed=True)
        if tag == b'I': return int(str(self.take(self.size()), 'ascii'))
        if tag == b'f':
            count = self.size(); assert self.take(6) == b's\x04List'
            return [self.value() for _ in range(count)]
        if tag == b'A':
            result = {}
            for _ in range(self.size()):
                assert self.take(1) == b'-'
                key = self.value(); result[key] = self.value()
            return result
        assert tag == b'\xc1' and self.take(1) == b'\x02', tag
        dimensions = [self.size() for _ in range(self.size())]
        count = 1
        for d in dimensions: count *= d
        numbers = array('i'); assert numbers.itemsize == 4; numbers.frombytes(self.take(4 * count))
        return numbers

def H(*parts):
    h = hashlib.blake2b(digest_size=16)
    for p in parts:
        p = p if isinstance(p, bytes) else repr(p).encode()
        h.update(len(p).to_bytes(4, 'little')); h.update(p)
    return h.digest()

def members(slice_, name):
    if slice_['Constants'][name][0] != 'inductive': return [name]
    block = slice_['Inductives'][name][1] + slice_['Inductives'][name][3]
    return [name] + [m for m in block if m != name]

def fieldCount(slice_, name):
    kind = slice_['Constants'][name][0]
    if kind != 'inductive': return 4 if kind == 'quot' else 1
    _, block, nested, constructors, _ = slice_['Inductives'][name]
    return 2 * len(block) + len(constructors) + nested

def digests(data, implicitness=True):
    reader = Reader(data); slice_ = reader.value(); assert reader.at == len(data)
    table, constants, inductives = slice_['Table'], slice_['Constants'], slice_['Inductives']
    names, naturals, strings = table['Names'], table['Naturals'], table['Strings']
    rows, levels = table['Levels'], [None]
    for i in range(0, len(rows), 3):
        kind, a, b = rows[i:i + 3]
        levels.append(H('level', kind, *((levels[a],) if kind == 1 else (levels[a], levels[b]) if kind in (2, 3) else (names[a - 1],) if kind == 4 else ())))
        assert kind < 5
    lists = [None] + [H('levels', *(levels[i] for i in x)) for x in table['LevelLists']]
    nodes, terms = table['Nodes'], [b'none']
    for i in range(0, len(nodes), 5):
        kind, a, b, c, d = nodes[i:i + 5]; here = len(terms)
        if kind == 3: assert a < here > b; parts = (terms[a], terms[b])
        elif kind in (4, 5): assert b < here > c; parts = (terms[b], terms[c], d) if implicitness else (terms[b], terms[c])
        elif kind == 2: parts = (names[a - 1], lists[b])
        elif kind == 0: parts = (a,)
        elif kind == 1: parts = (levels[a],)
        elif kind == 6: assert max(b, c, d) < here; parts = (terms[b], terms[c], terms[d])
        elif kind == 7: parts = (naturals[a - 1],)
        elif kind == 8: parts = (strings[a - 1],)
        else: assert kind == 9 and c < here; parts = (names[a - 1], b, terms[c])
        terms.append(H(kind, *parts))
    roots, at, result = table['Roots'], 0, {}
    for name in slice_['Order']:
        own, fields = members(slice_, name), fieldCount(slice_, name)
        extra = [inductives[m] for m in inductives[name][1]] if constants[name][0] == 'inductive' else []
        digest = H([constants[m] for m in own], extra, own, *(terms[r] for r in roots[2 * at:2 * (at + fields)])).hex()
        at += fields; result[name] = digest
    assert 2 * at == len(roots)
    return result

def main():
    if sys.argv[1] == 'digest':
        data = open(sys.argv[2], 'rb').read()
        json.dump({'slice': sys.argv[2].split('/')[-1], 'sha256': hashlib.sha256(data).hexdigest(), 'digests': digests(data), 'logical': digests(data, False)}, open(sys.argv[3], 'x'))
    else:
        files = [json.load(open(path)) for path in sys.argv[2:]]
        for key, meaning in [('digests', 'contents'), ('logical', 'contents besides implicit arguments')]:
            seen, users = collections.defaultdict(set), collections.Counter()
            for f in files:
                for name, digest in f[key].items(): seen[name].add(digest); users[name] += 1
            differ = sorted(n for n in seen if len(seen[n]) > 1)
            print(len(files), 'slices,', sum(users.values()), 'declarations,', len(seen), 'names,', sum(u > 1 for u in users.values()), 'in more than one slice,', len(differ), 'with different', meaning)
            for n in differ: print('  ', n, users[n])

if __name__ == '__main__': main()
