"""python3 targets.py EVIDENCE > new.csv, then targets.csv : the theorems that can be saved with BRIDGE_SAVE, one row for each row of ledger.csv
with a proof in TypeTheory. EVIDENCE is the folder of the slices and of logs/. A theorem is listed only if the strict log of
its script has it proved and ends as expected, and the slice only by its own bytes. A script of LAYERED was last run over the native layer, with its log in the folder of the
stores beside EVIDENCE: its row stays as targets.csv has it, if the log is the one the row names and proves its theorems."""
import csv, hashlib, re, sys
from pathlib import Path

here, evidence = Path(__file__).parent, Path(sys.argv[1])
# script: the slice of its strict run, and the log if that is not SCRIPT-full.log
RUNS = {
    'Aliquot': 'al', 'Bounds': 'siv', 'CongruentQ': 'cq', 'Counts': 'ct', 'DedekindSum': 'dd', 'Defaults': 'df', 'Digits': 'dg', 'Discriminants': 'md', 'Factors': 'ft',
    'GrassmannianDimension': ('gdm', 'GrassmannianDimension-matrices-full.log'), 'LegendreSymbolValue': 'nt', 'Lists': 'li', 'MultisetCoefficient': 'mcs',
    'Predicates': 'pr', 'PrimeTests': 'prt', 'PrimitiveRootQ': 'prq', 'Pseudoprimes': ('psp', 'Pseudoprimes-psp-full.log'), 'Ranks': 'rk', 'Recurrences': 'rq',
    'SharedStore': ('ccs', 'CompositionCount-full.log'), 'Squares': 'sq', 'SumFree': 'smf', 'Sums': 'sm', 'Tables': 'fin', 'Triangles': 'tr'}
LAYERED = {'PrimitiveRootQ'}
stores = evidence.parent / 'bridge-stores-20261222' / 'shared'
written = {(r['wl_symbol'], r['wl_type']): r for r in csv.DictReader((here / 'targets.csv').open(newline=''))}
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
runs = {}

def run(script):
    if script not in runs:
        prefix, log = (RUNS[script], script + '-full.log') if isinstance(RUNS[script], str) else RUNS[script]
        text, slice_ = (evidence / 'logs' / log).read_text(), evidence / (prefix + '-full.wxf')
        assert 'ALL AS EXPECTED' in text and not re.search('PROBLEM|conditional|CONDITIONAL|FAILED', text), log
        runs[script] = (set(re.findall(r'^proved +(\S+)', text, re.M)), re.search(r'NumberTheory: (\d+) constants', text)[1], slice_.name, sha(slice_), log, sha(evidence / 'logs' / log))
    return runs[script]

rows = list(csv.DictReader((here / 'ledger.csv').open(newline='')))
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(['wl_symbol', 'wl_type', 'wl_domain', 'mathlib_declaration', 'theorems', 'script', 'slice_constants', 'slice', 'slice_sha256', 'strict_log', 'strict_log_sha256'])
for row in rows:
    if not row['proved_equal'].startswith('yes'): continue
    text, script = re.search(r'in TypeTheory [\d.]+: (.*?) ?\((\w+)\.wls\)', row['proved_equal']).groups()
    if script in LAYERED:
        kept = written[row['wl_symbol'], row['wl_type']]; log = stores / kept['strict_log']
        proved = set(re.findall(r'^proved +(\S+)', log.read_text(), re.M))
        assert sha(log) == kept['strict_log_sha256'] and set(kept['theorems'].split()) <= proved and re.match(r'\w+', text)[0] == kept['theorems'].split()[0], kept
        out.writerow(kept.values())
        continue
    proved, constants, *files = run(script)
    theorems = [w for w in re.findall(r'\w+', text) if w in proved]
    assert theorems and theorems[0] == re.match(r'\w+', text)[0], (row['wl_symbol'], text)
    out.writerow([row['wl_symbol'], row['wl_type'], row['wl_domain'], row['mathlib_declaration'], ' '.join(theorems), script, constants, *files])
