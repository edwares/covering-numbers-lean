"""Read the proposed certs, compare with the specified base's catalog,
verify point deletion arithmetic and enumerate each existing construction.
Run in the patched repository root after building the data in check mode.
"""
import csv
import itertools
import pathlib
import yaml

def read_csv(path):
    with open(path, encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f))

def read_cert(cid):
    return yaml.safe_load((pathlib.Path("certificates/covering-design") /
                           (cid + '.yml')).read_text(encoding="utf-8"))

table = {}
for r in read_csv('literature/bounds/covering-design.csv'):
    table[r['constant']] = max(table.get(r['constant'], 0), int(r['lower_bound'] or 0))
missing = {r['constant']: int(r['value_latex']) for r in read_csv('data/unverified_bounds.csv')
           if r['family'] == 'covering-design' and r['bound'] == 'lower'}
assert len(missing) == 73
rows = read_csv(pathlib.Path(__file__).with_name('results.csv'))
index = {(int(r['v']), int(r['k']), int(r['t'])): int(r['lower']) for r in rows}
assert len(index) == len(rows) == 38
exact = lifts = 0
for row in rows:
    v, k, t, m, u = (int(row[z]) for z in ['v','k','t','lower','upper'])
    key = f'covering-design-{v}-{k}-{t}'
    assert m == table[key] == missing[key] and m <= u
    lo = read_cert(row['lower_id'])
    hi = read_cert(row['upper_id'])
    assert lo['constant'] == hi['constant'] == key
    assert lo['bound'] == 'lower' and lo['kind'] == 'lean' and lo['value'] == m
    assert hi['bound'] == 'upper' and hi['kind'] == 'witness' and hi['value'] == u
    mod = 'LeapsInBounds.Proofs.CoveringDesign' + row['module']
    assert lo['lean']['module'] == mod
    assert lo['lean']['theorem'] == f'{mod}.lower_{v}_{k}_{t}'
    if 'point-deletion' in lo['notes']:
        assert m == (v*index[v-1,k-1,t-1] + k-1)//k
        lifts += 1
    pts = set(range(1, v + 1))
    blocks = [frozenset(map(int, line.split())) for line in hi['witness']['data'].splitlines()]
    assert len(set(blocks)) == len(blocks) == u and all(len(b) == k and b <= pts for b in blocks)
    covered = {a for b in blocks for a in itertools.combinations(sorted(b), t)}
    assert covered == set(itertools.combinations(sorted(pts), t))
    print(f'C({v},{k},{t})   lower {m:3}   upper {u:3}   all {len(covered):4} subsets covered')
    exact += m == u
assert exact == 25 and lifts == 21, (exact,lifts)
print(f'Of {len(missing)} pending lower endpoints, all {len(index)} proposed certificates match the catalog.')
print(f'{exact} exact matches, {len(index)-exact} gaps. Checked {lifts} lifts and all {len(index)} constructions.')
