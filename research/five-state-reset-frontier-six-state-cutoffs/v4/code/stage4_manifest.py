"""Audit coverage of exact cutoff replay logs (not a checker of search nodes)."""
from collections import Counter
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1] / 'data' / 'stage4'
claims = {'full5': (5, 11520), 'rank4': (5, 10800), 'full6': (6, 9500)}
logroot = Path(sys.argv[1]) if len(sys.argv) == 2 else root
next_root = {c: 1 for c in claims}
nodes = Counter()
for line in (root / 'upper.tsv').read_text().splitlines():
    if not line or line.startswith('#'):
        continue
    c, t, k, o, a, b, path = line.split()
    t, k, o, a, b = map(int, (t, k, o, a, b))
    T, K = claims[c]
    assert t == T and k <= K and (o == 2 or (o == 6 and c == 'rank4')), line
    assert a == next_root[c] and a <= b <= 16142, line
    next_root[c] = b + 1
    text = (logroot / path).read_text().splitlines()
    result, = (x for x in text if x.startswith('EXHAUSTED '))
    assert not any(x.startswith(('survivor ', 'CAPPED ', 'SURVIVOR ')) for x in text), path
    d = dict(x.split('=') for x in result.split()[1:])
    expected = dict(n=6, T=t, K=k, final_K=k, best=0, options=o, first=a,
                    last=b, completed=b, mode=2, processed=b-a+1,
                    canonical=min(16142, b+1))
    assert all(int(d[key]) == v for key, v in expected.items()), path
    assert d['shard'] == '0/1'
    if b == 16142:
        assert int(d['raw']) == 7785061, path
    nodes[c] += int(d['nodes'])
for c in claims:
    assert next_root[c] == 16143, c
    print(f'{c}: all 16142 roots covered, {nodes[c]} search nodes across logged intervals')
