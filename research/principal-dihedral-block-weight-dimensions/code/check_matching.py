#!/usr/bin/env python3
"""Replay the finite matching using block-specific Brauer degrees from the Atlas."""
import csv
import itertools
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
local = {}
for line in (ROOT / 'data/local.txt').read_text().splitlines():
    if line.startswith('q='):
        q = int(line.split()[0].removeprefix('q='))
    if 'sorted_W=' in line:
        assert q not in local
        local[q] = tuple(map(int, re.findall(r'\d+', line.split('sorted_W=')[1])))

with (ROOT / 'data/brauer.tsv').open() as table:
    for row in csv.DictReader(table, delimiter='\t'):
        q = int(row['q'])
        g = tuple(map(int, row['sorted_principal_brauer_degrees'].split(',')))
        w = local[q]
        assert tuple(sorted(g)) == g and tuple(sorted(w)) == w
        assert len(g) == len(w) == 3
        best = tuple((a, b) for a, b in zip(g, w))
        assert all(b <= a for a, b in best)
        matches = sum(all(w[i] <= g[j] for j, i in enumerate(p))
                      for p in itertools.permutations(range(len(w))))
        assert matches == (6 if q == 5 else 2)
        print(f'q={q}: global={g}, local={w}, matching={best}; {matches} labeled matchings')

for q, w in sorted(local.items()):
    assert w == ((1, 1, 1) if q == 5 else (1, 2, 2))
print(f'All {len(local)} local profiles match the predicted dimensions.')
