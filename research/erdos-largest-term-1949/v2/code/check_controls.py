#!/usr/bin/env python3
"""Adversarial replay controls and exact anchors from Theorem 9 and its proof."""
from copy import deepcopy
from pathlib import Path
import json
import tempfile

from verify import replay, require

base = Path('data/census-399')
table = base.with_suffix('.tsv')
cert = json.loads(base.with_suffix('.json').read_text())
pairs = replay(399, cert, table)
anchors = {(j,t) for _,_,j,t in pairs}
require(len(pairs) == 50 and pairs[0] == (1121626023352385, 777451915729368, 40, 1),
        'published count or minimum')
require([(j,t) for _,_,j,t in pairs[:5]] == [(40,1),(44,1),(46,1),(60,1),(84,1)], 'published opening indices')
require({(3,1),(140,96),(1147,794)}.isdisjoint({(m,n) for m,n,_,_ in pairs}), 'small failures')
require({(108,3),(494,3),(180,1),(422,1)} <= anchors, 'published index anchors')
require([t for _,_,j,t in pairs if j==658] == [3,5,7,9], 'published t test at j=658')
require([(j,2*i+1) for j,_,out in cert['rows'] for i,o in enumerate(out) if o=='second-fails'] == [(658,1)],
        'published lone power-sum failure')
require(len([1 for _,_,j,t in pairs if j <= 606 and t == 1]) == 33, 'Best–te Riele anchor count')
require(sum(len(r[2]) for r in cert['rows']) == 149, 'published candidate count')
print('PASS published census anchors (not an external full-list diff)')


def must_reject(c, tsv, reason):
    try:
        replay(399, c, tsv)
    except ValueError as exc:
        require(str(exc).startswith(reason), f'wrong failure: {exc}; wanted {reason}')
        print(f'PASS rejects tampering: {exc}')
    else:
        raise ValueError(f'accepted tampering: {reason}')


c = deepcopy(cert)
c['cf'][-1] += 1
must_reject(c, table, 'CF cylinder check')
c = deepcopy(cert)
c['stop_q'] = str(int(c['stop_q']) - 1)
must_reject(c, table, 'stopping metadata')
c = deepcopy(cert)
c['rows'].pop()
must_reject(c, table, 'coverage or sign log mismatch')
c = deepcopy(cert)
r = next(r for r in c['rows'] if 'pair' in r[2])
r[2][r[2].index('pair')] = 'first-fails'
must_reject(c, table, 'coverage or sign log mismatch')
with tempfile.TemporaryDirectory(dir='.scratch') as tmp:
    p = Path(tmp) / 'missing.tsv'
    p.write_text('\n'.join(table.read_text().splitlines()[:-1]) + '\n')
    must_reject(cert, p, 'TSV mismatch')
