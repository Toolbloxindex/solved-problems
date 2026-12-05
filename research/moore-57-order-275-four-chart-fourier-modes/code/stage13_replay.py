#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check cross-replay streams and the analytic profile-0 size cut."""
import json
from pathlib import Path
from stage13_cayley import TYPES

ROOT = Path(__file__).resolve().parents[1]
D = ROOT / 'data/stage13'

for m, expected in enumerate((45,50,39)):
    p = D / f'all-{m}.txt'
    assert p.read_bytes() == (D/f'norm-{m}.txt').read_bytes()
    ll = p.read_text().splitlines()
    assert len(ll)==len(set(ll))==expected
    reject = 0
    for l, a in zip(ll,(D/f'audit-{m}.jsonl').read_text().splitlines(),strict=True):
        r = json.loads(a)
        c = list(map(int,l.split()[2:]))
        if r['rank']<=4:
            # Here the exact shape test eliminates profile 0 iff a diagonal is 10.
            assert any(x['profile']==0 for x in r['options']) == (10 not in c[::11])
            assert any(x['profile']==1 for x in r['options'])
            reject += 10 in c[::11]
    print(f'm={m}: both all-completion streams agree ({expected}); the analytic size cut rejects {reject} profile-0 instances after rank.')

expect = {}
for l in (D/'cayley.jsonl').read_text().splitlines():
    a=json.loads(l)
    for s,n in a['shapes']:
        expect[a['mu'],a['profile'],TYPES.index(a['type']),*s]=n
r=[tuple(map(int,l.split())) for l in (D/'cayley-replay.txt').read_text().splitlines()]
assert len(r)==len(expect)==532 and {t[:-1]:t[-1] for t in r}==expect
print(f'Two Cayley implementations agree on all {len(r)} indexed nonzero shape counts.')
