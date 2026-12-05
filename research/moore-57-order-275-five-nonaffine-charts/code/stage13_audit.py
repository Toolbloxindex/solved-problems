#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Audit all compressed matrices; compare Fourier and internal-Cayley shape cuts."""
from collections import Counter
from functools import cache
from pathlib import Path
import json
from stage10_verify import PIN, check
from stage13_cayley import TYPES, LIMITS

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data/stage13'
INV = (3,1,1,1,2,2)

def rank(A, p):
    A = [list(x) for x in A]
    n = 0
    for j in range(len(A[0])):
        i = next((i for i in range(n,len(A)) if A[i][j]%p), None)
        if i is None: continue
        A[i],A[n] = A[n],A[i]
        a = pow(A[n][j],-1,p)
        for i in range(n+1,len(A)):
            b = a*A[i][j]%p
            if b: A[i] = [(u-b*v)%p for u,v in zip(A[i],A[n])]
        n+=1
    return n

def shapes(c, v, diag, tables, profile, swap):
    rows = []
    for i in range(10):
        ops = []
        for h, ss in enumerate(tables):
            d = 2*(h>0)
            if h in (1,2):
                p = (h-1)^swap
                if v[i][p] or v[i][p+2]: continue
            for a in ss:
                if (d,a[0]+a[1],a[2]+a[3]) in diag[i]:
                    ops.append((h,a))
        if not ops: return None
        rows.append(ops)
    order=sorted(range(10),key=lambda i:len(rows[i]))
    @cache
    def go(k, left, totals):
        if k==10:
            assert not any(left)
            return () if not any(totals) else None
        for h,a in rows[order[k]]:
            if not left[h] or any(x>y for x,y in zip(a,totals)): continue
            u = tuple(x-(h==i) for i,x in enumerate(left))
            q = tuple(x-y for x,y in zip(totals,a))
            w = go(k+1,u,q)
            if w is not None: return ((order[k],h,a),*w)
        return None
    d = go(0,INV,LIMITS[profile])
    return None if d is None else sorted(d)

def main():
    tabs = {}
    for l in (DATA/'cayley.jsonl').read_text().splitlines():
        x = json.loads(l)
        table = tabs.setdefault((x['mu'],x['profile']), [[] for _ in TYPES])
        table[TYPES.index(x['type'])] = [tuple(a) for a,num in x['shapes'] if num]
    for m in range(3):
        old = {line.strip() for line in (ROOT/f'data/stage10/compressed-{m}.txt').read_text().splitlines()}
        seen = set()
        with (DATA/f'audit-{m}.jsonl').open('w') as out:
            for k,l in enumerate((DATA/f'all-{m}.txt').read_text().splitlines()):
                mt,key,*flat=l.split()
                assert int(mt)==m and l not in seen and len(flat)==100
                seen.add(l)
                c=tuple(tuple(map(int,flat[10*i:10*i+10])) for i in range(10))
                v=check(m,key,c)
                r=rank([[a-2*(i==j) for j,a in enumerate(row)] for i,row in enumerate(c)],5)
                diag=PIN['diag_choices'](c,v)
                opts=[]
                for (mu,prof), tab in sorted(tabs.items()):
                    for swap in range(2):
                        s=shapes(c,v,diag,tab,prof,swap)
                        if s is not None:
                            opts.append(dict(mu=mu,profile=prof,swap=swap,witness=s))
                print(json.dumps(dict(line=k+1,key=key,rank=r,options=opts)), file=out)
        assert old <= seen and {line.split()[1] for line in old} == {line.split()[1] for line in seen}
        report(m)

def report(m):
    rows=[json.loads(l) for l in (DATA/f'audit-{m}.jsonl').read_text().splitlines()]
    ctr=Counter(r['rank'] for r in rows)
    surv=[r for r in rows if r['rank']<=4 and r['options']]
    a=Counter(tuple(sorted(set(o['profile'] for o in r['options']))) for r in rows if r['rank']<=4)
    nv=Counter(tuple(sorted(set(o['profile'] for o in r['options']))) for r in rows)
    ks=Counter()
    for p in range(2):
        ks[p]=len({r['key'] for r in surv if any(o['profile']==p for o in r['options'])})
    print(m, 'all', len(rows), 'rank counts', sorted(ctr.items()), 'shapes only',sorted(nv.items()),
          'rank and shapes', sorted(a.items()), 'surviving keys per profile',dict(ks),
          'surviving keys union',len({r['key'] for r in surv}),flush=True)

if __name__ == '__main__': main()
