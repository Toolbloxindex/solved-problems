#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independently enumerate V keys, check witness equations, and test their phase marginals."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import argparse
import runpy

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
PIN = runpy.run_path(str(ROOT / 'code/stage6_phase.py'))
N = 10

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def edge(m,i,j):
    return i != j and i//2 == j//2 < m

def perms(m):
    return [p for p in permutations(range(4)) if
            all(edge(m,i,j) == edge(m,p[i],p[j]) and
                (i%2 == j%2) == (p[i]%2 == p[j]%2)
                for i in range(4) for j in range(4))]

def canon(cols, ps):
    cols = tuple(cols)
    return min(''.join(str(x) for r in zip(*sorted(tuple(c[i] for i in p) for c in cols)) for x in r)
               for p in ps)

@cache
def bags(deg):
    return [r for r in combinations_with_replacement(range(4), N)
            if sum(r)==10-deg and dot(r,r)==20-5*deg]

@cache
def arrangements(deg):
    support = []
    for r in bags(deg):
        nonzero = [a for a in r if a]
        for pat in set(permutations(nonzero)):
            for pp in combinations(range(N),len(nonzero)):
                rr = [0]*N
                for p,a in zip(pp,pat): rr[p]=a
                support.append(rr)
    return np.array(support,dtype=np.int64)


def independent_rows(m):
    # Generator orders each possible multiset on its support rather than
    # consuming residual row moments coordinate by coordinate.
    ps = perms(m)
    keys=set()
    raw=0
    def go(chosen):
        nonlocal raw
        i=len(chosen)
        if i==4:
            raw+=1
            keys.add(canon(zip(*chosen),ps))
            return
        r=arrangements(int(i//2 < m))
        for j,a in enumerate(chosen):
            r=r[r @ a == 10-5*edge(m,i,j)]
        tied=[j for j in range(1,N) if all(a[j]==a[j-1] for a in chosen)]
        r=r[(r[:,tied]>=r[:,[j-1 for j in tied]]).all(axis=1)]
        for a in r: go((*chosen,a))
    for b in bags(int(m>0)): go((np.array(b,dtype=np.int64),))
    return raw, keys


def central_markers(c,v):
    return [(i,j) for i,j in permutations(range(N),2)
            if c[i][i] == c[j][j] == 2 and v[i][0] == v[i][2] == v[j][1] == v[j][3] == 0]


def trace_marginal(c,v):
    dom=PIN['diag_choices'](c,v)
    for i,j in central_markers(c,v):
        options=[(a if k not in (i,j) else [(2,0,0)] if (2,0,0) in a else [])
                 for k,a in enumerate(dom)]
        if any(tuple(map(sum,zip(*a))) == (14,4,4) for a in product(*options)):
            return True
    return False


def equal_phases(c,v):
    # Constrained submodel: all nonzero phases equal, in a common chart.
    d=[c[i][i]%4 for i in range(N)]
    if sum(d)!=14: return None
    diag=[x-c[i][i]//4 for i,x in enumerate(d)]
    bounds=[[tuple(sorted({c[i][j]-5*b for b in range(8) if 0<=c[i][j]-4*b<=7}))
             if i!=j else (diag[i],) for j in range(N)] for i in range(N)]
    rows=[[x for x in product(*bounds[i]) if dot(x,x)+diag[i]==56] for i in range(N)]
    e=[None]*N
    def go(r):
        if not r: return tuple(e)
        i=min(r,key=lambda i:len(r[i]))
        for x in r[i]:
            nxt={j:[y for y in yy if y[i]==x[j] and dot(x,y)==-x[j]] for j,yy in r.items() if j!=i}
            if all(nxt.values()):
                e[i]=x
                w=go(nxt)
                if w is not None:return w
        return None
    return go(dict(enumerate(rows)))


def verify_lift(m,v,c,e):
    D=[[0]*54 for _ in range(54)]
    for i in range(4):
        for j in range(4): D[i][j]=2*(i==j)+5*edge(m,i,j)
        for j in range(N):
            for a in range(5): D[i][4+5*j+a]=D[4+5*j+a][i]=v[j][i]
    for i in range(N):
        for j in range(N):
            assert (c[i][j]-e[i][j])%5==0
            b=(c[i][j]-e[i][j])//5
            for a in range(5):
                for h in range(5): D[4+5*i+a][4+5*j+h]=b+(e[i][j] if a==h else 0)
    assert sum(D[i][i] for i in range(54))==78
    for p in range(1,5):
        assert sum(D[i][i if i<4 else 4+5*((i-4)//5)+(i-4+p)%5] for i in range(54))==28
    for i in range(54):
        assert sum(D[i])==52 and min(D[i])>=0 and max(D[i])<=7 and D[i][i] in (0,2)
        for j in range(54):
            assert D[i][j]==D[j][i] and dot(D[i],D[j])+D[i][j]==50+56*(i==j)
    return D


def check(m,key,c):
    v=tuple(tuple(int(k) for k in key[i::N]) for i in range(N))
    rows=tuple(zip(*v))
    assert len(key)==4*N and canon(v,perms(m))==key
    for i in range(4):
        di=int(i//2 < m)
        assert sum(rows[i])==10-di
        for j in range(4): assert dot(rows[i],rows[j])==(20-5*di if i==j else 10-5*edge(m,i,j))
        for j in range(N): assert dot(rows[i],c[j])+3*v[j][i]+5*di*v[j][i^1]==50
    for i in range(N):
        assert sum(c[i])+sum(v[i])==52 and min(c[i])>=0 and c[i][i] in range(0,11,2)
        for j in range(N): assert c[i][j]==c[j][i] and dot(c[i],c[j])+c[i][j]+5*dot(v[i],v[j])==250+56*(i==j)
    assert sum(c[i][i] for i in range(N))==30 and sum(c[i][i]>0 for i in range(N))>=7
    assert central_markers(c,v)
    return v


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--phases',action='store_true')
    ap.add_argument('--all-rows',action='store_true')
    args=ap.parse_args()
    for m in range(3):
        keys=None
        if args.all_rows:
            raw,keys=independent_rows(m)
            ncol=sum(any(a!=b and k[a]==k[a+20]==k[b+10]==k[b+30]=='0'
                         for a,b in permutations(range(N),2)) for k in keys)
            print(m,'raw=',raw,'canonical=',len(keys),'color-filter=',ncol,flush=True)
        ch=Counter()
        seen=set()
        for l in (ROOT/f'data/stage10/compressed-{m}.txt').read_text().splitlines():
            mt,k,*flat=l.split()
            assert int(mt)==m and k not in seen and len(flat)==100 and (keys is None or k in keys)
            seen.add(k)
            c=tuple(tuple(map(int,flat[i*N:(i+1)*N])) for i in range(N))
            v=check(m,k,c)
            ch['witnesses']+=1
            if args.phases:
                ch['phase_marginals']+=trace_marginal(c,v)
                e=equal_phases(c,v)
                ch['equal_phase_lifts']+=e is not None
                if e is not None:
                    import json
                    d=verify_lift(m,v,c,e)
                    (ROOT/f'data/stage10/equal-lift-{m}-{len(seen)}.json').write_text(json.dumps(d)+'\n')
        print(m, dict(ch),flush=True)

if __name__=='__main__': main()
