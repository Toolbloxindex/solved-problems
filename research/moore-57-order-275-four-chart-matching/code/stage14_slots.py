#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exhaust the phase-independent necessary conditions on four cubic leaf charts."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parents[1]
ORDERINGS = ((1,2,4,3),(1,3,4,2))
SUPPORTS = tuple(permutations(range(10),4))
DATA = ROOT / 'data/stage13'


def inputs():
    for m in range(3):
        audits = [json.loads(s) for s in (DATA/f'audit-{m}.jsonl').read_text().splitlines()]
        matrices = (DATA/f'all-{m}.txt').read_text().splitlines()
        assert len(matrices)==len(audits)
        for number,(s,audit) in enumerate(zip(matrices,audits),1):
            mm,key,*vals=s.split()
            assert int(mm)==m and len(vals)==100 and len(key)==40
            assert audit['line']==number and audit['key']==key
            v=tuple(tuple(map(int,key[10*i:10*i+10])) for i in range(4))
            c=tuple(tuple(map(int,vals[10*i:10*i+10])) for i in range(10))
            b=tuple(tuple((x-2*(i==j))%5 for j,x in enumerate(row)) for i,row in enumerate(c))
            yield m,number,key,b,v,audit


def eliminate(w, pivots):
    for i,v in pivots:
        z=w[i]
        if z: w=tuple((a-z*b)%5 for a,b in zip(w,v))
    return w


def basis(B):
    pivots=[]
    for row in B:
        v=eliminate(row,pivots)
        i=next((i for i,x in enumerate(v) if x),None)
        if i is not None: pivots.append((i,tuple(x*pow(v[i],-1,5)%5 for x in v)))
    return pivots


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))%5


@cache
def column_histograms(n, word):
    out=set()
    for offsets in combinations_with_replacement(range(5),n):
        h=[0]*5
        for offset in offsets:
            for x in word: h[(x+offset)%5]+=1
        bins=[0]*3
        for x,y in combinations(offsets,2):
            k=(y-x)%5;bins[min(k,5-k)]+=1
        if all(x<=y for x,y in zip(bins,(1,2,2))):out.add((tuple(h),tuple(bins)))
    return frozenset(out)


@cache
def central_row(row, where, double, i, own, matched):
    # Permuting the five entries of a word doesn't affect its contribution.
    word=[tuple(range(5))]*10
    for j,a in enumerate(where,1): word[a]=tuple(sorted((j*x**3+(double-i)*x)%5 for x in range(5)))
    for j in own: word[j]=(0,)*5
    ds=sorted((column_histograms(n,f) for n,f in zip(row,word) if n),key=len)
    @cache
    def search(k,t,c):
        if k==len(ds):return not any(t)
        for f,b in ds[k]:
            u=tuple(x-y for x,y in zip(t,f)); v=tuple(x-y for x,y in zip(c,b))
            if min(u)>=0 and min(v)>=0 and search(k+1,u,v):return True
        return False
    return search(0,(10-matched,)*5,(1,2,2))


def main():
    p=argparse.ArgumentParser(); p.add_argument('--inputs',action='store_true'); p.add_argument('--last',action='store_true'); args=p.parse_args()
    for m,n,key,B,V,audit in inputs():
        P=basis(B); r=len(P)
        assert r==audit['rank'] and (r>4 or r in (3,4))
        if r>4:continue
        assert audit['options']
        if args.inputs:
            print(m,n,key,*(x for row in B for x in row))
            continue
        cc=Counter()
        eligible=[]
        for w in SUPPORTS:
            a=tuple((w.index(j)+1) if j in w else 0 for j in range(10))
            if any(dot(a,row) for row in B):continue
            bad=tuple(h for h,row in enumerate(V) if dot(a,row))
            if len(bad)<=1:eligible.append((w,eliminate(a,P),bad))
        for ix in ORDERINGS:
            for d in range(5):
                idd=ix.index(d) if d else -1
                target=eliminate(tuple(dot(col,tuple((i-d)%5 for i in ix)) for col in zip(*V)),P)
                for w,a,bad in eligible:
                    if a!=target or (bad and bad!=(idd,)):continue
                    cc['cubic']+=1
                    for j,k in combinations((x for x in range(10) if x not in w),2):
                        if any((row[j]+row[k]+(V[idd][h] if d else 0))%5 for h,row in enumerate(B)):continue
                        cc['pair']+=1
                        if args.last and m==2:
                            assert d
                            print('two-edge',n,*ix,d,*w,j,k,V[idd][j],V[idd][k])
                        if d and (V[idd][j]+V[idd][k])%5:continue
                        cc['tally']+=1
                        local=0
                        free=tuple(x for x in range(10) if x not in w and x not in (j,k))
                        for perm in permutations(free):
                            col=dict(zip((u for u in range(5) if u!=d),perm))
                            if all(central_row(row,w,d,i,(j,k) if i==d else (col[i],),int(h//2<m))
                                   for h,(row,i) in enumerate(zip(V,ix))):
                                local+=1
                        if local:
                            cc['histogram']+=1;cc['slopes']+=local
        if not args.last: print(m,n,r,*(cc[x] for x in ('cubic','pair','tally','histogram','slopes')),flush=True)

if __name__=='__main__': main()
