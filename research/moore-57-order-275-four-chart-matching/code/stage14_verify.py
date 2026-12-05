#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Direct integer check of the concrete coupled phase-autocorrelation witnesses."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
D = ROOT / 'data/stage14'


@cache
def realizable(n, cap):
    out={}
    for xs in combinations_with_replacement(range(cap+1),5):
        if sum(xs)!=n: continue
        for x in set(permutations(xs)):
            if x[0]!=max(x): continue # Rotate any word to a maximum at zero.
            corr=tuple(sum(a*b for a,b in zip(x,x[k:]+x[:k])) for k in range(3))
            out[corr]=x
    return out


def quadratic_psd(d,e,q):
    # Check in Q(sqrt(5)) by multiplying numerator pairs, independently of tau code.
    (a,b),(c,d)=[(2*x-y-z,y-z) for x,y,z in (d,e)]
    for end in (14,-16):
        u=(end-a)*(end-c)+5*b*d-2*(2*q[0]-q[1]-q[2]); v=-(end-a)*d-(end-c)*b-2*(q[1]-q[2])
        assert u >= 0 and u*u >= 5*v*v


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--equal',action='store_true',help='optional equal-phase ansatz test, not used to verify certificates')
    args=parser.parse_args()
    pairs={}; observed=set()
    compressed={}
    for m in range(3):
        old=ROOT/f'data/stage13/all-{m}.txt'
        rows=[json.loads(x) for x in (ROOT/f'data/stage13/audit-{m}.jsonl').read_text().splitlines()]
        for l,s in enumerate(old.read_text().splitlines(),1):
            _,k,*c=s.split(); assert rows[l-1]['line']==l and rows[l-1]['key']==k
            compressed[m,l]=(k,tuple(map(int,c)))
            if rows[l-1]['rank']<=4:
                observed.update((m,l,o['profile']) for o in rows[l-1]['options'])
    if args.equal:
        from stage10_verify import equal_phases, verify_lift
        tested=set()
        for m,l,p in sorted(observed):
            if (m,l) in tested: continue
            tested.add((m,l))
            key,c=compressed[m,l]; c=tuple(c[i:i+10] for i in range(0,100,10))
            v=tuple(tuple(int(key[10*i+j]) for i in range(4)) for j in range(10))
            e=equal_phases(c,v)
            print(m,l,'sat' if e else 'unsat ansatz', flush=True)
            if e: print(verify_lift(m,v,c,e),flush=True)
        print('tested',len(tested))
        return
    import gzip
    source=(D/'diagonal.txt').read_text() if (D/'diagonal.txt').exists() else gzip.open(D/'diagonal.txt.gz','rt').read()
    for l in source.splitlines():
        m,i,p,key,*rest=l.split(); c=tuple(map(int,rest[:100])); ds=list(map(int,rest[100:])); ident=tuple(map(int,(m,i,p)))
        assert compressed[ident[:2]]==(key,c)
        ds=tuple(tuple(ds[j:j+3]) for j in range(0,30,3)); assert len(ds)==10 and all(a in (0,2) and b>=0 and d>=0 and a+2*b+2*d==c[11*j] for j,(a,b,d) in enumerate(ds))
        assert tuple(map(sum,zip(*ds)))==(14,4,4)
        pairs.setdefault(ident,[]).append(ds)
    assert set(pairs)==observed and all(len(q)==len(set(q)) for q in pairs.values())
    got=set()
    for l in (D/'shared.txt').read_text().splitlines():
        s,m,i,p,n,*qq=l.split()
        if s!='witness': continue
        tag=tuple(map(int,(m,i,p))); assert tag not in got; got.add(tag)
        ds=pairs[tag][int(n)-1]; key,c=compressed[tag[:2]]
        qq=iter(map(int,qq)); mat={}
        for a in range(10):
            for b in range(a+1,10):
                q=tuple(next(qq) for _ in range(3)); cap=6 if ds[a][0]==ds[b][0]==2 else 7
                assert q in realizable(c[10*a+b],cap)
                quadratic_psd(ds[a],ds[b],q)
                mat[a,b]=mat[b,a]=q
        assert next(qq,None) is None
        for a,(u,v,w) in enumerate(ds):
            d=(u,v,w,w,v); norm=sum(int(key[10*k+a])**2 for k in range(4))
            for r,target in enumerate((106,50,50)):
                assert sum(mat[a,b][r] for b in range(10) if b!=a)+sum(x*y for x,y in zip(d,d[r:]+d[:r]))+norm+d[r]==target
    assert got==observed
    print('diagonal inputs',sum(map(len,pairs.values())))
    print('verified witnesses',len(got),'pairs; split:',sorted(Counter((m,p) for m,_,p in got).items()))
    print('verified witnesses',len({(m,l) for m,l,p in got}),'matrices')

if __name__=='__main__': main()
