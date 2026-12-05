#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent arithmetic replay of the chart and shape filters.

Enumeration splits by exponent (not sign), packs no endpoint histograms, and
assigns the selected residue profile occurrences to slots by explicit recursion.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

import numpy as np

R=tuple(range(1,11)); Q=(1,3,4,5,9)
F=frozenset(R)

def chart_replay():
    # Enumerate successive K increments with the fifth fixed by cycle closure.
    for root in (3,4,5,9):
        A=defaultdict(list); H=[pow(root,-r,11) for r in range(5)]
        for d in product(range(1,11),repeat=4):
            d=(*d,-sum(d)%11)
            if not d[4]:continue
            p=frozenset(H[s]*d[s]%11 for s in range(5))
            q=frozenset(H[s]*(d[s]+d[(s+1)%5])%11 for s in range(5))
            if len(p)==len(q)==5 and 0 not in q:A[p,q].append(d)
        def fits(d,e):
            return all(d[s]==d[0]*pow(root,e*s,11)%11 for s in range(5))
        types=set(); n=0;c=0
        def t(d):
            e,=[e for e in (2,3,4) if fits(d,e)]
            b=d[0]*pow(pow(root,e,11)-1,-1,11)%11
            return e,1 if b in Q else -1
        for (p,q),u in A.items():
            w=A.get((F-p,F-q))
            if not w:continue
            c+=len(u);n+=len(u)*len(w)
            types.update(tuple(sorted((t(d),t(f)))) for d,f in product(u,w))
        assert (len(A),sum(map(len,A.values())),c,n)==(54,280,30,250)
        assert types=={((2,-1),(2,1)),((2,-1),(3,-1)),((2,1),(3,1)),((3,-1),(3,1)),((4,-1),(4,1))}
        print('chart increments',root,len(A),c,n,flush=True)

def vec(t):
    e,s=((2,1),(2,-1),(3,1),(3,-1))[t]
    U=(0,*(s*q%11 for q in Q))
    H=[]
    for u in U:
        c=Counter((u*pow(3,r,11)+s*pow(3,(1-e)*r,11))%11 for r in range(5))
        assert c[0]==0
        H.append(tuple(c[p] for p in R))
    return H

def side(ts):
    columns=[w for t in ts for w in vec(t)]
    out=defaultdict(list)
    def go(i,reps,h,total):
        if i==12:
            out[h].append(reps);return
        for m in range(min(5,10-total)+1):
            nxt=tuple(x+m*y for x,y in zip(h,columns[i]))
            if max(nxt)>5:break
            go(i+1,(*reps,m),nxt,total+m)
    go(0,(),(0,)*10,0)
    return out

@cache
def canfill(n,ds):
    if not ds:return not sum(n)
    for S in combinations([i for i,a in enumerate(n) if a],ds[0]):
        ss=tuple(sorted(a-(i in S) for i,a in enumerate(n)))
        if canfill(ss,ds[1:]):return True
    return False

@cache
def slot(n):
    n=tuple(sorted(n));out=[]
    for a,b,c in product(range(6),repeat=3):
        if a+b+c>5 or a+2*b+3*c!=sum(n):continue
        if canfill(n,(3,)*c+(2,)*b+(1,)*a):out.append(a+8*b+64*c)
    return out

def shape_sets():
    X=side((0,1));Y=side((2,3));shape=[]
    for sign in (0,1,-1):
        target=tuple(5-int(sign!=0 and (p in Q)==(sign==1)) for p in R)
        d=0;S=set()
        for h,u in X.items():
            w=Y.get(tuple(t-x for t,x in zip(target,h)),())
            d+=len(u)*len(w)
            for a,b in product(u,w):
                for s in product(slot(a[:6]),slot(a[6:]),slot(b[:6]),slot(b[6:])):
                    S.add(sum(x<<(9*i) for i,x in enumerate(s)))
        assert (d,len(S))==((163,706) if sign==0 else (64,224))
        print('shapes explicit filling',sign,d,len(S),flush=True)
        shape.append(np.array(sorted(S),dtype=np.uint64))
    return shape

def subset_opt(row,pos):
    if len(pos)!=5:return False
    # Hall condition, independently of the lexicographic permutations in cross.py.
    for j in range(1,5):
        for E in combinations(range(4),j):
            if sum(any(row[i][b]==0 for i in E) for b in pos)<j:return False
    return True

def row_replay(shape):
    idx=np.arange(4**10,dtype=np.uint32)
    D=np.array([(idx>>(2*b))&3 for b in range(10)],dtype=np.uint8)
    group=np.sum(((D==0)|(D==3)).astype(np.uint16)*(2**np.arange(10,dtype=np.uint16))[:,None],axis=0)
    count=np.array([m.bit_count()==5 for m in range(1024)])[group]
    D=D[:,count];group=group[count];out=set()
    for m in range(3):
        fp=Path(f'data/stage10/compressed-{m}.txt')
        for ind,l in enumerate(fp.read_text().splitlines()):
            k=l.split()[1];row=[tuple(map(int,k[10*i:10*(i+1)])) for i in range(4)]
            if max(map(sum,zip(*row)))>6:continue
            H=[]
            for r in row:
                h=np.zeros(D.shape[1],dtype=np.uint64)
                for b,s in enumerate(r):
                    if s:h+=np.left_shift(np.uint64(1),9*D[b].astype(np.uint64)+3*(s-1))
                H.append([np.isin(h,Y,kind='sort') for Y in shape])
            possible=defaultdict(int)
            for t in range(1<<m):
                test=np.logical_and.reduce([H[i][1+((t>>(i//2)&1)^(i&1)) if i<2*m else 0] for i in range(4)])
                for p in np.nonzero(test)[0]:possible[int(p)]|=1<<t
            for p,t in possible.items():
                g=int(group[p]);C=[b for b in range(10) if g>>b&1];J=[b for b in range(10) if not(g>>b&1)]
                if subset_opt(row,C) and subset_opt(row,J):out.add((m,ind,t,''.join(map(str,D[:,p]))))
    def parse(l):
        a,b,c,d=l.split();return int(a),int(b),int(c),d
    expected={parse(l) for l in Path('data/stage11/profile-domains.txt').read_text().splitlines()}
    assert out==expected, (len(out),len(expected))
    print('complete admissible assignment sets identical:',len(out),flush=True)

if __name__=='__main__':
    chart_replay();row_replay(shape_sets())
