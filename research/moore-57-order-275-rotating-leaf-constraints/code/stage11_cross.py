#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay cross-row coupling with actual K-residue subsets (no SAT solver)."""
import json
from collections import defaultdict,Counter
from functools import lru_cache
from itertools import combinations,permutations,product
from pathlib import Path
from time import monotonic

Q=(1,3,4,5,9)
S=((2,1),(2,-1),(3,1),(3,-1),(4,1),(4,-1))

def add(x,y):return tuple(a+b for a,b in zip(x,y))

def options(t,d):
    e,sign=S[t]
    U=tuple(sorted({0,*(sign*q%11 for q in Q)}));out=[]
    for A in combinations(U,d):
        H=Counter((q*u+sign*pow(q,(1-e)%5,11))%11 for q,u in product(Q,A))
        assert not H[0]
        out.append((sum(1<<u for u in A),tuple(H[p] for p in range(1,11))))
    return out

@lru_cache(maxsize=None)
def row_domain(row,ts,coset):
    target=tuple(5-int(coset!=0 and (p in Q)==(coset==1)) for p in range(1,11))
    ds=[options(t,d) for t,d in zip(ts,row)]
    order=sorted(range(10),key=lambda i:len(ds[i]),reverse=True)
    n=5
    def merge(indices):
        def go(k,h,ss):
            if k==len(indices):
                yield h,ss;return
            i=indices[k]
            for A,a in ds[i]:
                y=add(h,a)
                if all(x<=p for x,p in zip(y,target)):
                    yield from go(k+1,y,(*ss,A))
        yield from go(0,(0,)*10,())
    idx=defaultdict(list)
    for a,u in merge(order[:n]):idx[tuple(p-x for p,x in zip(target,a))].append(u)
    out=[]
    for b,w in merge(order[n:]):
        for u in idx[b]:
            q=[0]*10
            for i,M in zip(order,(*u,*w)):q[i]=M
            out.append(tuple(q))
    return out

@lru_cache(maxsize=None)
def pos(A,B):
    return sum((x-y)%11 in Q for x,y in
               product([j for j in range(11) if A>>j&1],[k for k in range(11) if B>>k&1]))

def compatible(i,j,a,b,matching,signs):
    assert i<j
    if any(x&y for x,y in zip(a,b)):return False
    actual=sum(pos(x,y) for x,y in zip(a,b) if x and y)
    target=(5 if signs>>(i//2)&1 else 0) if i//2==j//2<matching else 5
    return actual==target

def find(iorder,dd,m,s):
    if not iorder:return {}
    i=iorder[0]
    for a in dd[i]:
        nxt={}
        for j in iorder[1:]:
            def ok(b):return compatible(i,j,a,b,m,s) if i<j else compatible(j,i,b,a,m,s)
            nxt[j]=[b for b in dd[j] if ok(b)]
            if not nxt[j]:break
        else:
            w=find(sorted(nxt,key=lambda j:len(nxt[j])),nxt,m,s)
            if w is not None:return {i:a,**w}
    return None

def variants(kinds,rows):
    # The shape test coalesced exponents 3 and 4. For cross-pair tests we must
    # restore the actual exponent, since the profile-equating permutation of
    # residues need not preserve differences across rows.
    L=[b for b,t in enumerate(kinds) if t in (0,3)]
    R=[b for b,t in enumerate(kinds) if t in (1,2)]
    def orders(C):
        return [p for p in permutations(C) if all(rows[i][p[i]]==0 for i in range(4))]
    for p,q in product(orders(L),orders(R)):
        g=[(l,r) for l,r in zip(p,q) if (kinds[l],kinds[r])==(3,2)]
        for bits in product((0,1),repeat=len(g)):
            a=list(kinds)
            for (l,r),t in zip(g,bits):
                if t:a[l]=5;a[r]=4
            yield tuple(a)

def normalize(kinds,rows):
    # Permute only columns identical as four-vectors. This cannot affect any
    # tested constraint, which ignores the moving-to-moving block.
    pos=defaultdict(list);out=list(kinds)
    for b,col in enumerate(zip(*rows)):pos[col].append(b)
    for c in pos.values():
        for b,t in zip(c,sorted(kinds[b] for b in c)):out[b]=t
    return tuple(out)

def main():
    ks={m:[x.split()[1] for x in Path(f'data/stage10/compressed-{m}.txt').read_text().splitlines()] for m in range(3)}
    counts=Counter();seen=set();expanded=set()
    for l in Path('data/stage11/profile-domains.txt').read_text().splitlines():
        mt,jt,st,tt=l.split();m,j,signs=map(int,(mt,jt,st));collapsed=tuple(map(int,tt));key=ks[m][j]
        rows=[tuple(map(int,key[10*i:10*i+10])) for i in range(4)]
        vv=set(variants(collapsed,rows));assert vv
        for actual in vv:
            for s in range(1<<m):
                if signs>>s&1:expanded.add((m,j,actual,s))
        for kinds in sorted({normalize(w,rows) for w in vv}):
            for s in range(1<<m):
                if not(signs>>s&1) or (m,j,kinds,s) in seen:continue
                seen.add((m,j,kinds,s));start=monotonic()
                d={i:row_domain(rows[i],kinds,0 if i>=2*m else (-1 if (s>>(i//2)&1)^(i&1) else 1)) for i in range(4)}
                assert all(d.values())
                ans=find(sorted(d,key=lambda i:len(d[i])),d,m,s);counts[ans is not None]+=1
                out=dict(m=m,index=j,types=''.join(map(str,kinds)),signs=s,sizes=[len(d[i]) for i in range(4)],sat=ans is not None,
                         wall=round(monotonic()-start,3))
                if ans is not None:out['labels']=[[[x for x in range(11) if A>>x&1] for A in ans[i]] for i in range(4)]
                print(json.dumps(out),flush=True)
    print(json.dumps(dict(expanded=len(expanded),canonical=len(seen),sat=counts[True],unsat=counts[False])),flush=True)

if __name__=='__main__':main()
