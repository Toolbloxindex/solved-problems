#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Enumerate the first-moment obstruction in the unequal affine anchor case."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

def reduce(rows):
    M=[r.copy() for r in rows];piv=[]
    for j in range(4):
        k=len(piv)
        p=next((p for p in range(k,4) if M[p][j]%11),None)
        if p is None:continue
        M[k],M[p]=M[p],M[k]
        M[k]=[x*pow(M[k][j]%11,-1,11)%11 for x in M[k]]
        for p in range(4):
            if p!=k:M[p]=[(a-M[p][j]*b)%11 for a,b in zip(M[p],M[k])]
        piv.append(j)
    return M,piv

def pairings(V,i=0,seen=frozenset()):
    if i==4:
        yield ();return
    for a,b in combinations([j for j in range(10) if j not in seen and not V[i][j]],2):
        for rest in pairings(V,i+1,seen|{a,b}):yield ((a,b),*rest)

def main():
    for m in range(3):
        c=Counter();eq=0
        for j,x in enumerate(Path(f'data/stage10/compressed-{m}.txt').read_text().splitlines()):
            k=x.split()[1];V=[list(map(int,k[10*i:10*i+10])) for i in range(4)]
            for pp in pairings(V):
                M=[[int(i==z)+int(i//2==z//2<m and i!=z)+V[i][a]+V[i][b]
                    for z,(a,b) in enumerate(pp)] for i in range(4)]
                A,ps=reduce(M);c[len(ps)]+=1
                if len(ps)==4:continue
                assert len(ps)==3
                f,=set(range(4))-set(ps);v=[0]*4;v[f]=1
                for i,p in enumerate(ps):v[p]=-A[i][f]%11
                u=pow(next(a for a in v if a),-1,11);v=[a*u%11 for a in v]
                assert not any(sum(a*b for a,b in zip(row,v))%11 for row in M)
                if len(set(v))==1:eq+=1
                print(json.dumps(dict(m=m,index=j,key=k,pairs=pp,k=v)),flush=True)
        print(json.dumps(dict(m=m,ranks=dict(sorted(c.items())),equal_nonzero=eq,unequal=c[3]-eq)),flush=True)

if __name__=='__main__':main()
