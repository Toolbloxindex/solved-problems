#!/usr/bin/env python3
"""Exact checks on full 54-row lifts: row-local cyclic tests, and a phase-symmetric submodel."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import json
from pathlib import Path

N=10

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

@cache
def compositions(s,n=5):
    return tuple((a,)+v for a in range(min(s,7)+1) for v in compositions(s-a,n-1)) if n else (((),) if not s else ())

def circ(p,j):
    return sum(p[i]*p[(i+j)%5] for i in range(5))

@cache
def stats(s):
    return {tuple(circ(p,j) for j in range(3)) for p in compositions(s)}

@cache
def budgets(sums):
    # All attainable sums of (norm squared, autocorrelation shift 1, shift 2).
    states={(0,0,0)}
    for s in sums:
        states={(a+x,b+y,c+z) for a,b,c in states for x,y,z in stats(s)
                if a+x<=106 and b+y<=50 and c+z<=50}
    return states

def diag_choices(c,v):
    out=[]
    for i in range(N):
        q=c[i][i]
        bb=budgets(tuple(sorted(c[i][j] for j in range(N) if j!=i)))
        target=106-dot(v[i],v[i]),50-dot(v[i],v[i]),50-dot(v[i],v[i])
        valid=[]
        for d,b1,b2 in product((0,2),range(5),range(5)):
            if d+2*b1+2*b2!=q:
                continue
            p=(d,b1,b2,b2,b1)
            need=tuple(target[j]-p[j]-circ(p,j) for j in range(3))
            if need in bb:
                valid.append((d,b1,b2))
        out.append(valid)
    return out

def central_pairs(c,v):
    return [(i,j) for i,j in combinations(range(N),2) if c[i][i]==c[j][j]==2
            and any(not v[i][a] and not v[i][b] and not v[j][e] and not v[j][f]
                    for a,b,e,f in permutations(range(4)))]

def phase_diag_ok(c,v):
    dom=diag_choices(c,v)
    return [(i,j) for i,j in central_pairs(c,v)
            if any(tuple(map(sum,zip(*d)))==(14,4,4) for d in product(*[([(2,0,0)] if (2,0,0) in a else [])
                                                                     if k in (i,j) else a for k,a in enumerate(dom)]))]

def equal_lift(c,v):
    # Off and on diagonal phases 1,2,3,4 have equal entries, after labeling.
    # The other Fourier mode matrix E is integral: E_ij = phase0 - phase1.
    d=[c[i][i]%4 for i in range(N)]
    if sum(d)!=14 or not central_pairs(c,v):
        return None
    diag=[x-c[i][i]//4 for i,x in enumerate(d)]
    bounds=[[tuple(sorted({c[i][j]-5*p for p in range(8) if 0<=c[i][j]-4*p<=7})) if i!=j else (diag[i],)
             for j in range(N)] for i in range(N)]
    rows=[]
    for i in range(N):
        rows.append([x for x in product(*bounds[i]) if dot(x,x)==56-diag[i]])
    E=[None]*N
    def go(left,r):
        if not left: return E[:]
        i=min(left,key=lambda i:len(r[i]))
        left=left-{i}
        for x in r[i]:
            nxt={j:[y for y in r[j] if y[i]==x[j] and dot(x,y)==-x[j]] for j in left}
            if all(nxt.values()):
                E[i]=x
                w=go(left,nxt)
                if w is not None: return w
        return None
    return go(set(range(N)),rows)

def full_check(c,v,e):
    D=[[0]*54 for _ in range(54)]
    for i in range(4):
        D[i][i]=2
        for j in range(N):
            for p in range(5):
                k=4+5*j+p
                D[i][k]=D[k][i]=v[j][i]
    for i in range(N):
        for j in range(N):
            assert (c[i][j]-e[i][j])%5==0
            b=(c[i][j]-e[i][j])//5
            for t in range(5):
                for s in range(5):
                    D[4+5*i+t][4+5*j+s]=b+(e[i][j] if t==s else 0)
    T=list(range(4))+[4+5*i+(p+1)%5 for i in range(N) for p in range(5)]
    assert all(sum(r)==52 and min(r)>=0 and r[i] in (0,2) for i,r in enumerate(D))
    assert all(D[i][j]==D[j][i]==D[T[i]][T[j]] and dot(D[i],D[j])+D[i][j]==50+56*(i==j)
               for i in range(54) for j in range(54))
    assert sum(D[i][i] for i in range(54))==78
    for t in range(4):
        assert sum(D[i][T[i]] for i in range(54))==28
        T=[T[i] if i<4 else 4+5*((i-4)//5)+(T[i]-4+1)%5 for i in range(54)]
    return D

def main():
    ans=Counter()
    for k,line in enumerate(Path('data/stage6/c-witnesses.txt').read_text().splitlines()):
        x,_,*c=line.split()
        c=tuple(tuple(map(int,c[N*i:N*i+N])) for i in range(N))
        v=tuple(tuple(map(int,x[i::N])) for i in range(N))
        p=phase_diag_ok(c,v)
        e=equal_lift(c,v)
        ans['matrices']+=1
        ans['phase_diag_ok']+=bool(p)
        ans['equal_phase_lifts']+=e is not None
        print(json.dumps(dict(matrix=k,v=x,phase_diag_pairs=p,equal_phase_lift=e is not None)),flush=True)
        if e is not None:
            D=full_check(c,v,e)
            Path(f'data/stage6/d-{k}.json').write_text(json.dumps(dict(v=v,c=c,e=e,d=D))+'\n')
    print(json.dumps(ans))

if __name__=='__main__':
    main()
