#!/usr/bin/env python3
"""Rebuild the full stage-6 compressed search independently using exact integer arrays.
Run with OPENBLAS_NUM_THREADS=1. No candidate domains or certificates are read.
"""
import argparse
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from math import lcm, prod
from pathlib import Path
import numpy as np

N = 10

def multiset_rows():
    for bag in combinations_with_replacement(range(4), N):
        if sum(bag) == 10 and sum(x*x for x in bag) == 20:
            yield bag

def splitrows(bag):
    nz = [x for x in bag if x]
    for support in combinations(range(N), len(nz)):
        for weights in set(permutations(nz)):
            r = [0]*N
            for j, a in zip(support, weights):
                r[j] = a
            yield tuple(r)

def reconstruct_v():
    bags = list(multiset_rows())
    rows = [r for b in bags for r in splitrows(b)]
    count = 0
    canonical = set()
    def encode(v):
        return ''.join(str(x) for r in zip(*sorted(v)) for x in r)
    perms = list(permutations(range(4)))
    def go(cols, depth, total):
        nonlocal count
        if depth == 4:
            count += 1
            canonical.add(min(encode([tuple(col[i] for i in p) for col in cols]) for p in perms))
            return
        prevrows = tuple(zip(*cols))
        tied = [j for j in range(1,N) if cols[j-1] == cols[j]]
        for r in rows:
            if any(r[j-1]>r[j] for j in tied):
                continue
            if any(x+y>6 for x,y in zip(r,total)):
                continue
            if any(sum(x*y for x,y in zip(r,t))!=10 for t in prevrows):
                continue
            go([t+(x,) for t,x in zip(cols,r)], depth+1, tuple(x+y for x,y in zip(r,total)))
    for b in bags:
        go([(i,) for i in b], 1, b)
    return count, canonical

def inverse(m):
    m = [[Fraction(x) for x in r] + [Fraction(i==j) for j in range(5)] for i,r in enumerate(m.tolist())]
    for j in range(5):
        pivot = next((i for i in range(j,5) if m[i][j]), None)
        if pivot is None:
            return None
        m[j],m[pivot] = m[pivot],m[j]
        m[j] = [x/m[j][j] for x in m[j]]
        for i in range(5):
            if i!=j:
                m[i] = [x-m[i][j]*y for x,y in zip(m[i],m[j])]
    scale = lcm(*(x.denominator for row in m for x in row[5:]))
    return np.array([[int(scale*x) for x in r[5:]] for r in m], dtype=np.int64), scale

def build_columns(v):
    A = np.vstack([np.ones(N, dtype=np.int64), v-1])
    vdot = v.T@v
    s = v.sum(axis=0)
    B = np.vstack([52-s, s-2-3*v])
    centroid = A.T@B          # 10 times the minimum norm particular solution, columnwise
    p_comp = 10-np.sum(A*A,axis=0)  # 10 times diag of projection orthogonal to A
    fsets = list(combinations(range(N),5))
    @lru_cache(None)
    def lin(f):
        t = tuple(k for k in range(N) if k not in f)
        inv = inverse(A[:,t])
        return None if inv is None else (t,*inv)
    for j in range(N):
        # Exact radius using only the norm constraint and the five linear equations;
        # ignore the nonnegative q_jj term to enlarge the sphere safely.
        target = 306-5*int(vdot[j,j]); cj = centroid[:,j]
        radius100 = 100*target-int(cj@cj)
        ranges = [[x for x in range(0,11,2) if 10*(10*x-int(cj[i]))**2 <= radius100*int(p_comp[i])]
                  if i==j else [x for x in range(53) if 10*(10*x-int(cj[i]))**2 <= radius100*int(p_comp[i])]
                  for i in range(N)]
        if any(not r for r in ranges):
            yield np.empty((0,N),dtype=np.int64)
            continue
        for f in sorted(fsets,key=lambda f:prod(len(ranges[i]) for i in f)):
            tmp=lin(f)
            if tmp is not None:
                t, inv, scale = tmp
                break
        y = np.array(list(product(*(ranges[i] for i in f))), dtype=np.int64)
        rem = (B[:,j] - y@A[:,f].T)@inv.T
        okay = np.all(rem%scale==0,axis=1)
        y, xx = y[okay,:], rem[okay,:]//scale
        full = np.zeros((len(y),N),dtype=np.int64)
        full[:,f],full[:,t] = y,xx
        valid = (np.sum(full*full,axis=1)+full[:,j]==target)&(np.min(full,axis=1)>=0)&(full[:,j]>=0)&(full[:,j]<=10)&(full[:,j]%2==0)
        yield full[valid,:]

def decode(x):
    return np.array([int(i) for i in x],dtype=np.int64).reshape(4,N)

def complete(v):
    vdot = v.T@v
    domains = list(build_columns(v))
    if any(len(d)==0 for d in domains):
        return set()
    c = np.zeros((N,N),dtype=np.int64)
    order = sorted(range(N),key=lambda i:len(domains[i]))
    ans=set()
    def backtrack(k, d, trace):
        if trace > 30:
            return
        if k==N:
            if trace==30:
                pair_ok = any(c[i,i]==c[j,j]==2 and any(v[a,i]==v[b,i]==v[e,j]==v[f,j]==0
                                     for a,b,e,f in ((0,1,2,3),(0,2,1,3),(0,3,1,2),(1,2,0,3),(1,3,0,2),(2,3,0,1)))
                              for i,j in combinations(range(N),2))
                if pair_ok: ans.add(tuple(c.ravel().tolist()))
            return
        i=order[k]
        for x in d[i]:
            e=list(d)
            for j in order[k+1:]:
                e[j]=e[j][(e[j][:,i]==x[j])&(e[j]@x==250-x[j]-5*vdot[i,j])]
                if not len(e[j]):
                    break
            else:
                c[i]=x
                backtrack(k+1,e,trace+x[i])
    backtrack(0,domains,0)
    return ans

def main():
    p=argparse.ArgumentParser();p.add_argument('output',type=Path);args=p.parse_args()
    count, vv=reconstruct_v()
    print('column sorted', count, 'canonical',len(vv),flush=True)
    with args.output.open('w') as out:
        for x in sorted(vv):
            for c in sorted(complete(decode(x))):
                print(x,'MATRIX',*c,file=out,flush=True)

if __name__=='__main__':
    main()
