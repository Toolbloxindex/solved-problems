#!/usr/bin/env python3
"""Exact F2 group-algebra profiles. Reuses the version-2 red-team engine.

Group generation and attribution to A versus R are new. No use of the
centralizer parity/outer quotient rule to compute which terms contribute.
"""
from itertools import product
from pathlib import Path
import runpy

engine = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                            'redteam-2' / 'independent.py'))
sample, action, mul, inv = (engine[x] for x in ('sample', 'action', 'mul', 'inv'))


def labeled(title, gens, size, n, proper_types, rank):
    expected = [1] + [2]*len(proper_types)
    g, s, rows, b_support = sample(gens, size, title, expected, epair=2**rank)
    identity = tuple(range(len(gens[0])))
    assert len(s) == 2**(2*n+1)
    got = []
    for p, (_, _, ds) in rows.items():
        if not ds:
            continue
        if len(p) == len(s):
            assert ds == [1]
            got.append(('S',len(p),ds[0]))
        else:
            assert ds == [2]
            if len(p) == 2**(2*n) and all(mul(x,y) == mul(y,x) for x in p for y in p):
                got.append(('A',len(p),ds[0]))
            else:
                assert len(p) == 2**(n+2)
                assert len([x for x in p if all(mul(x,y)==mul(y,x) for y in p)]) == 2**n
                got.append(('R',len(p),ds[0]))
    assert sorted(t for t,_,_ in got) == sorted(['S']+proper_types)
    # Check the ambient Sylow is wreathed without assuming from |S| alone.
    def power(x,n):
        ans = identity
        for _ in range(n):
            ans = mul(ans,x)
        return ans
    m = 2**n
    found = False
    for a in sorted(s):
        if power(a,m) != identity or power(a,m//2) == identity:
            continue
        ap = {power(a,j) for j in range(m)}
        for t in sorted(s):
            if t == identity or mul(t,t) != identity:
                continue
            b = mul(mul(t,a),t)
            if mul(a,b) != mul(b,a):
                continue
            bp = {power(b,j) for j in range(m)}
            if ap & bp != {identity}:
                continue
            if t not in {mul(x,y) for x in ap for y in bp}:
                found = True
                break
        if found:
            break
    assert found
    print(f'  confirmed C{m} wr C2, r={rank}; contributing types (type,order,degree): {sorted(got)}',flush=True)


def affine(n, with_three):
    m=2**n
    maps = [lambda v: ((v[0]+1)%m,v[1]), lambda v:(v[0],(v[1]+1)%m),
            lambda v:(v[1],v[0])]
    if with_three:
        maps.append(lambda v:((-v[1])%m,(v[0]-v[1])%m))
    return tuple(action(f,m,2,True) for f in maps)


def gl2(q):
    # Prime q=5. Elementary matrices plus a generator of F_q^* on one axis.
    assert q==5
    return tuple(action(f,q,2) for f in (
        lambda v:((v[0]+v[1])%q,v[1]), lambda v:((-v[1])%q,v[0]),
        lambda v:((2*v[0])%q,v[1])))


def psu33():
    # F9 = F3[i], i^2=-1, encoded a+3b for a+bi. Work on all F9-lines.
    def add(x,y):
        a,b= x%3,x//3
        c,d= y%3,y//3
        return (a+c)%3 + 3*((b+d)%3)
    def m(x,y):
        a,b=x%3,x//3
        c,d=y%3,y//3
        return (a*c-b*d)%3 + 3*((a*d+b*c)%3)
    def bar(x):
        return x%3 + 3*((- (x//3))%3)
    def sum_f(xs):
        s=0
        for x in xs:
            s=add(s,x)
        return s
    inverses = {x:next(y for y in range(1,9) if m(x,y)==1) for x in range(1,9)}
    def norm(v):
        f=inverses[next(x for x in v if x)]
        return tuple(m(f,x) for x in v)
    vv = sorted({norm(v) for v in product(range(9),repeat=3) if any(v)})
    ids = {v:j for j,v in enumerate(vv)}
    def perm(mat):
        cols=list(zip(*mat))
        def cp(u,v):
            return sum_f(m(bar(u[j]), v[2-j]) for j in range(3))
        assert all(cp(u,v)==(j+k==2) for j,u in enumerate(cols) for k,v in enumerate(cols))
        a,b,c=mat
        det=sum_f((m(a[0],add(m(b[1],c[2]),m(2,m(b[2],c[1])))),
                   m(a[1],add(m(b[2],c[0]),m(2,m(b[0],c[2])))),
                   m(a[2],add(m(b[0],c[1]),m(2,m(b[1],c[0]))))))
        assert det==1
        return tuple(ids[norm(tuple(sum_f(m(x,y) for x,y in zip(row,v)) for row in mat))] for v in vv)
    gens=[((0,0,1),(0,2,0),(1,0,0))]
    for a,b in product(range(9),repeat=2):
        if add(add(b,bar(b)),m(a,bar(a)))==0:
            gens.append(((1,m(2,bar(a)),b),(0,1,a),(0,0,1)))
    assert len(gens)==28
    # Matrices are in SU_3(3) of order 6048, with trivial center; sample()
    # verifies the generated permutation group's order is the full 6048.
    return tuple(map(perm,gens))


def main():
    labeled('C4 wr C2',affine(2,False),32,2,[],2)
    labeled('C4^2:S3',affine(2,True),96,2,['A'],1)
    labeled('GL2(5)',gl2(5),480,2,['R'],1)
    labeled('PSU3(3)',psu33(),6048,2,['A','R'],0)
    labeled('C8^2:S3',affine(3,True),384,3,['A'],1)
    # Pad the actions with an independent 3-cycle to exercise an odd core.
    g=gl2(5)
    d=len(g[0]); g=tuple(x+(d,d+1,d+2) for x in g)
    labeled('GL2(5) x C3',g+(tuple(range(d))+(d+1,d+2,d),),1440,2,['R'],1)


if __name__ == '__main__':
    main()
