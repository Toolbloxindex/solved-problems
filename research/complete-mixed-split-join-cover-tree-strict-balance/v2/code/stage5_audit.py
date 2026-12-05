#!/usr/bin/env python3
"""Stage 5 finite audits: oriented-tree census, rank moments, and scope examples."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod
from subprocess import run

from exact import all_counts, count
from stage2_audit import trees
from stage4_audit import list_extensions


def recognize(n, es):
    up, down = [[] for _ in range(n)], [[] for _ in range(n)]
    for x,y in es:
        up[x].append(y)
        down[y].append(x)

    def reach(v, go):
        seen, q = set(), list(go[v])
        while q:
            z = q.pop()
            if z not in seen:
                seen.add(z)
                q.extend(go[z])
        return seen

    def terminals(go, back):
        J = {v for v in range(n) if len(back[v]) >= 2}
        ends = {v for v in J if not J & reach(v, go)}
        good = set()
        for v in range(n):
            if back[v]:
                continue
            q = v
            while len(go[q]) == 1:
                q, = go[q]
                if q in ends:
                    good.add(q)
                    break
        return len(good)

    J = {v for v in range(n) if len(down[v]) >= 2}
    R = tuple((s,t) for s in range(n) if len(up[s]) >= 2 for t in sorted(reach(s, up) & J))
    term = max(terminals(up,down), terminals(down,up)) >= 2
    common = len(R) >= 2 and min(len({s for s,_ in R}), len({t for _,t in R})) == 1
    return R, term, common


def batch(exe, cases):
    inp = ''.join(' '.join(map(str, [n, *(x for edge in es for x in edge)]))+'\n' for n,es in cases)
    return [tuple(map(int, line.split(','))) for line in
            run([exe, 'batch'], input=inp, text=True, capture_output=True, check=True).stdout.splitlines()]


def census(exe, cap):
    _, oriented = trees(cap)
    print('n,oriented_trees,exactly_two,common_endpoint,terminal_test,union,least_delta_in_union')
    independent = Counter()
    for n in range(1, cap+1):
        cases, C = [], Counter()
        for _, es, _ in oriented[n]:
            R, term, common = recognize(n, es)
            dual = tuple((y,x) for x,y in es)
            R2, term2, common2 = recognize(n, dual)
            assert set(R2) == {(y,x) for x,y in R} and (term,common) == (term2,common2)
            C['two'] += len(R) == 2
            C['common'] += common
            C['terminal'] += term
            if len(R) == 2:
                assert term or common
            if term or common:
                cases.append((n,es))
        vals = []
        for (n,es),(e,b,x,y,_) in zip(cases,batch(exe,cases),strict=True):
            assert 3*b > e
            vals.append(F(b,e))
            num = independent[n]
            if num < 24:
                e2, allp = all_counts(n, es)
                assert e2 == e and b == min(allp[x,y],allp[y,x])
                assert b == max(min(k,e-k) for k in allp.values())
                if n <= 7:
                    assert (e2,allp) == list_extensions(n,es)
                independent[n] += 1
        print(n,len(oriented[n]),C['two'],C['common'],C['terminal'],len(cases),min(vals,default='-'),sep=',')
    print('all-pair independent recounts by order:', sorted(independent.items()))


# An independent explicit cover constructor for the serial cases. A graft spec
# is its size and whether it has an initial (inward) or final (outward) T.
def serial(gaps, A, U, lefts, D):
    k = 1+sum(gaps)
    es = [(i,i+1) for i in range(k-1)]

    def graft(root, spec, inward):
        nonlocal k
        j, tr = spec
        labels = tuple(range(k,k+j))
        k += j
        blocks = [(v,) for v in labels]
        if tr:
            assert j >= 3
            triple = labels[:3] if inward else labels[-3:]
            es.append((triple[0],triple[1]))
            blocks = [triple]+blocks[3:] if inward else blocks[:-3]+[triple]
        blocks = blocks+[(root,)] if inward else [(root,)]+blocks
        for b,c in zip(blocks, blocks[1:]):
            es.extend(product(b[1:] if len(b)==3 else b, (c[0],c[2]) if len(c)==3 else c))
        return labels

    joins = tuple(sum(gaps[:i+1]) for i in range(len(gaps)))
    ac = graft(0,A,True)
    graft(0,U,False)
    ls = tuple(graft(v,spec,True) for v,spec in zip(joins,lefts,strict=True))
    graft(joins[-1],D,False)
    assert len(es) == k-1
    return k,tuple(es),joins,ac,ls


def beta(i,j):
    return F(factorial(i)*factorial(j),factorial(i+j+1))


def moments():
    # Polynomial integration in X=S/H, Y=H/Z, Z. The Jacobian is Y Z^2.
    # Case ranges are just regressions, not a search cut-off.
    c = Counter()
    for A,U,L,D,r,d in product(((0,0),(1,0),(2,0),(3,1),(4,1)),
                               ((1,0),(2,0),(3,1)), ((1,0),(2,0),(3,1),(4,1)),
                               ((0,0),(1,0)), range(2), range(1,4)):
        n,es,(t,z),ac,(ls,(w,)) = serial((r+1,d),A,U,(L,(1,0)),D)
        a,u,l,g = A[0],U[0],L[0],D[0]
        e = count(n,es)
        assert e > 0
        def event(x,y):
            return F(count(n,es+((x,y),)),e)
        def I(i,j):
            return sum((-1)**v * comb(u,v)*beta(a+v+i,r)*
                       beta(a+r+l+1+v+j,d-1)*beta(a+r+l+d+2+v,g)
                       for v in range(u+1))
        denominator = prod(factorial(k) for k in (a,l,u,g,r,d-1))
        assert F(e,factorial(n)) == I(0,0)*F(3**(A[1]+L[1]+U[1]),denominator)
        Y, XY, X = (I(i,j)/I(0,0) for i,j in ((0,1),(1,1),(1,0)))
        assert event(w,t) == Y and event(w,0) == XY
        c['root comparisons'] += 2
        if r:
            assert event(w,t-1) == F(r,r+1)*Y + F(1,r+1)*XY > Y/2
            c['highest interior'] += 1
        if l >= 2:
            assert event(w,ls[1]) == F(8,3 if L[1] else 4)*Y/(l+1) <= 2*Y/3
            c['earlier graft second label'] += 1
        if l == 1:
            ell, = ls
            assert event(ell,0) == X
            c['earlier singleton vs split'] += 1
            if a >= 2:
                assert event(ell,ac[1]) == F(8,3 if A[1] else 4)*X/(a+1) <= 2*X/3
                c['incoming graft second label'] += 1
            if a == 1:
                assert X < F(2,3)
                c['one incoming point tilt'] += 1
            if a == 0 and r == 0:
                assert (F(2,3) < Y) if d == 1 else (Y < F(3,3+d) <= F(3,5))
                c['last density split cases'] += 1
        c['total-volume identities'] += 1
    for key in sorted(c):
        print(key+':',c[key])


def reach_matrix(n,es):
    M = [[False]*n for _ in range(n)]
    for x,y in es:
        M[x][y] = True
    for i in range(n):
        for x,y in product(range(n),repeat=2):
            M[x][y] |= M[x][i] and M[i][y]
    return M


def examples(exe):
    # Both examples exceed Gupta's order cutoff and Aigner's width scope.
    # The prime induced six-point order also excludes the modular N-closure.
    for gaps,g in (((2,3),2),((2,2,3),1)):
        n, es, js, _, ls = serial(gaps,(3,0),(4,1),((1,0),)*len(gaps),(g,0))
        M = reach_matrix(n,es)
        R,term,common = recognize(n,es)
        assert len(R)==len(gaps) and common and not term and n>14
        u = next(y for x,y in es if x==0 and y!=1)
        a,b = ls[0][0], ls[1][0]
        assert all(not M[x][y] and not M[y][x] for x,y in combinations((a,b,u),2))
        B = (0,js[0],js[1],u,a,b)
        assert {(i,j) for i,j in product(range(6),repeat=2) if M[B[i]][B[j]]} == {
            (0,1),(0,2),(0,3),(1,2),(4,1),(4,2),(5,2)}
        for k in range(2,6):
            for S in combinations(B,k):
                assert any(len({(M[v][x],M[x][v]) for x in S})>1 for v in B if v not in S)
        e,bmin,x,y,_ = batch(exe,[(n,es)])[0]
        f,g = count(n,es+((x,y),)),count(n,es+((y,x),))
        assert (f+g,min(f,g))==(e,bmin) and 3*bmin>e
        print('serial-example (n, R, cover edges, strict witness x,y,num,den):', n,R,es,(x,y,f,e))
        print('prime induced six-point subposet (56 proper nonsingleton modules excluded):',B)

    # First unresolved incidence shape: induced-six-point example itself is linear.
    es0 = ((0,2),(1,2),(0,3),(4,3),(1,5))
    R0,t0,c0 = recognize(6,es0)
    assert R0 == ((0,2),(0,3),(1,2)) and not (t0 or c0)
    print('first mixed-incidence shape not covered by theorem:',R0,es0)


def main():
    ap = ArgumentParser()
    ap.add_argument('--binary', required=True)
    ap.add_argument('--max-order', type=int, default=10)
    args = ap.parse_args()
    census(args.binary,args.max_order)
    moments()
    examples(args.binary)


if __name__=='__main__':
    main()
