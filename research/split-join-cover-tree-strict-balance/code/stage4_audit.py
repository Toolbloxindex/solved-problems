#!/usr/bin/env python3
"""Check the unique split-to-join theorem's residual and shuffle identities.
Standard library. Residual: two exact counters; --checks: finite regressions.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial

from exact import all_counts, count
from stage2_audit import trees
from stage3_audit import rooted_forests

Z, S, Q = (0, False), (1, False), (4, True)


def diagram(B, A, U, L, D):
    # Grafts labeled internally in ordinal-block order. Each T is labeled
    # lower, upper, singleton. Covers (not transitive completion) suffice.
    n = B + 1
    es = [(i, i+1) for i in range(B)]
    groups, packets = [], []
    for (size, fork), root, inward in zip((A, U, L, D), (0, 0, B, B), (True, False, True, False)):
        g = tuple(range(n, n + size))
        groups.append(g)
        n += size
        packet = (g[:3] if inward else g[-3:]) if fork else ()
        packets.append(packet)
        if not g:
            continue
        if fork:
            a, b, c = packet
            es.append((a, b))
            pts = g[3:] if inward else g[:-3]
            bs = [((a, c), (b, c))] if inward else []
            bs += [((x,), (x,)) for x in pts]
            if not inward:
                bs.append(((a, c), (b, c)))
        else:
            bs = [((x,), (x,)) for x in g]
        if inward:
            bs.append(((root,), (root,)))
        else:
            bs.insert(0, ((root,), (root,)))
        for (_, hi), (lo, _) in zip(bs, bs[1:]):
            es.extend(product(hi, lo))
    assert len(es) == n - 1
    return n, tuple(es), groups, packets


def list_extensions(n, es):
    # Independent of memoized imposed-relation ideals counts: list actual
    # topological orders by destructive indegree updates and tally all pairs.
    incoming = [0]*n
    outgoing = [[] for _ in range(n)]
    for x, y in es:
        incoming[y] += 1
        outgoing[x].append(y)
    ext = 0
    pairs = {(x, y): 0 for x in range(n) for y in range(n) if x != y}
    order = []

    def go():
        nonlocal ext
        if len(order) == n:
            ext += 1
            for x, y in combinations(order, 2):
                pairs[x, y] += 1
            return
        for x, k in enumerate(incoming):
            if k == 0:
                incoming[x] = -1
                for y in outgoing[x]:
                    incoming[y] -= 1
                order.append(x)
                go()
                order.pop()
                for y in outgoing[x]:
                    incoming[y] += 1
                incoming[x] = 0
    go()
    return ext, pairs


def residual():
    # If L=Q then A vanishes, otherwise a<=1 if U=S and <=2 if U=Q.
    # D is subject to the dual bounds. Thus A and D are chains in this list.
    print('a,u,l,d,n,extensions,x,y,x_before_y,y_before_x,delta')
    rows = []
    for U, L in product((S, Q), repeat=2):
        max_a = 0 if L == Q else 2 if U == Q else 1
        max_d = 0 if U == Q else 2 if L == Q else 1
        for a, d in product(range(max_a + 1), range(max_d + 1)):
            n, es, _, _ = diagram(2, (a, False), U, L, (d, False))
            e, ps = all_counts(n, es)
            assert (e, ps) == list_extensions(n, es)
            x, y = max(combinations(range(n), 2), key=lambda xy: min(ps[xy], e - ps[xy]))
            b = min(ps[x,y], ps[y,x])
            assert 3*b > e
            rows.append((a, U[0], L[0], d, n, e, x, y, ps[x,y], ps[y,x], F(b,e)))
    assert len(rows) == 11
    for row in sorted(rows):
        print(','.join(map(str, row)))


def formula_checks():
    totals = Counter()
    for B, A, D in product((3,4,5,7,17,32), (Z, S, (2,False), (6,False), (3,True), (7,True)),
                           (Z, S, (5,False), (3,True), (6,True))):
        n, es, (ag, _, lg, _), (ap, _, _, dp) = diagram(B, A, S, S, D)
        ev = es + tuple((p[1],p[2]) for p in (ap, dp) if p) # first internal T order
        a, d, y = A[0], D[0], lg[0]
        M, N = a+B+1, d+B+1
        H = M*N+B
        assert count(n, ev) == H and count(n, es) == H*3**(bool(ap) + bool(dp))
        p = lambda r: F(N*r + max(0,r-a-1), H)
        main = ag + tuple(range(B+1))
        for r, v in enumerate(main, 1):
            assert F(count(n, ev + ((y,v),)), H) == p(r)
            totals['virtual rank events'] += 1
        if ap:
            wanted = ((2*p(1)+p(2))/3, (p(2)+2*p(3))/3, (p(1)+p(2)+p(3))/3)
            for v, prob in zip(ap, wanted):
                assert F(count(n, es + ((y,v),)), count(n, es)) == prob
                totals['real T events'] += 1
        totals['singleton gap models'] += 1

    # Exact Dirichlet mixture for the B=2 cutoff: y=(T-S), z=(1-T), x=S.
    def left_of_s(a, u, l, d):
        tot = event = 0
        for i, j in product(range(u+1), range(l+1)):
            A, B, C = a+j+1, i+l-j+2, d+u-i+1
            w = comb(u,i)*comb(l,j)*factorial(A-1)*factorial(B-1)*factorial(C-1)
            q = F(A,A+B) if l == 1 else 1-(F(B,A+B)*F(B+1,A+B+1)*F(B+2,A+B+2))*(1+F(A,3*(A+B+3)))
            event += w*q
            tot += w
        return event/tot

    cutoff = 1-(F(10,12)*F(11,13)*F(12,14))*(1+F(2,45))
    assert cutoff > F(1,3)
    for a, U, L, d in product((0,1,2,3,5,8), (S,Q), (S,Q), (0,1,4,9)):
        n, es, (_, _, lg, _), _ = diagram(2, (a,False), U, L, (d,False))
        p = F(count(n, es + ((lg[0],0),)), count(n, es))
        assert p == left_of_s(a, U[0], L[0], d)
        if a > 0 and L == Q:
            assert p >= cutoff
        elif L == S:
            assert p >= F(a+1, a+U[0]+L[0]+3)
        totals['Dirichlet mixture events'] += 1
    print(f'beta(2,10) cutoff value = {cutoff}')
    print(dict(totals))


def recognize(cap):
    ff = rooted_forests(cap-3)
    _, ts = trees(cap)
    k = total = 0
    for n in range(2, len(ts)):
        found = 0
        expected = sum(len(ff[a])*len(ff[u])*len(ff[l])*len(ff[d])
                       for a in range(n-3) for d in range(n-3) for u in range(1,n-2)
                       for l in range(1,n-2) if a+u+l+d <= n-2)
        for _, es, _ in ts[n]:
            ins, outs = [0]*n, [0]*n
            up = [0]*n
            for x,y in es:
                ins[y] += 1
                outs[x] += 1
                up[x] |= 1 << y
            for i in range(n):
                for j in range(n):
                    if up[j] >> i & 1:
                        up[j] |= up[i]
            if sum(outs[x]>=2 and ins[y]>=2 and up[x]>>y&1 for x,y in product(range(n),repeat=2)) == 1:
                e, ps = all_counts(n, es)
                assert any(e < 3*z < 2*e for z in ps.values())
                found += 1
            total += 1
        assert found == expected
        k += found
        print(f'order {n}: unique corridor = {found} / {len(ts[n])}')
    print(f'independent recognition through order {cap}: {k} strict out of {k} recognized / {total} orientations')


if __name__ == '__main__':
    arg = argparse.ArgumentParser()
    arg.add_argument('--checks', action='store_true')
    args = arg.parse_args()
    if args.checks:
        formula_checks()
        recognize(8)
    else:
        residual()
