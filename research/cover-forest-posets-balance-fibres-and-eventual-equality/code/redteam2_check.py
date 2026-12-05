#!/usr/bin/env python3
"""Labeled edge-subset census and literal extension traversal; no writer imports.

Run from the campaign directory: nice -n 10 python3 code/redteam2_check.py
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil


def components(vertices, edges):
    blocks = [{x} for x in vertices]
    for a, b in edges:
        A = next(s for s in blocks if a in s)
        B = next(s for s in blocks if b in s)
        if A is not B:
            A.update(B)
            blocks.remove(B)
    return blocks


def count(vertices, edges):
    """Enumerate extensions (no DP); keep orientation counts for every pair."""
    req = {a: {b for b, x in edges if x == a} for a in vertices}
    xy = Counter()
    e = 0
    first = None

    def walk(seq, todo):
        nonlocal e, first
        if not todo:
            e += 1
            if first is None:
                first = seq
            for pair in combinations(seq, 2):
                xy[pair] += 1
        else:
            for x in sorted(todo):
                if not req[x] & todo:
                    walk(seq + (x,), todo - {x})

    walk((), set(vertices))
    assert e
    minor = max((min(xy[x, y], xy[y, x]) for x, y in combinations(vertices, 2)), default=0)
    return e, xy, first, F(minor, e)


def induced(S, edges):
    return tuple((x, y) for x, y in edges if x in S and y in S)


def test(n, edges):
    V = set(range(n))
    e, xy, order, d = count(V, edges)
    # An ordered pair is a relation iff every extension agrees on it.
    up = {x: {y for y in V if xy[x, y] == e} for x in V}
    down = {x: {y for y in V if x in up[y]} for x in V}
    assert set(edges) == {(x, y) for x in V for y in up[x] if not (up[x] & down[y])}
    A = {x: {x} | up[x] | down[x] for x in V}
    universal = {x for x in V if A[x] == V}
    degree = max((n - len(a) for a in A.values()), default=0)
    if n >= 2 and not universal:
        assert any(not (A[x] & A[y]) for x, y in combinations(V, 2))
        assert degree >= ceil(n / 2)

    # An ordinal cut must be a prefix of *any* extension; check all prefixes.
    cuts = [0] + [i for i in range(1, n) if all(y in up[x] for x in order[:i] for y in order[i:])] + [n]
    factors = [set(order[a:b]) for a, b in zip(cuts, cuts[1:]) if b > a]
    decomp = len(factors) > 1
    parts = components(V, edges)
    if decomp:
        assert len(parts) == 1 and universal
        assert universal == set().union(*(s for s in factors if len(s) == 1))
        k = len(universal)
        L = factors[0] if len(factors[0]) > 1 else set()
        U = factors[-1] if len(factors[-1]) > 1 else set()
        assert factors == ([L] if L else []) + [{x} for x in order if x in universal] + ([U] if U else [])
        assert k >= 1
        ends = []
        for S, direction in [(L, up), (U, down)]:
            sc = components(S, induced(S, edges))
            if S:
                assert len(sc) >= 2
                assert all(sum(not direction[x] & c for x in c) == 1 for c in sc)
                ends.append(tuple(sorted(map(len, sc))))
        dL = count(L, induced(L, edges))[3]
        dU = count(U, induced(U, edges))[3]
        assert d == max(dL, dU)
        assert (d == F(1, 3)) == (bool(ends) and all(s == (1, 2) for s in ends))
    if n >= 2 and not decomp:
        assert not universal
    assert d == 0 or d >= F(1, 3)

    slots = 0
    for a, b in combinations(V, 2):
        if down[a] or down[b] or not up[a] or not up[b] or up[a] & up[b]:
            continue
        if any(y not in up[x] and x not in up[y] for S in [up[a], up[b]] for x, y in combinations(S, 2)):
            continue
        if xy[a, b] > xy[b, a]:
            a, b = b, a
        accum = [0] + [xy[a, x] for x in sorted({b} | up[b], key=lambda x: len(down[x]))] + [e]
        q = [y-x for x, y in zip(accum, accum[1:])]
        assert q[0] > q[1] and all(x >= y for x, y in zip(q, q[1:])) and d > F(1, 3)
        slots += 1
    return d, decomp, slots, degree, e


def census():
    print('n,oriented_labeled_forests,decomposable,eq_decomp,eq_indecomp,slot_pairs')
    for n in range(7):
        V = range(n)
        all_edges = tuple(combinations(V, 2))
        counts = Counter()
        for k in range(max(n, 1)):
            for H in combinations(all_edges, k):
                if k != n - len(components(V, H)):
                    continue  # forest iff each connected component has |V|-1 edges
                for signs in product((1, -1), repeat=k):
                    es = tuple(edge[::s] for edge, s in zip(H, signs))
                    d, dec, slots, *_ = test(n, es)
                    counts['total'] += 1
                    counts['dec'] += dec
                    counts['slots'] += slots
                    if d == F(1, 3):
                        counts['eq_dec' if dec else 'eq_ind'] += 1
        print(n, *(counts[t] for t in ('total', 'dec', 'eq_dec', 'eq_ind', 'slots')), sep=',', flush=True)


def examples():
    for m in range(2, 9):
        edges = tuple((x, x+1) for x in range(2*m-1) if x != m-1) + ((0, 2*m-1),)
        _, dec, _, degree, _ = test(2*m, edges)
        assert not dec and degree == m
    for m in range(4, 15):
        edges = ((0, 1), (1, 3), (2, 3)) + tuple((x, x+1) for x in range(3, m-1))
        d, dec, _, _, e = test(m+1, edges)  # an extra singleton
        assert not dec and d > F(1, 3) and e == 3*(m+1)
    for k in range(1, 9):
        mids = tuple((x, x+1) for x in range(3, k+2))
        ends = ((0, 1), (1, 3), (2, 3), (k+2, k+3), (k+2, k+5), (k+3, k+4))
        assert test(k+6, mids+ends)[:2] == (F(1, 3), True)
    assert test(5, ((0, 2), (0, 3), (1, 4), (2, 4)))[0] == F(4, 11)
    print('targets: 7 sharp paths; 11 singleton/chain-tail boundary tests; 8 double-T normal forms; Ma N-containing cover path 4/11')


if __name__ == '__main__':
    census()
    examples()
