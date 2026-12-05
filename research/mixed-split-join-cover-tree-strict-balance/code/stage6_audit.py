#!/usr/bin/env python3
"""Exact replay for the mixed three-pair reduction and its finite residual."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial

from exact import count
from stage2_audit import trees
from stage5_audit import batch, recognize


def reduced(k, b, d, triples=False):
    """Central labels 0..k, then the labels of a, v, u, w, B and E."""
    a, v, u, w = range(k + 1, k + 5)
    edges = [(i, i + 1) for i in range(k)]
    edges += [(0, v), (a, v), (u, k), (u, w)]
    n = k + 5
    for root, size, inward in ((u, b, True), (v, d, False)):
        if triples and size == 3:
            if inward:
                edges += [(n, n + 1), (n + 1, root), (n + 2, root)]
            else:
                edges += [(root, n), (n, n + 1), (root, n + 2)]
            n += 3
        else:
            for _ in range(size):
                edges.append((n, root) if inward else (root, n))
                root = n
                n += 1
    return n, tuple(edges)


def integral(k, b, d, rank_power):
    """Integrate the monomials separately over H<V and V<H."""
    total = Fraction(0)
    for i, j, (extra, coeff), h_smaller in product(
            range(k), range(d + 1), ((0, b + 2), (1, -b - 1)), (False, True)):
        h = k - 1 - i + b + 1 + extra
        v = j + 1 - rank_power
        truncation_power = rank_power + i + 1
        if h_smaller:
            h += truncation_power
        else:
            v += truncation_power
        total += Fraction((-1)**(i + j) * comb(k - 1, i) * comb(d, j) * coeff,
                          truncation_power * (h + v + 2) * ((h if h_smaller else v) + 1))
    return total


def moments():
    for k, b, d in product(range(1, 8), range(5), range(5)):
        n, edges = reduced(k, b, d)
        normalization = (b + 1) * (b + 2) * factorial(b) * factorial(d) * factorial(k - 1)
        e = count(n, edges)
        volume = integral(k, b, d, 0)
        assert volume / normalization == Fraction(e, factorial(n))
        q = integral(k, b, d, 1) / volume
        assert q == Fraction(count(n, edges + ((k + 1, 0),)), e)
    print('volume and comparison matched on 175 reduced diagrams')
    for k in range(1, 6):
        d = max(0, k - 2)
        n, edges = reduced(k, 0, d)
        e = count(n, edges)
        p = Fraction(count(n, edges + ((k + 1, 0),)), e)
        assert p > Fraction(1, 3)
        print(f'threshold k={k} d={d} count={p.numerator}/{p.denominator}')


def beta_binomial(n, j, a, b):
    normalizer = Fraction(factorial(a - 1) * factorial(b - 1), factorial(a + b - 1))
    beta = Fraction(factorial(j + a - 1) * factorial(n - j + b - 1), factorial(n + a + b - 1))
    return comb(n, j) * beta / normalizer


def slot_bounds():
    base = []
    for j in range(1, 6):
        b = max(1, 10 // j - 1)
        p = beta_binomial(5, j, 2, b)
        assert p < Fraction(1, 3)
        assert b == 1 or beta_binomial(5, j, 2, b - 1) <= p
        assert beta_binomial(5, j, 2, b + 1) <= p
        base.append(p)
    print('beta(2,b) base maxima:', ', '.join(map(str, base)))
    checked = 0
    for n in range(5, 15):
        for b in range(1, 3*n):
            for j in range(1, n + 1):
                assert beta_binomial(n, j, 1, b) < Fraction(1, 3)
                assert beta_binomial(n, j, 2, b) < Fraction(1, 3)
                checked += 2
    print(f'{checked} finite slot-bound checks passed')


def residual(binary):
    params = [(k, b, d) for k in range(3, 6) for b, d in product(range(k - 2), repeat=2)]
    cases = [reduced(*row) for row in params]
    print('k,b,d,order,extensions,x,y,x_before_y')
    for (k, b, d), (n, edges), (e, bal, x, y, _) in zip(params, cases, batch(binary, cases), strict=True):
        assert count(n, edges) == e
        p = count(n, edges + ((x, y),))
        assert 3 * min(p, e - p) > e
        assert min(p, e - p) == bal
        print(k, b, d, n, e, x, y, p, sep=',')


def closure(n, edges):
    above = [set() for _ in range(n)]
    for a, b in edges:
        above[a].add(b)
    for z in range(n):
        for a in range(n):
            if z in above[a]:
                above[a].update(above[z])
    return above


def outside_overlap(binary):
    k = 6
    n, edges = reduced(k, 3, 3, triples=True)
    a, v, u, w = range(k + 1, k + 5)
    prime = {a, v, 0, k, u, w}
    above = closure(n, edges)
    antichain = (a, 0, u)
    assert all(x not in above[y] and y not in above[x] for x, y in combinations(antichain, 2))
    for size in range(2, len(prime)):
        for module in combinations(prime, size):
            assert any(len({(q in above[x], x in above[q]) for x in module}) > 1
                       for q in prime.difference(module))
    pairs, terminal, common = recognize(n, edges)
    assert set(pairs) == {(0, k), (0, v), (u, k)} and not terminal and not common
    (e, bal, x, y, _), = batch(binary, [(n, edges)])
    p = count(n, edges + ((x, y),))
    assert count(n, edges) == e and min(p, e - p) == bal and 3*bal > e
    print(f'outside overlap: order={n}, edges={edges}, antichain={antichain}, prime={sorted(prime)}')
    print(f'outside overlap witness: p({x},{y})={p}/{e}')


def exceptional_outer_graft():
    for length in (2, 3):
        path = (0, *range(9, 8 + length), 4)
        x = path[-2]
        edges = ((0, 1), (2, 1), (2, 3), (5, 6), (6, 8), (7, 8), (8, 4))
        edges += tuple(zip(path, path[1:]))
        n = len(edges) + 1
        pair = (6, x) if length == 2 else (x, 8)
        p = Fraction(count(n, edges + (pair,)), count(n, edges))
        assert p < Fraction(2, 3)
        print(f'exceptional outer graft length={length}, p{pair}={p}')


def census(binary):
    _, oriented = trees(10)
    print('order,mixed,subdivided_center,long_outer_only,all_three_edges,selected_without_stage5')
    for n, rows in enumerate(oriented[1:], 1):
        mixed = centers = outer = short = outside = 0
        cases = []
        for _, edges, _ in rows:
            pairs, terminal, common = recognize(n, edges)
            if len(pairs) != 3 or len({x for x, _ in pairs}) != 2 or len({y for _, y in pairs}) != 2:
                continue
            s = next(x for x, _ in pairs if sum(a == x for a, _ in pairs) == 2)
            t = next(y for _, y in pairs if sum(b == y for _, b in pairs) == 2)
            u = next(x for x, _ in pairs if x != s)
            v = next(y for _, y in pairs if y != t)
            above = closure(n, edges)
            if s in above[u] or u in above[s] or t in above[v] or v in above[t]:
                continue
            mixed += 1
            center = (s, t) not in edges
            long_outer = (len(above[s] & {x for x in range(n) if v in above[x]}) >= 2 or
                          len(above[u] & {x for x in range(n) if t in above[x]}) >= 2)
            all_edges = (s, v) in edges and (u, t) in edges and not center
            centers += center
            outer += not center and long_outer
            short += all_edges
            if center or long_outer or all_edges:
                cases.append((n, edges))
                outside += not (terminal or common)
        assert all(3 * bal > e for e, bal, *_ in batch(binary, cases))
        print(n, mixed, centers, outer, short, outside, sep=',')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--binary', required=True)
    args = parser.parse_args()
    slot_bounds()
    moments()
    residual(args.binary)
    outside_overlap(args.binary)
    exceptional_outer_graft()
    census(args.binary)
