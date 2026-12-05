#!/usr/bin/env python3
"""Exact arithmetic checks for CURVATURE-BOUND.md, not a topology verifier."""
from fractions import Fraction as R
from itertools import combinations, product


def floor(x):
    return x.numerator // x.denominator


cases = [
    ('12, o<=2', 12, R(3, 2), 12),
    ('12, o=3', 12, R(5, 4), 8),
    ('12, o=4', 12, R(1), 8),
    ('12, o=5', 12, R(3, 4), 6),
    ('14', 14, R(5, 3), 14),
    ('16', 16, R(2), 16),
    ('18 (all larger scale linearly)', 18, R(18, 6), 18),
]
for name, d, u, q in cases:
    lhs, rhs = u + R(5, 6)*d, 23*(9*u-q)
    assert lhs <= rhs
    print(f'nonsaturated {name}: left={lhs}, right={rhs}')

# Audit all endpoint flags and possible gap weights in the saturated case.
for a in range(7):
    worst_ratio = R(0)
    for flags in combinations(range(6), a):
        pair_higher = sum({2*i, 2*i+1} <= set(flags) for i in range(3))
        pair_degree_three = sum(not ({2*i, 2*i+1} & set(flags)) for i in range(3))
        for run_wt in product((0, 1), repeat=3):
            for gap_wt in product((0, R(1, 2), 1), repeat=3):
                if any(gap_wt[i] == 1 and not ({2*i, 2*i+1} <= set(flags)) for i in range(3)):
                    continue
                q = sum(run_wt) + sum(gap_wt)
                slack = R(9, 2) + R(a, 3) - q
                if a == 0 and q == R(9, 2):  # good face
                    assert slack == 0
                    continue
                assert slack > 0
                worst_ratio = max(worst_ratio, (R(1, 2) + R(5, 3)*pair_degree_three)/slack)
                assert gap_wt.count(1) <= pair_higher
    assert worst_ratio <= 23
    print(f'saturated, not good, high-degree endpoints={a}: max relaxed ratio={worst_ratio}')

# Smoke-test the triangle-cluster calculation on every subset of the eight
# faces of the octahedron (the closed good component at Song's equality case).
triangles = list(product((0, 1), (2, 3), (4, 5)))
for flags in product((False, True), repeat=len(triangles)):
    ts = [t for t, flag in zip(triangles, flags) if flag]
    mult = {e: sum(set(e) <= set(t) for t in ts) for e in combinations(range(6), 2)}
    b = sum(v == 1 for v in mult.values())
    assert b == 0 and len(ts) in (0, 8) or b >= 3 and 3*len(ts) <= 10*b
print('all 256 octahedral face subsets pass the boundary-count smoke test')

n,m,chi,t = 60,72,2,0
assert 1602*m == 1991*n-2058*chi+23*t
assert R(87,70)-R(1991,1602) == R(1,28035)
assert R(90,70)-R(2058,1602) == R(30,28035)
for chi in (1, 2):
    c = chi*2058
    lower = (c + 388)//389
    assert lower == (6 if chi == 1 else 11)
    old = lambda n: R(87*n-90*chi, 70)
    new = lambda n: R(1991*n-2058*chi, 1602)
    bound = next(n for n in range(lower, 28036+30*chi) if floor(new(n)) < floor(old(n)))
    assert old(bound)-new(bound) == R(bound-30*chi, 28035)
    print(f'chi={chi}: first strict rounded improvement n={bound}, {floor(old(bound))}->{floor(new(bound))}; old={old(bound)} new={new(bound)}')
