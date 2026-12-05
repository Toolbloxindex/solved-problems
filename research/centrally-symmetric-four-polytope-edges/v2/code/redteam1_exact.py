#!/usr/bin/env python3
"""Independent red-team checks: strict integer Fourier–Motzkin and graphs.

No campaign algorithms imported. Finite stress tests are not the upper proof.
Run from any directory: nice -n 10 python3 code/redteam1_exact.py
"""
import json
from itertools import combinations, product
from math import gcd
from pathlib import Path
from random import Random

DATA = Path(__file__).resolve().parents[1] / 'data'


def cancel(p, q, j):
    # q[j] > 0; scale p positively, then subtract p[j] times q.
    return normalize(q[j] * x - p[j] * y
                     for k, (x, y) in enumerate(zip(p, q, strict=True)) if k != j)


def normalize(row):
    row = tuple(row)
    g = gcd(*row)
    return tuple(x // g for x in row) if g else row


def feasible_strict(rows, dim):
    """A row (a,b) means a.x < b, including constant strict inequalities."""
    while True:
        if any(not any(r[:-1]) and r[-1] <= 0 for r in rows):
            return False
        rows = {r for r in rows if any(r[:-1])}
        if not rows:
            return True
        j = min(range(dim), key=lambda k: (sum(r[k] > 0 for r in rows)
                                            * sum(r[k] < 0 for r in rows)))
        pos = [r for r in rows if r[j] > 0]
        neg = [r for r in rows if r[j] < 0]
        # A coordinate exists iff every strict lower bound is below every
        # strict upper bound. If one side is empty there is no pair condition.
        rows = {r[:j] + r[j+1:] for r in rows if not r[j]} | {
            cancel(n, p, j) for p in pos for n in neg}
        dim -= 1


def exposed(points, i, j):
    qs = [points[i] + (1,), points[j] + (1,)]
    rows = {v + (1,) for k, v in enumerate(points) if k not in (i, j)}
    # Substitute two exact equalities into all other (strict) inequalities.
    while qs:
        q = qs.pop()
        k = next((z for z, x in enumerate(q[:-1]) if x), None)
        if k is None:
            if q[-1]:
                return False
            continue
        if q[k] < 0:
            q = tuple(-x for x in q)
        qs = [cancel(p, q, k) for p in qs]
        rows = {cancel(r, q, k) for r in rows}
    return feasible_strict(rows, len(next(iter(rows))) - 1)


def minus(v):
    return tuple(-x for x in v)


def edges(reps):
    points = reps + [minus(v) for v in reps]
    assert len(set(points)) == len(points)
    return {(i, j) for i, j in combinations(range(len(points)), 2) if exposed(points, i, j)}


def det(mat):
    if not mat:
        return 1
    return sum((-1)**k * x * det([r[:k] + r[k+1:] for r in mat[1:]])
               for k, x in enumerate(mat[0]) if x)


def generic(reps):
    return all(det(list(rs)) for rs in combinations(reps, 4))


def check_local(E, m):
    deficient = {(i, j) for i, j in combinations(range(m), 2)
                 if (i, j) not in E or (i, j+m) not in E}
    for six in combinations(range(m), 6):
        assert len(deficient.intersection(combinations(six, 2))) >= 2, (E, six)
    return deficient


def rep_tests():
    fixture = [tuple(p) for p in json.loads((DATA / 'witness12.json').read_text())['points']]
    target = {(17,0,0,0), (0,17,0,0), (0,0,17,0), (0,0,0,17),
              (-6,9,-12,19), (-10,-19,14,-8)}
    assert set(fixture[:6]) == target and fixture[6:] == [minus(v) for v in fixture[:6]]
    E = edges(fixture[:6]); assert len(E) == 56
    assert {i for e in E for i in e} == set(range(12))
    assert generic(fixture[:6])
    stored = {tuple(e) for e in json.loads((DATA / 'witness12-verified.json').read_text())['edges']}
    assert stored == E
    missing = [e for e in combinations(range(12), 2) if e[1] != e[0]+6 and e not in E]
    print(f'Independent witness: 12 extreme points, rank 4, {len(E)} labelled edges; missing nonantipodal {missing}; deficient {sorted(check_local(E, 6))}')

    rng = Random(6119)
    base = [tuple(9 * (i == j) for j in range(4)) for i in range(4)]
    counts = {}; all_extreme = 0
    for t in range(300):
        m = 6 + t % 3
        while True:
            reps = base + [tuple(rng.randint(-17, 17) for _ in range(4)) for _ in range(m-4)]
            if generic(reps):
                break
        E = edges(reps)
        all_extreme += len({i for e in E for i in e}) == 2*m
        ds = check_local(E, m)
        if m == 6:
            counts[len(ds)] = counts.get(len(ds), 0) + 1
    print(f'300 generic rank-four fixtures (m=6,7,8), {all_extreme} with all 2m extreme; no six-pair violation. m=6 deficiency histogram: {dict(sorted(counts.items()))}')

    cube = [(1,) + xyz for xyz in product((-1, 1), repeat=3)]
    E = edges(cube); assert not generic(cube) and len(E) == 32
    check_local(E, 8)
    counts = []
    for _ in range(8):
        while True:
            perturbed = [tuple(10**5 * x + rng.randint(-20, 20) for x in v) for v in cube]
            if generic(perturbed):
                break
        Q = edges(perturbed)
        assert E <= Q
        check_local(Q, 8)
        counts.append(len(Q))
    print(f'Degenerate 4-cube: 32 edges, all retained in each of eight generic symmetric perturbations; counts {counts}')


def tie_tests():
    # Three increasingly directed consecutive sums s1, s2, s3 satisfy
    # s2=s1+s3, so every circuit coefficient is tied for the minimum.
    B = [(2, -1), (2, 1), (3, 2), (4, 3), (2, 3), (1, 2)]
    def cross(a, b):
        return a[0]*b[1] - a[1]*b[0]
    d = cross(B[4], B[5])
    reps = [tuple(d * (i == j) for j in range(4)) for i in range(4)]
    reps += [tuple(-cross(b, B[5]) for b in B[:4]),
             tuple(-cross(B[4], b) for b in B[:4])]
    assert generic(reps)
    E = edges(reps)
    assert {i for e in E for i in e} == set(range(12))
    for a, u in enumerate([(-1, 1), (1, 0), (-3, 5)]):
        w = [x*u[0] + y*u[1] for x, y in B]
        assert all(w) and all(sum(v*x for v, x in zip(w, col, strict=True)) == 0
                              for col in zip(*reps, strict=True))
        pair = (2*a, 2*a + 1)
        W = sum(abs(w[j]) for j in pair)
        assert 2*W == sum(map(abs, w))
        signed = tuple(sorted(j + 6*(w[j] < 0) for j in pair))
        assert signed not in E
    missing = check_local(E, 6)
    assert {(0, 1), (2, 3), (4, 5)} <= missing
    assert missing & {(1, 2), (3, 4), (0, 5)}
    print(f'Exact circuit tie: all three signs/cases yield W=total/2 and absent edges; independently counted {len(E)} edges and a deficiency in the rotated matching')


def graph_tests():
    for m in range(6, 9):
        es = list(combinations(range(m), 2))
        six = [sum(1 << i for i, (u, v) in enumerate(es) if u in S and v in S)
               for S in combinations(range(m), 6)]
        parts = [i % 4 for i in range(m)]
        t4 = sum(parts[u] != parts[v] for u, v in es)
        good = []
        for d in range(len(es) - t4 + 1):
            count = 0
            for miss in combinations(range(len(es)), d):
                M = sum(1 << i for i in miss)
                count += all((M & S).bit_count() >= 2 for S in six)
            good.append(count)
        assert all(x == 0 for x in good[:-1]) and good[-1] > 0
        print(f'Graphs m={m}: numbers passing six-set test with 0..{len(es)-t4} missing={good}; extremum {t4}')


if __name__ == '__main__':
    rep_tests()
    tie_tests()
    graph_tests()
