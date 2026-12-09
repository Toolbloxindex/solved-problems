#!/usr/bin/env python3
"""Exact arithmetic checks for the counterexample and Example 1."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from random import Random


def sign(value):
    return int(value > 0) - int(value < 0)


def parity(order):
    return (-1) ** sum(a > b for a, b in combinations(order, 2))


def determinant(matrix):
    n = len(matrix)
    return sum(parity(p) * prod(matrix[p[j]][j] for j in range(n))
               for p in permutations(range(n)))


def formation(columns, rates):
    return tuple(sum(a * value for a, value in zip(row, rates))
                 for row in zip(*columns))


def jacobian(columns, derivatives):
    return tuple(zip(*(formation(columns, column)
                       for column in zip(*derivatives))))


def hoopings(columns, derivatives, rank):
    """Enumerate signed, admissible labelled cycle covers by edge support."""
    n = len(columns[0])
    for vertices in combinations(range(n), rank):
        for targets in permutations(vertices):
            possible = [
                [(r, sign(col[i] * derivatives[r][j]))
                 for r, col in enumerate(columns)
                 if col[i] * derivatives[r][j]]
                for j, i in zip(vertices, targets)
            ]
            for assignment in product(*possible):
                labels, signs = zip(*assignment)
                if len(set(labels)) != rank:
                    continue
                minor = determinant([[columns[r][i] for r in labels]
                                     for i in vertices])
                if minor:
                    hoop_sign = (-1) ** (rank + 1) * parity(targets) * prod(signs)
                    yield tuple(zip(vertices, targets, labels)), signs, hoop_sign


def replay_split_rate():
    columns = ((1, 0, -1), (-1, 0, 1), (0, -1, 1), (0, 1, -1))
    assert formation(columns, (1, 0, 0, 0)) == (1, 0, -1)
    assert all(sum(a) == 0 for a in columns)
    assert determinant(((columns[0][0], columns[2][0]),
                        (columns[0][1], columns[2][1]))) == -1

    def rates(x, y):
        return (4 + max(x - 2, 0)**2 + (y - 1)**2,
                5 - max(2 - x, 0)**2, y, 1)

    def derivatives(x, y):
        return ((2*max(x - 2, 0), 2*(y - 1), 0),
                (2*max(2 - x, 0), 0, 0), (0, 1, 0), (0, 0, 0))

    for point, expected in (((1, 1, 3), 2), ((3, 1, 1), -2)):
        x, y, _ = point
        assert min(point) > 0 and sum(point) == 5
        assert min(rates(x, y)) > 0
        assert formation(columns, rates(x, y)) == (0, 0, 0)
        j = jacobian(columns, derivatives(x, y))
        reduced = tuple(tuple(row[k] - row[2] for k in (0, 1)) for row in j[:2])
        assert determinant(reduced) == expected
        assert sum(determinant([[j[i][k] for k in v] for i in v])
                   for v in combinations(range(3), 2)) == expected
        print(f"Counterexample equilibrium {point}: reduced determinant {expected:+}")

    # Each partial has a fixed sign on each of the 3 x 3 cells, including
    # the equality cells. Therefore the representatives exhaust graph types.
    all_signs = defaultdict(set)
    for x, y in product((1, 2, 3), (Q(1, 2), 1, 2)):
        h = tuple(hoopings(columns, derivatives(x, y), 2))
        if x == 2:
            assert h == ()
        else:
            label = 1 if x < 2 else 0
            signs = (-1 if x < 2 else 1, -1)
            assert h == ((((0, 0, label), (1, 1, 2)), signs, sign(x - 2)),)
        for key, signs, total_sign in h:
            all_signs[key].add((signs, total_sign))
    assert len(all_signs) == 2 and all(len(s) == 1 for s in all_signs.values())
    print("Counterexample: 9 sign cells, 2 labelled size-two hoopings, "
          "at most 1 per cell, no edge or hoop sign variation within a label")

    # Rank-one control is the same split rate with the Y coordinate omitted.
    columns = ((1, -1), (-1, 1))
    for x in (1, 2, 3):
        h = tuple(hoopings(columns, tuple((d[0], 0) for d in derivatives(x, 1)[:2]), 1))
        assert len(h) == int(x != 2)
        if h:
            assert h[0][0] == ((0, 0, int(x < 2)),)
            assert h[0][2] == sign(x - 2)
    assert all(formation(columns, rates(x, 1)[:2]) == (0, 0) for x in (1, 3))
    print("Rank-one control: 2 equilibria on x+z=4, derivatives -2,+2")


# Reaction order R1, R-1, R2, R-2, Ra, Rb, Rc. Constant sources
# have identically zero derivative and cannot label a hooping.
EXAMPLE_COLUMNS = (
    (-1, 0, 1), (1, 0, -1), (0, 1, -1), (0, -1, 1),
    (-1, 0, 0), (0, -1, 0), (0, 0, -1),
)


def example_derivatives(k, a, c):
    k1, km1, k2, km2, ga, gb, gc = k
    return ((k1*c*c, 0, 2*k1*a*c), (0, 0, 3*km1*c*c), (0, 0, k2),
            (0, km2, 0), (ga, 0, 0), (0, gb, 0), (0, 0, gc))


def eq6(k, a, c):
    k1, km1, k2, km2, ga, gb, gc = k
    return ((2*k1*a*c - 3*km1*c*c)*(km2 + gb)*ga
            - (k2*gb + (km2 + gb)*gc)*(ga + k1*c*c))


def eval_poly(coefficients, x):
    result = 0
    for coefficient in coefficients:
        result = result*x + coefficient
    return result


def bisect(poly, lo, hi):
    left_sign = sign(eval_poly(poly, lo))
    assert left_sign * sign(eval_poly(poly, hi)) == -1
    for _ in range(72):
        mid = (lo + hi)/2
        mid_sign = sign(eval_poly(poly, mid))
        if not mid_sign:
            return mid, mid
        if mid_sign == left_sign:
            lo = mid
        else:
            hi = mid
    return lo, hi


class Interval:
    """Closed rational intervals for verifying the stability inequalities."""

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi

    def __add__(self, other):
        other = other if isinstance(other, Interval) else Interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = other if isinstance(other, Interval) else Interval(other)
        ends = [a*b for a, b in product((self.lo, self.hi), (other.lo, other.hi))]
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__


def replay_cubic(name, k, sa, sc, brackets, expected=None):
    k1, km1, k2, km2, ga, gb, gc = k
    d = km2 + gb
    q = gc + k2*gb/d
    total = sa + sc
    poly = (k1*q + ga*km1, -k1*total, ga*q, -ga*sc)
    assert len(brackets) == 3 and poly[0] > 0
    assert all(0 < lo < hi for lo, hi in brackets)
    assert all(a[1] < b[0] for a, b in zip(brackets, brackets[1:]))
    print(f"{name}: cubic coefficients {[str(c) for c in poly]}")
    for i, (lo, hi) in enumerate(brackets):
        lo, hi = bisect(poly, lo, hi)
        c = Interval(lo, hi)
        a = (total - q*c)*(1/ga)
        assert a.lo > 0 and (k2*c*(1/d)).lo > 0
        j = jacobian(EXAMPLE_COLUMNS, example_derivatives(k, a, c))
        det = determinant(j)
        assert (det.hi < 0 if i != 1 else det.lo > 0)
        if i != 1:
            a1 = -sum(j[t][t] for t in range(3))
            a2 = sum(determinant([[j[t][u] for u in v] for t in v])
                     for v in combinations(range(3), 2))
            a3 = -det
            assert min(a1.lo, a2.lo, a3.lo, (a1*a2-a3).lo) > 0
        if expected is not None:
            base_c, base_det = expected[i]
            assert base_c-Q(1, 20000) < lo <= hi < base_c+Q(1, 20000)
            assert base_det-Q(1, 2000) < det.lo <= det.hi < base_det+Q(1, 2000)
        print(f"  C={float((lo + hi)/2):.12f}, "
              f"det(J)={float((det.lo + det.hi)/2):+.12f}, "
              f"{'locally asymptotically stable' if i != 1 else 'unstable'}")


def replay_example():
    rng = Random(107)
    max_error = 0.0
    for _ in range(256):
        sampled = [Q(rng.randint(1, 20), rng.randint(8, 24)) for _ in range(9)]
        k, a, c = sampled[:7], sampled[7], sampled[8]
        assert determinant(jacobian(EXAMPLE_COLUMNS, example_derivatives(k, a, c))) == eq6(k, a, c)
        k, a, c = list(map(float, k)), float(a), float(c)
        error = abs(determinant(jacobian(EXAMPLE_COLUMNS, example_derivatives(k, a, c))) - eq6(k, a, c))
        max_error = max(error, max_error)
    print(f"Eq. (6): exact agreement at 256 rational inputs, "
          f"max float absolute error {max_error:.3g}")

    k = tuple(map(Q, ("1", "0.01", "1", "1", "10", "1", "1")))
    replay_cubic("Brief gamma_a=10 reconstruction", k, Q(11), Q("0.4"),
                 [(Q(3, 10), Q(4, 10)), (Q(12, 10), Q(13, 10)), (Q(5), Q(6))],
                 [(Q(c), Q(det)) for c, det in
                  (("0.3604", "-14.814"), ("1.2603", "12.222"), ("5.5043", "-69.858"))])
    k0 = (*k[:4], Q(0), *k[5:])
    for sa, expected in ((Q(11), Q("-173.28")), (Q("2.75"), Q("-13.230"))):
        c = (sa + Q("0.4")) / Q("1.5")
        a = (sa + Q("0.01")*c**3)/c**2
        b = c/2
        # Direct evaluation of Eq. (4), independent of the determinant formula.
        assert (sa-a*c*c+Q("0.01")*c**3, c-2*b,
                Q("0.4")+a*c*c-Q("0.01")*c**3-2*c+b) == (0, 0, 0)
        derivatives = example_derivatives(k0, a, c)
        assert expected == eq6(k0, a, c) == determinant(jacobian(EXAMPLE_COLUMNS, derivatives))
        h = tuple(hoopings(EXAMPLE_COLUMNS, derivatives, 3))
        assert h and all(s == -1 for _, _, s in h)
        print(f"Brief gamma_a=0 with S_A={sa}: C={c}, det(J)={expected}, "
              f"{len(h)} negative and 0 positive admissible nuclei")

    figure = tuple(map(Q, ("2", "2", "1", "0.5", "0.25", "0.1", "0.3")))
    replay_cubic("Published Figure 3 parameters at k1=2", figure, Q(1), Q("0.0001"),
                 [(Q(1, 100000), Q(1, 1000)), (Q(1, 100), Q(1, 10)), (Q(1), Q(2))])


if __name__ == "__main__":
    replay_split_rate()
    replay_example()
