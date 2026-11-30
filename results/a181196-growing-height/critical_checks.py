"""Exact finite controls for the square-root tableau asymptotic.

The rational numbers are exact. Rounded logarithms describe scale tests.
Run with the Python standard library from this file's directory.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, lcm, prod


def matrix_product(left, right):
    columns = list(zip(*right))
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in left]


def pfaffian_sum_coefficient(ab, degree):
    """Coefficient of t**degree in the unit formal square root of det(I-t AB)."""
    size = len(ab)
    columns = list(zip(*ab))
    power = ab
    traces = []
    coeff = [1]
    for k in range(1, degree + 1):
        if k > 1:
            if k == degree:
                trace = sum(x * y for row, col in zip(power, columns) for x, y in zip(row, col))
            else:
                power = matrix_product(power, ab)
                trace = sum(power[i][i] for i in range(size))
        else:
            trace = sum(ab[i][i] for i in range(size))
        traces.append(trace)
        numerator = -sum(coeff[k - j] * traces[j - 1] for j in range(1, k + 1))
        assert numerator % (2 * k) == 0
        coeff.append(numerator // (2 * k))
    return coeff[-1]


def strict_pfaffian(r, n):
    """Random-rank strict contribution, normalized by 4**binom(r,2)/H(r,n)."""
    weights = [comb(n, x) for x in range(n + 1)]
    scale = lcm(*range(1, 2 * n))

    def matrix(reflect):
        return [
            [
                0
                if x == y
                else (y - x) * weights[y] * (scale // ((2 * n - x - y) if reflect else (x + y)))
                for y in range(n + 1)
            ]
            for x in range(n + 1)
        ]

    a = matrix(False)
    b = matrix(True)
    if r % 2 == 0:
        scaled = pfaffian_sum_coefficient(matrix_product(a, b), r // 2)
    else:
        # Append the star to both matrices. Every physical-star pair is 1
        # before the integer and weight scales are applied. Subtracting the
        # nonbordered coefficient retains exactly the subsets using the star.
        degree = (r + 1) // 2
        without_star = pfaffian_sum_coefficient(matrix_product(a, b), degree)
        for matrix_ in (a, b):
            for row in matrix_:
                row.append(scale)
            matrix_.append([-scale * weight for weight in weights] + [0])
        with_star = pfaffian_sum_coefficient(matrix_product(a, b), degree)
        scaled, remainder = divmod(with_star - without_star, scale)
        assert remainder == 0
    return scaled * strict_scalar(r, n) / scale**r


def strict_scalar(r, n):
    return Fraction(
        4**comb(r, 2) * prod(factorial(n + j) // factorial(j) for j in range(r)),
        (2**n * factorial(n))**r,
    )


def strict_subsets(r, n):
    total = Fraction(0)
    for sites in combinations(range(n + 1), r):
        total += prod(comb(n, x) for x in sites) * prod(
            Fraction((y - x)**2, (x + y) * (2 * n - x - y)) for x, y in combinations(sites, 2)
        )
    return strict_scalar(r, n) * total


def literal_counts(r, n):
    """Count legal row additions in the original cell poset and split the cut mass."""
    empty = (0,) * r
    full = (n,) * r

    def successors(state):
        for i, col in enumerate(state):
            if col < n and (i == 0 or state[i - 1] >= min(n, col + 2)):
                yield state[:i] + (col + 1,) + state[i + 1:]

    @lru_cache(None)
    def suffixes(state):
        if state == full:
            return 1
        return sum(suffixes(successor) for successor in successors(state))

    layer = {empty: 1}
    weighted_strict = 0
    for rank in range(r * n + 1):
        next_layer = {}
        for state, prefixes in layer.items():
            if len(set(state)) == r:
                weighted_strict += comb(r * n, rank) * prefixes * suffixes(state)
            for successor in successors(state):
                next_layer[successor] = next_layer.get(successor, 0) + prefixes
        layer = next_layer
    ordinary = Fraction(factorial(r * n)) * prod(
        Fraction(factorial(i), factorial(n + i)) for i in range(r)
    )
    scale = Fraction(4**comb(r, 2), ordinary)
    return scale * suffixes(empty), scale * Fraction(weighted_strict, 2**(r * n))


def quadratic_checks(r, n):
    """Check rank, quadratic, quartic and boundary variance identities on subsets."""
    numerator = [Fraction(0) for _ in range(5)]
    normalizer = 0
    for sites in combinations(range(n + 1), r):
        weight = prod(comb(n, x) for x in sites) * prod(
            (y - x)**2 for x, y in combinations(sites, 2)
        )
        normalizer += weight
        ys = [Fraction(2 * x - n, 2) for x in sites]
        p1, p2, p3, p4 = (sum(y**k for y in ys) for k in range(1, 5))
        pair_powers = [y + z for y, z in combinations(ys, 2)]
        assert sum(z**2 for z in pair_powers) == (r - 2) * p2 + p1**2
        assert sum(z**4 for z in pair_powers) == (r - 8) * p4 + 4 * p1 * p3 + 3 * p2**2
        for i, stat in enumerate((p1, p1**2, p2, p4, p2**2)):
            numerator[i] += weight * stat
    rank, rank_sq, mean, fourth, mean_sq = (q / normalizer for q in numerator)

    def edge_sq(i):
        return Fraction(i * (n + 1 - i), 4) if 0 <= i <= n + 1 else 0

    assert rank == 0
    assert rank_sq == Fraction(r * (n - r + 1), 4)
    assert mean == Fraction(n * r**2, 4) - Fraction(r * (r - 1) * (2 * r - 1), 12)
    assert fourth == sum(
        (edge_sq(i) + edge_sq(i + 1))**2
        + edge_sq(i - 1) * edge_sq(i)
        + edge_sq(i + 1) * edge_sq(i + 2)
        for i in range(r)
    )
    assert mean_sq - mean**2 == edge_sq(r) * (edge_sq(r - 1) + edge_sq(r + 1))


def main():
    cases = 0
    for n in range(1, 10):
        for r in range(1, n + 2):
            full, strict = literal_counts(r, n)
            assert strict_pfaffian(r, n) == strict_subsets(r, n) == strict
            assert full >= strict
            quadratic_checks(r, n)
            cases += 1
    print(f"{cases} literal cell-poset, exact Pfaffian and subset comparisons across both parities.")
    print(f"{cases} subset controls for rank, quadratic mean and variance, and quartic trace.")
    full, strict = literal_counts(3, 4)
    print(f"Height three, width four normalized full={full}, strict={strict}, tied={full - strict}.")
    full, strict = literal_counts(2, 8)
    print(f"Height two, width eight normalized full={full}, strict={strict}, tied={full - strict}.")
    assert full == Fraction(6, 5)

    with localcontext() as ctx:
        ctx.prec = 40
        print("r n  centered log of strict ratio  prediction -r^4/(32n^2)", flush=True)
        for r, n in ((3, 36), (5, 100), (5, 25), (7, 49), (9, 81), (8, 16), (10, 25), (12, 36), (16, 64), (18, 81)):
            strict = strict_pfaffian(r, n)
            log_strict = (Decimal(strict.numerator) / Decimal(strict.denominator)).ln()
            mean = Decimal(r**3 - r) / (4 * n)
            predicted = -Decimal(r**4) / (32 * n**2)
            print(r, n, format(log_strict - mean, ".12f"), format(predicted, ".12f"), flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
