"""Finite checks for the written group and sieve arguments, using exact arithmetic."""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factors(n):
    d = 2
    while d * d <= n:
        if n % d == 0:
            power = 1
            while n % d == 0:
                n //= d
                power *= d
            yield d, power
        d += 1
    if n > 1:
        yield n, n


def commuting_heisenberg():
    # Use alternating coordinates, with third entry c - ab/2.
    # Count equality of products by summing the seven-by-seven central lifts.
    counts = {}
    vectors = list(product(range(7), repeat=2))
    for i, j in product(range(3), repeat=2):
        si, sj = pow(2, i, 7), pow(2, j, 7)
        lifts = sum(
            ((1 - sj * sj) * c - (1 - si * si) * f) % 7 == 0
            for c, f in product(range(7), repeat=2)
        )
        count = 0
        for (a, b), (u, v) in product(vectors, repeat=2):
            if ((1 - sj) * a - (1 - si) * u) % 7:
                continue
            if ((1 - sj) * b - (1 - si) * v) % 7:
                continue
            # The central equation has right side -(si+sj)(av-bu)/2.
            rhs = -(si + sj) * (a * v - b * u) * 4 % 7
            if i or j:
                assert lifts == 7
                count += lifts  # The nonzero central coefficient is surjective.
            elif rhs == 0:
                count += lifts
        counts[i, j] = count
    assert counts[0, 0] // 343 == 55

    # On a fixed-point-free abelian module, the commuting equation on the
    # two module entries has |A| solutions unless both exponents are zero.
    for x, y, expected in [(3, 1, 131), (130, 45, 239711), (2433, 1, 108479381)]:
        q = x * x - x * y + y * y
        assert q % 54 == 7 and all(power % 3 == 1 for _, power in factors(q))
        order = 1029 * q
        commuting = sum(value * (q if i or j else q * q) for (i, j), value in counts.items())
        assert commuting % order == 0 and commuting // order == expected
        assert prime(expected)
        assert 1 + 3 * (expected - 3) == 55 * q
        assert all(next(power for p, power in factors(55 * q) if p == r) % 3 == 2 for r in (5, 11))
        print(f"commuting-pair count: Q={q} order={order} k={expected}")


def metacyclic_profiles():
    fixtures = [(m, n) for m in range(1, 150, 2) for n in range(1, 24, 2) if gcd(m, n) == 1]
    fixtures.extend([(91, 9), (133, 9), (637, 9), (133, 27), (361, 9)])
    presentations = 0
    for m, n in fixtures:
        for s in range(m):
            if pow(s, n, m) != 1 % m:
                continue
            local = [(next(j for j in range(1, n + 1) if pow(s, j, p) == 1), power)
                     for p, power in factors(m)]
            powers = [pow(s, i, m) for i in range(n)]
            # In the direct commuting equation A*x=B*y (mod m), the
            # index of the image is gcd(m,A,B).
            actual = sum(gcd(m, 1 - u, 1 - v) for u, v in product(powers, repeat=2))
            predicted = sum(prod(power for o, power in local if i % o == 0 and j % o == 0)
                            for i, j in product(range(n), repeat=2))
            assert actual == predicted and actual % n == 0
            presentations += 1
    print(f"metacyclic presentations: {presentations}, including prime powers and nonfaithful actions")


def solve(matrix, rhs):
    """Solve a nonsingular system over Q by row reduction."""
    rows = [list(row) + [entry] for row, entry in zip(matrix, rhs, strict=True)]
    for j in range(len(rows)):
        pivot = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [entry / rows[j][j] for entry in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [a - row[j] * b for a, b in zip(row, rows[j], strict=True)]
    return [row[-1] for row in rows]


def sieve_tests():
    candidates = [7, 13, 17, 19, 23, 31]
    systems = 0
    for mode, d, b in [("norm", 5, 5), ("overlap", 5, 5), ("overlap", 9, 9),
                       ("overlap", 21, 5), ("prime", 3, 3), ("prime", 7, 7)]:
        excluded = 330
        if mode != "norm":
            excluded *= d * (d * b - 1)
        if mode == "overlap":
            excluded *= d * (3 * b - 8) - 3
        masks = {}
        for p in candidates:
            if excluded % p == 0:
                continue
            bad = set()
            for t in range(p * p):
                if t % p == 0:
                    bad.add(t)
                if mode != "prime" and p % 3 == 2 and gcd(3 * t - 8, p * p) == p:
                    bad.add(t)
                if mode != "norm" and p % d != 1 and gcd(1 + d * (t - b), p * p) == p:
                    bad.add(t)
            active = int(mode != "prime" and p % 3 == 2) + int(mode != "norm" and p % d != 1)
            assert len(bad) == p + (p - 1) * active
            masks[p] = bad

        divisors = list(map(prod, product(*[(1, p) for p in masks])))
        density = {u: prod(Fraction(len(bad), p * p) for p, bad in masks.items() if u % p == 0)
                   for u in divisors}
        for cutoff in (1, 17, 100, 400):
            support = sorted(u for u in divisors if u <= cutoff)
            matrix = [[density[lcm(u, v)] for v in support] for u in support]
            # Minimize w^T M w under w_1=1 by solving for stationarity.
            matrix_for_weights = [[Fraction(1)] + [Fraction(0)] * (len(support) - 1), *matrix[1:]]
            weights = solve(matrix_for_weights, [Fraction(1)] + [Fraction(0)] * (len(support) - 1))
            assert all(abs(w) <= 1 for w in weights)
            main = sum(weights[i] * weights[j] * matrix[i][j]
                       for i, j in product(range(len(support)), repeat=2))
            normalizer = sum(prod(density[p] / (1 - density[p]) for p in masks if u % p == 0)
                             for u in support)
            assert main * normalizer == 1
            x = 1703
            survivors, weight_total = 0, Fraction(0)
            for t in range(1, x + 1):
                bad_product = prod(p for p, bad in masks.items() if t % (p * p) in bad)
                survivors += bad_product == 1
                weight_total += sum(w for u, w in zip(support, weights, strict=True)
                                    if bad_product % u == 0) ** 2
            error_bound = sum(abs(weights[i] * weights[j]) * lcm(support[i], support[j]) ** 2
                              for i, j in product(range(len(support)), repeat=2))
            assert survivors <= weight_total and abs(weight_total - x * main) <= error_bound
            systems += 1
    print(f"square-modulus sieve: {systems} exact stationary systems and interval checks")


def polynomial():
    norm = lambda x, y: x * x - x * y + y * y
    residue_pairs = 0
    for x, y in product(range(54), repeat=2):
        if norm(x, y) % 54 != 7:
            continue
        residue_pairs += 1
        a, b, c = 53460, -53460, 53460
        e, f = 990 * (2 * x - y), 990 * (2 * y - x)
        g = (55 * norm(x, y) + 8) // 3
        delta = b * b - 4 * a * c
        invariant = a * f * f - b * e * f + c * e * e + delta * g
        assert g % 990 == 131 and gcd(a, b, c, e, f, g) == 1
        assert delta < 0 and invariant * 3 == delta * 8
    print(f"Iwaniec polynomial content, discriminant and invariant: {residue_pairs} residue pairs")


if __name__ == "__main__":
    commuting_heisenberg()
    metacyclic_profiles()
    sieve_tests()
    polynomial()
