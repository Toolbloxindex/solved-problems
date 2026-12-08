"""Independent exact controls for the pinned dyadic-kernel manuscript."""

from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod


@cache
def catalan(n):
    return comb(2 * n, n) // (n + 1)


def generalized_choose(x, n):
    if n < 0:
        return 0
    return Q(prod(x - j for j in range(n)), factorial(n))


def source_polynomial(a, j):
    return (-12 * a**3 - 6 * a**2 * (4 * j - 3)
            - 2 * a * (12 * j**2 - 10 * j - 1)
            - 2 * (3 * j + 2) * (2 * j - 1) * (j - 1))


def factor_product(low, high):
    return prod(range(low, high + 1))


@cache
def source_limit(a, b):
    """Transcribe (5.28) before clearing or cancelling any factors."""
    if a == b:
        return Q(0)
    if a < b:
        return -source_limit(b, a)
    start = a - 2 * b + 2
    total = Q((a + 1) * factor_product(start, 2 * a - b - 2))
    for j in range(1, b):
        numerator = ((-1)**(j + 1) * catalan(a - 1) * source_polynomial(a, j)
                     * j * factorial(2 * a - b - 2) * factorial(a + j - 2)
                     * factorial(2 * j) * factor_product(start, a - 2 * j - 1))
        denominator = (2**(2 * j + 2) * factorial(j + 1) * factorial(2 * a - j - 2)
                       * factorial(j) * (2 * j - 1))
        total += Q(numerator, denominator)
    return total * Q((-1)**(a - 1) * (3 * a - 1) * (3 * b - 1) * (a - b),
                     2**(2 * a - 1) * factorial(a + b))


def scaled(a, b):
    return source_limit(a, b) * 2**(2 * a + 2 * b - 2)


def normalized(a, b):
    return scaled(a, b) * (-1)**(a - 1) / catalan(a - 1)


def series_coefficient(a, power, index):
    # Recover A from the original Catalan series and its single Laurent term.
    catalan_series = sum(
        Q((-1)**j * j * catalan(j), 4**j * (2 * j - 1))
        * source_polynomial(a, j) * generalized_choose(power + j, index - j)
        for j in range(1, index + 1)
    )
    return catalan_series + Q(2, 3) * source_polynomial(a, -1) * generalized_choose(
        power - 1, index + 1
    )


def coefficient_controls():
    for n in range(1, 41):
        assert series_coefficient(n + 1, n - 1, 2 * n) == 0, n
        assert series_coefficient(Q(2 * n + 1, 2), Q(2 * n - 3, 2), 2 * n - 1) == (
            -12 * n * (2 * n + 1) * generalized_choose(Q(-1, 2), n)
        ), n
        assert series_coefficient(-n, 2 * n + 1, n + 1) == (
            -6 * n * (2 * n + 1) * Q(comb(2 * n, n), 4**n)
        ), n
    print("120 direct Catalan-series coefficient checks for (5)–(7)")


def newton_values(first, values):
    coefficients = []
    while values:
        coefficients.append(values[0])
        values = [right - left for left, right in zip(values, values[1:])]
    return lambda x: sum(term * generalized_choose(x - first, j)
                         for j, term in enumerate(coefficients))


def mixed_choose(q, n):
    return sum(c * generalized_choose(q, n - j)
               for j, c in enumerate((2, 3, -3, -2)))


def normalized_residues(b, positive, negative):
    for s, residue in negative.items():
        pole = -s
        first_shift = Q(prod(4 * pole + 4 * i - 6 for i in range(1, s + 1)),
                        prod(pole + i for i in range(1, s)))
        n = b - s
        if n == 0:
            expected = (1 + (-1)**s) // 2
        elif n == 1:
            expected = -3 * (2 * s + 1) - (-1)**s
        else:
            expected = (-1)**n * 4**(n - 1) * mixed_choose(3 * s + 2 * n - 2, n)
        assert residue / first_shift == expected, (b, s, residue)
    for t, residue in positive.items():
        pole = Q(2 * t + 1, 2)
        first_shift = prod(4 * (pole + 1 - i) for i in range(1, t + 1))
        first_shift /= prod(pole - i - Q(1, 2) for i in range(1, t))
        n = b - 2 * t
        expected = (-1)**(t + 1 + n) * 2**(2 * t - 2) * 4**n * mixed_choose(
            3 * t + 2 * n - Q(5, 2), n
        )
        assert expected.denominator == 1 and residue / first_shift == expected, (b, t, residue)


def rational_controls():
    checked = 0
    for b in (*range(1, 21), 29, 30, 31, 32, 33):
        # Work with the monic denominator and standard residues in a.
        integral_roots = [Q(-s) for s in range(b + 1)]
        other_roots = [Q(m, 2) for m in range(2, b + 2)]
        roots = integral_roots + other_roots

        def denominator(x):
            return prod(x - root for root in roots)

        start = b + 1
        stop = start + len(roots) + 2
        data = [normalized(a, b) * denominator(a) for a in range(start, stop)]
        numerator = newton_values(start, data)
        for a in (stop, stop + 9):
            assert numerator(a) == normalized(a, b) * denominator(a), (a, b)
        residues = {r: numerator(r) / prod(r - v for v in roots if v != r) for r in roots}
        assert all(residues[r] == 0 for r in roots if r >= 0 and r.denominator == 1)
        negative = {s: residues[Q(-s)] for s in range(1, b + 1)}
        positive = {t: residues[Q(2 * t + 1, 2)] for t in range(1, b // 2 + 1)}
        normalized_residues(b, positive, negative)
        checked += len(residues)

        def polynomial_part(a):
            return normalized(a, b) - sum(residue / (a - r) for r, residue in residues.items())

        value = polynomial_part(start)
        slope = polynomial_part(start + 1) - value
        assert value.denominator == slope.denominator == 1, b
        assert polynomial_part(stop) == value + (stop - start) * slope, b

    print(f"{checked} poles reconstructed by interpolation of uncombined (5.28)")


def boundary_controls():
    pairs = {(a, b) for a in range(2, 41) for b in range(1, a)}
    for b in (2, 3, 11, 12, 31, 32, 33, 63, 64, 65, 127, 128, 129):
        for a in (b + 1, 2 * b - 2, 2 * b - 1, 2 * b, 2 * b + 1, 3 * b + 1):
            if a > b:
                pairs.add((a, b))
    for a, b in sorted(pairs):
        assert scaled(a, b).denominator == 1, (a, b)
    assert scaled(2, 1) == -10
    assert scaled(3, 2) == -64
    assert scaled(6, 5) == -50456 and scaled(7, 6) == -554880
    sharp = scaled(20, 12)
    assert sharp == 146600678376026875 and sharp % 2 == 1
    print(f"{len(pairs)} direct kernel pairs and sharpness K(20,12) = {sharp}")


def choose(n, j):
    return comb(n, j) if 0 <= j <= n else 0


def block_weights(r, e):
    if e == 1:
        return {c: choose(c - 1, 2 * r + 2 - c) for c in range(r + 2, 2 * r + 3)}
    return {c: sum(choose(c, j) for j in range(2 * r + 3 - c))
            for c in range(1, 2 * r + 3)}


@cache
def auxiliary(r, e):
    return sum(Q(w * (-1)**c * (3 * c - 1) * catalan(c - 1), 2**(2 * c - 1))
               for c, w in block_weights(r, e).items())


def entry(r, e, s, f):
    if (e, f) == (0, 1):
        return -entry(s, f, r, e)
    value = sum(weight1 * weight2 * source_limit(c1, c2)
                for c1, weight1 in block_weights(r, e).items()
                for c2, weight2 in block_weights(s, f).items())
    if (e, f) == (0, 0):
        value += auxiliary(r, e) - auxiliary(s, f) + (r > s) - (r < s)
    if (e, f) == (1, 0):
        value += auxiliary(r, e) + (r == s)
    return value


def pfaffian_controls():
    indices = [(r, e) for r in range(8) for e in (1, 0)]
    matrix = [[entry(*row, *col) for col in indices] for row in indices]
    for i, (r, _) in enumerate(indices):
        for j, (s, _) in enumerate(indices):
            assert matrix[i][j] == -matrix[j][i]
            assert (matrix[i][j] * 2**(4 * r + 4 * s + 6)).denominator == 1

    @cache
    def pfaffian(remaining):
        if not remaining:
            return Q(1)
        return sum((-1)**(j + 1) * matrix[remaining[0]][remaining[j]]
                   * pfaffian(remaining[1:j] + remaining[j + 1:])
                   for j in range(1, len(remaining)))

    known_numerators = (3, 59, 7737, 6803145, 40210542795)
    for k in range(1, 9):
        value = pfaffian(tuple(range(2 * k)))
        assert (value * 2**(4 * k * k + 2 * k)).denominator == 1
        if k <= len(known_numerators):
            assert value == Q(known_numerators[k - 1], 2**(2 * k * k + k))
    print("256 limiting block entries and 8 Pfaffians; 5 published values reproduced")


if __name__ == "__main__":
    coefficient_controls()
    rational_controls()
    boundary_controls()
    pfaffian_controls()
