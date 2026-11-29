"""Exact comparison of forward complete functions and backward label products."""

from fractions import Fraction
from math import comb, factorial, prod


def forward_values(rank, mark, power, limit):
    values = [[0] * (mark + 1) for _ in range(rank + 1)]
    values[0][0] = 1
    yield 0
    for label in range(1, limit + 1):
        for degree in range(1, rank + 1):
            for order in range(mark + 1):
                values[degree][order] += label**2 * values[degree - 1][order]
                if order:
                    values[degree][order] += label * values[degree - 1][order - 1]
        yield label**power * values[rank][mark]


def backward_weight(cutoff, holes, marks):
    values = {(0, 0): Fraction(1)}
    for label in range(1, cutoff + 1):
        following = values.copy()
        for (hole, mark), value in values.items():
            if hole < holes:
                key = (hole + 1, mark)
                following[key] = following.get(key, 0) + value / label**2
            if mark < marks:
                key = (hole, mark + 1)
                following[key] = following.get(key, 0) + value / label
        values = following
    return values.get((holes, marks), 0)


for n in (4, 5, 8):
    denominator = 3 * n - 1
    for mark, rank, power, degree in ((0, n - 1, 1, 2*n - 2), (4, n, 2, 2*n - 3)):
        forward = list(forward_values(rank, mark, power, denominator + 3))
        reduced = [
            sum((-1)**k * comb(denominator, k) * forward[i + 1 - k]
                for k in range(min(i + 1, denominator) + 1))
            for i in range(len(forward) - 1)
        ]
        assert max(i for i, value in enumerate(reduced) if value) == degree
        reversed_numerator = reduced[:degree + 1][::-1]
        base = n if mark == 0 else n + 1
        for m in range(n + 3):
            raw = sum(reversed_numerator[i] * comb(denominator + m - i - 1, m - i)
                      for i in range(min(degree, m) + 1))
            index = base + m
            weight = backward_weight(index - 1, m, mark)
            assert raw == index**power * factorial(index - 1)**2 * weight, (n, mark, m)
            rising = prod(range(base, base + m))
            leading_weight = backward_weight(base - 1, 0, mark)
            expected = Fraction(index, base)**power * Fraction(rising, n**m)**2
            expected *= weight / leading_weight
            assert Fraction(raw, reversed_numerator[0] * n**(2*m)) == expected
        print(f"n={n}, marker={mark}: exact forward/reciprocal coefficients m=0..{n+2}")
print("PASS")
