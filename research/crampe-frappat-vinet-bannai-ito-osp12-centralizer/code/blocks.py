"""Exact spectral-idempotent PBW bounds and scalar counterexamples."""
import argparse
from collections import Counter
from fractions import Fraction
from math import isqrt


def interval(n, s):
    return abs(s - n), min(s + n, 2 * n)


def x_value(r):
    return -r if r % 2 == 0 else r + 1


def shifted_omega(n, s):
    sign = (-1) ** (3 * n - s)
    return (2 * n + 1) * (2 * n + 1 + sign * (2 * s + 1)) // 2


def spec_data(n):
    x = set(range(-2 * n, 2 * n + 1, 2))
    omegas = {(2 * n + 1) * factor - 1
              for factor in range(1 - 2 * n, 4 * n + 2, 2)}
    diffs = set()
    for s in range(3 * n + 1):
        lo, hi = interval(n, s)
        omega = shifted_omega(n, s) - 1
        for r in range(lo, hi + 1):
            diffs.add(x_value(r) - omega)
    return x, omegas, diffs


def prefix(i, t):
    k = i + 1
    value = Fraction(k) if i % 2 else k - Fraction(t, k)
    return -(value * value) / 4


def has_allowed_spectrum(diagonal, backtracks, allowed):
    found = 0
    for root in allowed:
        earlier, current = 1, root - diagonal[0]
        for i in range(1, len(diagonal)):
            earlier, current = current, (root - diagonal[i]) * current - backtracks[i - 1] * earlier
        found += current == 0
    return found == len(diagonal)


def zero_vertex_upper(t, values):
    """Bound the block with r=0, retaining both Y and Z polynomials."""
    size = len(values)
    if len(set(values)) < size:
        # In a corner, the monotone path and a path via vertex zero
        # carrying one copy of delta span over the central variable d.
        # The right endpoint gives an annihilator of degree at most size.
        return 2 * size**3
    assert values[-1] == 0
    roots = [Fraction(2 * x_value(i) - 1, 2) for i in range(size)]
    upper = size**2  # d=0, where the square-free spectrum kills delta.
    for k, d in enumerate(values[:-1]):
        magnitude = -d
        delta = Fraction(isqrt(magnitude.numerator), isqrt(magnitude.denominator))
        assert delta**2 == magnitude and delta
        diagonal = [Fraction(t, 2 * x_value(i) - 2) for i in range(1, k + 1)]
        backtracks = [value - d for value in values[:k]]
        plus = [Fraction(-t, 2) + delta, *diagonal]
        minus = [Fraction(-t, 2) - delta, *diagonal]
        # Swapping the two signs exchanges B and C. Their neighboring
        # off-diagonal signs do not affect the characteristic polynomial.
        if has_allowed_spectrum(plus, backtracks, roots) and has_allowed_spectrum(
                minus, backtracks, roots):
            upper += 2 * (k + 1)**2
    return upper


def block_bounds(n, s):
    lo, hi = interval(n, s)
    t = shifted_omega(n, s)
    values = [prefix(i, t) for i in range(lo - 1, hi + 1)]
    assert values[0] == values[-1] and values[0] not in values[1:-1]
    # Check the telescoping primitive directly from the three relations.
    for i in range(lo, hi + 1):
        a = Fraction(2 * x_value(i) - 1, 2)
        b = t / (2 * a - 1)
        assert prefix(i, t) - prefix(i - 1, t) == (-1) ** i * (a + t - 2 * b * b) / 2
        k = t - Fraction(1, 4) + (Fraction(t, 2 * n + 1) - (2 * n + 1)) ** 2
        assert t - Fraction(1, 4) - 4 * values[0] == k
    size = hi - lo + 1
    if lo == 0:
        return size * size, zero_vertex_upper(t, values[1:])
    if max(Counter(values).values()) == 2:
        positions = {}
        for i, value in enumerate(values):
            positions.setdefault(value, []).append(i)
        allowed = [Fraction(2 * x_value(i) - 1, 2) for i in range(lo, hi + 1)]
        upper = 0
        for d, endpoints in positions.items():
            if len(endpoints) != 2:
                continue
            start, end = endpoints
            diagonal = [Fraction(t, 2 * x_value(lo + i) - 2) for i in range(start, end)]
            backtracks = [value - d for value in values[start + 1:end]]
            if has_allowed_spectrum(diagonal, backtracks, allowed):
                upper += (end - start)**2
        return size * size, upper
    # In corner (i,j) the monotonic path is annihilated by both
    # products. Multiplicities in their gcd bound that corner.
    prefixes = [Counter(values[:i + 1]) for i in range(size)]
    suffixes = [Counter(values[i + 1:]) for i in range(size)]
    upper = 0
    for i in range(size):
        for j in range(i, size):
            degree = sum((prefixes[i] & suffixes[j]).values())
            upper += degree if i == j else 2 * degree
    return size * size, upper


def scalar_characters(n):
    x_values, w_values, diffs = spec_data(n)
    for x in sorted(x_values):
        w = 2 * x * x - 3 * x
        if w in w_values and x - w in diffs:
            s, = (s for s in range(3 * n + 1) if shifted_omega(n, s) == w + 1)
            lo, hi = interval(n, s)
            if hi > lo:
                yield x, w, s, hi - lo + 1


def verify_family(m):
    n, r = m * (4 * m + 3), 2 * m
    x, w = -r, 2 * n
    s = n - 1
    assert 2 * x * x == 3 * x + w
    assert w in {(2 * n + 1) * k - 1 for k in range(1 - 2 * n, 4 * n + 2, 2)}
    assert shifted_omega(n, s) == w + 1
    assert abs(s - n) <= r <= min(s + n, 2 * n)
    assert x_value(r) == x
    assert 3 * Fraction(2 * x - 1, 2) ** 2 - (w + 1 - Fraction(1, 4) + w**2) == 4 * (m**2 - n**2)
    return n, (n + 1) ** 4 - n**4


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="+")
    args = parser.parse_args()
    for n in args.n:
        target, upper = map(sum, zip(*(block_bounds(n, s) for s in range(3 * n + 1))))
        assert target == (n + 1) ** 4 - n**4 and upper >= target
        characters = list(scalar_characters(n))
        print(f"2j={n} centralizer={target} quotient_lower={target + len(characters)} "
              f"quotient_upper={upper} extra_scalar_characters={characters}")
    for m in range(1, 21):
        n, target = verify_family(m)
        print(f"family m={m} 2j={n} centralizer={target} quotient_lower={target+1}")


if __name__ == "__main__":
    main()
