"""Independent exact checks for the two-boundary identity and mixed alternant."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod


def partitions(size, length, largest):
    if not length:
        if not size:
            yield ()
        return
    for part in range(min(largest, size), -1, -1):
        for tail in partitions(size - part, length - 1, part):
            yield (part, *tail)


def hall_littlewood(lam, x, t):
    """Single-variable interlacing recursion (Betea et al., Eq. (4))."""
    if not x:
        return F(1)
    upper_counts = Counter(lam)
    result = F(0)
    intervals = [range(lower, upper + 1) for upper, lower in zip(lam, lam[1:])]
    for mu in product(*intervals):
        lower_counts = Counter(mu)
        weight = prod(1 - t**count for part, count in lower_counts.items()
                      if part > 0 and count == upper_counts[part] + 1)
        result += weight * x[-1]**(sum(lam) - sum(mu)) * hall_littlewood(mu, x[:-1], t)
    return result


def signed_weights(y, t):
    for ordered in permutations(y):
        for signs in product((-1, 1), repeat=len(y)):
            w = tuple(value**sign for value, sign in zip(ordered, signs))
            weight = 1 / prod(1 - v**-2 for v in w)
            for a, b in combinations(w, 2):
                weight *= (a - t*b) * (a*b - t) / ((a - b) * (a*b - 1))
            yield w, weight


def ordinary_coefficients(x, y, t, boundary, degree):
    """Sum ordinary coefficients using Venkateswaran's Eq. (5)."""
    rank = len(y)
    surplus = rank - len(x)
    weights = [(w, weight, [prod(1 - p/v for p in boundary) for v in w])
               for w, weight in signed_weights(y, t)]
    scale = (1-t)**rank / prod(1 - t**k for k in range(1, surplus + 1))
    result = []
    for d in range(degree + 1):
        total = F(0)
        for lam in partitions(d, len(x), d):
            # The weight on K cancels its multiplicity normalization.
            bc_sum = sum(weight * prod(v**k * c for v, c, k in zip(w, factors, lam) if k)
                         for w, weight, factors in weights)
            total += hall_littlewood(lam, x, t) * bc_sum
        result.append(scale * total)
    return result


def polynomial_product(factors, degree):
    out = [F(1)] + [F(0)] * degree
    for factor in factors:
        out = [sum(out[i-j] * c for j, c in enumerate(factor) if j <= i)
               for i in range(degree + 1)]
    return out


def h(x, z):
    return 1 - x*z + x*x


def vandermonde(values):
    return prod(b - a for a, b in combinations(values, 2))


def reduced_coefficients(x, y, t, boundary, degree):
    """Clear denominators in Eq. (5), then divide as series in a common x-scale."""
    u = t**(len(y) - len(x) + 1)
    z = [v + 1/v for v in y]
    denominator = polynomial_product(
        [(1, 0, -t*a*b) for a, b in combinations(x, 2)]
        + [(1, 0, -t*a*a) for a in x]
        + [(1, -a*b, a*a) for a in x for b in z], degree)
    numerator = [F(0)] * (degree + 1)
    boundary_factors = [(1, -p*a) for p in boundary for a in x]
    for scaled in product((False, True), repeat=len(x)):
        r = [a*t if flag else a for a, flag in zip(x, scaled)]
        factors = boundary_factors + [(1, 0, -a*b) for a, b in combinations(r, 2)]
        for a, flag in zip(x, scaled):
            v = a if flag else a*t
            factors.extend((1, -v*b, v*v) for b in z)
        multiplier = (-u)**sum(scaled) * vandermonde(r) / vandermonde(x)
        for i, coefficient in enumerate(polynomial_product(factors, degree)):
            numerator[i] += multiplier * coefficient
    out = []
    for i, c in enumerate(numerator):
        out.append(c - sum(denominator[j] * out[i-j] for j in range(1, i + 1)))
    return out


def determinant(rows):
    a = [list(row) for row in rows]
    value = F(1)
    for i, row in enumerate(a):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return F(0)
        if pivot != i:
            a[i], a[pivot] = a[pivot], row
            value = -value
        value *= a[i][i]
        for j in range(i + 1, len(a)):
            factor = a[j][i] / a[i][i]
            a[j] = [entry - factor * p for entry, p in zip(a[j], a[i])]
    return value


def check_mixed_alternants():
    r_sets = ((F(0),), (F(2, 7),), (F(1, 3), F(1, 3)),
              (F(1, 3), F(3)), (F(-2, 5), F(1, 6), F(3, 5)))
    count = 0
    for r in r_sets:
        for m in (0, 1, 3):
            z = tuple(F(j, 11) for j in range(1, len(r) + m + 1))
            rows = [[v**k for v in z] for k in range(m)]
            rows.extend([1 / h(a, b) for b in z] for a in r)
            actual = determinant(rows)
            expected = (prod(r)**m * vandermonde(z) * vandermonde(r)
                        * prod(1 - a*b for a, b in combinations(r, 2))
                        / prod(h(a, b) for a in r for b in z))
            assert actual == expected, (r, m, actual, expected)
            count += 1
    return count


def main():
    directions = tuple(map(F, (2, -3, 5)))
    spectra = tuple(map(F, (2, 3, 5, 7, 11)))
    parameters = ((F(2, 5), (F(1, 4), F(-2, 7))),
                  (F(-2, 3), (F(-1, 5), F(1, 9))),
                  (F(3, 2), (F(2, 7), F(2, 7))),
                  (F(4, 7), (F(0), F(1, 8))))
    degree = 6
    count = 0
    for t, boundary in parameters:
        for n, rank in ((1, 1), (1, 4), (2, 3), (2, 4), (3, 3)):
            x, y = directions[:n], spectra[:rank]
            actual = ordinary_coefficients(x, y, t, boundary, degree)
            expected = reduced_coefficients(x, y, t, boundary, degree)
            assert actual == expected, (n, rank, t, boundary, actual, expected)
            count += len(actual)
    x, y = directions[:2], spectra[:3]
    t = F(2, 5)
    boundary = (F(1, 4), F(-2, 7), F(1, 8))
    actual = ordinary_coefficients(x, y, t, boundary, 1)
    expected = reduced_coefficients(x, y, t, boundary, 1)
    assert actual[0] == expected[0]
    assert actual[1] - expected[1] == (1-t**2)*(1-t**3)*t**2*prod(boundary)*sum(x)
    assert actual[1] != expected[1]
    print(f'{count} exact coefficients of the complete ordinary series through degree {degree}')
    print(f'{check_mixed_alternants()} direct mixed alternant comparisons')
    print(f'Three-boundary negative control, exact linear difference {actual[1] - expected[1]}')


if __name__ == '__main__':
    main()
