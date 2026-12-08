"""Exact and modular replay of the Chen–Larson scalar coefficients."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import factorial


def partitions(total, maximum=None):
    """Yield unordered positive partitions, in decreasing lexicographic order."""
    if total == 0:
        yield ()
        return
    if maximum is None:
        maximum = total
    for part in range(min(total, maximum), 0, -1):
        for tail in partitions(total - part, part):
            yield (part, *tail)


def partition_count(total):
    counts = [1] + [0] * total
    for part in range(1, total + 1):
        for size in range(part, total + 1):
            counts[size] += counts[size - part]
    return counts[total]


@cache
def series_c(degree):
    return tuple(
        Fraction(factorial(6 * k), factorial(3 * k) * factorial(2 * k) * 72**k)
        for k in range(degree + 1)
    )


@cache
def log_c(degree):
    c = series_c(degree)
    logarithm = [Fraction(0)]
    for k in range(1, degree + 1):
        lower = sum(j * logarithm[j] * c[k - j] for j in range(1, k))
        logarithm.append((k * c[k] - lower) / k)
    return tuple(logarithm)


def scalar_pair(g, ell, signature):
    """Return (printed, Ionel-corrected) over Q via the logarithmic recurrence."""
    if g < 2 or ell < 1 or sum(signature) != ell * (2 * g - 2) or -ell in signature:
        raise ValueError("invalid signature")
    a = g // 3 + 1
    m = 2 * g - 2
    n = m + len(signature)
    c = log_c(a)
    weights = [(Fraction(ell, ell + x), count) for x, count in Counter(signature).items()]
    moments = [m] + [
        n - sum(count * weight**k for weight, count in weights)
        for k in range(1, a + 1)
    ]
    b = [Fraction(1)]
    for k in range(1, a + 1):
        b.append(-sum(j * c[j] * moments[j] * b[k - j] for j in range(1, k + 1)) / k)
    if g % 3 != 1:
        return b[a], b[a]
    marked = 2 * moments[1] * b[a - 1] + 12 * sum(
        (j - 1) * c[j - 1] * moments[j] * b[a - j] for j in range(2, a + 1)
    )
    return b[a] - marked, m * b[a] - marked


def multiply(left, right, degree):
    return [
        sum((left[j] * right[k - j] for j in range(k + 1)), Fraction(0))
        for k in range(degree + 1)
    ]


def divide(numerator, denominator, degree):
    quotient = []
    for k in range(degree + 1):
        lower = sum(denominator[j] * quotient[k - j] for j in range(1, k + 1))
        quotient.append((numerator[k] - lower) / denominator[0])
    return quotient


def power(series, exponent, degree):
    result = [Fraction(1)] + [Fraction(0)] * degree
    while exponent:
        if exponent % 2:
            result = multiply(result, series, degree)
        exponent //= 2
        if exponent:
            series = multiply(series, series, degree)
    return result


def direct_pair(g, ell, signature):
    """Independent expansion by polynomial multiplication/division and C'/C."""
    a = g // 3 + 1
    m = 2 * g - 2
    n = m + len(signature)
    c = series_c(a)
    numerator = [Fraction(1)] + [Fraction(0)] * a
    for part, count in Counter(signature).items():
        scale = Fraction(ell, ell + part)
        scaled = [c[k] * scale**k for k in range(a + 1)]
        numerator = multiply(numerator, power(scaled, count, a), a)
    quotient = divide(numerator, power(c, n, a), a)
    if g % 3 != 1:
        return quotient[a], quotient[a]
    log_derivative = divide([k * c[k] for k in range(1, a + 1)], c, a - 1)
    correction = [Fraction(0)] * (a + 1)
    scales = [Fraction(ell, ell + part) for part in signature]
    correction[1] = -2 * (n - sum(scales))
    for k in range(2, a + 1):
        correction[k] = -12 * log_derivative[k - 2] * (n - sum(s**k for s in scales))
    tail = multiply(quotient, correction, a)[a]
    return quotient[a] + tail, m * quotient[a] + tail


PRIME = 1_000_000_007


@cache
def modular_tables(g, ell, prime):
    a = g // 3 + 1
    c = tuple(x.numerator * pow(x.denominator, -1, prime) % prime for x in log_c(a))
    divisions = tuple(pow(k, -1, prime) for k in range(1, a + 1))
    return c, divisions


@cache
def modular_powers(part, ell, a, prime):
    scaled = ell * pow(ell + part, -1, prime) % prime
    return tuple(pow(scaled, k, prime) for k in range(1, a + 1))


def modular_scalar(g, ell, signature, prime=PRIME):
    """Return the corrected scalar mod prime, raising for bad denominators."""
    a = g // 3 + 1
    m = 2 * g - 2
    n = m + len(signature)
    c, divisions = modular_tables(g, ell, prime)
    moments = [0] + [n] * a
    for part, count in Counter(signature).items():
        for k, scale in enumerate(modular_powers(part, ell, a, prime), start=1):
            moments[k] -= count * scale
    b = [1]
    for k in range(1, a + 1):
        lower = sum(j * c[j] * moments[j] * b[k - j] for j in range(1, k + 1))
        b.append(-lower * divisions[k - 1] % prime)
    if g % 3 != 1:
        return b[a]
    marked = 2 * moments[1] * b[a - 1] + 12 * sum(
        (j - 1) * c[j - 1] * moments[j] * b[a - j] for j in range(2, a + 1)
    )
    return (m * b[a] - marked) % prime
