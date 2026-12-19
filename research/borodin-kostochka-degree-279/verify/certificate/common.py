from fractions import Fraction as Q
from math import comb, factorial
from sys import version_info

if not __debug__ or version_info < (3, 10):
    raise SystemExit("Use Python 3.10+ without optimization")

from sys import argv

D = 278 if argv[1:] == ["boundary"] else 279
q = D - 1
scale = 1 << 416
fac = [factorial(i) for i in range(3 * D + 1)]
L = 20


def ceiling(n, d):
    return (n + d - 1) // d


def upper(r):
    return ceiling(scale * r.numerator, r.denominator)


def million(r):
    return ceiling(10**6 * r.numerator, r.denominator)


def integral(l, x):
    return sum((-x) ** i * Q(fac[l], fac[l + i]) for i in range(10))


def occupancy():
    # Number of maps from [m] to [q] of image size o
    rows = [[1] + [0] * q]
    for m in range(1, q + 1):
        p = rows[-1]
        rows.append([0] + [j * p[j] + (q + 1 - j) * p[j - 1] for j in range(1, q + 1)])
        assert sum(rows[-1]) == q**m
    return rows
