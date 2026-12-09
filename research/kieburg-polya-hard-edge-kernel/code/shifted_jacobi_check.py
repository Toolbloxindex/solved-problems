#!/usr/bin/env python3
"""Check the shifted Jacobi kernel at nonzero coordinates using two quadrature orders."""

import argparse
import csv
from fractions import Fraction
from math import factorial, pi, sqrt
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from finite_kernel import bessel_series


def first_factors(size, shift, x):
    previous, current = [], [Fraction(1)]
    scaled_monomials = [x**degree / factorial(degree) for degree in range(size)]
    factors = []
    for degree in range(size):
        factors.append(sum(float(coefficient) * monomial
                           for coefficient, monomial in zip(current, scaled_monomials)))
        if degree + 1 == size:
            break
        next_polynomial = [Fraction(0)] * (degree + 2)
        linear_weight = Fraction(2 * degree + 1, degree + 1)
        for power, coefficient in enumerate(current):
            next_polynomial[power] += linear_weight * shift * coefficient
            next_polynomial[power + 1] += linear_weight * coefficient / size
        for power, coefficient in enumerate(previous):
            next_polynomial[power] -= Fraction(degree, degree + 1) * coefficient
        previous, current = current, next_polynomial
    return np.array(factors)


def finite_kernel(size, shift, x, y, order):
    nodes, weights = np.polynomial.legendre.leggauss(order)
    breaks = np.array([0, .0001, .001, .01, .05, .2, .5, .8, .96, .999, 1])
    halfwidth = np.diff(breaks) / 2
    points = ((breaks[1:] + breaks[:-1])[:, None] / 2 + halfwidth[:, None] * nodes).ravel()
    quadrature = (halfwidth[:, None] * weights).ravel()
    direction = np.sign(y)
    half_interval = 1 - direction * float(shift)
    legendre = np.polynomial.legendre.legvander(
        float(shift) + direction * half_interval * points, size - 1
    )
    second_weights = quadrature * np.exp(-abs(y) / (size * half_interval * points)) / points
    norm = (2 * np.arange(size) + 1) / (2 * size)
    return np.dot(first_factors(size, shift, x) * norm, second_weights @ legendre)


def limiting_kernel(shift, x, y, order):
    nodes, weights = np.polynomial.legendre.leggauss(order)
    s = (1 + nodes) / 2
    b = 1 / sqrt(1 - float(shift)**2)
    first = bessel_series(1j * x * b * s**2)[0] if x else np.ones_like(s)
    _, second = bessel_series(1j * y * b * s**2)
    return (2 * b / pi) * np.dot(weights, s * (first * second).real)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sizes", nargs="+", type=int, default=[16, 32, 64, 128])
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["shift", "size", "x", "y", "finite_64", "finite_96", "limit_192", "limit_256"])
    for shift in (Fraction(0), Fraction(3, 5)):
        for x, y in ((-1, -1), (1, 1), (-1, 1), (0, -1)):
            limit_192 = limiting_kernel(shift, x, y, 192)
            limit_256 = limiting_kernel(shift, x, y, 256)
            for size in args.sizes:
                finite_64 = finite_kernel(size, shift, x, y, 64)
                finite_96 = finite_kernel(size, shift, x, y, 96)
                values = [finite_64, finite_96, limit_192, limit_256]
                writer.writerow([shift, size, x, y, *(f"{v:.13g}" for v in values)])


if __name__ == "__main__":
    main()
