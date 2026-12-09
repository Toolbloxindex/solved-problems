#!/usr/bin/env python3
"""Check the averaged displacement and its derivative by exact Fourier algebra."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import sys

# A Gaussian rational is a pair (real part, imaginary part).
def add(*polynomials):
    result = defaultdict(lambda: (Q(0), Q(0)))
    for polynomial in polynomials:
        for exponent, (real, imaginary) in polynomial.items():
            previous_real, previous_imaginary = result[exponent]
            result[exponent] = previous_real + real, previous_imaginary + imaginary
    return dict(result)


def multiply(left, right):
    terms = []
    for (p, (a, b)), (q, (c, d)) in product(left.items(), right.items()):
        terms.append({p + q: (a * c - b * d, a * d + b * c)})
    return add(*terms)


def scale(polynomial, scalar):
    return {
        exponent: (real * scalar, imaginary * scalar)
        for exponent, (real, imaginary) in polynomial.items()
    }


def mean(*factors):
    polynomial = {0: (Q(1), Q(0))}
    for factor in factors:
        polynomial = multiply(polynomial, factor)
    real, imaginary = polynomial.get(0, (Q(0), Q(0)))
    assert imaginary == 0
    return real


def cosine(frequency):
    return {frequency: (Q(1, 2), Q(0)), -frequency: (Q(1, 2), Q(0))}


def sine(frequency):
    return {frequency: (Q(0), Q(-1, 2)), -frequency: (Q(0), Q(1, 2))}


def determinant(matrix):
    (a, b, c), (d, e, f), (g, h, i) = matrix
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def main():
    # At (A,B,phi) = (1,1,-pi/2), U = cos(theta) + sin(3 theta).
    slow_cosine, slow_sine = cosine(1), sine(1)
    fast_cosine, fast_sine = sine(3), scale(cosine(3), -1)
    signal = add(slow_cosine, fast_cosine)
    kernels = slow_sine, fast_sine, slow_cosine, fast_cosine
    averages = tuple(mean(signal, signal, signal, kernel) for kernel in kernels)
    assert averages == (Q(3, 8), Q(-1, 8), Q(9, 8), Q(9, 8)), averages

    slow_norm, fast_norm = Q(4), Q(4, 3)
    damping, center_increment = Q(3, 32), Q(9, 8)
    slow_radial, fast_radial, slow_angular, fast_angular = averages
    displacement = (
        -damping + slow_radial / slow_norm,
        -damping - fast_radial / fast_norm,
        center_increment * (1 / fast_norm + 3 / slow_norm)
        - fast_angular / fast_norm - 3 * slow_angular / slow_norm,
    )
    assert displacement == (0, 0, 0), displacement

    columns = []
    for variable, signal_derivative in enumerate(
        (slow_cosine, fast_cosine, cosine(3))
    ):
        derivatives = [
            3 * mean(signal, signal, signal_derivative, kernel) for kernel in kernels
        ]
        if variable == 2:
            derivatives[1] += mean(signal, signal, signal, fast_cosine)
            derivatives[3] -= mean(signal, signal, signal, fast_sine)
        ds_radial, df_radial, ds_angular, df_angular = derivatives
        columns.append((
            -damping * (variable == 0) + ds_radial / slow_norm,
            -damping * (variable == 1) - df_radial / fast_norm,
            -(df_angular - fast_angular * (variable == 1)) / fast_norm
            - 3 * (ds_angular - slow_angular * (variable == 0)) / slow_norm,
        ))
    derivative = tuple(zip(*columns))
    assert tuple(tuple(x * 32 for x in row) for row in derivative) == (
        (3, 3, 0), (9, -3, 0), (-54, -54, -12)
    ), derivative
    eigenvalues = Q(3, 16), Q(-3, 16), Q(-3, 8)
    for eigenvalue in eigenvalues:
        shifted = tuple(
            tuple(x - eigenvalue * (i == j) for j, x in enumerate(row))
            for i, row in enumerate(derivative)
        )
        assert determinant(shifted) == 0

    print(f"Python {sys.version.split()[0]}")
    print("Fourier averages:", ", ".join(map(str, averages)))
    print("Averaged displacement:", ", ".join(map(str, displacement)))
    print("Transverse averaged eigenvalues:", ", ".join(map(str, eigenvalues)))


if __name__ == "__main__":
    main()
