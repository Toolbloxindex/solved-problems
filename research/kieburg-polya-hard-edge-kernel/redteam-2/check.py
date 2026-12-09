#!/usr/bin/env python3
"""Independent floating-point checks via contour averages and real-space sine integrals."""

from math import factorial, pi, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss, legvander


def quadrature(breaks, order):
    nodes, weights = leggauss(order)
    widths = np.diff(breaks) / 2
    centers = (breaks[:-1] + breaks[1:]) / 2
    return ((centers[:, None] + widths[:, None] * nodes).ravel(),
            (widths[:, None] * weights).ravel())


def weight(a, factors, order):
    if factors == 1:
        return np.exp(-a)
    # The substitution t = sqrt(a) exp(s) in the two-factor Mellin convolution.
    s, ds = quadrature(np.arange(21.0), order)
    return 2 * (np.exp(-2 * np.sqrt(a[:, None]) * np.cosh(s)) @ ds)


def circle(factors, count=64):
    z = 0.75 * np.exp(2j * pi * np.arange(count) / count)
    chi = sum(z**k / factorial(k)**factors for k in range(24))
    return z, chi


def finite(n, c, x, y, factors, order):
    z, chi = circle(factors, 256)
    direction = np.sign(y)
    endpoint = n * (1 - direction * c)
    breaks = np.concatenate(([0.0], np.geomspace(1e-8, 1, 32),
                            np.linspace(1, endpoint, 4*n + 1)[1:]))
    v, dv = quadrature(breaks, order)
    first = chi @ legvander(c + x / (n * z), n - 1) / z.size
    second = ((weight(abs(y) / v, factors, order) * dv / v)
              @ legvander(c + direction * v / n, n - 1))
    return np.dot(first * (2 * np.arange(n) + 1) / (2 * n), second).real


def limit(c, x, y, factors, order, cutoff):
    z, chi = circle(factors)
    b = 1 / sqrt(1 - c*c)
    breaks = np.concatenate(([0.0], np.geomspace(1e-6, 1, 30),
                            np.linspace(1, cutoff, int((cutoff - 1) * b) + 2)[1:]))
    v, dv = quadrature(breaks, order)
    displaced = x / z[:, None] - np.sign(y) * v
    transformed = chi @ (b / pi * np.sinc(b * displaced / pi)) / z.size
    return np.dot(transformed, weight(abs(y) / v, factors, order) * dv / v).real


def main():
    print(f"NumPy {np.__version__}")
    print("r,c,x,y,finite_48,finite_96,finite_192,sine_integral,quadrature_check,cutoff_check")
    for r, c, x, y in ((1, 0, 0, -1), (1, 0.6, -1, 1), (1, -0.6, 1, -1),
                       (1, 0.93, 0.25, 0.25), (2, 0, 0, 1),
                       (2, 0.6, 0.35, -0.5), (2, -0.6, -0.35, 0.5)):
        finite_values = [finite(n, c, x, y, r, 24) for n in (48, 96, 192)]
        quadrature_check = abs(finite_values[-1] - finite(192, c, x, y, r, 32))
        limiting = limit(c, x, y, r, 10, 1024)
        cutoff_check = abs(limiting - limit(c, x, y, r, 8, 512))
        assert quadrature_check < 3e-7
        assert cutoff_check < 2e-5
        assert abs(finite_values[-1] - limiting) < 0.012
        print(f"{r},{c},{x},{y}," + ",".join(f"{v:.11g}" for v in
              (*finite_values, limiting, quadrature_check, cutoff_check)))

    z = 0.75 * np.exp(2j * pi * np.arange(64) / 64)
    print("complex L2 norms squared at u=0.35i/0.75 and c=0.93")
    b = 1 / sqrt(1 - 0.93**2)
    u = 0.35 / z[48]
    for n in (24, 96, 384):
        values = legvander(0.93 + u/n, n-1).ravel()
        norm = np.dot((2*np.arange(n)+1)/(2*n), abs(values)**2)
        print(n, f"{norm:.11g}")
    print("Plancherel", f"{np.sinh(2*b*u.imag)/(2*pi*u.imag):.11g}")


if __name__ == "__main__":
    main()
