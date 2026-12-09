#!/usr/bin/env python3
"""Independent floating-point checks from WBC Eqs. (1), (25)–(26), (31), (37)–(38)."""

from math import comb, log2, pi, sin, sqrt, tan

import numpy as np
from numpy.polynomial import Chebyshev
from numpy.polynomial.polynomial import polyval


def source_angles(n, fraction):
    index = {2: n // 4 + 1, 4: n // 4, 6: 3 * n // 4 + 1, 0: 3 * n // 4 + 1}
    theta_star = 2 * pi * index[n % 8] / (n + 1)
    phi = np.sign(sin(2 * theta_star)) * fraction * pi / (4 * n)
    return phi, theta_star + (n - 1) * phi / (n + 1)


def diagonal_coefficients(n):
    # For even n the normalized coefficient is ±sqrt(2)/2**n.
    signs = [1 if (n - 1 - 2 * k) % 8 in (1, 7) else -1 for k in range(n + 1)]
    return np.array([s * comb(n, k) * sqrt(2) / 2**n for k, s in enumerate(signs)])


def shifted_maximum(coefficients, shift):
    # Autocorrelation coefficients express |p(e**it) - z|**2 in T_k(cos(t)).
    shifted = coefficients.copy()
    shifted[0] -= shift
    autocorrelation = np.correlate(shifted, shifted, mode="full")[len(shifted) - 1 :]
    autocorrelation[1:] *= 2
    square = Chebyshev(autocorrelation)
    roots = square.deriv().roots()
    real = roots.real[(abs(roots.imag) < 1e-8) & (abs(roots.real) < 1)]
    return sqrt(max(square(np.r_[-1.0, real, 1.0])))


def coordinate_maxima(n, shift, rng):
    # Compute e_k of the other local phases by convolution, without the
    # manuscript's two-product formula. For a+b*w, align b*w with a.
    points = 32
    phases = np.exp(2j * pi * rng.random((points, n)))
    residue = (n - 1 - 2 * np.arange(n + 1)) % 8
    weights = np.where((residue == 1) | (residue == 7), 1.0, -1.0) * sqrt(2) / 2**n
    for _ in range(16):
        for coordinate in range(n):
            symmetric = np.ones((points, 1), dtype=complex)
            for k in range(n):
                if k != coordinate:
                    term = symmetric * phases[:, k, None]
                    pad = np.zeros((points, 1))
                    symmetric = np.hstack((symmetric, pad)) + np.hstack((pad, term))
            a = symmetric @ weights[:-1] - shift
            b = symmetric @ weights[1:]
            phases[:, coordinate] = np.exp(1j * (np.angle(a) - np.angle(b)))
    return max(abs(a + b * phases[:, -1]))


def support_excess(n, coefficients, directions, circle):
    values = polyval(circle, coefficients)
    real_sign = 1 if n % 8 in (0, 2) else -1
    real = real_sign * values.real
    imag = abs(values.imag)
    epsilon = 1 if n % 4 == 2 else -1
    largest = -np.inf
    for psi in directions:
        observed = max(real * np.cos(psi) + imag * np.sin(psi))
        u = (psi - pi / 4) / (n + 1)
        claimed = np.cos(u)**(n + 1) + epsilon * np.sin(u)**(n + 1)
        largest = max(largest, observed - claimed)
    return largest


def main():
    fractions = sorted(set(np.linspace(0, 1, 65)) | {2**-20, 1 - 2**-20})
    directions = sorted(set(np.linspace(0, pi, 65)) |
                        {pi / 4 + sign * 2**-20 for sign in (-1, 1)} | {pi - 2**-20})
    circle = np.exp(1j * np.linspace(0, pi, 32769))
    shift_error = dual_error = born_error = 0.0
    projection_excess = -np.inf
    off_diagonal_excess = -np.inf
    rng = np.random.default_rng(4519)
    for n in range(2, 33, 2):
        coefficients = diagonal_coefficients(n)
        projection_excess = max(projection_excess, support_excess(n, coefficients, directions, circle))
        k = np.arange(n + 1)
        for fraction in fractions:
            phi, theta = source_angles(n, fraction)
            alpha = theta + phi
            lam = polyval(np.exp(1j * alpha), coefficients)
            shift = lam.real + tan(n * phi) * lam.imag
            candidate = abs(lam - shift)
            best = shifted_maximum(coefficients, shift)
            shift_error = max(shift_error, abs(best - candidate))
            gamma = -sin(n * phi)
            bell = np.dot(coefficients, np.sin(k * theta - (n - k) * phi))
            dual_error = max(dual_error, abs(candidate + shift * gamma - bell))
            if n <= 12 and fraction in (0, 0.25, 0.5, 0.75, 1):
                parity = np.array([(-1.0) ** i.bit_count() for i in range(2**n)])
                # Eq. (31) amplitudes in the product eigenbasis at input zero.
                probabilities = abs(1 + 1j * parity * np.exp(1j * n * phi))**2 / 2**(n + 1)
                binary = (1 + gamma) / 2
                entropy = n - 1 - binary * log2(binary) - (1 - binary) * log2(1 - binary)
                born_error = max(born_error, abs(np.sum(probabilities) - 1),
                                 abs(np.dot(parity, probabilities) - gamma),
                                 abs(-np.dot(probabilities, np.log2(probabilities)) - entropy))
            if n <= 16 and fraction in (0, 0.25, 0.5, 0.75, 1):
                excess = coordinate_maxima(n, shift, rng) - candidate
                off_diagonal_excess = max(off_diagonal_excess, excess)
    assert max(shift_error, dual_error, born_error, off_diagonal_excess, projection_excess) < 5e-12
    print(f"{16 * len(directions)} projection grids, max excess {projection_excess:.3g}")
    print(f"{16 * len(fractions)} diagonal critical-point checks, max discrepancy {shift_error:.3g}")
    print(f"{16 * len(fractions)} unrotated GHZ Bell/dual checks, max discrepancy {dual_error:.3g}")
    print(f"30 Born-rule probability/entropy checks, max discrepancy {born_error:.3g}")
    print(f"1280 torus starts over 40 shifts, max excess {off_diagonal_excess:.3g}")


if __name__ == "__main__":
    main()
