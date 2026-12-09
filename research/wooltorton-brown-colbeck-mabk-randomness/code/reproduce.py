#!/usr/bin/env python3
"""Reproduce the matrix, threshold, Hessian and supporting-bound checks."""

import argparse
import cmath
from itertools import product
import json
from math import cos, pi, sin, sqrt, tan
import os
import platform
import random
from time import perf_counter

import numpy as np

TABLE = {
    2: 1.299038105676658,
    4: 2.658283776100125,
    6: 5.412519474140316,
    8: 10.93208547970192,
    10: 22.00126183851497,
    12: 44.19316043036512,
}
X = np.array([[0, 1], [1, 0]], dtype=complex)


def coefficient(n, weight):
    # cos(pi*(n-1-2*weight)/4) at odd multiples of pi/4.
    positive = (n - 1 - 2 * weight) % 8 in (1, 7)
    return (1 if positive else -1) * 2.0 ** (-n // 2)


def dense_shift(n, angles, z):
    dim = 1 << n
    matrix = np.zeros((dim, dim), dtype=complex)
    observables = [(X, np.array([[0, cmath.exp(-1j * a)],
                                 [cmath.exp(1j * a), 0]])) for a in angles]
    for bits in product((0, 1), repeat=n):
        term = np.ones((1, 1), dtype=complex)
        for (zero, one), bit in zip(observables, bits):
            term = np.kron(term, one if bit else zero)
        matrix += coefficient(n, sum(bits)) * term
    return matrix - z * np.fliplr(np.eye(dim))


def symbol(angles):
    n = len(angles)
    beta = (n - 1) * pi / 4
    positive, negative = cmath.exp(1j * beta), cmath.exp(-1j * beta)
    for angle in angles:
        w = cmath.exp(1j * angle)
        positive *= 1 - 1j * w
        negative *= 1 + 1j * w
    return (positive + negative) * 2 ** (-(n + 1) / 2)


def diagonal(n, angle):
    scale = sqrt(2) ** (n - 1)
    u = angle / 2 - pi / 4
    return scale * np.exp(1j * (n * angle / 2 - pi / 4)) * (
        np.cos(u) ** n + 1j * np.sin(u) ** n
    )


def paper_angles(n, fraction):
    mod = n % 8
    center = pi / 2 if mod in (2, 4) else 3 * pi / 2
    sign = 1 if mod in (2, 0) else -1
    theta_star = center + sign * pi / (2 * (n + 1))
    phi = -sign * fraction * pi / (4 * n)
    return theta_star + 2 * n / (n + 1) * phi, phi


def hessian(n, angle, z):
    # Differentiate the independent monomial expansion of Eq. (1).
    value = 0j
    gradient = np.zeros(n, dtype=complex)
    second = np.zeros((n, n), dtype=complex)
    for mask in product((0, 1), repeat=n):
        bits = np.array(mask)
        k = sum(mask)
        term = coefficient(n, k) * cmath.exp(1j * k * angle)
        value += term
        gradient += 1j * term * bits
        second -= term * np.outer(bits, bits)
    shifted = value - z
    return 2 * np.real(np.conj(shifted) * second +
                       np.outer(np.conj(gradient), gradient))


def matrix_controls(rng):
    result = []
    for n in (2, 4, 6):
        diffs = []
        start = perf_counter()
        for _ in range(8):
            angles = [rng.uniform(-pi, pi) for _ in range(n)]
            z = rng.uniform(-1, 1)
            matrix = dense_shift(n, angles, z)
            eigenvalues = np.linalg.eigvalsh(matrix)
            block_norm = max(abs(symbol(tuple(s * a for s, a in zip(signs, angles))) - z)
                             for signs in product((-1, 1), repeat=n))
            diffs.append(abs(np.max(np.abs(eigenvalues)) - block_norm))
        assert max(diffs) < 1e-14
        result.append(dict(n=n, cases=len(diffs), max_abs_error=max(diffs),
                           seconds=perf_counter() - start))
    return result


def threshold_controls():
    result = []
    for n, expected in TABLE.items():
        alpha, _ = paper_angles(n, 0)
        value = symbol([alpha] * n)
        b = pi / (4 * (n + 1))
        eps = 1 if n % 4 == 2 else -1
        support_value = 2 ** ((n - 1) / 2) * (cos(b) ** (n + 1) + eps * sin(b) ** (n + 1))
        assert abs(value.imag - expected) < 2e-13
        assert abs(value.imag - support_value) < 2e-13
        row = dict(n=n, table=expected, reproduced=value.imag,
                   abs_error=abs(value.imag - expected), support_value=support_value)
        if n <= 8:
            eigenvalues = np.linalg.eigvalsh(hessian(n, alpha, value.real))
            assert eigenvalues[-1] < 0
            row['hessian_squared_distance_eigenvalues'] = eigenvalues.tolist()
        result.append(row)
    return result


def dual_controls():
    result = []
    grid = np.linspace(-pi, pi, 65537)
    for n in (4, 6):
        diagonal_grid = diagonal(n, grid)
        for fraction in (0.25, 0.50, 0.75):
            alpha, phi = paper_angles(n, fraction)
            value = symbol([alpha] * n)
            z = value.real + tan(n * phi) * value.imag
            gamma = -sin(n * phi)
            psi = np.array([1, 1j * cmath.exp(1j * n * phi)]) / sqrt(2)
            h = np.array([[0, (value - z).conjugate()], [value - z, 0]])
            norm = abs(value - z)
            residual = np.linalg.norm(h @ psi - norm * psi)
            bell = (cmath.exp(-1j * n * phi) * value).imag
            gap = norm + z * gamma - bell
            sampled_excess = float(np.max(np.abs(diagonal_grid - z))) - norm
            assert residual < 1e-14 and abs(gap) < 1e-14 and sampled_excess < 1e-14
            result.append(dict(n=n, fraction=fraction, z=z, gamma=gamma,
                               bell=bell, candidate_norm=norm, dual_gap=gap,
                               eigenvector_residual=residual, sampled_excess=sampled_excess))
    return result


def benchmarks():
    timings = []
    grid = np.linspace(0, pi / 2, 65537)
    for n in (4, 8, 16, 32, 64, 128, 256):
        alpha, phi = paper_angles(n, 0.5)
        shift = symbol([alpha] * n)
        z = shift.real + tan(n * phi) * shift.imag
        start = perf_counter()
        for _ in range(12):
            np.max(np.abs(diagonal(n, grid) - z))
        seconds = (perf_counter() - start) / 12
        timings.append(dict(n=n, points=len(grid), mean_seconds=seconds))
    return timings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--benchmark', action='store_true')
    args = parser.parse_args()
    result = dict(
        python=platform.python_version(), numpy=np.__version__, nice=os.nice(0),
        dense_matrix=matrix_controls(random.Random(84527)),
        table_and_hessian=threshold_controls(), dual=dual_controls(),
    )
    if args.benchmark:
        result['diagonal_grid_benchmark'] = benchmarks()
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
