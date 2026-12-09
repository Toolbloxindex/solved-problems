#!/usr/bin/env python3
"""Floating cross-check of the two analytic ellipse energy representations."""
import json
from math import gamma, pi, sqrt

import numpy as np


def angular_energy(a, b, p):
    if b == 0:
        average = gamma((1 - p) / 2) / (sqrt(pi) * gamma(1 - p / 2))
        return a ** (-p) * average
    phi = (np.arange(32768) + 0.5) * (2 * pi / 32768)
    return np.mean((a*a*np.cos(phi)**2 + b*b*np.sin(phi)**2) ** (-p / 2))


def beta_energy(a, b, p, nodes, weights):
    trace = (a + b) / 2
    r = (a - b) / (a + b)
    alpha = p / 2
    if r == 1:
        return trace ** -p * gamma(1 - p) / gamma(1 - alpha)**2
    x = 0.5 * nodes ** (1 / alpha)
    y = 0.5 * nodes ** (1 / (1 - alpha))
    first = (0.5 ** alpha / alpha) * (1 - x)**(-alpha) * (1 - x*r*r)**(-alpha)
    second = (0.5 ** (1 - alpha) / (1 - alpha)) * (1 - y)**(alpha - 1) * (1 - (1 - y)*r*r)**(-alpha)
    return trace ** -p * (weights @ (first + second)) / (gamma(alpha) * gamma(1 - alpha))


def shape(a, b, angle):
    co, si = np.cos(angle), np.sin(angle)
    rotation = np.array([[co, -si], [si, co]])
    return (rotation * [a, b]) @ rotation.T


def main():
    nodes, weights = np.polynomial.legendre.leggauss(256)
    nodes, weights = (nodes + 1) / 2, weights / 2
    rng = np.random.default_rng(20261209)
    max_relative_energy_difference = 0
    min_ratio = float("inf")
    count = 0
    for p in (0.05, 0.25, 0.5, 0.75, 0.95):
        def capacity(matrix):
            b, a = np.linalg.eigvalsh(matrix)
            if b <= 1e-14 * a:
                b = 0
            return angular_energy(a, b, p) ** (-1 / p)

        for b in (0, 0.02, 0.1, 0.45, 0.9, 1):
            angular = angular_energy(1, b, p)
            by_beta = beta_energy(1, b, p, nodes, weights)
            max_relative_energy_difference = max(max_relative_energy_difference,
                                                 abs(angular / by_beta - 1))
        for _ in range(32):
            a, b, c, d = rng.uniform(0.05, 2, size=4)
            x, y = rng.uniform(0, pi, size=2)
            k, l = shape(a, b, x), shape(c, d, y)
            ratio = capacity(k + l) / (capacity(k) + capacity(l))
            min_ratio = min(min_ratio, ratio)
            count += 1
        e, f = shape(1, 0, 0), shape(1, 0, pi / 2)
        assert capacity(e + f) > capacity(e) + capacity(f)
        assert abs(capacity(3 * e) - 3 * capacity(e)) < 1e-12
    assert max_relative_energy_difference < 5e-7
    assert min_ratio > 1
    print(json.dumps(dict(radial_angular_checks=30, random_rotated_pairs=count,
                          max_relative_energy_difference=max_relative_energy_difference,
                          min_numeric_capacity_ratio=min_ratio), indent=2))


if __name__ == "__main__":
    main()
