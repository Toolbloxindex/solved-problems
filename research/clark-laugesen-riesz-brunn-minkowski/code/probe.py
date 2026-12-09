#!/usr/bin/env python3
"""Simplex energy QPs on dyadic cube unions, with exact bound primitives."""
import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from math import gamma, isqrt, sqrt
from pathlib import Path
from time import perf_counter
import sys

import numpy as np


def cells(base, m):
    """Integer lower corners of occupied cells of side 1/m."""
    d = len(next(iter(base)))
    return sorted(tuple(m * a + b for a, b in zip(point, offset))
                  for point in base for offset in product(range(m), repeat=d))


def minkowski(k, l):
    """Lower corners of unit cells in the exact sum of closed cube unions."""
    return {tuple(a + b + c for a, b, c in zip(i, j, bit))
            for i in k for j in l for bit in product((0, 1), repeat=len(i))}


def kernel_key(a, b):
    return tuple(sorted(abs(x - y) for x, y in zip(a, b)))


@lru_cache(maxsize=None)
def quadrature(dimension, order):
    nodes, weights = np.polynomial.legendre.leggauss(order)
    nodes, weights = (nodes + 1) / 2, weights / 2
    table = np.array(list(product(range(order), repeat=dimension)))
    return nodes[table], weights[table].prod(axis=1)


@lru_cache(maxsize=None)
def box_average(key, p, order):
    """Gauss–Legendre estimate of the uniform cube-cube energy (unit sides)."""
    d = len(key)
    nodes, weights = quadrature(d, order)
    k = np.array(key)
    value = 0.0
    for shift in product((-1, 0), repeat=d):
        left = k + shift
        if np.all((left == -1) | (left == 0)):
            # Reflect into a positive orthant, then split by largest coordinate.
            radial = nodes[:, 0] ** (1 / (d - p))
            angular = nodes[:, 1:]
            radii = 1 + np.sum(angular ** 2, axis=1)
            for axis in range(d):
                z = radial[:, None] * np.insert(angular, axis, 1.0, axis=1)
                r = z * np.where(left == -1, -1, 1)
                tent = np.prod(1 - np.abs(r - k), axis=1)
                value += weights @ (tent * radii ** (-p / 2)) / (d - p)
        else:
            r = nodes + left
            tent = np.prod(1 - np.abs(r - k), axis=1)
            value += weights @ (tent * np.sum(r ** 2, axis=1) ** (-p / 2))
    return float(value)


def kernel_table(points, p, order, bound):
    x = np.asarray(points, dtype=np.int32)
    x -= x.min(axis=0)
    limits = tuple(int(w) + 1 for w in x.max(axis=0))
    table = np.empty(limits)
    for offset in np.ndindex(limits):
        key = tuple(sorted(offset))
        if bound == "lower":
            table[offset] = sum((v + 1) ** 2 for v in key) ** (-p / 2)
        else:
            table[offset] = box_average(key, p, order)
    return x, table


def dense_matvec(x, table):
    offsets = tuple(np.abs(x[:, j, None] - x[None, :, j]) for j in range(x.shape[1]))
    matrix = table[offsets]
    return lambda v: matrix @ v


def fft_matvec(x, table):
    """Use a zero-padded circulant embedding of the offset-indexed matrix."""
    shape = tuple(1 << (2 * width - 2).bit_length() for width in table.shape)
    axes = tuple(range(x.shape[1]))
    offsets = [np.minimum(np.arange(size), size - np.arange(size)) for size in shape]
    index = np.ix_(*(np.minimum(o, w - 1) for o, w in zip(offsets, table.shape)))
    mask = np.ones(shape, dtype=bool)
    for axis, (o, w) in enumerate(zip(offsets, table.shape)):
        view = (1,) * axis + (-1,) + (1,) * (len(shape) - axis - 1)
        mask &= (o < w).reshape(view)
    transform = np.fft.rfftn(np.where(mask, table[index], 0), axes=axes)
    grid = np.zeros(shape)
    occupied = tuple(x.T)

    def matvec(v):
        grid[occupied] = v
        raw = np.fft.irfftn(np.fft.rfftn(grid, axes=axes) * transform, s=shape, axes=axes)
        return raw[occupied]

    return matvec


def simplex_projection(x):
    ordered = np.sort(x)[::-1]
    threshold = np.maximum.accumulate((np.cumsum(ordered) - 1) / np.arange(1, x.size + 1))[-1]
    projected = np.maximum(x - threshold, 0)
    return projected / projected.sum()


def solve(matvec, count, tolerance=2e-7, max_iterations=2200):
    """Accelerated projected gradient with a final primal/tangent gap."""
    x = z = np.full(count, 1 / count)
    lipschitz = matvec(np.ones(count)).max()
    for iteration in range(1, max_iterations + 1):
        next_x = simplex_projection(z - matvec(z) / lipschitz)
        z = next_x + (iteration - 1) / (iteration + 2) * (next_x - x)
        x = next_x
        if iteration % 20 == 0 or iteration == max_iterations:
            gradient = matvec(x)
            value = float(x @ gradient)
            gap = 2 * max(0.0, value - float(gradient.min()))
            if gap <= tolerance * value:
                break
    return x, value, gap, iteration


def evaluate(points, m, p, order, bound, backend='dense'):
    start = perf_counter()
    x, table = kernel_table(points, p, order, bound)
    matvec = (fft_matvec if backend == "fft" else dense_matvec)(x, table)
    built = perf_counter()
    weights, value, gap, iteration = solve(matvec, len(points))
    return dict(cells=len(points), backend=backend, iterations=iteration, capacity=value ** (-1 / p) / m,
                relative_qp_gap=gap / value, build_s=built - start,
                solve_s=perf_counter() - built), weights


def motifs(d):
    if d == 2:
        shapes = {
            "inverted-staircase": ({(0, 0), (1, 0), (0, 1), (0, 2)}, None),
            "inverted-islands": ({(0, 0), (4, 0), (0, 4)}, None),
            "parallel-islands": ({(0, 0), (3, 0), (8, 0)}, {(0, 0), (2, 0), (8, 0)}),
            "thin-orthogonal": ({(i, 0) for i in range(6)}, {(0, i) for i in range(6)}),
            "opposed-hooks": ({(i, 0) for i in range(5)} | {(0, i) for i in range(1, 4)}, None),
            "near-homothetic": ({(i, j) for i in range(4) for j in range(2)},
                                {(i, j) for i in range(4) for j in range(2)} - {(0, 0)}),
        }
    else:
        shapes = {
            "inverted-tetrahedral-islands": ({(0, 0, 0), (4, 0, 0), (0, 4, 0), (0, 0, 4)}, None),
            "inverted-tetrahedral-staircase": ({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)}, None),
            "thin-perpendicular-plates": ({(i, j, 0) for i in range(4) for j in range(3)},
                                          {(0, i, j) for i in range(4) for j in range(3)}),
            "thin-parallel-islands": ({(0, 0, 0), (4, 0, 0), (9, 0, 0)},
                                     {(0, 0, 0), (3, 0, 0), (9, 0, 0)}),
            "near-homothetic": ({(i, j, 0) for i in range(4) for j in range(2)},
                                {(i, j, 0) for i in range(4) for j in range(2)} - {(0, 0, 0)}),
        }
    for label, (k, l) in shapes.items():
        if l is None:
            l = {tuple(-c - 1 for c in point) for point in k}
        yield label, k, l


def screen(records):
    for d, levels in [(2, (2, 4, 8)), (3, (1, 2, 3))]:
        for label, k, l in motifs(d):
            s = minkowski(k, l)
            for m, shift in product(levels, (0.25, 0.5, 0.75)):
                p = d - 2 + shift
                row = {"dimension": d, "p": p, "pair": label, "m": m}
                order = 8 if d == 2 else 6
                for name, shape in [("k", k), ("l", l), ("sum", s)]:
                    points = cells(shape, m)
                    backend = "fft" if len(points) > 400 else "dense"
                    row[name], _ = evaluate(points, m, p, order, "average", backend)
                total = row["k"]["capacity"] + row["l"]["capacity"]
                row["ratio"] = row["sum"]["capacity"] / total
                records.write(json.dumps(row) + "\n")
                records.flush()


def negative_reference():
    # Coordinates in a unit edge basis with dot product e1.e2 = 1/2.
    triangle = {(0, 0), (1, 0), (0, 1)}
    difference = {(a - c, b - d) for a, b in triangle for c, d in triangle}

    def squared_radius(point, center):
        x, y = (v - c for v, c in zip(point, center))
        return x*x + x*y + y*y

    def maximum_energy(points, center, support):
        upper = 2 * max(squared_radius(point, center) for point in points)
        assert tuple(Fraction(sum(v), len(support)) for v in zip(*support)) == center
        achieved = 2 * sum(squared_radius(point, center) for point in support) / len(support)
        assert upper == achieved
        return float(upper)

    k_energy = maximum_energy(triangle, (Fraction(1, 3), Fraction(1, 3)), triangle)
    hexagon = difference - {(0, 0)}
    s_energy = maximum_energy(difference, (Fraction(0), Fraction(0)), hexagon)
    return dict(p=-2, triangle_diameter=1, twice_capacity=2 * sqrt(k_energy),
                difference_capacity=sqrt(s_energy))


def references(records):
    a = 0.75
    beta = lambda x, y: gamma(x) * gamma(y) / gamma(x + y)
    segment_capacity = (beta(1 - a, a) / beta(a, a)) ** -2
    records.write(json.dumps(negative_reference()) + "\n")
    for m in (8, 16, 24, 32, 48, 64):
        result, _ = evaluate(cells({(0, 0)}, m), m, 0.5, 20, "average")
        row = dict(p=0.5, m=m, segment_capacity_sum=2 * segment_capacity, square=result,
                   ratio=result["capacity"] / (2 * segment_capacity))
        records.write(json.dumps(row) + "\n")
        records.flush()


PRECISION = 2 ** 40


def inverse_power_floor(q, p):
    """Floor(PRECISION * q**(-p/2)) by exact repeated integer square roots."""
    exponent = p / 2
    denominator = exponent.denominator
    if denominator & (denominator - 1):
        raise ValueError("p must be dyadic")
    value = PRECISION ** denominator * q.denominator ** exponent.numerator // q.numerator ** exponent.numerator
    while denominator > 1:
        value = isqrt(value)
        denominator //= 2
    return value


@lru_cache(maxsize=None)
def lower_entry(key, p):
    return inverse_power_floor(Fraction(sum((v + 1) ** 2 for v in key)), p)


@lru_cache(maxsize=None)
def upper_entry(key, p, subdivisions):
    """Ceiling(PRECISION * upper bound for unit cube-cube energy)."""
    d = len(key)
    m = subdivisions
    mass_denominator = (2 * m ** 2) ** d
    scaled_total = 0
    axes = []
    for offset in key:
        intervals = []
        for j in range(-m, m):
            left = offset * m + j
            nearest = max(left, -left - 1, 0)
            mass_numerator = 2 * m - abs(2 * j + 1)
            intervals.append((nearest ** 2, mass_numerator))
        axes.append(intervals)
    for intervals in product(*axes):
        distance2 = sum(v[0] for v in intervals)
        if distance2:
            mass = 1
            for _, numerator in intervals:
                mass *= numerator
            scaled_total += mass * (1 + inverse_power_floor(Fraction(distance2, m ** 2), p))
        else:
            # Tent density <= 1, and integral of ||x||_infty^-p on [0,1/m]^d.
            peak = 1 + inverse_power_floor(Fraction(1, m ** 2), p)
            r = Fraction(d * peak * mass_denominator, m ** d) / (d - p)
            scaled_total += -(-r.numerator // r.denominator)
    return -(-scaled_total // mass_denominator)


def integer_weights(weights, total=2 ** 22):
    rounded = np.floor(weights * total).astype(np.int64)
    rounded[weights.argmax()] += total - rounded.sum()
    return tuple(int(w) for w in rounded)


def certified_lower(points, weights, p):
    """Energy lower bound, using a tangent of the exact PSD matrix."""
    numerators = [sum(w * lower_entry(kernel_key(a, b), p)
                      for b, w in zip(points, weights) if w) for a in points]
    total = sum(weights)
    # Use a lower row bound and an upper bound on the same matrix's primal value.
    return Fraction(2 * min(numerators) * total
                    - sum(w * (v + total) for w, v in zip(weights, numerators)),
                    total ** 2 * PRECISION)


def certified_upper(points, weights, p, subdivisions):
    active = [(point, w) for point, w in zip(points, weights) if w]
    numerator = 0
    for i, (a, u) in enumerate(active):
        numerator += u ** 2 * upper_entry(kernel_key(a, a), p, subdivisions)
        for b, v in active[:i]:
            numerator += 2 * u * v * upper_entry(kernel_key(a, b), p, subdivisions)
    return Fraction(numerator, PRECISION * sum(weights) ** 2)


def capacity_floor(energy, p, m):
    """Floor(PRECISION * unit-cell energy**(-1/p) / m)."""
    if energy <= 0:
        raise ValueError("energy bound must be positive")
    return inverse_power_floor(energy, 2 / p) // m


def emit_certificate(path):
    records = {}
    p = Fraction(1, 2)
    for name, points, m, side, subdivisions in [
        ("segment_lower_energy", cells({(0,)}, 256), 256, "lower", 0),
        ("square_upper_energy", [(0, 0)], 1, "upper", 32),
    ]:
        _, w = evaluate(points, m, float(p), 12, "lower" if side == "lower" else "average")
        weights = integer_weights(w)
        records[name] = dict(points=points, m=m, side=side, weights=weights,
                             p=str(p), subdivisions=subdivisions)
    path.write_text(json.dumps(records, separators=(",", ":")) + "\n")


def verify_certificate(path):
    records = json.loads(path.read_text())
    energies, bounds = {}, {}
    for name, row in records.items():
        points, weights = row["points"], row["weights"]
        p, m = Fraction(row["p"]), row["m"]
        assert p == Fraction(1, 2)
        assert len(points) == len(weights) and min(weights) >= 0 and sum(weights) > 0
        if name == "segment_lower_energy":
            assert points == [[i] for i in range(m)] and row["side"] == "lower"
            energy = certified_lower(points, weights, p)
            bound = Fraction(capacity_floor(energy, p, m) + 1, PRECISION)
        elif name == "square_upper_energy":
            assert points == [[0, 0]] and m == 1 and row["side"] == "upper"
            energy = certified_upper(points, weights, p, row["subdivisions"])
            bound = Fraction(capacity_floor(energy, p, m), PRECISION)
        else:
            raise ValueError(name)
        energies[name], bounds[name] = str(energy), bound
    margin = bounds["square_upper_energy"] - 2 * bounds["segment_lower_energy"]
    assert margin > 0
    print(json.dumps({"unit_cell_energy": energies,
                      "capacity_bounds": {k: str(v) for k, v in bounds.items()},
                      "margin_lower": str(margin), "margin_lower_decimal": float(margin)}, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["screen", "references", "certificate", "verify"])
    parser.add_argument("path", nargs="?", type=Path)
    args = parser.parse_args()
    if args.mode == "certificate":
        emit_certificate(args.path)
    elif args.mode == "verify":
        verify_certificate(args.path)
    elif args.path:
        with args.path.open("w") as records:
            globals()[args.mode](records)
    else:
        globals()[args.mode](sys.stdout)


if __name__ == "__main__":
    main()
