#!/usr/bin/env python3
"""Exact controls and incidence certificates for the core-point probe."""
import argparse
from fractions import Fraction
from itertools import combinations, permutations, product
from time import process_time


def barycentric(vertices, point):
    """Solve coordinates in an affinely independent simplex by elimination."""
    size = len(vertices)
    equations = [[Fraction(1)] * (size + 1)]
    equations.extend(
        [Fraction(vertex[i]) for vertex in vertices] + [Fraction(value)]
        for i, value in enumerate(point)
    )
    for col in range(size):
        pivot = next(row for row in range(col, len(equations)) if equations[row][col])
        equations[col], equations[pivot] = equations[pivot], equations[col]
        divisor = equations[col][col]
        equations[col] = [entry / divisor for entry in equations[col]]
        for row in range(len(equations)):
            if row != col and equations[row][col]:
                factor = equations[row][col]
                equations[row] = [
                    entry - factor * constant
                    for entry, constant in zip(equations[row], equations[col])
                ]
    if any(row[-1] for row in equations[size:]):
        return None
    return tuple(row[-1] for row in equations[:size])


def reproduce():
    for m in range(6):
        base = (1 + m, -m, m, -m)
        vertices = [base[i:] + base[:i] for i in range(4)]
        low, high = min(base), max(base)
        count = 0
        lattice_points = set()
        for prefix in product(range(low, high + 1), repeat=3):
            last = 1 - sum(prefix)
            if low <= last <= high:
                point = (*prefix, last)
                count += 1
                weights = barycentric(vertices, point)
                if weights is not None and min(weights) >= 0:
                    lattice_points.add(point)
        assert lattice_points == set(vertices)
        print(f"C4 m={m} layer_box={count} vertices={len(vertices)} extras=0")

    vertices = sorted(set(permutations((2, 0, 0, -1))))
    numerators = [4 if vertex[0] == 2 else 1 for vertex in vertices]
    assert len(vertices) == 12 and sum(numerators) == 21
    weighted_sum = tuple(
        sum(weight * vertex[i] for weight, vertex in zip(numerators, vertices))
        for i in range(4)
    )
    assert min(numerators) > 0 and weighted_sum == (21, 0, 0, 0)
    print("S4 vertices=12 interior=(1,0,0,0) weights=4/21 or 1/21")


def johnson_edges(k):
    edges = list(combinations(range(k), 2))
    column_sets = [frozenset(edge) for edge in edges]
    direction = {
        2: (k - 2) * (k - 3),
        1: -(k - 3),
        0: 2,
    }
    weights = [direction[len(column & {0, 1})] for column in column_sets]
    return k, column_sets, weights, k * (k - 3) // 2


def affine_axes(p, d):
    points = list(product(range(p), repeat=d))
    column_sets = [
        frozenset(i * p + coordinate for i, coordinate in enumerate(point))
        for point in points
    ]
    n = len(points)
    weights = [
        n * int(not any(point)) + d - 1 - p * point.count(0)
        for point in points
    ]
    return p * d, column_sets, weights, n - 1 - d * (p - 1)


def affine_rank_one(p):
    """2x2 matrices over F_p, with all rank-one projective dual directions."""
    points = list(product(range(p), repeat=4))
    directions = [
        matrix for matrix in points
        if next((value for value in matrix if value), 0) == 1
        and (matrix[0] * matrix[3] - matrix[1] * matrix[2]) % p == 0
    ]
    column_sets = [
        frozenset(
            i * p + sum(a * b for a, b in zip(point, direction)) % p
            for i, direction in enumerate(directions)
        )
        for point in points
    ]
    assert len(directions) == (p + 1) ** 2
    n = len(points)
    weights = [
        n * int(not any(point)) + len(directions) - 1
        - p * sum(row % p == 0 for row in column)
        for point, column in zip(points, column_sets)
    ]
    return p * len(directions), column_sets, weights, n - 1 - len(directions) * (p - 1)


def check_incidence(rows, columns, weights, nullity):
    assert len(set(columns)) == len(columns)
    assert len({len(column) for column in columns}) == 1
    assert len(columns) == len(weights) and any(weights) and sum(weights) == 0
    assert nullity > 0
    totals = [0] * rows
    for column, weight in zip(columns, weights):
        for row in column:
            totals[row] += weight
    assert not any(totals)
    return len(columns) * len(columns[0])


def benchmark():
    cases = [
        (f"J({k},2)", johnson_edges, (k,), 3) for k in (5, 6, 7, 17, 64, 128, 256)
    ] + [
        (f"affine-axes({p},{d})", affine_axes, (p, d), 3)
        for p, d in ((3, 3), (13, 2), (3, 5), (3, 7), (3, 9), (3, 10))
    ] + [
        (f"affine-matrices(2,2,{p})", affine_rank_one, (p,), 3)
        for p in (2, 3, 5, 7)
    ]
    print("case,degree,rows,ones,kernel_dimension,repeats,min_cpu_s")
    for label, construct, args, repeat in cases:
        samples = []
        for _ in range(repeat):
            start = process_time()
            rows, columns, weights, nullity = construct(*args)
            entries = check_incidence(rows, columns, weights, nullity)
            samples.append(process_time() - start)
        print(f"{label},{len(columns)},{rows},{entries},{nullity},{repeat},{min(samples):.6f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("controls", "benchmark"))
    args = parser.parse_args()
    if args.mode == "controls":
        reproduce()
    else:
        benchmark()


if __name__ == "__main__":
    main()
