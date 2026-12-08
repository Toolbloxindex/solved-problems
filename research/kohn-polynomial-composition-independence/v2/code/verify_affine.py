#!/usr/bin/env python3
"""Check the affine certificates using evaluation and the Leibniz determinant."""

import json
from fractions import Fraction
from itertools import combinations, permutations
from math import prod
from pathlib import Path


def evaluate(coefficients, point):
    value = 0
    for coefficient in reversed(coefficients):
        value = value * point + coefficient
    return value


def verify(record):
    degree = record["degree"]
    inputs = record["inputs_slope_intercept"]
    weights = list(map(Fraction, record["weights"]))
    outer = list(map(Fraction, record["outer_ascending"]))
    assert inputs[0] == [1, 0] and len(set(map(tuple, inputs))) == 3
    assert all(slope for slope, _ in inputs) and all(weights)
    assert outer[-2:] == [0, 1]
    derivative = [j * outer[j] for j in range(1, degree + 1)]
    points = range(degree + 1)
    matrix = []
    for t in points:
        arguments = [a * t + b for a, b in inputs]
        values = [evaluate(outer, y) for y in arguments]
        assert sum(c * value for c, value in zip(weights, values, strict=True)) == 0
        entries = {}
        for i in [2, 3]:
            value = weights[i - 1] * evaluate(derivative, arguments[i - 1])
            entries[f"slope_{i}"] = value * t
            entries[f"intercept_{i}"] = value
            entries[f"weight_{i}"] = values[i - 1]
        matrix.append([entries[name] for name in record["jacobian_variables"]])
    det = sum((-1)**sum(a > b for a, b in combinations(order, 2))
              * prod(matrix[i][j] for i, j in enumerate(order))
              for order in permutations(points))
    vandermonde = prod(j - i for i, j in combinations(points, 2))
    assert det / vandermonde == Fraction(record["jacobian_determinant"]) != 0
    return {"degree": degree, "evaluation_determinant": str(det),
            "vandermonde_determinant": vandermonde}


if __name__ == "__main__":
    file = Path(__file__).resolve().parents[1] / "data" / "affine-certificates.json"
    print(json.dumps([verify(record) for record in json.loads(file.read_text())], indent=2))
