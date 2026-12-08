#!/usr/bin/env python3
"""Exact identity and Jacobian certificates for bad quartics and quintics."""

import json
from fractions import Fraction
from math import comb


def affine_power(slope, intercept, exponent):
    return [comb(exponent, i) * slope**i * intercept**(exponent - i)
            for i in range(exponent + 1)]


def composition(outer, slope, intercept):
    return [sum(outer[j] * comb(j, i) * slope**i * intercept**(j - i)
                for j in range(i, len(outer))) for i in range(len(outer))]


def determinant(columns):
    matrix = [[Fraction(x) for x in row] for row in zip(*columns, strict=True)]
    result = Fraction(1)
    for i in range(len(matrix)):
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != i:
            matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
            result = -result
        value = matrix[i][i]
        result *= value
        for j in range(i + 1, len(matrix)):
            scale = matrix[j][i] / value
            for k in range(i + 1, len(matrix)):
                matrix[j][k] -= scale * matrix[i][k]
    return result


def certificate(degree):
    inputs = [(1, 0), (2, 1), (3, 3)]
    # With c1=1, solve the two leading equations for c2,c3.
    slopes = [a**degree for a, _ in inputs]
    shifts = [a**(degree - 1) * b for a, b in inputs]
    denominator = slopes[1] * shifts[2] - slopes[2] * shifts[1]
    weights = [Fraction(1), Fraction(-shifts[2], denominator),
               Fraction(shifts[1], denominator)]
    assert all(weights)
    columns = [[sum(c * entry for c, entry in zip(weights, row, strict=True))
                for row in zip(*(affine_power(a, b, j) for a, b in inputs),
                               strict=True)] for j in range(degree + 1)]
    outer = [Fraction(0)] * (degree - 1) + [Fraction(0), Fraction(1)]
    for j in reversed(range(degree - 1)):
        outer[j] = -sum(outer[k] * columns[k][j] for k in range(j + 1, degree + 1)) / columns[j][j]
    composed = [composition(outer, a, b) for a, b in inputs]
    assert all(sum(c * x for c, x in zip(weights, row, strict=True)) == 0
               for row in zip(*composed, strict=True))
    derivative = [j * outer[j] for j in range(1, degree + 1)]
    jacobian = []
    for c, (a, b) in zip(weights[1:], inputs[1:], strict=True):
        d = [c * value for value in composition(derivative, a, b)]
        jacobian.extend(([0] + d, d + [0]))
    jacobian.extend(composed[1:])
    variables = ["slope_2", "intercept_2", "slope_3", "intercept_3", "weight_2", "weight_3"]
    if degree == 4:
        del jacobian[3]
        del variables[3]
    det = determinant(jacobian)
    assert det
    return {
        "degree": degree,
        "inputs_slope_intercept": inputs,
        "weights": [str(value) for value in weights],
        "outer_ascending": [str(value) for value in outer],
        "moment_pivots": [str(columns[j][j]) for j in range(degree - 1)],
        "jacobian_variables": variables,
        "jacobian_determinant": str(det),
    }


if __name__ == "__main__":
    print(json.dumps([certificate(4), certificate(5)], indent=2))
