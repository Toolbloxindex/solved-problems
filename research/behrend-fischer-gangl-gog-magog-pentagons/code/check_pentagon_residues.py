#!/usr/bin/env python3
"""Exact interpolation certificate for the fixed-width pentagon identity."""

import argparse
from itertools import combinations
from math import prod


def cutoff(width, cut):
    return tuple(
        0 if i <= width - cut else i + cut - width + 1
        for i in range(1, width + 1)
    )


def determinant(matrix):
    """Fraction-free elimination over the integers, with row pivoting."""
    matrix = [list(row) for row in matrix]
    size = len(matrix)
    previous_pivot = 1
    sign = 1
    for col in range(size - 1):
        pivot_row = next((i for i in range(col, size) if matrix[i][col]), None)
        if pivot_row is None:
            return 0
        if pivot_row != col:
            matrix[col], matrix[pivot_row] = matrix[pivot_row], matrix[col]
            sign = -sign
        pivot = matrix[col][col]
        for row in range(col + 1, size):
            for j in range(col + 1, size):
                numerator = pivot * matrix[row][j] - matrix[row][col] * matrix[col][j]
                matrix[row][j], remainder = divmod(numerator, previous_pivot)
                if remainder:
                    raise ArithmeticError('nonexact Bareiss division')
            matrix[row][col] = 0
        previous_pivot = pivot
    return sign * matrix[-1][-1]


def gog_alternants(width, points, cuts):
    """Take signed sums by the set of variables occupying the first positions."""
    size = len(points)
    reflected = tuple(1 - x for x in points)
    z = tuple(x * y for x, y in zip(points, reflected))
    pair = tuple(
        tuple((x + w * y**2, y + w * x**2) for w in z)
        for x, y in zip(points, reflected)
    )
    weights = tuple(
        tuple(
            tuple(
                (x ** (width + exponent) * y ** (width - position),
                 y ** (width + exponent) * x ** (width - position))
                for x, y in zip(points, reflected)
            )
            for position, exponent in enumerate(exponents, 1)
        )
        for exponents in cuts
    )
    partial = {0: (1,) * len(cuts)}
    for position in range(width):
        next_partial = {}
        for subset in combinations(range(size), position + 1):
            mask = sum(1 << node for node in subset)
            totals = [0] * len(cuts)
            for index, last in enumerate(subset):
                earlier = partial[mask ^ (1 << last)]
                sign = (-1) ** (position - index)
                pairs = pair[last]
                positive = prod(pairs[node][0] for node in subset if node != last)
                negative = prod(pairs[node][1] for node in subset if node != last)
                for cut, subtotal in enumerate(earlier):
                    upper, lower = weights[cut][position][last]
                    totals[cut] += sign * subtotal * (upper * positive - lower * negative)
            next_partial[mask] = tuple(totals)
        partial = next_partial
    return partial


def verify_width(width):
    individual_degree = width - 1 + (width + 1) // 2
    points = tuple(range(2, 2 + individual_degree + width))
    cuts = tuple(cutoff(width, cut) for cut in range(width + 1))
    alternants = gog_alternants(width, points, cuts)
    magog_rows = tuple(
        tuple(
            tuple(
                x ** (width - i) * (1 - x) ** (width + i + exponent - 1)
                - (1 - x) ** (width - i) * x ** (width + i + exponent - 1)
                for x in points
            )
            for i, exponent in enumerate(cut, 1)
        )
        for cut in cuts
    )
    checks = 0
    for nodes in combinations(range(len(points)), width):
        x = tuple(points[node] for node in nodes)
        z = tuple(value * (1 - value) for value in x)
        delta = prod(1 - 2 * value for value in x) * prod(
            z[i] - z[j] for i in range(width) for j in range(i + 1, width)
        )
        mask = sum(1 << node for node in nodes)
        H = alternants[mask]
        for cut, rows in enumerate(magog_rows):
            D = determinant([[row[node] for node in nodes] for row in rows])
            if cut == 0 and D != delta:
                raise ArithmeticError(f'Delta mismatch at width {width}, nodes {x}')
            if delta * H[cut] != D * H[0]:
                raise ArithmeticError(f'identity fails at width {width}, cut {cut}, nodes {x}')
            checks += 1
    print(f'{width}\t{width}\t{individual_degree}\t{len(points)}\t{len(alternants)}\t{checks}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-width', type=int, default=7)
    args = parser.parse_args()
    if args.max_width < 1:
        parser.error('--max-width must be positive')
    print('width\tpositive_cutoffs\tdegree_bound\tnodes\tsubsets\tidentities', flush=True)
    for width in range(1, args.max_width + 1):
        verify_width(width)


if __name__ == '__main__':
    main()
