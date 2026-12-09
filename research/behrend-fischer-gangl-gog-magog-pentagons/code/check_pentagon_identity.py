#!/usr/bin/env python3
"""Check the reciprocal evaluations and determinant corrections over Q."""

import argparse
from fractions import Fraction
from itertools import permutations, product
from math import prod
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).with_name('check_pentagon_residues.py')))
cutoff = previous['cutoff']
determinant = previous['determinant']
gog_alternants = previous['gog_alternants']


def z(x):
    return x * (1 - x)


def delta(points):
    return prod(1 - 2 * x for x in points) * prod(
        z(left) - z(right)
        for i, left in enumerate(points)
        for right in points[i + 1:]
    )


def omega(points):
    if not points:
        return Fraction(1)
    width = len(points)
    alternant = gog_alternants(width, points, ((0,) * width,))
    return Fraction((-1)**width * alternant[(1 << width) - 1][0], delta(points))


def interpolate(nodes, value):
    """Evaluate the interpolating polynomial by the Lagrange formula."""
    return sum(
        y * prod((value - other) / Fraction(node - other)
                 for other in nodes if other != node)
        for node, y in nodes.items()
    )


def direct_alternant(points, exponents):
    """Expand the signed permutations from the original pair factors."""
    width = len(points)
    total = 0
    for order in permutations(range(width)):
        inversions = sum(order[i] > order[j]
                         for i in range(width) for j in range(i + 1, width))
        for reflected in product((False, True), repeat=width):
            x = tuple(1 - points[node] if flip else points[node]
                      for node, flip in zip(order, reflected))
            total += (-1)**(inversions + sum(reflected)) * prod(
                a**(width + f) * (1 - a)**(width - i)
                for i, (a, f) in enumerate(zip(x, exponents), 1)
            ) * prod(
                (1 - a * (1 - b)) * (1 - (1 - a) * (1 - b))
                for i, a in enumerate(x)
                for b in x[i + 1:]
            )
    return total


def magog_rows(points, exponents):
    width = len(points)
    return [
        [z(x)**(width - i) * ((1 - x)**(2*i + f - 1) - x**(2*i + f - 1))
         for x in points]
        for i, f in enumerate(exponents, 1)
    ]


def verify(width):
    points = tuple(range(3, width + 3))
    degree = width // 2
    probes = range(width + 4, width + 5 + degree)
    values = {z(a): omega((*points, a)) for a in probes}
    extra = width + 5 + degree
    base = omega(points)
    assert interpolate(values, z(extra)) == omega((*points, extra))
    assert interpolate(values, 0) == base == omega((*points, 0))
    reciprocal = 0
    for j, a in enumerate(points):
        others = points[:j] + points[j + 1:]
        smaller = omega(others)
        for x in (a, 1 - a):
            inverse = Fraction(1, x)
            expected = smaller * prod(1 + z(y) * Fraction((1-x)**2, x)
                                      for y in others)
            assert interpolate(values, z(inverse)) == expected
            if width <= 5:
                assert omega((*points, inverse)) == expected
                reciprocal += 1
            reciprocal += 1

    cuts = tuple(cutoff(width, cut) for cut in range(1, width + 1))
    alternants = gog_alternants(width, points, cuts)[(1 << width) - 1]
    direct_checks = corrections = 0
    for cut, (exponents, alternant) in enumerate(zip(cuts, alternants), 1):
        rows = magog_rows(points, exponents)
        assert (-1)**width * alternant == base * determinant(rows)
        if width <= 4:
            assert alternant == direct_alternant(points, exponents)
            direct_checks += 1
        for d in range(1, degree + 1):
            exponent = 2*width + cut - 3*d
            correction = [z(x)**d * ((1-x)**exponent - x**exponent) for x in points]
            assert determinant([*rows[:-1], correction]) == 0
            corrections += 1
    print(width, degree, reciprocal, width, corrections, direct_checks, sep='\t', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-width', type=int, default=9)
    args = parser.parse_args()
    if args.max_width < 1:
        parser.error('--max-width must be positive')
    print('width\tdegree\treciprocal_checks\tidentity_checks\trow_checks\tdirect_checks')
    for width in range(1, args.max_width + 1):
        verify(width)


if __name__ == '__main__':
    main()
