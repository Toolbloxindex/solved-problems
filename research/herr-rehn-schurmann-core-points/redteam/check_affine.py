#!/usr/bin/env python3
"""Enumerate lattice residues for small orbit simplices using exact arithmetic."""

from collections import deque
from fractions import Fraction
from itertools import product
from math import lcm


def inverse_and_determinant(matrix):
    n = len(matrix)
    rows = [
        list(map(Fraction, row)) + [Fraction(j == i) for j in range(n)]
        for i, row in enumerate(matrix)
    ]
    determinant = Fraction(1)
    for i in range(n):
        pivot = next(j for j in range(i, n) if rows[j][i])
        if pivot != i:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            determinant = -determinant
        scale = rows[i][i]
        determinant *= scale
        rows[i] = [entry / scale for entry in rows[i]]
        for j in range(n):
            if j != i:
                scale = rows[j][i]
                rows[j] = [a - scale * b for a, b in zip(rows[j], rows[i])]
    return [row[n:] for row in rows], determinant


def simplex_lattice_points(matrix):
    n = len(matrix)
    assert all(sum(column) == 1 for column in zip(*matrix))
    inverse, determinant = inverse_and_determinant(matrix)
    denominator = lcm(*(value.denominator for row in inverse for value in row))
    generators = {
        tuple(int(value * denominator) % denominator for value in column)
        for column in zip(*inverse)
    }
    zero = (0,) * n
    generators.discard(zero)
    seen = {zero}
    pending = deque([zero])
    extra = 0
    while pending:
        residue = pending.popleft()
        if sum(residue) == denominator:
            extra += 1
        for generator in generators:
            candidate = tuple((a + b) % denominator for a, b in zip(residue, generator))
            if candidate not in seen:
                seen.add(candidate)
                pending.append(candidate)
    assert len(seen) == abs(determinant)
    return len(seen), n, extra


def verify_affine_action(matrix, points):
    index = {x: i for i, x in enumerate(points)}
    maps = (
        lambda a, b: ((a + 1) % 3, b),
        lambda a, b: (a, (b + 1) % 3),
        lambda a, b: ((-a) % 3, b),
        lambda a, b: (b, a),
    )
    for action in maps:
        perm = [index[action(*point)] for point in points]
        assert all(
            matrix[perm[i]][perm[j]] == entry
            for i, row in enumerate(matrix)
            for j, entry in enumerate(row)
        )


def main():
    points = tuple(product(range(3), repeat=2))
    # The kernel for the two axial marginals is the tensor product of the
    # centered spaces in each coordinate. Use that product to build the ray.
    for m in (0, 1, 2):
        matrix = [
            [int(x == y) + m * (3 * (x[0] == y[0]) - 1) * (3 * (x[1] == y[1]) - 1)
             for y in points]
            for x in points
        ]
        verify_affine_action(matrix, points)
        result = simplex_lattice_points(matrix)
        assert result == ((1 + 9 * m) ** 4, 9, 0)
        print(f"F3^2 signed swaps, m={m}: residues={result[0]}, vertices={result[1]}, extra={result[2]}")

    # With repeated incidence columns the same projector lift can leave extra
    # lattice points. The partition into two coordinate pairs gives this matrix.
    repeated_columns = [[2, -1, 0, 0], [-1, 2, 0, 0], [0, 0, 2, -1], [0, 0, -1, 2]]
    control = simplex_lattice_points(repeated_columns)
    assert control == (9, 4, 4)
    print(f"Repeated columns: residues={control[0]}, vertices={control[1]}, extra={control[2]}")


if __name__ == "__main__":
    main()
