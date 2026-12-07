"""Deterministic matrix fixtures for the split-family probe."""

import argparse
import itertools


def identity(dimension):
    return [[int(i == j) for j in range(dimension)] for i in range(dimension)]


def diagonal(entries):
    matrix = identity(len(entries))
    for i, entry in enumerate(entries):
        matrix[i][i] = entry
    return matrix


def cycle(dimension):
    return [[int(j == (i + 1) % dimension) for j in range(dimension)]
            for i in range(dimension)]


def jordan(dimension):
    matrix = identity(dimension)
    for i in range(dimension - 1):
        matrix[i][i + 1] = 1
    return matrix


def fixtures(extended=False):
    # Row actions. Quotient generators have common order m and T permutes them.
    # A fixture consists of name, n, p, m, action matrices, T, permutation, mode.
    yield ['c2-dihedral', 2, 2, 2, [jordan(2)], identity(2), [1], 2]
    yield ['c2-inner', 2, 2, 2, [jordan(2)], jordan(2), [1], 2]
    yield ['c3-A4', 3, 2, 3, [[[0, 1], [1, 1]]], identity(2), [1], 2]
    yield ['c3-A4-inner', 3, 2, 3, [[[0, 1], [1, 1]]], [[0, 1], [1, 1]], [1], 2]
    yield ['c3-modular', 3, 3, 3, [jordan(3)], identity(3), [1], 2]
    for n, prime, root in [(5, 11, 3), (6, 7, 3)]:
        yield [f'frobenius-{n}', n, prime, n, [[[root]]], [[1]], [1], 2]
        yield [f'twisted-trivial-quotient-{n}', n, prime, n, [[[root]]],
               [[pow(root, 2, prime)]], [1], 2]
        yield [f'non-full-quotient-{n}', n, prime, 2 * n, [[[1]]], [[1]], [1], 2]
    for n, prime, size in [(5, 5, 5), (6, 2, 2), (6, 3, 3)]:
        for dimension in range(1, size + 1):
            yield [f'jordan-{n}-{prime}-{dimension}', n, prime, size,
                   [jordan(dimension)], identity(dimension), [1], 2]
    for n, prime, root, orbit in [(5, 2, 1, 5), (5, 11, 3, 5),
                                   (6, 2, 1, 3), (6, 7, 3, 2)]:
        action = [diagonal([root if i == j else 1 for i in range(orbit)])
                  for j in range(orbit)]
        # If T sends input row basis i to i+1, the conjugation T^-1 D T
        # sends the nontrivial diagonal entry at i to i+1.
        permutation = list(range(2, orbit + 1)) + [1]
        order = prime ** orbit * n ** orbit
        yield [f'twisted-cycle-{n}-{prime}', n, prime, n, action,
               cycle(orbit), permutation, 2 if order <= 100_000 else 0]
    for n, prime, root in [(5, 11, 3), (6, 7, 3)]:
        for dimension in range(1, 8 if extended else 6):
            action = [diagonal([root if j <= i else 1 for j in range(dimension)])
                      for i in range(dimension)]
            yield [f'rank-growth-{n}-{dimension}', n, prime, n, action,
                   identity(dimension), list(range(1, dimension + 1)),
                   2 if (prime * n) ** dimension <= 100_000 else 0]
        for dimension in range(1, 10):
            action = [diagonal([root] + [1] * (dimension - 1))]
            # Pad with an n-splitting summand so density stays fixed.
            twist = diagonal([1] + [root] * (dimension - 1))
            yield [f'vector-growth-{n}-{dimension}', n, prime, n, action, twist,
                   [1], 2 if dimension <= 4 else 0]
    # Vary commuting modular actions. Every tuple in each stated grid is tested.
    for n, prime, dimension in [(5, 5, 5), (6, 2, 2), (6, 3, 3)]:
        for first, second, twist in itertools.product(range(prime), repeat=3):
            yield [f'modular-grid-{n}-{prime}-{first}-{second}-{twist}',
                   n, prime, prime, [jordan(dimension)] * 2, jordan(dimension),
                   [1, 2], 0, [first, second, twist]]


def gap_literal(obj):
    if isinstance(obj, list):
        return '[' + ','.join(map(gap_literal, obj)) + ']'
    if isinstance(obj, str):
        return '"' + obj + '"'
    return str(obj)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true')
    args = parser.parse_args()
    print('fixtures := ' + gap_literal(list(fixtures(args.extended))).replace('],["', '],\n["') + ';;')
