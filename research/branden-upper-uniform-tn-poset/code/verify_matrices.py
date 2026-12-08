#!/usr/bin/env python3
"""Replay the saved minor signs and resolvability without importing probe.py."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path


@cache
def determinant(matrix):
    if not matrix:
        return 1
    total = 0
    for j, entry in enumerate(matrix[0]):
        if entry:
            submatrix = tuple(row[:j] + row[j + 1:] for row in matrix[1:])
            total += (-1)**j * entry * determinant(submatrix)
    return total


def check_minors(record):
    matrix = record['rank_transition']
    certificate = record['minors']
    assert certificate['first_negative'] is None
    for size in range(1, len(matrix) + 1):
        indices = list(combinations(range(len(matrix)), size))
        signs = Counter()
        for rows, columns in product(indices, repeat=2):
            minor = tuple(tuple(matrix[i][j] for j in columns) for i in rows)
            value = determinant(minor)
            assert value >= 0
            signs['positive' if value else 'zero'] += 1
        assert dict(signs) == certificate['counts_by_order'][str(size)]


def resolve(matrix):
    """Recover all weights when the leading coefficient divisions are unique."""
    previous = [[Fraction(x) for x in matrix[0]]]
    weights = []
    for n, row in enumerate(matrix[1:]):
        current = [[Fraction(x) for x in row]]
        step_weights = []
        for k, old_polynomial in enumerate(previous):
            coefficient = old_polynomial[k]
            assert coefficient > 0
            weight = current[-1][k] / coefficient
            assert weight >= 0
            new_polynomial = [x - weight * y for x, y in zip(current[-1], old_polynomial, strict=True)]
            assert not any(new_polynomial[:k + 1])
            current.append(new_polynomial)
            step_weights.append(str(weight))
        assert current[-1] == [int(i == n + 1) for i in range(len(row))]
        previous = current
        weights.append(step_weights)
    return weights


def main():
    source = Path('data')
    output = {}
    assert determinant(((1, 2), (1, 1))) == -1
    for name in ('controls', 'designs', 'affine-spread', 'catalogue-through9'):
        data = json.loads((source / f'{name}.json').read_text())
        if name == 'catalogue-through9':
            cases = {str(record['index']): record for cases in data['cases'].values() for record in cases}
        else:
            cases = {name: data} if name == 'affine-spread' else data
        for label, record in cases.items():
            check_minors(record)
            output[f'{name}/{label}'] = resolve(record['rank_transition'])
            if name == 'controls':
                order = int(label)
                assert output[f'{name}/{label}'] == [[str(1 + order * k) for k in range(n + 1)] for n in range(4)]
                proper = record['p4_constant_first'][1:]
                values = [sum(c * x**i for i, c in enumerate(proper))
                          for x in map(Fraction, ('-1', '-1/2', '-1/10', '0'))]
                assert [v > 0 for v in values] == [False, True, False, True] and all(values)
        determinant.cache_clear()
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
