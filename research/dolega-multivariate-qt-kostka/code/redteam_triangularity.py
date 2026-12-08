"""Check the certificate from modified Macdonald triangularity, without tableaux.

Haglund, Haiman and Loehr, arXiv:math/0409538v1, equation (4).
Work in the power-sum basis over a prime field. Full rank at each
specialization makes its normalized triangularity solution unique.
"""

import gzip
import json
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial, prod
from pathlib import Path


PRIME = 1_000_000_007


@cache
def partitions(size, ceiling=None):
    if size == 0:
        return ((),)
    return tuple((first,) + rest
                 for first in range(min(size, ceiling or size), 0, -1)
                 for rest in partitions(size - first, first))


@cache
def z_value(shape):
    return prod(part**count * factorial(count)
                for part, count in Counter(shape).items())


def add_scaled(target, source, scale):
    for shape, value in source.items():
        target[shape] = (target.get(shape, 0) + scale * value) % PRIME


def multiply(left, right):
    result = {}
    for a, va in left.items():
        for b, vb in right.items():
            key = tuple(sorted(a + b, reverse=True))
            result[key] = (result.get(key, 0) + va * vb) % PRIME
    return result


@cache
def complete(size):
    return {shape: pow(z_value(shape), -1, PRIME) for shape in partitions(size)}


@cache
def schur(shape):
    @cache
    def determinant(columns):
        if not columns:
            return {(): 1}
        row = len(shape) - len(columns)
        result = {}
        for position, column in enumerate(columns):
            degree = shape[row] - row + column
            if degree >= 0:
                minor = determinant(columns[:position] + columns[position + 1:])
                add_scaled(result, multiply(complete(degree), minor), (-1)**position)
        return result

    return determinant(tuple(range(len(shape))))


def dominates(left, right):
    return all(sum(left[:i]) >= sum(right[:i]) for i in range(1, len(right) + 1))


def conjugate(shape):
    return tuple(sum(row >= col for row in shape) for col in range(1, shape[0] + 1))


def solve(rows, width):
    rows = [row[:] for row in rows]
    for column in range(width):
        pivot = next((i for i in range(column, len(rows)) if rows[i][column]), None)
        if pivot is None:
            raise ValueError(f"rank deficient in column {column}: this specialization is unusable")
        rows[column], rows[pivot] = rows[pivot], rows[column]
        scale = pow(rows[column][column], -1, PRIME)
        rows[column] = [value * scale % PRIME for value in rows[column]]
        for i, row in enumerate(rows):
            if i != column and row[column]:
                factor = row[column]
                for j in range(column, width + 1):
                    row[j] = (row[j] - factor * rows[column][j]) % PRIME
    if any(any(row) for row in rows[width:]):
        raise ValueError("inconsistent triangularity equations")
    return [row[-1] for row in rows[:width]]


def modified_macdonald(limit, q, t):
    result = {(): {(): 1}}
    for size in range(1, limit + 1):
        shapes = partitions(size)
        weights = [[prod(1 - pow(value, part, PRIME) for part in shape) % PRIME
                    for shape in shapes] for value in (q, t)]
        inner = {shape: [z_value(rho) * schur(shape).get(rho, 0) % PRIME
                         for rho in shapes] for shape in shapes}
        constraints = [{shape: [x * y % PRIME for x, y in zip(inner[shape], weight)] + [0]
                        for shape in shapes} for weight in weights]
        for shape in shapes:
            rows = [inner[(size,)] + [1]]
            for bound, constraint in zip((shape, conjugate(shape)), constraints):
                rows.extend(constraint[mu] for mu in shapes if not dominates(mu, bound))
            result[shape] = dict(zip(shapes, solve(rows, len(shapes))))
    return result


def row_sum(shapes):
    return tuple(sum(shape[i] for shape in shapes if i < len(shape))
                 for i in range(max(map(len, shapes))))


def check(records, q, t):
    macdonald = modified_macdonald(10, q, t)
    assert macdonald[(2,)] == {(2,): (1 - q) * pow(2, -1, PRIME) % PRIME,
                               (1, 1): (1 + q) * pow(2, -1, PRIME) % PRIME}
    assert macdonald[(1, 1)] == {(2,): (1 - t) * pow(2, -1, PRIME) % PRIME,
                                 (1, 1): (1 + t) * pow(2, -1, PRIME) % PRIME}
    counts = Counter()
    for inputs, terms in records:
        shapes = tuple(map(tuple, inputs))
        expected = macdonald[row_sum(shapes)].copy()
        product = {(): 1}
        for shape in shapes:
            product = multiply(product, macdonald[shape])
        if len(shapes) == 2:
            add_scaled(expected, product, -1)
        else:
            assert len(shapes) == 3
            for i, j in combinations(range(3), 2):
                add_scaled(expected, multiply(macdonald[row_sum((shapes[i], shapes[j]))],
                                              macdonald[shapes[3 - i - j]]), -1)
            add_scaled(expected, product, 2)
        actual = {rho: 0 for rho in expected}
        divisor = pow(q - 1, len(shapes) - 1, PRIME)
        for output, polynomial in terms:
            evaluated = sum(value * pow(q, a, PRIME) * pow(t, b, PRIME)
                            for a, b, value in polynomial) % PRIME
            add_scaled(actual, schur(tuple(output)), divisor * evaluated)
        if actual != expected:
            raise AssertionError(f"cumulant mismatch: {shapes=}, {q=}, {t=}")
        counts[len(shapes)] += 1
    assert counts == {2: 478, 3: 512}
    print(f"p={PRIME}, q={q}, t={t}: {counts[2]} pairs and {counts[3]} triples agree")


if __name__ == "__main__":
    certificate = Path(__file__).resolve().parents[1] / "data/cumulants-n10.jsonl.gz"
    with gzip.open(certificate, "rt") as stream:
        records = [json.loads(line) for line in stream]
    for q, t in ((2, 3), (17, 29), (101, 193)):
        check(records, q, t)
