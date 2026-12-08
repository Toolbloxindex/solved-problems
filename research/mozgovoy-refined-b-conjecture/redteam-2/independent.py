"""Independent exact Jack and finite-Lax checks for the singleton theorem."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json
from math import factorial, prod
from pathlib import Path


@cache
def partitions(n, cap=None):
    if n == 0:
        return ((),)
    cap = min(n, cap) if cap is not None else n
    return tuple((part,) + tail for part in range(1, cap + 1)
                 for tail in partitions(n - part, part))


def set_partitions(values):
    if not values:
        yield ()
        return
    head, *tail = values
    for blocks in set_partitions(tail):
        yield ((head, 1),) + blocks
        for i, (total, size) in enumerate(blocks):
            yield blocks[:i] + ((head + total, size + 1),) + blocks[i + 1:]


def z(shape):
    return prod(shape) * prod(factorial(k) for k in Counter(shape).values())


@cache
def monomial(shape):
    """Use set-partition Möbius inversion to enforce distinct variable indices."""
    coefficients = defaultdict(int)
    for blocks in set_partitions(shape):
        key = tuple(sorted((total for total, _ in blocks), reverse=True))
        coefficients[key] += prod((-1)**(size - 1) * factorial(size - 1)
                                  for _, size in blocks)
    divisor = prod(factorial(k) for k in Counter(shape).values())
    return {key: Q(value, divisor) for key, value in coefficients.items() if value}


def dot(left, right, hall):
    return sum(value * right.get(shape, 0) * hall[shape]
               for shape, value in left.items())


@cache
def jacks(n, alpha):
    hall = {shape: z(shape) * alpha**len(shape) for shape in partitions(n)}
    basis = {}
    for shape in sorted(hall):
        row = monomial(shape).copy()
        for vector, norm in basis.values():
            projection = dot(row, vector, hall) / norm
            for key, value in vector.items():
                row[key] = row.get(key, 0) - projection * value
        scale = row[(1,) * n]
        row = {key: value / scale for key, value in row.items() if value}
        norm = dot(row, row, hall)
        assert norm > 0
        basis[shape] = row, norm
    return basis


def multiply(left, right):
    result = defaultdict(Q)
    for a, va in left.items():
        for b, vb in right.items():
            key = tuple(tuple(sorted(i + j, reverse=True)) for i, j in zip(a, b))
            result[key] += va * vb
    return {key: value for key, value in result.items() if value}


def disconnected(n, alpha, scale):
    values = defaultdict(Q)
    for vector, norm in jacks(n, alpha).values():
        for a, b, c in product(vector, repeat=3):
            values[a, b, c] += vector[a] * vector[b] * vector[c] / norm
    return {key: value * scale**(n - sum(map(len, key)))
            for key, value in values.items() if value}


def from_tables(n):
    path = Path(__file__).resolve().parents[1] / 'data' / f'n{n}.jsonl'
    with path.open() as stream:
        next(stream)
        return {(family, tuple(map(tuple, profiles))): coefficients
                for family, profiles, coefficients in map(json.loads, stream)}


def evaluate(coefficients, b, e, weight):
    for i, j, coefficient in coefficients:
        assert i >= 0 and j >= 0 and coefficient > 0 and i + 2 * j == weight
    return sum(coefficient * b**i * e**j for i, j, coefficient in coefficients)


def inspect_localization(alpha, scale, limit):
    b, e = (alpha - 1) * scale, alpha * scale**2
    raw = [{}] + [disconnected(n, alpha, scale) for n in range(1, limit + 1)]
    powers = raw
    connected = [defaultdict(Q) for _ in raw]
    for k in range(1, limit + 1):
        for n in range(k, limit + 1):
            for key, value in powers[n].items():
                connected[n][key] += Q((-1)**(k - 1), k) * value
        next_powers = [{} for _ in raw]
        for n in range(k + 1, limit + 1):
            row = defaultdict(Q)
            for i in range(k, n):
                for key, value in multiply(powers[i], raw[n - i]).items():
                    row[key] += value
            next_powers[n] = {key: value for key, value in row.items() if value}
        powers = next_powers

    marked_count = cup_count = hook_count = 0
    for n in range(1, limit + 1):
        shapes = partitions(n)
        hook = (n - 1, 1) if n >= 2 else None
        table = from_tables(n)
        for a, c in product(shapes, repeat=2):
            for length in range(1, n + 1):
                actual = expected = 0
                for d in shapes:
                    if len(d) == length and 1 in d:
                        weight = n + 2 - len(a) - len(c) - length
                        expected += Q(d.count(1), n) * evaluate(
                            table['h', tuple(sorted((a, c, d)))], b, e, weight)
                        actual += d.count(1) * e * connected[n].get((a, c, d), 0)
                assert actual == expected, (alpha, scale, a, c, length, actual, expected)
                marked_count += 1
            if n >= 2:
                value = e * connected[n].get((a, c, hook), 0)
                if n == 2:
                    assert 2 * value in (0, 1)
                if n >= 3:
                    hook_count += 1
        for a, c, d in product(shapes, repeat=3):
            if hook is None or hook not in (a, c, d) or a > c:
                continue
            weight = n - len(a) - len(c) + len(d)
            value = z(d) * e**len(d) * raw[n].get((a, c, d), 0)
            expected = evaluate(table['cup', (a, c, d)], b, e, weight)
            assert value == expected, (alpha, scale, a, c, d, value, expected)
            cup_count += 1
    print(f'alpha={alpha}, -t2={scale}, b={b}, e={e}: {marked_count} marked '
          f'marginals, {hook_count} fixed-hook pairs (n>=3), {cup_count} cup entries')


def solve(matrix, data):
    rows = [list(row) + list(rhs) for row, rhs in zip(matrix, data)]
    size = len(rows)
    for j in range(size):
        pivot = next(i for i in range(j, size) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [entry / scale for entry in rows[j]]
        for i in range(size):
            if i != j and rows[i][j]:
                scale = rows[i][j]
                rows[i] = [a - scale * b for a, b in zip(rows[i], rows[j])]
    return [row[size:] for row in rows]


def inspect_lax(alpha, u, limit):
    """Invert the positive-index block directly and compare with dJ/dp1."""
    checked = 0
    for n in range(1, limit + 1):
        j_basis = jacks(n, alpha)
        states = [(i, s) for i in range(n) for s in partitions(n - 1 - i)]
        index = {state: i for i, state in enumerate(states)}
        matrix = [[Q(0) for _ in states] for _ in states]
        for j, (i, shape) in enumerate(states):
            matrix[j][j] += u + i * (alpha - 1)
            for s in range(1, i + 1):
                extended = tuple(sorted(shape + (s,), reverse=True))
                matrix[index[i - s, extended]][j] += 1
            for s, m in Counter(shape).items():
                remaining = list(shape)
                remaining.remove(s)
                matrix[index[i + s, tuple(remaining)]][j] += alpha * s * m
        rhs = [[alpha * (i + 1) * (shape.count(i + 1) + 1) *
                vector.get(tuple(sorted(shape + (i + 1,), reverse=True)), 0)
                for vector, _ in j_basis.values()] for i, shape in states]
        result = solve(matrix, rhs)
        for col, (diagram, (vector, _)) in enumerate(j_basis.items()):
            projected = defaultdict(Q)
            for (i, shape), row in zip(states, result):
                key = tuple(sorted(shape + (i + 1,), reverse=True))
                projected[key] += row[col]
            contents = [alpha * j - i for i, length in enumerate(diagram)
                        for j in range(length)]
            at_u = sum(value * u**len(key) for key, value in vector.items())
            assert at_u == prod(u + c for c in contents)
            derivative = alpha * sum(value * key.count(1) * u**(len(key) - 1)
                                     for key, value in vector.items())
            assert derivative == sum(value * u**len(key) for key, value in projected.items())
            for key in partitions(n):
                assert projected[key] * at_u == vector.get(key, 0) * derivative
            checked += 1
    print(f'alpha={alpha}, u={u}: {checked} direct inverse-block checks on Jack eigenvectors')


if __name__ == '__main__':
    for alpha, scale in ((Q(1), Q(3)), (Q(2), Q(2)), (Q(5, 2), Q(3, 2)),
                         (Q(3, 5), Q(4, 3))):
        inspect_localization(alpha, scale, 7)
        for u in (Q(17), Q(-13, 2)):
            inspect_lax(alpha, u, 7)
