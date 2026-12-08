"""Independent exact low-degree check and two integer evaluations of every record."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations, product, zip_longest
import gzip
import json
from math import comb, factorial, prod
from pathlib import Path


@cache
def partitions(n):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(1, n + 1) for p in partitions(n - a)
                 if not p or a >= p[0])


def sign(permutation):
    return (-1) ** sum(a > b for index, a in enumerate(permutation)
                       for b in permutation[index + 1:])


@cache
def brute(shape, n):
    cells = [(r, c) for r in reversed(range(len(shape))) for c in range(shape[r])]
    attacks = [(a, b) for i, a in enumerate(cells) for b in cells[i + 1:]
               if a[0] == b[0] or (a[0] == b[0] + 1 and a[1] > b[1])]
    table = defaultdict(Counter)
    for letters in product(range(n), repeat=len(cells)):
        entry = dict(zip(cells, letters))
        descents = [(r, c) for r, c in cells if r and entry[r, c] > entry[r - 1, c]]
        inv = sum(entry[a] > entry[b] for a, b in attacks)
        inv -= sum(shape[r] - c - 1 for r, c in descents)
        maj = sum(sum(width > c for width in shape[r:]) for r, c in descents)
        counts = Counter(letters)
        table[tuple(counts[i] for i in range(n))][inv, maj] += 1
    return table


def row_sum(*shapes):
    return tuple(sum(parts) for parts in zip_longest(*shapes, fillvalue=0))


def moments(shapes):
    if len(shapes) == 2:
        return [(1, (row_sum(*shapes),)), (-1, shapes)]
    a, b, c = shapes
    return [(1, (row_sum(a, b, c),)), (-1, (row_sum(a, b), c)),
            (-1, (row_sum(a, c), b)), (-1, (row_sum(b, c), a)), (2, shapes)]


def monomial_product(shapes, exponents, n):
    if len(shapes) == 1:
        return brute(shapes[0], n).get(exponents, {})
    result = Counter()
    for left, a_poly in brute(shapes[0], n).items():
        rest = tuple(y - x for x, y in zip(left, exponents))
        if min(rest) < 0:
            continue
        for (i, j), a in a_poly.items():
            for (k, l), b in monomial_product(shapes[1:], rest, n).items():
                result[i + k, j + l] += a * b
    return result


def check_small(inputs, schurs, n):
    delta = tuple(reversed(range(n)))
    proposed = dict(schurs)
    for shape in partitions(n):
        shifted = tuple(x + y for x, y in zip(shape + (0,) * n, delta))
        coefficient = Counter()
        for p in permutations(range(n)):
            exponent = tuple(shifted[i] - delta[p[i]] for i in range(n))
            if min(exponent) < 0:
                continue
            for scale, factors in moments(inputs):
                for key, value in monomial_product(factors, exponent, n).items():
                    coefficient[key] += scale * sign(p) * value
        expected = Counter()
        order = len(inputs) - 1
        for q, t, value in proposed.get(shape, ()):
            for k in range(order + 1):
                expected[q + k, t] += value * comb(order, k) * (-1) ** (order - k)
        assert +coefficient == +expected and -coefficient == -expected, (inputs, shape)


@cache
def evaluate_monomial(weight, alphabet):
    if not weight:
        return 1
    if len(weight) > len(alphabet):
        return 0
    *rest, x = alphabet
    result = evaluate_monomial(weight, tuple(rest))
    for exponent in set(weight):
        index = weight.index(exponent)
        tail = weight[:index] + weight[index + 1:]
        result += x ** exponent * evaluate_monomial(tail, tuple(rest))
    return result


def determinant(matrix):
    """Fraction-free elimination on the bialternants with nonzero leading pivots."""
    previous = 1
    for k in range(len(matrix) - 1):
        pivot = matrix[k][k]
        assert pivot
        for i in range(k + 1, len(matrix)):
            for j in range(k + 1, len(matrix)):
                top = pivot * matrix[i][j] - matrix[i][k] * matrix[k][j]
                matrix[i][j], remainder = divmod(top, previous)
                assert not remainder
        previous = pivot
    return matrix[-1][-1]


@cache
def evaluate_schur(shape, alphabet):
    n = len(alphabet)
    exponents = [a + n - i - 1 for i, a in enumerate(shape + (0,) * (n - len(shape)))]
    numerator = determinant([[x ** a for a in exponents] for x in alphabet])
    denominator = prod(x - y for i, x in enumerate(alphabet) for y in alphabet[i + 1:])
    result, remainder = divmod(numerator, denominator)
    assert not remainder
    return result


def hhl_specializations(directory, size, cases):
    values = [Counter() for _ in cases]
    for n in range(1, size + 1):
        with (directory / f'.hhl-{n}.tsv').open() as stream:
            for line in stream:
                shape, weight, inv, maj, count = line.split()
                shape = tuple(map(int, shape.split(',')))
                weight = tuple(map(int, weight.split(',')))
                for output, (q, t, alphabet) in zip(values, cases):
                    output[shape] += int(count) * q ** int(inv) * t ** int(maj) * evaluate_monomial(weight, alphabet)
    return values


@cache
def specht_dimension(shape):
    hooks = (shape[r] - c + sum(width > c for width in shape[r + 1:])
             for r in range(len(shape)) for c in range(shape[r]))
    return factorial(sum(shape)) // prod(hooks)


def check_pair_dimension(inputs, schurs, n):
    a, b = inputs
    cross = sum(x * y for x, y in zip(a, b))
    dimension = sum(specht_dimension(shape) * sum(value for _, _, value in terms)
                    for shape, terms in schurs)
    assert 2 * dimension == factorial(n) * cross, inputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table_directory', type=Path)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--max-size', type=int, default=10)
    parser.add_argument('--max-order', type=int, default=3)
    args = parser.parse_args()
    cases = [(2, 3, tuple(range(1, args.max_size + 1))),
             (3, 0, tuple(range(2, args.max_size + 2)))]
    hhl_values = hhl_specializations(args.table_directory, args.max_size, cases)
    certificate_inputs = set()
    small = 0
    with gzip.open(args.certificate, 'rt') as stream:
        for line in stream:
            inputs, schurs = json.loads(line)
            inputs = tuple(map(tuple, inputs))
            n = sum(map(sum, inputs))
            canonical = tuple(sorted(inputs))
            assert canonical not in certificate_inputs
            certificate_inputs.add(canonical)
            schurs = [(tuple(shape), poly) for shape, poly in schurs]
            assert len(dict(schurs)) == len(schurs)
            for shape, terms in schurs:
                assert shape in partitions(n) and terms
                assert len({(i, j) for i, j, _ in terms}) == len(terms)
                assert all(i >= 0 and 0 <= j <= sum(k * part for k, part in enumerate(row_sum(*inputs)))
                           and value > 0 for i, j, value in terms)
            if len(inputs) == 2:
                check_pair_dimension(inputs, schurs, n)
            if n <= 5:
                check_small(inputs, schurs, n)
                small += 1
            for values, (q, t, alphabet) in zip(hhl_values, cases):
                computed = sum(evaluate_schur(shape, alphabet) *
                               sum(value * q ** i * t ** j for i, j, value in terms)
                               for shape, terms in schurs)
                numerator = sum(scale * prod(values[factor] for factor in factors)
                                for scale, factors in moments(inputs))
                assert computed * (q - 1) ** (len(inputs) - 1) == numerator, (inputs, q, t)
    available = sorted(shape for n in range(1, args.max_size) for shape in partitions(n))
    expected = {inputs for r in range(2, args.max_order + 1)
                for inputs in combinations_with_replacement(available, r)
                if sum(map(sum, inputs)) <= args.max_size}
    assert certificate_inputs == expected
    print(f'{len(expected)} unique inputs checked for completeness, sign, t-degree bound and two exact evaluations')
    print(f'{small} inputs independently checked coefficient by coefficient by brute fillings and alternants')
    print(f'{sum(len(inputs) == 2 for inputs in expected)} pair dimensions checked against the HHL mean-inversion identity')


if __name__ == '__main__':
    main()
