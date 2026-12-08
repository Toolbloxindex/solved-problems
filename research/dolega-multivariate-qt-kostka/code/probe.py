"""Exact Schur expansions of modified Macdonald cumulants of orders two and three."""

import argparse
from collections import Counter, defaultdict
from functools import cache
import gzip
from itertools import combinations_with_replacement, product, zip_longest
import json
from math import factorial, prod
from pathlib import Path
from time import perf_counter


@cache
def partitions(size, bound=None):
    if size == 0:
        return ((),)
    if bound is None:
        bound = size
    return tuple((part,) + tail for part in range(min(size, bound), 0, -1)
                 for tail in partitions(size - part, part))


def add(target, source, scalar=1):
    for key, value in source.items():
        target[key] += scalar * value


def compact(counter):
    return {key: value for key, value in counter.items() if value}


def row_sum(*shapes):
    return tuple(map(sum, zip_longest(*shapes, fillvalue=0)))


@cache
def splits(weight, left_degree):
    """Split the exponents of a fixed monomial between two symmetric factors."""
    result = Counter()
    for left in product(*(range(power + 1) for power in weight)):
        if sum(left) == left_degree:
            right = (power - a for power, a in zip(weight, left))
            canonical_left = tuple(sorted(filter(None, left), reverse=True))
            canonical_right = tuple(sorted(filter(None, right), reverse=True))
            result[canonical_left, canonical_right] += 1
    return result


def multiply(left, right, left_degree, right_degree):
    result = {}
    for weight in partitions(left_degree + right_degree):
        coefficient = Counter()
        for (a, b), multiplicity in splits(weight, left_degree).items():
            for (q1, t1), x in left.get(a, {}).items():
                for (q2, t2), y in right.get(b, {}).items():
                    coefficient[q1 + q2, t1 + t2] += multiplicity * x * y
        result[weight] = compact(coefficient)
    return result


@cache
def kostka(shape, weight):
    """Count SSYT by stripping the horizontal strip of their largest letter."""
    if not weight:
        return int(not shape)
    if len(shape) > len(weight):
        return 0
    ranges = [range(b, a + 1) for a, b in zip(shape, shape[1:] + (0,))]
    return sum(kostka(tuple(filter(None, lower)), weight[:-1])
               for lower in product(*ranges) if sum(lower) == sum(weight[:-1]))


def schur(monomial, size):
    result = {}
    for weight in partitions(size):
        poly = Counter(monomial[weight])
        for shape, coefficient in result.items():
            count = kostka(shape, weight)
            if count:
                add(poly, coefficient, -count)
        if poly := compact(poly):
            result[weight] = poly
    return result


def divide_q_minus_one(poly):
    quotient = Counter()
    for t_degree in {t for _, t in poly}:
        running = 0
        for q_degree in range(max(q for q, t in poly if t == t_degree), -1, -1):
            running += poly.get((q_degree, t_degree), 0)
            if q_degree:
                quotient[q_degree - 1, t_degree] = running
        if running:
            raise ArithmeticError(f"nonzero remainder in t-degree {t_degree}: {running}")
    return compact(quotient)


def numerator(inputs, mac, size):
    terms = [(1, mac[row_sum(*inputs)])]
    if len(inputs) == 2:
        a, b = inputs
        terms.append((-1, multiply(mac[a], mac[b], sum(a), sum(b))))
    else:
        a, b, c = inputs
        for left, right, single in ((a, b, c), (a, c, b), (b, c, a)):
            joint = row_sum(left, right)
            terms.append((-1, multiply(mac[joint], mac[single], sum(joint), sum(single))))
        ab = multiply(mac[a], mac[b], sum(a), sum(b))
        terms.append((2, multiply(ab, mac[c], sum(a) + sum(b), sum(c))))
    result = {}
    for weight in partitions(size):
        coefficient = Counter()
        for sign, term in terms:
            add(coefficient, term[weight], sign)
        for _ in range(len(inputs) - 1):
            coefficient = divide_q_minus_one(coefficient)
        result[weight] = coefficient
    return result


def read_hhl(path, size):
    result = defaultdict(lambda: defaultdict(dict))
    with path.open() as stream:
        for line in stream:
            shape, weight, inv, maj, count = line.split()
            shape = tuple(map(int, shape.split(',')))
            weight = tuple(map(int, weight.split(',')))
            key = int(inv), int(maj)
            if key in result[shape][weight]:
                raise ValueError(f"duplicate HHL entry: {line}")
            result[shape][weight][key] = int(count)
    assert set(result) == set(partitions(size))
    for weights in result.values():
        assert set(weights) == set(partitions(size))
        for weight, polynomial in weights.items():
            assert sum(polynomial.values()) == factorial(size) // prod(map(factorial, weight))
    return result


def verify_control(mac):
    control = schur(mac[2, 1], 3)
    expected = {(3,): {(0, 0): 1}, (2, 1): {(1, 0): 1, (0, 1): 1},
                (1, 1, 1): {(1, 1): 1}}
    assert control == expected
    assert sum(kostka(shape, (1, 1, 1)) * sum(poly.values())
               for shape, poly in control.items()) == 6


def encode(expansion):
    return [[shape, [[q, t, value] for (q, t), value in sorted(poly.items())]]
            for shape, poly in expansion.items()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table_directory', type=Path)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--max-size', type=int, default=10, choices=range(3, 13))
    parser.add_argument('--max-order', type=int, default=3, choices=(2, 3))
    args = parser.parse_args()
    shapes, mac = [], {}
    with args.certificate.open('wb') as raw, gzip.GzipFile(
            filename='', mode='wb', fileobj=raw, mtime=0) as certificate:
        for n in range(1, args.max_size + 1):
            start = perf_counter()
            mac.update(read_hhl(args.table_directory / f'.hhl-{n}.tsv', n))
            if n == 3:
                verify_control(mac)
            for order in range(2, min(n, args.max_order) + 1):
                count = nonzero = monomials = negatives = 0
                order_start = perf_counter()
                for inputs in combinations_with_replacement(shapes, order):
                    if sum(map(sum, inputs)) != n:
                        continue
                    expansion = schur(numerator(inputs, mac, n), n)
                    encoded = json.dumps([inputs, encode(expansion)], separators=(',', ':'))
                    certificate.write((encoded + '\n').encode())
                    count += 1
                    nonzero += len(expansion)
                    monomials += sum(map(len, expansion.values()))
                    tuple_negatives = sum(value < 0 for poly in expansion.values()
                                          for value in poly.values())
                    negatives += tuple_negatives
                    if tuple_negatives:
                        print(f'negative coefficient: {inputs}', flush=True)
                print(f'n={n} r={order} tuples={count} nonzero_schur={nonzero} '
                      f'monomials={monomials} negatives={negatives} '
                      f'seconds={perf_counter() - order_start:.4f}', flush=True)
            print(f'n={n} total_seconds={perf_counter() - start:.4f}', flush=True)
            shapes.extend(partitions(n))


if __name__ == '__main__':
    main()
