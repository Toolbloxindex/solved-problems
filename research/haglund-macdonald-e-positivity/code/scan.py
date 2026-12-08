#!/usr/bin/env python3
"""Exact elementary coefficients from HHL counts and the exterior-power plethysm."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import json
from math import factorial, prod
from pathlib import Path
import subprocess
import time


def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for part in range(min(n, n if cap is None else cap), 0, -1):
        for tail in partitions(n - part, part):
            yield (part, *tail)


def conjugate(shape):
    return tuple(sum(part >= i for part in shape) for i in range(1, shape[0] + 1))


def add(target, source, scale=1, shift=0):
    for degree, coefficient in source.items():
        exponent = degree + shift
        total = target.get(exponent, 0) + scale * coefficient
        if total:
            target[exponent] = total
        else:
            target.pop(exponent, None)


def multiply(left, right):
    result = {}
    for degree, coefficient in left.items():
        add(result, right, coefficient, degree)
    return result


def divide_q_minus_one(poly, times):
    for _ in range(times):
        if not poly:
            return {}
        top = max(poly)
        running = 0
        quotient = {}
        for i in range(top + 1):
            running -= poly.get(i, 0)
            if running:
                quotient[i] = running
        if running:
            raise ArithmeticError('numerator has a nonzero remainder at q=1')
        poly = quotient
    return poly


@cache
def matrix_column(top):
    """Monomial coefficients of e_(top'), via the 0/1 matrix row recurrence."""
    rows = conjugate(top)

    @cache
    def fill(row, remaining):
        if row == len(rows):
            return int(not any(remaining))
        if sum(power > 0 for power in remaining) < rows[row]:
            return 0
        total = 0
        for selected in combinations((i for i, p in enumerate(remaining) if p), rows[row]):
            indexes = set(selected)
            # Equal residuals have the same continuation count, but these
            # choices still count with their labeled-column multiplicities.
            next_row = tuple(sorted((p - (i in indexes) for i, p in enumerate(remaining)),
                                    reverse=True))
            total += fill(row + 1, next_row)
        return total

    result = {}
    for power in partitions(sum(top)):
        if power >= top:
            continue
        count = fill(0, power)
        if count:
            result[power] = count
    assert fill(0, top) == 1
    return result


def monomial_to_elementary(coefficients):
    residual = {power: poly.copy() for power, poly in coefficients.items()}
    result = {}
    for power in sorted(coefficients, reverse=True):
        poly = residual[power]
        if poly:
            result[conjugate(power)] = poly
            for lower, count in matrix_column(power).items():
                add(residual[lower], poly, -count)
    return result


def plethysm(n, k, elementary):
    # e_r[(q^k-1)X] = sum_i q^(ki) e_i (-1)^(r-i) h_(r-i).
    # The coefficient of e_beta in h_d is (-1)^(d-len(beta)) times
    # the number of ordered compositions with sorted tuple beta.
    @cache
    def generator(r):
        result = defaultdict(dict)
        for i in range(r + 1):
            for beta in partitions(r - i):
                composition_count = factorial(len(beta)) // prod(
                    factorial(v) for v in Counter(beta).values()
                )
                shape = tuple(sorted((*((i,) if i else ()), *beta), reverse=True))
                add(result[shape], {k * i: (-1) ** len(beta) * composition_count})
        return result

    numerator = defaultdict(dict)
    for shape, poly in elementary.items():
        term = {(): poly}
        for part in shape:
            product = defaultdict(dict)
            for left, lhs in term.items():
                for right, rhs in generator(part).items():
                    result_shape = tuple(sorted(left + right, reverse=True))
                    add(product[result_shape], multiply(lhs, rhs))
            term = {shape: value for shape, value in product.items() if value}
        for result_shape, result_poly in term.items():
            add(numerator[result_shape], result_poly)
    return {shape: divide_q_minus_one(poly, n) for shape, poly in numerator.items() if poly}


def hhl(executable, shape):
    output = subprocess.check_output([executable, *map(str, shape)], text=True)
    counts = {}
    for line in output.splitlines():
        weight, *terms = line.split()
        counts[tuple(map(int, weight.split(',')))] = [tuple(map(int, term.split(','))) for term in terms]
    assert tuple(counts) == tuple(partitions(sum(shape)))
    assert sum(count for _, _, count in counts[(1,) * sum(shape)]) == factorial(sum(shape))
    return counts


def specialize(counts, n, k):
    monomial = {}
    for power, terms in counts.items():
        poly = {}
        for inv, maj, count in terms:
            add(poly, {inv + k * maj: count})
        monomial[power] = poly
    return plethysm(n, k, monomial_to_elementary(monomial))


def q_integer(n):
    assert n >= 0
    return dict.fromkeys(range(n), 1)


def q_product(factors, shift=0):
    result = {shift: 1}
    for factor in factors:
        result = multiply(result, q_integer(factor))
    return result


def single_part_formula(shape, k):
    return q_product([k * sum(shape)] + [col + k * row
                     for row, width in enumerate(shape) for col in range(width) if row or col])


def check_specialization(shape, k, result):
    n = sum(shape)
    assert result[(n,)] == single_part_formula(shape, k), (shape, k, 'Theorem 6.1')
    bottom = {0: 1}
    for row, width in enumerate(shape):
        for col in range(width):
            arm = width - col - 1
            leg = sum(w > col for w in shape[row + 1:])
            difference = k * (leg + 1) - arm
            factor = {degree + min(arm, k * (leg + 1)): 1 if difference > 0 else -1
                      for degree in range(abs(difference))}
            bottom = multiply(bottom, factor)
    top = conjugate(shape)
    assert result.get(top, {}) == bottom, (shape, k, 'leading monomial')
    for power in result:
        assert all(sum(power[:i]) >= sum(top[:i]) for i in range(1, len(top) + 1)), (
            shape, k, 'dominance support', power)


def two_column_formula(shape, k):
    n = sum(shape)
    ell = shape.count(2)
    result = {}
    for j in range(ell + 1):
        if j == ell:
            factors = ([k * i for i in range(1, n - 2 * ell + 1)]
                       + [k * i for i in range(1, ell + 1)]
                       + [k * i - 1 for i in range(n - 2 * ell + 1, n - ell + 1)])
        else:
            factors = ([k * (n - 2 * j)] + [k * i + 1 for i in range(ell - j)]
                       + [k * i for i in range(1, n - ell - j)]
                       + [k * i for i in range(ell - j + 1, ell + 1)]
                       + [k * i - 1 for i in range(n - ell - j + 1, n - ell + 1)])
        value = q_product(factors, j)
        if value:
            result[(n - j, j) if j else (n,)] = value
    return result


def scan_cases():
    shapes = {shape for n in range(1, 9) for shape in partitions(n) if len(shape) > 1 and shape[1] > 1}
    shapes.update({(6, 3), (5, 4), (5, 2, 2), (4, 3, 2), (3, 3, 3), (3, 2, 2, 2),
                   (7, 3), (6, 4), (5, 5), (5, 3, 2), (4, 4, 2), (4, 3, 3), (3, 3, 2, 2)})
    return sorted(shapes, key=lambda mu: (sum(mu), mu))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exe', default='./code/hhl_counts')
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--shape', action='append', nargs='+', type=int)
    parser.add_argument('--k', nargs='+', type=int, default=[1, 2, 3])
    args = parser.parse_args()
    if min(args.k) < 1:
        parser.error('k must be positive')
    shapes = [tuple(shape) for shape in args.shape] if args.shape else scan_cases()
    with args.out.open('w') as destination:
        for shape in shapes:
            start = time.perf_counter()
            counts = hhl(args.exe, shape)
            counted = time.perf_counter()
            for k in args.k:
                result = specialize(counts, sum(shape), k)
                check_specialization(shape, k, result)
                if shape[0] <= 2:
                    assert result == two_column_formula(shape, k), (shape, k, 'Corollary 5.3')
                ordered = [[power, sorted(poly.items())] for power, poly in sorted(result.items(), reverse=True)]
                destination.write(json.dumps({'shape': shape, 'k': k, 'coefficients': ordered},
                                             separators=(',', ':')) + '\n')
                destination.flush()
            print(f'n={sum(shape):2} shape={shape!s:18} HHL={counted-start:.5f}s '
                  f'total={time.perf_counter()-start:.5f}s', flush=True)


if __name__ == '__main__':
    main()
