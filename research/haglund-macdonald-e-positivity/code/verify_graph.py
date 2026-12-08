#!/usr/bin/env python3
"""Replay e-expansions using graph colorings and an independent monomial check."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations
import json
from math import factorial
from pathlib import Path


def polynomial_product(a, b):
    result = Counter()
    for i, x in a.items():
        for j, y in b.items():
            result[i + j] += x * y
    return {i: x for i, x in result.items() if x}


def q_integer(m):
    if m >= 0:
        return dict.fromkeys(range(m), 1)
    return dict.fromkeys(range(m, 0), -1)


def compositions_in_order(n, largest):
    if n == 0:
        yield ()
    else:
        for first in range(min(n, largest), 0, -1):
            for rest in compositions_in_order(n - first, first):
                yield (first,) + rest


def subsets_of_size(mask, count):
    for group in combinations((1 << j for j in range(mask.bit_length()) if mask & (1 << j)), count):
        yield sum(group)


def color_dp(n, cross_edges, groups, within):
    """Assign one class of equal variable colors at a time in increasing order."""
    @cache
    def cross(old, new):
        return sum(weight for i, j, weight in cross_edges if old & (1 << i) and new & (1 << j))

    @cache
    def evaluate(old, remaining):
        if not remaining:
            return {0: 1}
        result = Counter()
        for group in subsets_of_size(((1 << n) - 1) ^ old, remaining[0]):
            internal = within(group)
            if internal:
                exponent = cross(old, group)
                later = evaluate(old | group, remaining[1:])
                for degree, coefficient in polynomial_product(internal, later).items():
                    result[degree + exponent] += coefficient
        return {i: x for i, x in result.items() if x}

    return evaluate(0, groups)


@cache
def rectangle_coefficients(r, s, k):
    """Use X_G[(1+q+...+q^(k-1))X;q] for h=((s+k)^s,(r+s)^r)."""
    assert 1 <= k <= r
    n = r + s
    edges = tuple((i, j, 1) for i in range(n)
                  for j in range(i + 1, (s + k) if i < s else n))

    @cache
    def palette(available, lowest):
        # Vertices of one variable color use disjoint secondary colors on
        # edges. Sending a set to the current secondary color gives exactly
        # its contribution to the ascent statistic and palette monomial.
        if not available:
            return {0: 1}
        if lowest == k:
            return {}
        result = Counter()
        part = available
        while True:
            if not any(part & (1 << i) and part & (1 << j) for i, j, _ in edges):
                later = available ^ part
                shift = lowest * part.bit_count()
                shift += sum(bool(part & (1 << i) and later & (1 << j)) for i, j, _ in edges)
                for degree, coefficient in palette(later, lowest + 1).items():
                    result[degree + shift] += coefficient
            if not part:
                break
            part = (part - 1) & available
        return dict(result)

    return {weight: color_dp(n, edges, weight, lambda subset: palette(subset, 0))
            for weight in compositions_in_order(n, n)}


def haglund_wilson_coefficients(shape, k):
    """Specialize Theorem 3.1.1 and factor the choices of vertical edges."""
    n = sum(shape)
    widths = [sum(w > col for w in shape) for col in range(max(shape))]
    cells = [(row, col) for row in reversed(range(len(widths))) for col in range(widths[row])]
    attacking = []
    vertical = []
    for i, (row, col) in enumerate(cells):
        for j in range(i + 1, n):
            other_row, other_col = cells[j]
            if other_row == row or (other_row == row - 1 and other_col < col):
                attacking.append((i, j, k))
            if other_row == row - 1 and other_col == col:
                d = 1 + sum(w > col for w in widths[row + 1:]) - k * (widths[row] - 1 - col)
                vertical.append((i, j, d))
    base = {0: 1}
    for _ in range(widths[0]):
        base = polynomial_product(base, q_integer(k))

    @cache
    def within(group):
        if any(group & (1 << i) and group & (1 << j) for i, j, _ in attacking):
            return {}
        result = {0: 1}
        for i, j, d in vertical:
            if group & (1 << i):
                if group & (1 << j):
                    factor = {degree + d: c for degree, c in q_integer(k - d).items()}
                else:
                    factor = q_integer(k)
                result = polynomial_product(result, factor)
        return result

    edges = tuple(attacking + vertical)
    return {weight: polynomial_product(base, color_dp(n, edges, weight, within))
            for weight in compositions_in_order(n, n)}


@cache
def elemental_count(parts, powers):
    """Expand e_parts by selecting distinct labeled variables in each factor."""
    if not parts:
        return int(not any(powers))
    total = 0
    for selected in combinations((i for i, power in enumerate(powers) if power), parts[0]):
        residual = list(powers)
        for i in selected:
            residual[i] -= 1
        total += elemental_count(parts[1:], tuple(residual))
    return total


def verify(row, coefficients):
    basis = [(tuple(part), dict(poly)) for part, poly in row['coefficients']]
    for weight, expected in coefficients.items():
        actual = Counter()
        for part, poly in basis:
            count = elemental_count(part, weight)
            for degree, value in poly.items():
                actual[degree] += count * value
        assert {i: x for i, x in actual.items() if x} == expected, (row['shape'], row['k'], weight)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths', nargs='+', type=Path)
    parser.add_argument('--method', choices=['rectangle', 'haglund-wilson'], required=True)
    parser.add_argument('--max-size', type=int, default=10)
    args = parser.parse_args()
    checked = 0
    for path in args.paths:
        with path.open() as file:
            for line in file:
                row = json.loads(line)
                shape, k = tuple(row['shape']), row['k']
                if sum(shape) > args.max_size:
                    continue
                if args.method == 'rectangle':
                    if len(shape) != 2 or k > shape[0]:
                        continue
                    expected = rectangle_coefficients(*shape, k)
                else:
                    expected = haglund_wilson_coefficients(shape, k)
                n = sum(shape)
                if args.method == 'rectangle':
                    # At q=1 the squarefree coefficient also counts colorings
                    # by n distinct variable colors and k choices per vertex.
                    assert sum(expected[(1,) * n].values()) == factorial(n) * k ** n
                verify(row, expected)
                print(f'{args.method} matched shape={shape}, k={k}', flush=True)
                checked += 1
    assert checked
    print(f'{checked} complete expansions matched')


if __name__ == '__main__':
    main()
