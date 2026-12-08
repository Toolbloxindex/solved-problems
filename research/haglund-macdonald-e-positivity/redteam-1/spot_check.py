#!/usr/bin/env python3
"""Compare literal HHL superfillings with literal product-alphabet colorings."""

from collections import Counter
from itertools import combinations, product
from math import comb
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def partitions(total, cap):
    if total == 0:
        yield ()
    for first in range(min(total, cap), 0, -1):
        for rest in partitions(total - first, first):
            yield (first, *rest)


def words(weight):
    """List each word with the prescribed color counts once."""
    remaining = list(weight)
    prefix = []

    def fill():
        if len(prefix) == size:
            yield tuple(prefix)
        for color, count in enumerate(remaining):
            if count:
                remaining[color] -= 1
                prefix.append(color)
                yield from fill()
                prefix.pop()
                remaining[color] += 1

    size = sum(weight)
    return fill()


def clean(polynomial):
    return {degree: value for degree, value in polynomial.items() if value}


def above(a, b):
    # Alphabet 1 < bar(1) < 2 < bar(2) < ...; negative ties count.
    return a > b or (a == b and a % 2 == 1)


def hhl_numerator(r, s, k, weight):
    # Read the upper French row first and the lower row second.
    attacks = (list(combinations(range(s), 2))
               + list(combinations(range(s, r + s), 2))
               + [(upper, s + lower) for upper in range(s) for lower in range(upper)])
    numerator = Counter()
    for colors in words(weight):
        for signs in product((0, 1), repeat=r + s):
            letters = tuple(2 * color + sign for color, sign in zip(colors, signs))
            inversions = sum(above(letters[i], letters[j]) for i, j in attacks)
            exponent = inversions + k * (r + s - sum(signs))
            for i in range(s):
                if above(letters[i], letters[s + i]):
                    exponent += k - (s - i - 1)
            assert exponent >= 0
            numerator[exponent] += (-1) ** sum(signs)
    return clean(numerator)


def coloring_sum(r, s, k, weight):
    # Use a literal palette of pairs ordered first by color, then by shade.
    edges = [(i, j) for i, j in combinations(range(r + s), 2)
             if i >= s or j < s + k]
    result = Counter()
    for colors in words(weight):
        for shades in product(range(k), repeat=r + s):
            palette = tuple(zip(colors, shades))
            if all(palette[i] != palette[j] for i, j in edges):
                degree = sum(shades) + sum(palette[i] < palette[j] for i, j in edges)
                result[degree] += 1
    return clean(result)


def elementary_monomial(parts, weight):
    # Expand elementary factors by actually choosing distinct letters.
    choices = (tuple(combinations(range(len(weight)), degree)) for degree in parts)
    target = Counter(dict(enumerate(weight)))
    return sum(Counter(i for selection in term for i in selection) == target
               for term in product(*choices))


def certificate_sum(row, weight):
    result = Counter()
    for parts, polynomial in row['coefficients']:
        multiplier = elementary_monomial(parts, weight)
        for degree, value in polynomial:
            result[degree] += multiplier * value
    return clean(result)


def multiply_denominator(polynomial, n):
    result = Counter()
    for degree, value in polynomial.items():
        for offset in range(n + 1):
            result[degree + offset] += value * comb(n, offset) * (-1) ** (n - offset)
    return clean(result)


def main():
    certificates = {}
    for name in ('scan', 'controls', 'boundary'):
        for line in (ROOT / 'data' / f'{name}.jsonl').read_text().splitlines():
            row = json.loads(line)
            key = (*row['shape'], row['k'])
            assert key not in certificates or certificates[key] == row
            certificates[key] = row

    checks = 0
    for r, s, k in ((1, 1, 1), (2, 1, 1), (2, 1, 2), (2, 2, 1), (2, 2, 2),
                    (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 1), (3, 3, 2),
                    (3, 3, 3), (4, 2, 2), (4, 2, 3), (4, 2, 4)):
        row = certificates.get((r, s, k))
        for weight in partitions(r + s, r + s):
            coloring = coloring_sum(r, s, k, weight)
            assert hhl_numerator(r, s, k, weight) == multiply_denominator(coloring, r + s), (
                r, s, k, weight)
            if row is not None:
                assert coloring == certificate_sum(row, weight), (r, s, k, weight)
            checks += 1
        print(f'({r}, {s}), k={k}: all monomial partitions agree'
              + (' with deposited data' if row is not None else ''))

    # The first excluded k cannot be handled by clamping the heights to n.
    r, s, k = 3, 2, 4
    weight = (1,) * (r + s)
    actual = hhl_numerator(r, s, k, weight)
    certified = certificate_sum(certificates[(r, s, k)], weight)
    clamped = coloring_sum(r, s, k, weight)
    assert actual == multiply_denominator(certified, r + s)
    assert actual != multiply_denominator(clamped, r + s)
    degree = next(d for d in sorted(certified.keys() | clamped.keys())
                  if certified.get(d, 0) != clamped.get(d, 0))
    print(f'{checks} exact polynomial comparisons passed')
    print(f'Clamped (3, 2), k=4 rejected at [q^{degree} x_1*x_2*x_3*x_4*x_5]: '
          f'actual {certified.get(degree, 0)}, clamped {clamped.get(degree, 0)}')


if __name__ == '__main__':
    main()
