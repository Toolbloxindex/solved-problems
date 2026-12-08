# SPDX-License-Identifier: Apache-2.0
"""Independent exact Schur coefficient checks for selected Macdonald cumulants.

Uses HHL Theorem 2.2, a direct coefficient convolution, and the Schur
bialternant. No imports from the written proof's coordinate or filling checks.
"""

from collections import Counter
from functools import cache
from itertools import product, zip_longest
from math import comb, factorial

CASES = (
    ((),),
    ((2, 1),),
    ((), (), (1, 1), (2,)),
    ((1, 1), (1,), (1,)),
    ((1,),) * 4,
    ((2, 2), (1,), (1,), (1,)),
    ((1, 1), (1, 1), (2,), (1,)),
    ((1, 1), (1,), (1,), (1,), (1,)),
)

# Full characters from the geometry-based Stage 2 trace replay.
MIXED_TRIPLE = {
    (4,): {},
    (3, 1): {(0, 0): 1},
    (2, 2): {(0, 0): 1},
    (2, 1, 1): {(0, 0): 2, (0, 1): 1, (1, 0): 1},
    (1, 1, 1, 1): {(0, 1): 2, (1, 1): 1},
}
FOUR_SINGLETONS = {
    (4,): {},
    (3, 1): {(0, 0): 1},
    (2, 2): {(0, 0): 3, (1, 0): 1},
    (2, 1, 1): {(0, 0): 6, (1, 0): 4, (2, 0): 1},
    (1, 1, 1, 1): {(0, 0): 6, (1, 0): 6, (2, 0): 3, (3, 0): 1},
}


def partitions(n, upper):
    if n == 0:
        yield ()
    for part in range(min(n, upper), 0, -1):
        for rest in partitions(n - part, part):
            yield (part, *rest)


def set_partitions(n):
    if not n:
        yield ()
        return
    for smaller in set_partitions(n - 1):
        yield (*smaller, (n - 1,))
        for i, block in enumerate(smaller):
            yield (*smaller[:i], (*block, n - 1), *smaller[i + 1:])


def row_sum(shapes):
    return tuple(map(sum, zip_longest(*shapes, fillvalue=0)))


def add_polynomial(dst, src, scale=1):
    for degree, coefficient in src.items():
        dst[degree] += scale * coefficient


def product_polynomial(a, b):
    result = Counter()
    for (q, t), lhs in a.items():
        for (u, v), rhs in b.items():
            result[q + u, t + v] += lhs * rhs
    return result


def fillings(weight, prefix):
    if not any(weight):
        yield prefix
        return
    for i, count in enumerate(weight):
        if count:
            smaller = (*weight[:i], count - 1, *weight[i + 1:])
            yield from fillings(smaller, (*prefix, i))


@cache
def hhl(shape, weight):
    cells = tuple((row, col) for row in reversed(range(len(shape)))
                  for col in range(shape[row]))
    attacks = tuple(
        (i, j)
        for i, (row, col) in enumerate(cells)
        for j, (below, other_col) in enumerate(cells)
        if i < j and (row == below or (row == below + 1 and col > other_col))
    )
    descents = tuple(
        (i, cells.index((row - 1, col)), shape[row] - col - 1,
         sum(length > col for length in shape[row:]))
        for i, (row, col) in enumerate(cells) if row
    )
    result = Counter()
    for filling in fillings(weight, ()):
        q = sum(filling[i] > filling[j] for i, j in attacks)
        t = 0
        for i, j, arm, height in descents:
            if filling[i] > filling[j]:
                q -= arm
                t += height
        assert q >= 0
        result[q, t] += 1
    return result


def canonical(weight):
    return tuple(sorted((m for m in weight if m), reverse=True))


@cache
def product_coefficient(shapes, weight):
    first, *rest = shapes
    if not rest:
        return hhl(first, weight)
    result = Counter()
    for subweight in product(*(range(m + 1) for m in weight)):
        if sum(subweight) == sum(first):
            remainder = canonical(a - b for a, b in zip(weight, subweight))
            term = product_polynomial(hhl(first, canonical(subweight)),
                                      product_coefficient(tuple(rest), remainder))
            add_polynomial(result, term)
    return result


def alternant_terms(exponents, unused, weight=(), sign=1):
    if not exponents:
        yield canonical(weight), sign
        return
    bound, *remaining = exponents
    for i, power in enumerate(unused):
        if power <= bound:
            yield from alternant_terms(remaining, (*unused[:i], *unused[i + 1:]),
                                       (*weight, bound - power), sign * (-1) ** i)


def divide_q_minus_one(numerator, power):
    remaining = numerator.copy()
    quotient = Counter()
    for q, t in sorted(numerator.keys() | {(i, t) for q, t in numerator
                                             for i in range(q)}, reverse=True):
        coefficient = remaining[q, t]
        if not coefficient:
            continue
        assert q >= power, (q, t, coefficient)
        quotient[q - power, t] = coefficient
        for i in range(power + 1):
            remaining[q - power + i, t] -= coefficient * comb(power, i) * (-1) ** (power - i)
    assert all(value == 0 for value in remaining.values())
    return quotient


def cumulant(inputs):
    terms = Counter()
    for partition in set_partitions(len(inputs)):
        shapes = tuple(sorted(row_sum(inputs[i] for i in block) for block in partition))
        m = len(partition) - 1
        terms[shapes] += (-1) ** m * factorial(m)
    n = sum(map(sum, inputs))
    delta = tuple(reversed(range(n)))
    result = {}
    for shape in partitions(n, n):
        target = tuple(a + b for a, b in zip_longest(shape, delta, fillvalue=0))
        numerator = Counter()
        for weight, sign in alternant_terms(target, delta):
            for shapes, multiplicity in terms.items():
                if multiplicity:
                    add_polynomial(numerator, product_coefficient(shapes, weight),
                                   sign * multiplicity)
        result[shape] = divide_q_minus_one(numerator, len(inputs) - 1)
    return result


def main():
    for inputs in CASES:
        coefficients = cumulant(inputs)
        n = sum(map(sum, inputs))
        bound = sum(row * length for shape in inputs for row, length in enumerate(shape))
        assert all(coefficient > 0 and 0 <= t <= bound
                   for p in coefficients.values() for (_, t), coefficient in p.items())
        if len(inputs) > 1 and () in inputs:
            assert not any(coefficients.values())
        if inputs == ((2, 1),):
            assert coefficients == {(3,): {(0, 0): 1},
                                    (2, 1): {(1, 0): 1, (0, 1): 1},
                                    (1, 1, 1): {(1, 1): 1}}
        if inputs == ((1, 1), (1,), (1,)):
            assert coefficients == MIXED_TRIPLE
        if inputs == ((1,),) * 4:
            assert coefficients == FOUR_SINGLETONS
        support = sum(map(len, coefficients.values()))
        top = sorted(coefficients[(1,) * n].items())
        t_max = max((t for p in coefficients.values() for _, t in p), default=0)
        print(f"{inputs}: Schur slots={len(coefficients)} support={support} "
              f"max_t={t_max} determinant={top}")
    print("Both full S4 characters match the geometry-based replay. All assertions passed.")


if __name__ == "__main__":
    main()
