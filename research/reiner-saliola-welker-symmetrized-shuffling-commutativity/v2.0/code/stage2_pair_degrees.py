"""Check the degree witnesses against exact pair actions from the shuffle count."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod

from shuffle import (
    alternating_block,
    apply,
    binomial_signatures,
    brute_matrices,
    factorial_multiplicity,
    matrix,
    pairs,
    partitions,
    wedge_project_scaled,
    witness,
)


def contrasts(n, vector):
    edges = dict(zip(pairs(n), vector))
    return {
        (i, gap): edges[i, j + 1] + edges[i + 1, j]
        - edges[i, j] - edges[i + 1, j + 1]
        for i in range(n - 3)
        for gap in range(n - 3 - i)
        for j in (i + gap + 2,)
    }


def differences(values, p, q):
    return sum(
        (-1)**(p + q - i - j) * comb(p, i) * comb(q, j) * values[i, j]
        for i in range(p + 1) for j in range(q + 1)
    )


def degree(n, values, boundary=False):
    return max(
        (p + q for p in (range(1) if boundary else range(n - 3))
         for q in range(n - 3 - p) if differences(values, p, q)),
        default=-1,
    )


def min_position_moment(n, power):
    # The common beta-integral denominator has no effect on a degree test.
    return [prod(range(i + 1, i + 1 + power)) for i, _ in pairs(n)]


@cache
def alternating_matrix(shape):
    return alternating_block(sum(shape), matrix(shape, True, binomial_signatures))


@cache
def symmetric_matrix(shape):
    return matrix(shape, False, binomial_signatures)


def check_degrees(n, shape, wedge, symmetric):
    largest, second = shape[:2]
    signed = contrasts(n, apply(wedge, [1] * len(pairs(n))))
    assert degree(n, signed, boundary=True) == min(largest - 2, second - 1), shape
    for bound in range(max(3, second + 1), largest):
        vector = min_position_moment(n, bound - second)
        result = contrasts(n, apply(symmetric(), vector))
        assert degree(n, result, boundary=True) == bound - 1, (shape, bound)
    if largest == second + 1:
        total = signed
    else:
        power = 1 if largest == second else largest - second - 1
        total = contrasts(n, apply(symmetric(), min_position_moment(n, power)))
    assert degree(n, total) == largest + second - 4, shape
    return max(0, largest - max(3, second + 1))


def check_matching(n, shape, wedge):
    k = shape.count(2)
    m = n - 2*k
    numerator = factorial(n)*factorial(n-2)
    denominator = 6 * 4**(k-1) * factorial(k-1)*factorial(m)
    eigenvalue, remainder = divmod(numerator, denominator)
    assert remainder == 0
    g = [n - 2*(j - i) for i, j in pairs(n)]
    norm = sum(entry**2 for entry in g)
    for i, row in enumerate(wedge):
        projected = wedge_project_scaled(n, row)
        assert [x*norm for x in projected] == [n*eigenvalue*g[i]*x for x in g], shape
    return eigenvalue


def projected_normalized_wedge(shape):
    n = sum(shape)
    columns = alternating_matrix(shape)
    words = factorial(n)//prod(factorial(part) for part in shape)
    scale = Fraction(factorial_multiplicity(shape), words**2)
    # Return n times the normalized restriction, extended by zero on gradients.
    return [[scale*x for x in wedge_project_scaled(n, row)] for row in columns]


def check_affine(n):
    comparisons = 0
    for a in range(3, n - 1):
        base = projected_normalized_wedge((a, *([1]*(n-a))))
        first = projected_normalized_wedge((a, 2, *([1]*(n-a-2))))
        assert witness(base, first) is not None, (n, a)
        for k in range(2, (n-a)//2 + 1):
            shape = (a, *([2]*k), *([1]*(n-a-2*k)))
            expected = [[u + k*(v-u) for u, v in zip(old, new)]
                        for old, new in zip(base, first)]
            assert projected_normalized_wedge(shape) == expected, shape
            comparisons += 1
    return n-4, comparisons


def covered_pairs(shapes):
    mixed = [s for s in shapes if s[0] >= 3 and s[1] >= 2]
    matching = [s for s in shapes if s[0] == 2]
    by_top = Counter(s[:2] for s in mixed)
    return len(mixed)*len(matching), comb(len(mixed), 2) - sum(
        comb(count, 2) for count in by_top.values()
    ), sum(comb(count, 2) for count in by_top.values())


def main():
    total = [0]*8
    anchor_checks = affine_checks = 0
    for n in range(3, 12):
        shapes = [s for s in partitions(n) if len(s) >= 2 and s[0] > 1]
        brute_ordered = brute_matrices(n, True) if n <= 6 else None
        brute_symmetric = brute_matrices(n, False) if n <= 6 else None
        mixed = matchings = boundary_checks = 0
        for shape in shapes:
            if shape[0] == 2:
                wedge = alternating_matrix(shape)
                eigenvalue = check_matching(n, shape, wedge)
                matchings += 1
                if brute_ordered is not None:
                    direct = alternating_block(n, brute_ordered[shape])
                    assert wedge == direct
                    assert check_matching(n, shape, direct) == eigenvalue
            elif shape[1] >= 2:
                wedge = alternating_matrix(shape)
                if brute_ordered is not None:
                    assert wedge == alternating_block(n, brute_ordered[shape])
                    assert symmetric_matrix(shape) == brute_symmetric[shape]
                boundary_checks += check_degrees(n, shape, wedge, lambda: symmetric_matrix(shape))
                mixed += 1
        with_matching, different_top, identical_top = covered_pairs(shapes)
        counts = (mixed, boundary_checks, matchings, with_matching, different_top,
                  identical_top, mixed if n <= 6 else 0, matchings if n <= 6 else 0)
        total = [old + new for old, new in zip(total, counts)]
        print(n, *counts)
        if n >= 5:
            anchors, affine = check_affine(n)
            anchor_checks += anchors
            affine_checks += affine
    print('Totals', *total)
    print('Affine-family commutator anchors:', anchor_checks)
    print('Additional affine matrix comparisons:', affine_checks)


if __name__ == '__main__':
    main()
