"""Replay the exterior-power witnesses for the triple-double shuffle."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, isqrt, prod


def sign(indices):
    return (-1) ** sum(a > b for a, b in combinations(indices, 2))


def reverse_odd_projection(n, subsets, column):
    """Return 2n times the orthogonal projection to the reversal-odd wedge."""
    reversal_sign = (-1) ** comb(len(subsets[0]), 2)
    odd = {
        a: column[a] - reversal_sign * column[tuple(n - 1 - i for i in reversed(a))]
        for a in subsets
    }
    contracted = Counter()
    for subset, value in odd.items():
        for index in range(len(subset)):
            contracted[subset[:index] + subset[index + 1:]] += (-1)**index * value
    return tuple(
        n * odd[a] - sum((-1)**i * contracted[a[:i] + a[i + 1:]] for i in range(len(a)))
        for a in subsets
    )


def direct_columns(n, rank):
    """Count embeddings directly, including a marked singleton if present."""
    core = list(combinations(range(5), rank))
    faces = list(combinations(range(5), rank - 1))
    raw_core = {a: Counter() for a in core}
    raw_single = {a: Counter() for a in faces}
    for triple_slots in combinations(range(5), 3):
        double_slots = sorted(set(range(5)) - set(triple_slots))
        core_slots = triple_slots + tuple(double_slots)
        for positions in combinations(range(n), 5):
            images = tuple(positions[i] for i in core_slots)
            for marked, column in raw_core.items():
                values = tuple(images[i] for i in marked)
                column[tuple(sorted(values))] += sign(values)
            if n > 5:
                singles = set(range(n)) - set(positions)
                for marked, column in raw_single.items():
                    for singleton in singles:
                        values = tuple(images[i] for i in marked) + (singleton,)
                        column[tuple(sorted(values))] += sign(values)
    return raw_core, raw_single


def check_group_algebra_definition():
    for n in (5, 6):
        blocks = [
            (triple, double)
            for triple in combinations(range(n), 3)
            for double in combinations(sorted(set(range(n)) - set(triple)), 2)
        ]
        for rank in (2, 3):
            subsets = list(combinations(range(n), rank))
            basis = {a: i for i, a in enumerate(subsets)}
            expected = [[0] * len(subsets) for _ in subsets]
            for word in permutations(range(n)):
                coefficient = sum(
                    word[a] < word[b] < word[c] and word[d] < word[e]
                    for (a, b, c), (d, e) in blocks
                )
                for j, a in enumerate(subsets):
                    image = tuple(word[i] for i in a)
                    expected[basis[tuple(sorted(image))]][j] += coefficient * sign(image)
            core, singleton = direct_columns(n, rank)
            columns = list(core.values())
            if n == 6:
                columns.extend(singleton.values())
            assert expected == [
                [sum(column[a]*column[b] for column in columns) for b in subsets]
                for a in subsets
            ]
    print('Group-algebra definition agrees with the full wedge placement Gram matrices at n=5,6.')


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def matrix_product(a, b):
    return [[dot(row, column) for column in zip(*b)] for row in a]


def trace(matrix):
    return sum(row[i] for i, row in enumerate(matrix))


def direct_moments(n, rank):
    subsets = list(combinations(range(n), rank))
    raw_core, raw_single = direct_columns(n, rank)
    projected = [reverse_odd_projection(n, subsets, a) for a in raw_core.values()]
    weights = [Fraction(1, 4*n*n)] * len(projected)
    if n > 5:
        projected.extend(reverse_odd_projection(n, subsets, a) for a in raw_single.values())
        weights.extend([Fraction(1, (n - 5)*4*n*n)] * len(raw_single))
    gram = [[w*dot(a, b) for b in projected] for a, w in zip(projected, weights)]
    square = matrix_product(gram, gram)
    t, t2, t3 = trace(gram), trace(square), trace(matrix_product(gram, square))
    determinant = (t*t - t2)/2
    third_elementary = (t**3 - 3*t*t2 + 2*t3)/6
    assert determinant > 0 and third_elementary == 0
    return t, determinant, t*t - 4*determinant


def check_formula():
    for n in range(6, 11):
        scale = Fraction(prod(n-i for i in range(-1, 5)), 2520)
        trace_value = scale*(6*n - 11)
        discriminant = scale**2*(9*n*n - 66*n + 361)
        assert direct_moments(n, 3) == (trace_value, (trace_value**2-discriminant)/4, discriminant)
    print('Third exterior power: direct trace, determinant and rank at n=6,...,10.')


def check_exceptions():
    exceptions = []
    for d in range(1, isqrt(60) + 1):
        if 60 % d == 0:
            n, remainder = divmod(60//d - d + 11, 3)
            if remainder == 0 and n >= 5:
                exceptions.append(n)
    assert sorted(exceptions) == [5, 6, 13]
    for n in sorted(exceptions):
        tr, det, disc = direct_moments(n, 2)
        assert disc > 0
        assert isqrt(disc.numerator)**2 != disc.numerator or isqrt(disc.denominator)**2 != disc.denominator
        print(f'Second exterior power: n={n}, trace={tr}, determinant={det}, discriminant={disc}.')


if __name__ == '__main__':
    check_group_algebra_definition()
    check_formula()
    check_exceptions()
