from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, prod


def less(left, right):
    return left != right and left[0] <= right[0] and left[1] <= right[1]


def literal_words(cells, length):
    support = set(cells)
    for word in product(cells, repeat=length):
        if set(word) == support and all(
            not less(right, left)
            for i, right in enumerate(word)
            for left in word[:i]
        ):
            yield word


@cache
def count_by_deletion(cells, length):
    if not cells or not length:
        return int(not cells and not length)
    corners = [cell for cell in cells if not any(less(cell, x) for x in cells)]
    return len(corners) * count_by_deletion(cells, length - 1) + sum(
        count_by_deletion(tuple(x for x in cells if x != cell), length - 1)
        for cell in corners
    )


def signed_permutations(size):
    for perm in permutations(range(size)):
        inversions = sum(perm[i] > perm[j] for j in range(size) for i in range(j))
        yield (-1) ** inversions, perm


def generalized_binomial(top, bottom):
    if bottom < 0:
        return 0
    if top < 0:
        return (-1) ** bottom * comb(bottom - top - 1, bottom)
    return comb(top, bottom)


def egf_product(left, right):
    return [
        sum(comb(n, i) * left[i] * right[n - i] for i in range(n + 1))
        for n in range(len(left))
    ]


def skew_determinant(outer, inner, cutoff):
    size = len(outer)
    entries = []
    for i in range(size):
        row = []
        for j in range(size):
            exponent = i - j - 1
            index = outer[i] - inner[j] - i + j
            row.append([
                generalized_binomial(n + exponent, n - index)
                for n in range(cutoff + 1)
            ])
        entries.append(row)

    coefficients = [0] * (cutoff + 1)
    for sign, perm in signed_permutations(size):
        term = [1] + [0] * cutoff
        for i, j in enumerate(perm):
            term = egf_product(term, entries[i][j])
        coefficients = [a + sign * b for a, b in zip(coefficients, term)]
    return coefficients


def multiply(left, right):
    coeffs = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coeffs[i + j] += a * b
    return coeffs


cutoff = 12
for sign in (-1, 1):
    cells = tuple((row, sign * row + level) for row in (1, 2) for level in (0, 1))
    names = dict(zip(cells, 'ABCD'))
    witnesses = {''.join(names[cell] for cell in word) for word in literal_words(cells, 4)}
    counts = [sum(1 for _ in literal_words(cells, n)) for n in range(8)]
    if sign == -1:
        assert witnesses == {'ABCD', 'ACBD', 'ACDB', 'CABD', 'CADB'}
        denominator = multiply([1, -2, 1], [1, -6, 12, -8])
        extended = skew_determinant((3, 2), (1, 0), cutoff)
        assert extended[:len(counts)] == counts
        assert multiply(denominator, extended)[:cutoff + 1] == (
            [0, 0, 0, 0, 5, -8] + [0] * (cutoff - 5)
        )
    else:
        assert witnesses == {'ABCD'}
        assert counts[4:] == [comb(n - 1, 3) for n in range(4, len(counts))]
    print(f'Shift {sign:+d}: {", ".join(sorted(witnesses))}; lengths 0–7: {counts}')

partitions = [
    tuple(reversed(shape)) for shape in combinations_with_replacement(range(4), 3)
]
tested = 0
for outer in partitions:
    for inner in partitions:
        if any(a < b for a, b in zip(outer, inner)):
            continue
        cells = tuple(
            (i, j) for i, (a, b) in enumerate(zip(outer, inner)) for j in range(b + 1, a + 1)
        )
        seen = [count_by_deletion(cells, n) for n in range(cutoff + 1)]
        assert skew_determinant(outer, inner, cutoff) == seen, (outer, inner)
        tested += 1
print(f'Determinant and literal deletion agree through length {cutoff} on {tested} skew diagrams.')

for rows in range(1, 6):
    for steps in range(6):
        determinant = sum(
            sign * prod(
                Fraction(1, factorial(steps - i + j)) if steps - i + j >= 0 else 0
                for i, j in enumerate(perm)
            )
            for sign, perm in signed_permutations(rows)
        )
        hook_product = prod(rows + steps - i - j - 1 for i in range(rows) for j in range(steps))
        assert determinant == Fraction(1, hook_product), (rows, steps)
print('Top exponential determinant agrees with the reciprocal hook product on 30 rectangles.')
print('PASS')
