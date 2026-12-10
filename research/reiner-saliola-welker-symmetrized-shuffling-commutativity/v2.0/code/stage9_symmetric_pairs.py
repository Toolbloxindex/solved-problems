"""Exact replay of the reversal-odd symmetric-pair spectral calculation."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt
from pathlib import Path
import sys

# Python's isolated mode leaves the script directory off the import path.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from stage8_four_doubles import discriminant as alternating_discriminant
from stage8_four_doubles import placements


@cache
def gap_terms(sizes, first, second):
    """Integer coefficients of twice the reversal-odd marginal."""
    size = sum(sizes)
    terms = Counter()
    for word in placements(sizes, tuple(range(size))):
        i, j = sorted((word[first], word[second]))
        gaps = (i, j - i - 1, size - j - 1)
        terms[gaps] += 1
        terms[gaps[::-1]] -= 1
    return tuple((gaps, weight) for gaps, weight in terms.items() if weight)


def twice_marginal(terms, gaps):
    x, y, z = gaps
    return sum(weight * comb(x, a) * comb(y, b) * comb(z, c)
               for (a, b, c), weight in terms)


def column_identities():
    """Return the projected column identities before division by placement counts."""
    zero = (
        ((1, 1), ((0, 1),)),
        ((1, 2), ((0, 1), (0, 2))),
        ((2,), ((0, 1),)),
        ((2, 2), tuple(product(range(2), range(2, 4)))),
    )
    for sizes, marked_pairs in zero:
        for i, j in marked_pairs:
            yield gap_terms(sizes, i, j), 0, 0, False
    for (i, j), alpha in zip(combinations(range(4), 2), (1, -2, 0, 0, 2, -1)):
        yield gap_terms((4,), i, j), alpha, 0, False
    for j, alpha in enumerate((1, -3, 3, -1), start=1):
        yield gap_terms((1, 4), 0, j), alpha, 0, False
    first_double_rank = ((0, 1), (-2, -1), (4, -1), (-2, 1))
    second_double_rank = tuple((-a, -b) for a, b in reversed(first_double_rank))
    for i, row in enumerate((first_double_rank, second_double_rank)):
        for j, (alpha, beta) in enumerate(row, start=2):
            yield gap_terms((2, 4), i, j), alpha, beta, True


def check_column_identities():
    identities = tuple(column_identities())
    a_terms = gap_terms((1, 4), 0, 1)
    b_terms = gap_terms((2, 4), 0, 2)
    points = 0
    for a, b, c, d, e in product(range(5), repeat=5):
        if a + b + c + d + e > 4:
            continue
        a += 2
        n = a + b + c + d + e + 4
        pair_gaps = (
            ((a, b, c + d + e + 2), (a + b + c + 2, d, e)),
            ((a, b + c + 1, d + e + 1), (a + b + 1, c + d + 1, e)),
            ((a, b + c + d + 2, e), (a + b + 1, c, d + e + 1)),
        )
        for terms, alpha, beta, double in identities:
            for gaps in pair_gaps:
                left = 2 * sum(twice_marginal(terms, g) for g in gaps)
                multiplier = n - 5 if double else 2
                right = sum(alpha * multiplier * twice_marginal(a_terms, g)
                            + 2 * beta * twice_marginal(b_terms, g) for g in gaps)
                if gaps == pair_gaps[0]:
                    offset = left - right
                else:
                    assert left - right == offset, (n, terms, pair_gaps)
        points += 1
    assert points == 126 and len(identities) == 26
    print('26 column identities, two contrasts each, on a 126-point simplex.', flush=True)


def project_odd(column, n):
    row_sums = [0] * n
    for (i, j), value in column.items():
        row_sums[i] += value
        row_sums[j] += value
    assert sum(row_sums) == 0
    return {pair: value - Fraction(row_sums[pair[0]] + row_sums[pair[1]], n - 2)
            for pair, value in column.items()}


def dot(left, right):
    return sum(value * right[pair] for pair, value in left.items())


def gram_data(n):
    pairs = tuple(combinations(range(n), 2))
    a_terms = gap_terms((1, 4), 0, 1)
    b_terms = gap_terms((2, 4), 0, 2)
    x = project_odd({(i, j): Fraction((n - 5) * twice_marginal(a_terms, (i, j-i-1, n-j-1)), 4)
                     for i, j in pairs}, n)
    y = project_odd({(i, j): Fraction(twice_marginal(b_terms, (i, j-i-1, n-j-1)), 2)
                     for i, j in pairs}, n)
    return x, y


def geometry(n):
    g = Fraction((n - 5)**2 * comb(n + 2, 7), 8 * (n - 2))
    j = Fraction((n + 3) * (n - 2), 6)
    return g, j


def symmetric_discriminant(n, k):
    return (15 * (n - 4) + 10 * k * (n - 3))**2 + 96 * k * k * (n + 3) * (n - 2)


def orthogonal_weights(n, k):
    return 10 * (n - 4) * (n - 2) + 8 * k * (n - 2)**2, 8 * k * (n - 2), 8 * k


def check_gram_and_discriminant():
    for n in range(6, 18):
        x, y = gram_data(n)
        g, j = geometry(n)
        assert dot(x, x) == g
        assert dot(x, y) == g * (n - 1)
        assert dot(y, y) == g * ((n - 1)**2 + j)
    for n, k in product(range(6, 11), range(3)):
        _, j = geometry(n)
        a, b, c = orthogonal_weights(n, k)
        factor = Fraction(2 * (n - 2), 3)
        assert (a - c*j)**2 + 4*b*b*j == factor**2 * symmetric_discriminant(n, k)
    print('Three Gram identities on 12 points and the discriminant identity on a 5 by 3 grid.', flush=True)


def check_full_placements():
    for k, m in ((1, 0), (1, 1), (1, 2), (2, 0), (2, 1)):
        n = 4 + 2*k + m
        pairs = tuple(combinations(range(n), 2))
        counts = {pair: Counter() for pair in pairs}
        words = tuple(placements((4,) + (2,) * k + (1,) * m, tuple(range(n))))
        scale = Fraction(15 * comb(n, 6), 2 * len(words))
        for word in words:
            for i, j in pairs:
                counts[i, j][tuple(sorted((word[i], word[j])))] += 1
        columns = [project_odd({(i, j): scale * (col[i, j] - col[n-1-j, n-1-i])
                                for i, j in pairs}, n) for col in counts.values()]
        x, y = gram_data(n)
        z = {pair: y[pair] - (n - 1) * x[pair] for pair in pairs}
        g, j = geometry(n)
        inferred_weights = [Fraction(0)] * 3
        for column in columns:
            alpha, beta = dot(column, x) / g, dot(column, z) / (g*j)
            assert all(column[pair] == alpha*x[pair] + beta*z[pair] for pair in pairs)
            inferred_weights[0] += alpha**2
            inferred_weights[1] += alpha*beta
            inferred_weights[2] += beta**2
        assert tuple(inferred_weights) == orthogonal_weights(n, k)
        trace = sum(dot(column, column) for column in columns)
        second = sum(dot(u, v)**2 for u, v in product(columns, repeat=2))
        assert 2*second-trace**2 == (2*g*(n-2)/3)**2 * symmetric_discriminant(n, k)
    print('Five full placement comparisons verified the span, weights and discriminant.', flush=True)


def check_defining_coefficients():
    """Use group-algebra coefficients directly for one double and up to one singleton."""
    for n in (6, 7):
        vertices = tuple(range(n))
        pairs = tuple(combinations(vertices, 2))
        partitions = [(block, double) for block in combinations(vertices, 4)
                      for double in combinations((i for i in vertices if i not in block), 2)]
        columns = {pair: Counter() for pair in pairs}
        for w in permutations(vertices):
            value = sum(all(w[i] < w[j] for i, j in zip(block, block[1:]))
                        and w[double[0]] < w[double[1]] for block, double in partitions)
            if value:
                for i, j in pairs:
                    columns[i, j][tuple(sorted((w[i], w[j])))] += value
        x, y = gram_data(n)
        z = {pair: y[pair] - (n - 1) * x[pair] for pair in pairs}
        a, b, c = orthogonal_weights(n, 1)
        scale = Fraction(factorial(n), 48 * 15 * comb(n, 6))**2
        for pair, column in columns.items():
            direct = project_odd({(i, j): Fraction(column[i, j] - column[n-1-j, n-1-i], 2)
                                  for i, j in pairs}, n)
            for row, value in direct.items():
                assert value == scale * (a*x[row]*x[pair] + b*x[row]*z[pair]
                                         + b*z[row]*x[pair] + c*z[row]*z[pair])
    print('Direct group-algebra enumeration matched both projected matrices at n=6 and n=7.', flush=True)


def divisor_pairs(n):
    exponents = Counter()
    for value in (5400, n - 4, n - 4, n + 3, n - 2):
        prime = 2
        while prime * prime <= value:
            while value % prime == 0:
                exponents[prime] += 1
                value //= prime
            prime += 1
        if value > 1:
            exponents[value] += 1
    c = 5400 * (n - 4)**2 * (n + 3) * (n - 2)
    divisors = [1]
    for prime, exponent in exponents.items():
        divisors = [d * prime**e for d in divisors for e in range(exponent + 1)]
    for u in divisors:
        v = c // u
        if u < v:
            yield u, v


def candidate_doubles(n):
    """Enumerate all admissible k for which the symmetric discriminant is square."""
    a = 7*n - 9
    b = 75*(n - 4)*(n - 3)
    for u, v in divisor_pairs(n):
        k, remainder = divmod(v - u - 2*b, 4*a*a)
        if remainder == 0 and 1 <= k <= (n - 4)//2 and (u + v) % (2*a) == 0:
            yield k


def is_square(value):
    return value >= 0 and isqrt(value)**2 == value


def check_divisor_filter():
    count = on_line = joint = 0
    for n in range(6, 2501):
        by_divisor = sorted(candidate_doubles(n))
        by_square = [k for k in range(1, (n-4)//2+1)
                     if is_square(symmetric_discriminant(n, k))]
        assert by_divisor == by_square, n
        count += len(by_divisor)
        on_line += sum(14*k == 3*(n-4) for k in by_divisor)
        joint += sum(is_square(alternating_discriminant(n, k)) for k in by_divisor)
    assert (count, on_line, joint) == (238, 178, 0)
    print('Through n=2,500: divisor test matched 238 symmetric-square cases, 178 on the line, 0 joint squares.', flush=True)


def line_sextic(n):
    x = -6*n**3 + 3008*n*n - 21260*n + 31206
    return x*x + 15*n*(n+2)*(n+3)*(27*n-112)*(n-4)*(n-5)


def check_line_square_approximation():
    for t in range(1, 8):
        n = 14*t + 4
        cubic = 21*n**3 - 938*n*n + Fraction(401065*n, 2) + 5904164
        deficit = Fraction(113989510705*n*n, 4) + 2369280615380*n + 34858178724460
        assert line_sextic(n) == cubic*cubic - deficit
        assert alternating_discriminant(n, 3*t) == (6*t)**2 * line_sextic(n)
        assert symmetric_discriminant(n, 3*t) == (t*(42*n + 96))**2
    print('The affine-line identities and its cubic square approximation passed a degree-certifying grid.', flush=True)


def check_line_finite_range():
    """Exclude squares on the line below the elementary square-gap threshold."""
    limit = 1_000_000_000
    last = (limit - 5) // 14
    primes = tuple(p for p in range(11, 54) if all(p % d for d in range(2, isqrt(p) + 1)))
    exclusions = []
    for p in primes:
        squares = {i*i % p for i in range(p)}
        exclusions.append((p, [t for t in range(p) if line_sextic(14*t + 4) % p not in squares]))
    survivors = 0
    block = 1_000_000
    for start in range(1, last + 1, block):
        size = min(block, last + 1 - start)
        candidates = bytearray(b'\x01') * size
        for p, bad_classes in exclusions:
            for residue in bad_classes:
                shift = (residue - start) % p
                candidates[shift::p] = bytes(len(range(shift, size, p)))
        i = candidates.find(b'\x01')
        while i >= 0:
            t = start + i
            assert not is_square(line_sextic(14*t + 4)), t
            survivors += 1
            i = candidates.find(b'\x01', i + 1)
    print(f'Affine line: {last:,} indices below n={limit:,}, {survivors:,} modular survivors, 0 integer squares.', flush=True)


if __name__ == '__main__':
    check_column_identities()
    check_gram_and_discriminant()
    check_full_placements()
    check_defining_coefficients()
    check_divisor_filter()
    check_line_square_approximation()
    check_line_finite_range()
