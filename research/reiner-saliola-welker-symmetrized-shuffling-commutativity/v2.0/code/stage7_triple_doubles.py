"""Exact replay of the triple and double block spectral obstruction."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, isqrt


def gap_columns(k):
    """Use a repeated gap index for a binomial with exponent two."""
    r = 2 * k + 1
    u, v = {}, {}
    for a, b in combinations_with_replacement(range(r + 1), 2):
        x, y, z = a // 2, (b - a) // 2, (r - b) // 2
        match (a % 2, b % 2):
            case (1, 1):
                u[a, b] = 2 * x + y
            case (0, 1):
                u[a, b] = x + z
                v[a, b] = 1
            case (0, 0):
                u[a, b] = y + 2 * z
            case (1, 0):
                u[a, b] = x + 2 * y + z
                v[a, b] = -1
    return u, v


def contract(poly, rank):
    out = Counter()
    for indices, coefficient in poly.items():
        for j in range(rank):
            merged = tuple(sorted((j, *(a - (a > j) for a in indices))))
            out[merged] += (-1)**j * coefficient
    return {key: value for key, value in out.items() if value}


def support_sums(poly):
    """Group the monomials by each subset of their nonzero coordinates."""
    sums = defaultdict(Counter)
    for indices, weight in poly.items():
        support = tuple(Counter(indices).items())
        for size in range(len(support) + 1):
            for selected in combinations(support, size):
                coords, powers = zip(*selected) if selected else ((), ())
                sums[coords][powers] += weight
    return sums


@cache
def local_correction(a, b):
    # Subtract the baseline 1, which is the full factor unless both exponents are positive.
    return [comb(a + b, a) - 1] + [
        comb(a + b - t, a) * comb(a, t) for t in range(1, min(a, b) + 1)
    ]


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i + j] += x * y
    return result


def inner_coefficients(left, right, max_overlap):
    result = [0] * (max_overlap + 1)
    for coords, left_sums in left.items():
        for a, x in left_sums.items():
            for b, y in right.get(coords, {}).items():
                terms = [1]
                for i, j in zip(a, b):
                    terms = multiply(terms, local_correction(i, j))
                for t, coefficient in enumerate(terms):
                    result[t] += x * y * coefficient
    return result


def gap_gram(left, right, rank, max_overlap):
    raw = inner_coefficients(support_sums(left), support_sums(right), max_overlap)
    down = inner_coefficients(
        support_sums(contract(left, rank)), support_sums(contract(right, rank)), max_overlap + 1
    )
    return raw, down


def gamma(k, m):
    z = 8*k*k + 32*k + 30
    return (
        k*k*z + m*k*(8*k*k + 30*k + 3) + m*m*k*(2*k + 7),
        -k*z - m*k*(4*k + 22),
        z + 16*m + 2*m*m,
    )


def check_padded_gram():
    for k in range(1, 13):
        c = 2*k + 3
        u, v = gap_columns(k)
        grams = [gap_gram(a, b, c - 2, 2) for a, b in ((u, u), (u, v), (v, v))]
        for m in range(4):
            n = c + m
            scale = Fraction(comb(n, c) * (n + 1) * (k + 1), 12 * n * (2*k + 5))
            for (raw, down), expected in zip(grams, gamma(k, m)):
                ordinary = sum(coefficient * comb(n, c + 2 - t) for t, coefficient in enumerate(raw))
                contracted = sum(coefficient * comb(n, c + 3 - t) for t, coefficient in enumerate(down))
                assert ordinary - Fraction(contracted, n) == scale * expected, (k, m)
    print('Projected two-column Gram: 48 degree-certifying evaluations, each with three exact identities.')


def trace_and_det(w, g):
    a, b, c = w
    x, y, z = g
    return a*x + 2*b*y + c*z, (a*c - b*b)*(x*z - y*y)


def check_padded_discriminant():
    # Both sides after clearing m have degree at most 14 in k and at most 6 in m.
    for k in range(1, 16):
        for m in range(7):
            n = 2*k + 3 + m
            w = (m*k + 3*k, 3*k*k, Fraction(3*m*k*k, 2) + 3*k**3)
            trace, det = trace_and_det(w, gamma(k, m))
            scale = 2*m*n*k*k
            assert trace == scale*((k + 5)*n - 5*k - 6)
            assert trace*trace - 4*det == scale**2*(((k + 2)*(n + 1) - 14)**2 + 48*k*(k + 4))
    print('Padded trace and discriminant: two polynomial identities certified on 105 points.')


def weaves(blocks, positions):
    """Enumerate all increasing placements of labelled blocks."""
    if not blocks:
        yield ()
        return
    for first in combinations(positions, blocks[0]):
        remaining = tuple(p for p in positions if p not in first)
        for rest in weaves(blocks[1:], remaining):
            yield first + rest


def inversions(values):
    return sum(a > b for a, b in combinations(values, 2))


def core_counts(k):
    n = 2*k + 3
    pairs = list(combinations(range(n), 2))
    columns = {omitted: Counter() for omitted in pairs}
    for placement in weaves((3,) + (2,)*k, tuple(range(n))):
        full_sign = (-1)**inversions(placement)
        for (i, j), column in columns.items():
            a, b = placement[i], placement[j]
            sign = full_sign * (-1)**(a + b + i + j + (a > b))
            column[min(a, b), max(a, b)] += sign
    return columns


def predicted_column(k, omitted, u, v):
    i, j = omitted
    if j < 3:
        return k*v if (i, j) == (0, 2) else Fraction(k*(1 - v), 2)
    if i < 3:
        if i == 1:
            return 0
        return Fraction(u, 2) if (i//2 + (j-3) % 2) % 2 == 0 else k - Fraction(u, 2)
    return k if (i - 3)//2 == (j - 3)//2 else 0


def odd_signed_columns(k, counts):
    n = 2*k + 3
    u, v = gap_columns(k)
    columns = []
    for omitted, edges in counts.items():
        column = {}
        for i, j in combinations(range(n), 2):
            average = Fraction(edges[i, j] + edges[n - 1 - j, n - 1 - i], 2 * factorial(k - 1))
            assert average == predicted_column(k, omitted, u.get((i, j-1), 0), v.get((i, j-1), 0))
            column[i, j] = (-1)**(i+j) * average
        columns.append(column)
    return columns


def project_pair(column, n):
    down = [0]*n
    for (i, j), value in column.items():
        down[i] -= value
        down[j] += value
    return [n*value + down[i] - down[j] for (i, j), value in column.items()]


def dot(left, right):
    return sum(x*y for x, y in zip(left, right))


def check_direct_padded():
    for k in (1, 2):
        n = 2*k + 4
        rank = n - 3
        subsets = list(combinations(range(n), rank))
        columns = [Counter() for _ in subsets]
        for placement in weaves((3,) + (2,)*k + (1,), tuple(range(n))):
            for selected, column in zip(subsets, columns):
                images = tuple(placement[i] for i in selected)
                column[tuple(sorted(images))] += (-1)**inversions(images)

        def project(column):
            reflected_sum = {
                s: column[s] + column[tuple(n - 1 - i for i in reversed(s))] for s in subsets
            }
            contraction = Counter()
            for s, value in reflected_sum.items():
                for j in range(rank):
                    contraction[s[:j] + s[j+1:]] += (-1)**j * value
            return [
                n*reflected_sum[s] - sum((-1)**j * contraction[s[:j] + s[j+1:]] for j in range(rank))
                for s in subsets
            ]

        projected = [project(column) for column in columns]
        # Each projected column is scaled by 2n and by the normalization of F.
        scale = (2*n*factorial(k - 1))**2
        trace = Fraction(sum(dot(col, col) for col in projected), scale)
        trace_square = Fraction(sum(dot(a, b)**2 for a in projected for b in projected), scale**2)
        q = Fraction(comb(n, n - 1)*k*k*(k + 1)*(n + 1), 6*(2*k + 5))
        assert trace == q*((k + 5)*n - 5*k - 6)
        assert 2*trace_square - trace**2 == q*q*(((k + 2)*(n + 1)-14)**2 + 48*k*(k + 4))
    print('Padded exterior action: direct full placements, including the singleton, agree at (k,n)=(1,6),(2,8).')


def check_unpadded():
    for k in range(1, 4):
        n = 2*k + 3
        cols = [project_pair(a, n) for a in odd_signed_columns(k, core_counts(k))]
        gram = [[dot(a, b)/(n*n) for a in cols] for b in cols]
        trace = sum(row[i] for i, row in enumerate(gram))
        # Second and third elementary coefficients detect rank on this positive Gram matrix.
        second = sum(gram[i][i]*gram[j][j] - gram[i][j]**2 for i, j in combinations(range(len(gram)), 2))
        third = sum(
            gram[i][i]*gram[j][j]*gram[l][l] + 2*gram[i][j]*gram[j][l]*gram[i][l]
            - gram[i][i]*gram[j][l]**2 - gram[j][j]*gram[i][l]**2 - gram[l][l]*gram[i][j]**2
            for i, j, l in combinations(range(len(gram)), 3)
        )
        scale = k*k*(k + 1)
        assert trace == scale*(2*k + 1)*(2*k + 3)
        assert second == scale**2*(k + 2)*(4*k*k + Fraction(20*k, 3) + 1)
        assert second > 0 and third == 0
    print('Unpadded sign twist: direct placements check all projected columns and both eigenvalue moments for k=1,2,3.')


def pair_interleavings():
    words = list(weaves((3, 2), tuple(range(5))))
    polynomials = []
    for a, b in ((0, 3), (0, 4), (1, 3)):
        coeffs = Counter()
        for word in words:
            i, j = sorted((word[a], word[b]))
            exponents = (i, j - i - 1, 4 - j)
            coeffs[exponents] += (-1)**(word[a] > word[b])
            coeffs[exponents[::-1]] += (-1)**(word[a] > word[b])
        polynomials.append(coeffs)
    f = {(0, 1, 2): 1, (0, 2, 1): 1, (1, 2, 0): 1, (2, 1, 0): 1}
    other = {**f, (0, 2, 1): 3, (1, 2, 0): 3, (0, 3, 0): 6, (1, 1, 1): 2}
    assert polynomials == [Counter(f), Counter(other), Counter({a: -2*c for a, c in f.items()})]
    return {tuple(i for i, power in enumerate(powers) for _ in range(power)): v for powers, v in f.items()}


def pair_gram(n):
    c = (n-3)*(n-4)
    scale = Fraction((n-1)*(n-2), 6)
    return (
        scale,
        scale * Fraction(n-5, 30),
        scale * Fraction(7*n**4 - 50*n**3 + 263*n*n - 856*n + 840, 2520*c),
    )


def check_pair_gram():
    unit, f = {(): 1}, pair_interleavings()
    groups = [(unit, unit), (unit, f), (f, f)]
    grams = [gap_gram(a, b, 2, min(len(next(iter(a))), len(next(iter(b))))) for a, b in groups]
    assert grams == [([1], [2, 2]), ([4], [20, 20]), ([112, 142, 50, 4], [840, 1680, 1050, 220, 10])]
    for n in range(5, 12):
        c = (n-3)*(n-4)
        for j, ((a, b), (raw, down)) in enumerate(zip(groups, grams)):
            degree = len(next(iter(a))) + len(next(iter(b)))
            ordinary = sum(coef*comb(n, 2+degree-t) for t, coef in enumerate(raw))
            contracted = sum(coef*comb(n, 3+degree-t) for t, coef in enumerate(down))
            assert (ordinary - Fraction(contracted, n))/c**j == pair_gram(n)[j]
    print('Ordinary pair witness: direct interleaving coefficients and exact projected Gram identities.')


def check_exceptions():
    cases = []
    for d in range(1, 6):
        constant = 48 - d*(14-d)
        for big_k in range(3, constant + 1):
            if constant % big_k:
                continue
            n_plus_one, remainder = divmod(12*big_k**2 - constant, d*big_k)
            if not remainder and n_plus_one > 2*big_k:
                cases.append((big_k - 2, n_plus_one - 1))
    expected = [(1, 6), (1, 13), (2, 20), (3, 18), (3, 52), (4, 33), (5, 78), (10, 70), (33, 418)]
    assert sorted(cases) == expected
    for k, n in expected:
        a = Fraction(n*(n-1), 8) + Fraction(k*(n*n-2*n+3), 36)
        trace, det = trace_and_det((a, Fraction(k, 2), 3*k), pair_gram(n))
        disc = trace*trace - 4*det
        assert det > 0 and disc > 0
        assert any(isqrt(s)**2 != s for s in (disc.numerator, disc.denominator))
        print(f'Padded exception k={k}, n={n}: ordinary pair discriminant {disc}.')


if __name__ == '__main__':
    check_padded_gram()
    check_padded_discriminant()
    check_direct_padded()
    check_unpadded()
    check_pair_gram()
    check_exceptions()
