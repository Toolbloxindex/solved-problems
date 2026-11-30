"""Exact spot checks of the written proof; no project libraries required."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, factorial, prod


def cut_counts(r, n, shifted):
    predecessors = []
    for i in range(r):
        for j in range(n):
            coordinates = [(i, j - 1), (i - 1, j)]
            if shifted:
                coordinates.extend([(i - 1, j - 1), (i - 1, j + 1)])
            predecessors.append(sum(1 << (a * n + b) for a, b in coordinates
                                    if 0 <= a < r and 0 <= b < n))
    full = (1 << (r * n)) - 1

    def successors(mask):
        for cell, needs in enumerate(predecessors):
            bit = 1 << cell
            if not mask & bit and mask & needs == needs:
                yield mask | bit

    @cache
    def suffixes(mask):
        if mask == full:
            return 1
        return sum(suffixes(new) for new in successors(mask))

    total = suffixes(0)
    front = {0: 1}
    cuts = {}
    for k in range(r * n + 1):
        next_front = Counter()
        for mask, prefix in front.items():
            lengths = tuple(((mask >> (i * n)) & ((1 << n) - 1)).bit_count()
                            for i in range(r))
            assert lengths not in cuts
            cuts[lengths] = Fraction(comb(r * n, k) * prefix * suffixes(mask), 2 ** (r * n))
            for new in successors(mask):
                next_front[new] += prefix
        front = next_front
    assert sum(cuts.values()) == total
    return total, cuts


def weight(n, sites):
    return prod(comb(n, x) for x in sites) * prod((a - b)**2 for a, b in combinations(sites, 2))


def inverse_product(n, sites):
    return prod(Fraction(n**2, (a + b) * (2 * n - a - b))
                for a, b in combinations(sites, 2))


def check_cut(r, n):
    ordinary, _ = cut_counts(r, n, False)
    smaller, smaller_cuts = cut_counts(r, n - r + 1, False)
    shifted, shifted_cuts = cut_counts(r, n, True)
    c = comb(r, 2)
    strict = {x: count for x, count in shifted_cuts.items() if len(set(x)) == r}
    exceptional = sum(shifted_cuts.values()) - sum(strict.values())
    assert exceptional > 0
    assert exceptional <= Fraction(2 * r * (2 * r - 1)**(r * n), 2**(r * n))
    expectation = 0
    assert len(strict) == len(smaller_cuts) == comb(n + 1, r)
    for mu, cut in smaller_cuts.items():
        sites = tuple(x + r - 1 - i for i, x in enumerate(mu))
        w = weight(n, sites)
        m = n - r + 1
        assert cut == Fraction(factorial(r * m) * w, 2**(r * m) * factorial(n)**r)
        f = inverse_product(n, sites)
        assert strict[sites] == Fraction(factorial(r * n) * w, 2**(r * n) * factorial(n)**r * n**(2 * c)) * f
        expectation += cut * f / smaller
    prefactor = prod(Fraction(n + i - j, n) for i in range(r) for j in range(r - 1))
    assert 4**c * Fraction(shifted - exceptional, ordinary) == prefactor * expectation
    return shifted, ordinary, exceptional


def edge_squared(n, k):
    return Fraction(k * (n + 1 - k), 4)


def krawtchouk(n, k, x):
    return sum((-1)**(k-j) * comb(x, j) * comb(n-x, k-j)
               for j in range(max(0, k - n + x), min(k, x) + 1))


def determinant(matrix):
    matrix = [list(map(Fraction, row)) for row in matrix]
    value = 1
    for i, row in enumerate(matrix):
        pivot = row[i]
        assert pivot > 0
        value *= pivot
        for other in matrix[i + 1:]:
            multiple = other[i] / pivot
            for j in range(i + 1, len(row)):
                other[j] -= multiple * row[j]
    return value


def check_ensemble(r, n):
    mass_by_shift = Counter()
    mass = first = second = 0
    tilted_mass = 0
    clip_squared = max(1, n // 3)**2
    multipliers = [1 + Fraction(min((2 * x - n)**2, clip_squared), n**2) for x in range(n+1)]
    for sites in combinations(range(n + 1), r):
        w = weight(n, sites)
        sum_squares = sum((2 * x - n)**2 for x in sites)
        mass += w
        first += w * sum_squares
        second += w * sum_squares**2
        mass_by_shift[sum(sites) - comb(r, 2)] += w
        tilted_mass += w * prod(multipliers[x] for x in sites)
    b = r * (n - r + 1)
    assert set(mass_by_shift) == set(range(b + 1))
    assert all(Fraction(mass_by_shift[k], mass) == Fraction(comb(b, k), 2**b) for k in range(b + 1))
    mean = Fraction(first, 4 * mass)
    variance = Fraction(second, 16 * mass) - mean**2
    lower = edge_squared(n, r) * edge_squared(n, r-1)
    upper = edge_squared(n, r) * edge_squared(n, r+1)
    assert mean == Fraction(r*r*n, 4) - Fraction(r * (r-1) * (2*r-1), 12)
    assert variance == lower + upper
    assert variance != lower and variance != upper

    polys = [[krawtchouk(n, k, x) for x in range(n+1)] for k in range(r)]
    # Change basis without square roots. Rows are divided by the known squared norms.
    matrix = [[sum(Fraction(comb(n, x) * u[x] * v[x], 2**n * comb(n, i)) * multipliers[x]
                   for x in range(n+1)) for v in polys] for i, u in enumerate(polys)]
    observed = Fraction(tilted_mass, mass)
    assert observed == determinant(matrix)
    assert 1 <= observed <= prod(matrix[i][i] for i in range(r))
    return lower, upper


def check_endpoints():
    for n in (8, 17, 64, 257):
        # Swap near-empty and near-full, and allow them simultaneously.
        for pair in [(0, 1), (n-1, n), (0, 2), (n-2, n), (0, n), (1, n-1)]:
            f = inverse_product(n, pair)
            top = Fraction(n*n, 2*n-1)
            assert f <= top <= n
            assert (f == top) == (sum(pair) in (1, 2*n-1))
        both = (0, 1, n-1, n)
        assert inverse_product(n, both) == (Fraction(n*n, 2*n-1)**2
                                            * Fraction(n*n, n*n-1)**2)

    # The clipped integrand is an upper bound only after restricting to the good event.
    n, sites, cutoff = 64, (0, 1, 63, 64), 16
    p1 = sum(Fraction(2*x-n, 2) for x in sites)
    clipped_u = Fraction((len(sites)-2) * sum(min(Fraction((2*x-n)**2, 4), cutoff**2)
                                             for x in sites), n*n)
    assert p1 == 0 and clipped_u == Fraction(1, 2)
    assert inverse_product(n, sites) > 1000
    print(f'Endpoint witness r=4 n=64 sites={sites}: F={inverse_product(n, sites)}, clipped U={clipped_u}, V=0.')


def main():
    source_controls = {(2, 6): 42, (3, 4): 29, (3, 6): 3532, (4, 4): 169,
                       (4, 5): 6392, (5, 3): 16, (5, 4): 985, (6, 4): 5741}
    cases = [(r, n) for r in range(2, 7) for n in range(max(1, r-1), 9)]
    for r, n in cases:
        t, h, bad = check_cut(r, n)
        if (r, n) in source_controls:
            assert t == source_controls[r, n]
        if r == 2:
            assert Fraction(t, h) == Fraction(n+1, 2 * (2*n-1))
        if (r, n) == (2, 8):
            assert bad == Fraction(429, 32768)
    # Thin published checks are independent of the smaller-rectangle bijection.
    for (r, n), count in source_controls.items():
        assert cut_counts(r, n, True)[0] == count
    print(f'{len(cases)} literal poset tests compared every cut weight, exceptional mass and total normalization.')
    for r in range(2, 7):
        for n in range(r+1, r+5):
            lower, upper = check_ensemble(r, n)
            if (r, n) == (4, 8):
                print(f'At r=4 n=8 the p2 variance has contributions {lower} and {upper}; centered rank variance is 5.')
    print('20 ensembles: full binomial rank law, both variance terms and clipped weighted Gram determinants.')
    check_endpoints()
    print('PASS')


if __name__ == '__main__':
    main()
