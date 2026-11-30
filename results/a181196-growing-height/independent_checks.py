"""Exact small-instance checks for the written sublinear-height bound."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, factorial, prod


def pair_factor(width, x, z):
    return Fraction(width**2, (x + z) * (2 * width - x - z))


def endpoint_control():
    words = []
    for top in combinations(range(1, 7), 3):
        bottom = sorted(set(range(1, 7)).difference(top))
        if all(a < b for a, b in zip(top, bottom)):
            words.append((top, bottom))
    assert len(words) == 5
    assert sorted(bottom[0] for _, bottom in words) == [2, 2, 3, 3, 4]
    empty = sum(comb(6, k) for _, bottom in words for k in range(bottom[0]))
    full = sum(comb(6, k) for top, _ in words for k in range(top[-1], 7))
    mass = Fraction(empty, len(words) * 2**6)
    assert empty == full == 100
    assert mass == Fraction(5, 16)
    strict_lattice = Fraction(sum(comb(3, j) for j in range(2)), 2**3)
    smaller_width = Fraction(sum(comb(2, j) for j in range(2)), 2**2)
    assert strict_lattice == Fraction(1, 2)
    assert smaller_width == Fraction(3, 4)
    both = sum(comb(6, k) for top, bottom in words for k in range(top[-1], bottom[0]))
    assert Fraction(both, len(words) * 2**6) == Fraction(1, 16)
    restricted_count = sum(all(a < b for a, b in zip(top[1:], bottom)) for top, bottom in words)
    assert Fraction(restricted_count, len(words)) == Fraction(2, 5)
    return mass


def literal_cut_counts(rows, width, diagonals):
    """Count prefix and suffix extensions from the four cell directions."""
    start = (0,) * rows
    end = (width,) * rows
    directions = ((0, -1), (-1, 0), (-1, -1), (-1, 1)) if diagonals else (
        (0, -1), (-1, 0)
    )

    @cache
    def successors(shape):
        result = []
        for i, j in enumerate(shape):
            if j == width:
                continue
            predecessors = ((i + di, j + dj) for di, dj in directions)
            inside = ((a, b) for a, b in predecessors if 0 <= a < rows and 0 <= b < width)
            if all(shape[a] > b for a, b in inside):
                result.append(shape[:i] + (j + 1,) + shape[i + 1:])
        return result

    @cache
    def suffix(shape):
        if shape == end:
            return 1
        return sum(suffix(child) for child in successors(shape))

    weighted = Counter()
    prefix = {start: 1}
    for k in range(rows * width + 1):
        next_prefix = Counter()
        for shape, count in prefix.items():
            weighted[shape] = count * suffix(shape) * Fraction(comb(rows * width, k), 2 ** (rows * width))
            for child in successors(shape):
                next_prefix[child] += count
        prefix = next_prefix
    assert sum(weighted.values()) == suffix(start)
    return suffix(start), weighted


def interleaving_controls():
    checked = 0
    for r in range(2, 5):
        for n in range(r, 8):
            t, restricted = literal_cut_counts(r, n, True)
            h, _ = literal_cut_counts(r, n, False)
            ts, _ = literal_cut_counts(r - 1, n, True)
            hs, _ = literal_cut_counts(r - 1, n, False)
            rn = r * n
            tied = 0
            for shape, weight in restricted.items():
                if len(set(shape)) < r:
                    assert shape[-1] == 0 or shape[0] == n
                    tied += weight
            disjoint = sum(comb(rn, k) * comb(rn - k, n) for k in range(rn + 1))
            assert disjoint == 2 ** (rn - n) * comb(rn, n)
            assert tied <= Fraction(2 * disjoint, 2**rn) * ts
            assert Fraction(comb(rn, n) * hs, h) == comb(n + r - 1, r - 1)
            beta = Fraction(2 * 4**(r-1) * comb(n + r - 1, r - 1), 2**n)
            strict = Fraction((t - tied) * 4**comb(r, 2), h)
            ratio = Fraction(t * 4**comb(r, 2), h)
            assert strict <= ratio <= strict + beta * Fraction(ts * 4**comb(r-1, 2), hs)
            ensemble_total = 0
            ensemble_weighted = 0
            for sites in combinations(range(n + 1), r):
                pairs = tuple(combinations(sites, 2))
                weight = prod(comb(n, x) for x in sites) * prod((x-z)**2 for x, z in pairs)
                ensemble_total += weight
                ensemble_weighted += weight * prod(pair_factor(n, x, z) for x, z in pairs)
            prefactor = prod(Fraction(n + i - j, n) for i in range(r) for j in range(r - 1))
            assert strict == prefactor * ensemble_weighted / ensemble_total
            checked += 1
    return checked


def outlier_controls():
    n = 64
    sites = (0, 1, 2, 62, 63, 64)
    left = sites[:3]
    right = sites[3:]
    same = [pair_factor(n, x, z) for end in (left, right) for x, z in combinations(end, 2)]
    opposite = [pair_factor(n, x, z) for x in left for z in right]
    assert len(same) == 6 and len(opposite) == 9
    assert same.count(Fraction(4096, 127)) == 2
    assert max(opposite) == Fraction(1024, 1023)
    assert prod(same + opposite) <= n**15
    single = (0, 31, 32, 33)
    assert sum(abs(2*x - n) > n//2 for x in single) == 1
    assert prod(pair_factor(n, x, z) for x, z in combinations(single, 2)) > 1

    checked = 0
    for n in range(4, 14):
        for r in range(2, min(6, n + 1)):
            masses = Counter()
            largest_incident_product = Fraction((2*n)**(r-1), factorial(r-1))
            for sites in combinations(range(n + 1), r):
                pairs = list(combinations(sites, 2))
                mass = prod(comb(n, x) for x in sites) * prod((x-z)**2 for x, z in pairs)
                far = tuple(x for x in sites if abs(2*x-n)*2 > n)
                k = len(far)
                masses[k] += mass
                factors = {pair: pair_factor(n, *pair) for pair in pairs}
                assert prod(factors.values()) <= Fraction(16, 7)**(len(pairs)-comb(k, 2)) * n**comb(k, 2)
                for x in sites:
                    incident = prod(factor for pair, factor in factors.items() if x in pair)
                    assert incident <= largest_incident_product
                marked = prod(factor for pair, factor in factors.items() if any(x in far for x in pair))
                assert marked <= largest_incident_product**k
            mu = Fraction(sum(k*mass for k, mass in masses.items()), sum(masses.values()))
            for rest in combinations(range(n+1), r-1):
                weights = {
                    x: comb(n, x)*prod((x-z)**2 for z in rest)
                    for x in range(n+1)
                }
                far_weight = sum(w for x, w in weights.items() if abs(2*x-n)*2 > n)
                assert Fraction(far_weight, sum(weights.values())) <= mu
            checked += 1
    return checked, prod(same + opposite)


def matrix_controls():
    """Use the unnormalized elementary symmetric basis and 2J over the integers."""
    def apply_square(vector, degrees, n):
        def apply(vector):
            target = [0] * degrees
            for i, value in enumerate(vector):
                if i + 1 < degrees:
                    target[i + 1] += (i + 1) * value
                if i:
                    target[i - 1] += (n + 1 - i) * value
            return target

        return apply(apply(vector))

    checked = 0
    for n in range(5, 17):
        for r in range(2, 6):
            for d in range(r, min(r+3, n+1)):
                gap = d - r
                full = [[int(i == j) for i in range(n+1)] for j in range(r)]
                cut = [vector[:d] for vector in full]
                for k in range(1, gap + 2):
                    full = [apply_square(vector, n+1, n) for vector in full]
                    cut = [apply_square(vector, d, n) for vector in cut]
                    assert sum(full[j][j] for j in range(r)) <= r * (4*n*(r+2*k))**k
                    if k <= gap:
                        assert [v[:r] for v in full] == [v[:r] for v in cut]
                    else:
                        # At first leakage there is one path out and back, from degree r-1.
                        edge_product = prod(i*(n+1-i) for i in range(r, d+1))
                        assert sum(full[j][j]-cut[j][j] for j in range(r)) == edge_product
                checked += 1
    return checked


if __name__ == "__main__":
    print(f"Two-row width-three ordinary endpoint mass: {endpoint_control()} (joint mass 1/16).")
    print(f"{interleaving_controls()} literal rectangles pass the strict-cut identity and tied-cut recursion.")
    ensembles, witness = outlier_controls()
    print(f"{ensembles} ensembles pass both pair bounds and all conditional single-site tests.")
    print(f"Width 64 with three sites at each end gives product {witness}.")
    print(f"{matrix_controls()} truncations pass block matching and the first leaking-walk test.")
    print("PASS")
