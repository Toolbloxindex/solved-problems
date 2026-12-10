"""Exact replay for the size-four block and doubles spectral theorem."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, isqrt


def placements(sizes, positions):
    """Image lists of all increasing placements of labelled blocks."""
    if not sizes:
        yield ()
        return
    for first in combinations(positions, sizes[0]):
        remaining = tuple(p for p in positions if p not in first)
        for rest in placements(sizes[1:], remaining):
            yield first + rest


@cache
def signed_terms(sizes, first, second):
    """Coefficients of the unnormalized, reversal-even pair marginal."""
    terms = Counter()
    for placement in placements(sizes, tuple(range(sum(sizes)))):
        a, b = sorted((placement[first], placement[second]))
        sign = 1 if a == placement[first] else -1
        gaps = (a, b - a - 1, sum(sizes) - b - 1)
        terms[gaps] += sign
        terms[gaps[::-1]] -= sign
    return tuple((gaps, Fraction(value, 2)) for gaps, value in terms.items() if value)


def marginal(column, gaps):
    x, y, z = gaps
    return sum(weight * comb(x, a) * comb(y, b) * comb(z, c)
               for (a, b, c), weight in column)


def column_table(n):
    zero_types = (
        ((1, 1), ((0, 1),)),
        ((1, 2), ((0, 1), (0, 2))),
        ((2,), ((0, 1),)),
        ((2, 2), tuple(product(range(2), range(2, 4)))),
    )
    for sizes, pairs in zero_types:
        for i, j in pairs:
            yield signed_terms(sizes, i, j), 1, 0, 0

    for (i, j), a in zip(combinations(range(4), 2), (n-2, -2, 0, 0, 2, 2-n)):
        yield signed_terms((4,), i, j), n-4, a, 0
    for j, a in enumerate((1, -1, -1, 1), 1):
        yield signed_terms((1, 4), 0, j), 1, a, 0

    d = n - 5
    types = ((0, 1), (d, -3), (-2*d, 3), (d, -1))
    for i, row in enumerate((types, types[::-1])):
        for j, (a, b) in enumerate(row, 2):
            yield signed_terms((2, 4), i, j), 1, a, b


def check_columns():
    a_col = signed_terms((1, 4), 0, 1)
    b_col = signed_terms((2, 4), 0, 2)
    checks = 0
    for a, b, c, d in product(range(6), repeat=4):
        if a + b + c + d > 5:
            continue
        a += 3
        n = a + b + c + d + 3
        ij, jl, il = (a, b, c+d+1), (a+b+1, c, d), (a, b+c+1, d)
        def curl(column):
            return marginal(column, ij) + marginal(column, jl) - marginal(column, il)
        x, y = curl(a_col), curl(b_col)
        for column, denominator, alpha, beta in column_table(n):
            assert denominator*curl(column) == alpha*x + beta*y, (a, b, c, d, column)
            checks += 1
    assert checks == 126 * 26
    print(f"26 projected column identities, each on a 126-point degree-certifying simplex.")


def project(column, n):
    down = [0] * n
    for (i, j), value in column.items():
        down[i] -= value
        down[j] += value
    return {pair: value + Fraction(down[pair[0]] - down[pair[1]], n)
            for pair, value in column.items()}


def dot(left, right):
    return sum(a * right[pair] for pair, a in left.items())


def gram_basis(n):
    projected = []
    for sizes, j in [((1, 4), 1), ((2, 4), 2)]:
        column = signed_terms(sizes, 0, j)
        projected.append(project({
            (i, j): marginal(column, (i, j-i-1, n-j-1))
            for i, j in combinations(range(n), 2)
        }, n))
    return projected


def discriminant(n, k):
    x = 1323*(n-2)*(n-4)*(n-5) - 2*k*(6*n**3 + 79*n*n - 349*n - 336)
    h = 60*n*(n+2)*(n+3)*(27*n-112)*(n-4)*(n-5)
    return x*x + h*k*k


def geometry(n):
    r = Fraction(42-n, 84)
    j = Fraction(n*(n+2)*(n+3)*(27*n-112), 105840*(n-4)*(n-5))
    g = Fraction((n+1)*(n-1)*(n-2)*(n-3)*(n-4)**2, 480)
    return r, j, g


def check_gram():
    for n in range(6, 18):
        d = n - 5
        a, b = gram_basis(n)
        r, j, g = geometry(n)
        assert dot(a, a) == g
        assert dot(a, b) == g*d*r
        assert dot(b, b) == g*d*d*(r*r+j)
    print("Three Gram identities on 12 points, certifying degree at most 11 after clearing n.")


def check_discriminant():
    for n in range(6, 13):
        _, j, _ = geometry(n)
        factor = Fraction(2646*(n-4)*(n-5), n)
        for k in range(3):
            a = Fraction(n*(n-2), 2) + Fraction(5*k*n*n, 882)
            b = Fraction(-10*k*n, 21)
            c = 40*k
            expected = factor**2*((a-c*j)**2 + 4*b*b*j)
            assert discriminant(n, k) == expected
    print("Discriminant identity on a 7 by 3 degree-certifying grid.")


def check_direct_placements():
    for k, m in [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1)]:
        sizes = (1,)*m + (2,)*k + (4,)
        n = sum(sizes)
        pairs = tuple(combinations(range(n), 2))
        counts = {pair: Counter() for pair in pairs}
        words = tuple(placements(sizes, tuple(range(n))))
        scale = Fraction(15*comb(n, 6), len(words))
        for word in words:
            for i, j in pairs:
                a, b = sorted((word[i], word[j]))
                counts[i, j][a, b] += 1 if a == word[i] else -1
        columns = [project({
            (i, j): scale*(col[i, j] - col[n-1-j, n-1-i])/2
            for i, j in pairs
        }, n) for col in counts.values()]
        a, b = gram_basis(n)
        aa, ab, bb = dot(a, a), dot(a, b), dot(b, b)
        det = aa*bb - ab*ab
        for col in columns:
            u, v = dot(a, col), dot(b, col)
            x, y = (u*bb - v*ab)/det, (v*aa - u*ab)/det
            assert all(col[pair] == x*a[pair] + y*b[pair] for pair in pairs)
        r, j, g = geometry(n)
        geometric_scale = (n-5)**2*g
        w11 = Fraction(n*(n-2), 2) + Fraction(5*k*n*n, 882)
        w12 = Fraction(-10*k*n, 21)
        w22 = 40*k
        trace = sum(dot(col, col) for col in columns)
        second_moment = sum(dot(left, right)**2 for left in columns for right in columns)
        actual = 2*second_moment - trace**2
        expected = geometric_scale**2*((w11-w22*j)**2 + 4*w12*w12*j)
        factor = Fraction(2646*(n-4)*(n-5), n)
        assert trace == geometric_scale*(w11+w22*j)
        assert actual == expected == geometric_scale**2*discriminant(n, k)/factor**2
    print("Five full placement comparisons verified the span, trace and discriminant.")


def fixed_discriminant(n, m):
    """Substitute twice the number of doubles by n-m-4."""
    a = n - m - 4
    x = 1323*(n-2)*(n-4)*(n-5) - a*(6*n**3 + 79*n*n - 349*n - 336)
    return x*x + 15*a*a*n*(n+2)*(n+3)*(27*n-112)*(n-4)*(n-5)


def quartic_times_eight(n, m):
    return (
        168*n**4 - (168*m+4144)*n**3 + (448*m+292964)*n**2
        + (306572*m+406448)*n + 306180*m*m + 6693288*m - 184864813
    )


def cubic(n, m):
    if m == 0:
        return 21*n**3 - 434*n*n + Fraction(69769*n, 2) + 190344
    return 21*n**3 - 434*n*n + Fraction(69013*n, 2) + 261660


def deficit(n, m):
    if m == 0:
        return Fraction(3754249905*n*n, 4) + 13522112520*n + 36046801980
    return Fraction(3515377845*n*n, 4) + 18223886940*n + 68346709200


def check_arithmetic_identities():
    for m in range(5):
        residuals = [64*fixed_discriminant(n, m) - quartic_times_eight(n, m)**2
                     for n in range(9)]
        for _ in range(4):
            residuals = [b-a for a, b in zip(residuals, residuals[1:])]
        assert residuals == [0]*5

    for m in (0, 1):
        for n in range(9):
            assert fixed_discriminant(n, m) == (n-4-m)**2*(cubic(n, m)**2-deficit(n, m))
    print("The degree-three remainder and the two cubic square approximations are certified.")


def reduced_discriminant(n, m):
    """The integer sextics obtained by removing the square factor."""
    coefficients = (
        (441, -18228, 1653505, -22285298, 113147272, -242001984, 184036356),
        (441, -18228, 1637629, -18961922, 84733201, -165945360, 119246400),
    )
    value = 0
    for a in coefficients[m]:
        value = n*value + a
    return value


def check_small_singleton_counts(limit=50_000_000):
    primes = tuple(p for p in range(11, 200) if all(p%d for d in range(2, isqrt(p)+1)))
    for m in (0, 1):
        for n in range(9):
            assert reduced_discriminant(n, m) == cubic(n, m)**2 - deficit(n, m)
        minimum = m + 6
        size = (limit-1-minimum)//2 + 1
        candidates = bytearray(b'\x01') * size
        for prime in primes:
            squares = {i*i % prime for i in range(prime)}
            for residue in range(prime):
                n = minimum + 2*residue
                if reduced_discriminant(n, m) % prime not in squares:
                    count = len(range(residue, size, prime))
                    candidates[residue::prime] = bytes(count)
        survivors = 0
        index = candidates.find(b'\x01')
        while index >= 0:
            n = minimum + 2*index
            value = reduced_discriminant(n, m)
            assert isqrt(value)**2 != value, (m, n, value)
            survivors += 1
            index = candidates.find(b'\x01', index + 1)
        print(f"m={m}: {size:,} admissible n below {limit:,}, {survivors:,} survivors, no squares.")


if __name__ == "__main__":
    check_columns()
    check_gram()
    check_discriminant()
    check_direct_placements()
    check_arithmetic_identities()
    check_small_singleton_counts()
