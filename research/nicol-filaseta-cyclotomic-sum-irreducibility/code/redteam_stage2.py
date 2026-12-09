"""Independent checks of the stage-2 seed and ternary collision formulas."""

from collections import Counter
from itertools import combinations
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def expand(exponents):
    """Expand a product of (1+x^e), retaining exact multiplicities."""
    coefficients = Counter({0: 1})
    for e in exponents:
        coefficients.update({j + e: c for j, c in coefficients.items()})
    return coefficients


def seed_polynomial():
    """Construct Phi_105(-x)+1 by triangular inversion of its divisor product."""
    numerator = expand([3, 5, 7, 105])
    denominator = expand([1, 15, 21, 35])
    degree = max(numerator) - max(denominator)
    coefficients = []
    for j in range(degree + 1):
        coefficients.append(numerator[j] - sum(
            c * coefficients[j - e] for e, c in denominator.items() if 0 < e <= j
        ))
    convolution = Counter()
    for j, a in enumerate(coefficients):
        for e, b in denominator.items():
            convolution[j + e] += a * b
    assert convolution == numerator and coefficients[-1] == coefficients[0] == 1
    assert (sum(c * c for c in numerator.values()),
            sum(c * c for c in denominator.values()),
            sum(c * denominator[e] for e, c in numerator.items())) == (16, 18, 2)
    coefficients[0] += 1
    return coefficients


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def divmod_mod(f, g, p):
    f = trim([c % p for c in f])
    q = [0] * max(0, len(f) - len(g) + 1)
    inverse = pow(g[-1], -1, p)
    while len(f) >= len(g):
        shift = len(f) - len(g)
        q[shift] = f[-1] * inverse % p
        for i, a in enumerate(g, shift):
            f[i] = (f[i] - q[shift] * a) % p
        trim(f)
    return trim(q), f


def gcd(f, g, p):
    while g:
        f, g = g, divmod_mod(f, g, p)[1]
    return [c * pow(f[-1], -1, p) % p for c in f]


def berlekamp_basis(f, p):
    """Nullspace of Frobenius minus the identity, in the monomial basis."""
    n = len(f) - 1
    matrix = [[0] * n for _ in range(n)]
    for j in range(n):
        _, remainder = divmod_mod([0] * (j * p) + [1], f, p)
        for i, a in enumerate(remainder):
            matrix[i][j] = a
        matrix[j][j] = (matrix[j][j] - 1) % p
    pivots = []
    for j in range(n):
        row = len(pivots)
        pivot = next((i for i in range(row, n) if matrix[i][j]), None)
        if pivot is None:
            continue
        matrix[row], matrix[pivot] = matrix[pivot], matrix[row]
        inverse = pow(matrix[row][j], -1, p)
        matrix[row] = [c * inverse % p for c in matrix[row]]
        for i in range(n):
            if i != row and matrix[i][j]:
                scale = matrix[i][j]
                matrix[i] = [(a - scale * b) % p for a, b in zip(matrix[i], matrix[row])]
        pivots.append(j)
    basis = []
    for j in sorted(set(range(n)) - set(pivots)):
        vector = [0] * n
        vector[j] = 1
        for i, pivot in enumerate(pivots):
            vector[pivot] = -matrix[i][j] % p
        basis.append(vector)
    return basis


def berlekamp(f, p):
    reduced = [a % p for a in f]
    derivative = trim([j * a % p for j, a in enumerate(reduced)][1:])
    assert gcd(reduced, derivative, p) == [1]
    basis = berlekamp_basis(reduced, p)
    factors = [reduced]
    for vector in basis:
        split = []
        for a in range(p):
            const = vector[:]
            const[0] = (const[0] - a) % p
            split.extend(gcd(factor, trim(const), p) if const else factor for factor in factors)
        factors = [factor for factor in split if len(factor) > 1]
    assert len(factors) == len(basis)  # Squarefree, so the nullity counts irreducibles.
    remaining = reduced
    for factor in factors:
        remaining, remainder = divmod_mod(remaining, factor, p)
        assert not remainder
    assert remaining == [1]
    return sorted(len(factor) - 1 for factor in factors)


def collision_test():
    """Check every short box triple plus candidates adjacent to each equality."""
    small = [p for p in range(3, 102, 2) if prime(p)]
    triples = set(combinations(small, 3))
    for p, q in combinations([p for p in range(3, 300, 2) if prime(p)], 2):
        pq = p * q
        targets = (pq + 1 - p, pq + 1 - q, pq - p - q,
                   (pq + 1) // (q - p), (pq - 1) // (q - p))
        for target in targets:
            for r in range(max(q + 1, target - 3), target + 4):
                if prime(r):
                    triples.add((p, q, r))
    hits = [0] * 5
    norms = Counter()
    double_hits = []
    for p, q, r in sorted(triples):
        a, b = [[], []]
        # Assign divisors by the parity of the number of primes omitted.
        for size in range(4):
            for factors in combinations((p, q, r), size):
                (a if (3 - size) % 2 == 0 else b).append(prod(factors))
        left, right = expand(a), expand(b)
        cross = (left.keys() & right.keys()) - {0}
        internal = {e for e, c in right.items() if c > 1}
        cases = (r == p * q + 1 - p, r == p * q + 1 - q, r == p * q - p - q,
                 r * (q - p) == p * q + 1, r * (q - p) == p * q - 1)
        assert max(left.values()) == 1 and len(cross) == sum(cases[:3])
        assert max(right.values()) <= 2 and len(internal) == sum(cases[3:])
        assert not cross & internal
        assert not any(cases) or r <= p * q + 1
        norm = sum(c * c for c in (left + right).values())
        assert norm == 34 + 2 * sum(cases) <= 38
        norms[norm] += 1
        for i, outcome in enumerate(cases):
            hits[i] += outcome
        if sum(cases) == 2:
            double_hits.append((p, q, r))
    assert hits[3] == 0 and all(hits[i] for i in (0, 1, 2, 4))
    assert (3, 5, 7) in double_hits
    print(f"Ternary triples: {len(triples)}; equality counts: {hits}; norms: {sorted(norms.items())}")
    print(f"First simultaneous collisions: {double_hits[:5]}")


if __name__ == "__main__":
    f = seed_polynomial()
    allowed = []
    for p in (3, 11):
        degrees = berlekamp(f, p)
        sums = {0}
        for degree in degrees:
            sums |= {i + degree for i in sums}
        allowed.append({i for i in sums if 0 < i <= (len(f) - 1) // 2})
        print(f"mod {p}: {degrees}; possible smaller degrees: {sorted(allowed[-1])}")
    assert not allowed[0] & allowed[1]
    collision_test()
