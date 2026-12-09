"""Exact independent controls for the sparse nondegeneracy review."""

from fractions import Fraction
from math import prod


def rank(rows):
    matrix = [list(map(Fraction, row)) for row in rows]
    pivot = 0
    for column in range(len(matrix[0])):
        row = next((i for i in range(pivot, len(matrix)) if matrix[i][column]), None)
        if row is None:
            continue
        matrix[pivot], matrix[row] = matrix[row], matrix[pivot]
        for i in range(pivot + 1, len(matrix)):
            ratio = matrix[i][column] / matrix[pivot][column]
            for j in range(column, len(matrix[i])):
                matrix[i][j] -= ratio * matrix[pivot][j]
        pivot += 1
    return pivot


def log_jacobian(sources, vectors, rates, x):
    flux = [k * prod(xi**exponent for xi, exponent in zip(x, source, strict=True))
            for k, source in zip(rates, sources, strict=True)]
    directions = list(zip(*vectors, strict=True))
    assert all(sum(a * b for a, b in zip(row, flux, strict=True)) == 0
               for row in directions)
    return [[sum(v * monomial * a for v, monomial, a in zip(row, flux, exponents, strict=True))
             for exponents in zip(*sources, strict=True)] for row in directions]


def mixed_exponent_fold():
    q = (-1, -1, 0, 1, 2, 2)
    ell = (1, -1, 1, -1, 1, -1)
    sources = (
        (3, 3, 3, 3, 3, 3), (3, 4, 3, 4, 3, 3), (4, 3, 3, 4, 3, 3),
        (2, 4, 3, 3, 3, 3), (3, 3, 4, 3, 3, 3), (5, 3, 3, 3, 4, 3),
        (3, 3, 3, 3, 2, 4),
    )
    basis = [tuple(-ell[j] if i == 0 else int(i == j) for i in range(6))
             for j in range(1, 6)]
    vectors = [basis[0], basis[0]]
    vectors.extend(tuple(b - a for a, b in zip(left, right, strict=True))
                   for left, right in zip(basis[:-1], basis[1:], strict=True))
    vectors.append(tuple(-v for v in basis[-1]))
    assert rank(vectors) == 5
    assert all(sum(a * b for a, b in zip(ell, direction, strict=True)) == 0
               for direction in vectors)
    assert all(a + b >= 0 for source, direction in zip(sources, vectors, strict=True)
               for a, b in zip(source, direction, strict=True))
    assert len(set(sources)) == 7
    assert rank([[x - y for x, y in zip(a, sources[0], strict=True)]
                 for a in sources[1:]]) == 5
    # The affine relation a1+a2=a3+a4 makes the flux condition quadratic.
    assert all(a + b == c + d for a, b, c, d in zip(*sources[:4], strict=True))
    assert len({sum(a * e for a, e in zip(source, q, strict=True))
                for source in sources}) == 1

    scale = [Fraction(1, 16**(e*e)) for e in q]
    scale[-1] /= 8
    level = Fraction(1, 2)
    for t, expected_rank in ((Fraction(1, 2), 4), (Fraction(1, 3), 5), (Fraction(2, 3), 5)):
        raw_rates = (1, t*(1-t), 1, 1, 1, 1, 1)
        rates = [k / prod(s**a for s, a in zip(scale, source, strict=True))
                 for k, source in zip(raw_rates, sources, strict=True)]
        point = [a*b for a, b in zip(scale, (1, 1/t, 1/t, 1/t, 1/t, 1/t**2), strict=True)]
        jacobian = log_jacobian(sources, vectors, rates, point)
        assert rank(jacobian) == expected_rank
        assert all(sum(a*b for a, b in zip(row, q, strict=True)) == 0 for row in jacobian)
        polynomial = [Fraction(0) for _ in range(4)]
        polynomial[1] = -level
        for a, x, e in zip(ell, point, q, strict=True):
            polynomial[e+1] += a*x
        # This is z times the class residual. Its cubic degree and the
        # three disjoint strict sign brackets force three simple roots.
        expected = (-1, 1, -1, 1)
        for e, sign in zip(range(-1, 3), expected, strict=True):
            z = Fraction(16)**(2*e)
            assert sign * sum(a*z**i for i, a in enumerate(polynomial)) > 0
        print(f"t={t}: three simple class roots, ambient log-Jacobian rank {expected_rank}")


def sharpness_family():
    for n in range(2, 13):
        polynomial = [1]
        for root in range(1, n+1):
            previous = [0, *polynomial]
            polynomial = [a - root*b for a, b in zip(previous, [*polynomial, 0], strict=True)]
        ell = [1 if a > 0 else -1 for a in polynomial[1:]]
        amplitudes = list(map(abs, polynomial[1:]))
        vectors = [[-ell[0]*ell[j] if i == 0 else int(i == j) for i in range(n)]
                   for j in range(1, n)]
        vectors.append([-sum(column) for column in zip(*vectors, strict=True)])
        sources = [[1 + int(i == n-1) for i in range(n)] for _ in range(n)]
        for j in range(1, n):
            sources[j][0] += j+1
            sources[j][j] -= 1
        assert max(map(sum, sources)) == 2*n
        assert all(a + b >= 0 for source, direction in zip(sources, vectors, strict=True)
                   for a, b in zip(source, direction, strict=True))
        rates = [Fraction(1, prod(a**e for a, e in zip(amplitudes, source, strict=True)))
                 for source in sources]
        for z in range(1, n+1):
            x = [a*z**i for i, a in enumerate(amplitudes, 1)]
            conservation_gradient = [a*b for a, b in zip(ell, x, strict=True)]
            assert sum(conservation_gradient) == -polynomial[0]
            jacobian = log_jacobian(sources, vectors, rates, x)
            assert rank([*jacobian, conservation_gradient]) == n
    print("Sharpness family: all 77 witnesses for 2 <= n <= 12 verified exactly")


if __name__ == "__main__":
    mixed_exponent_fold()
    sharpness_family()
