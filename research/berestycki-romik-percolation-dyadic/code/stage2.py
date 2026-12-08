"""Replay the algebra, residue certificates and kernel controls for the two bands."""

from fractions import Fraction
from math import comb, prod
from pathlib import Path
from runpy import run_path


def polynomial(coefficients, n):
    value = 0
    for coefficient in reversed(coefficients):
        value = n * value + coefficient
    return value


def x1(a, j):
    return (-12 * a**3 - 6 * a**2 * (4 * j - 3)
            - 2 * a * (12 * j**2 - 10 * j - 1)
            - 2 * (3 * j + 2) * (2 * j - 1) * (j - 1))


def p0(n):
    return polynomial((-10, -29, 180, 537, 378), n)


def p1(n):
    return polynomial((-32, 80, 290, -101, -741, 378), n)


def numerator(e, n):
    if e == 0:
        return 2 * (6 * n - 1) * (3 * n + 5) * (n - 2) * p0(n)
    return 4 * (3 * n + 5) * (n - 3) * p1(n)


def denominator_factors(e, n):
    if e == 0:
        return n + 2, 3 * n - 2, 3 * n - 1, 3 * n + 1, 3 * n + 2
    return n, n + 2, 3 * n - 5, 3 * n - 4, 3 * n - 1


def catalan(n):
    return comb(2 * n, n) // (n + 1)


def scaled_kernel(e, n):
    a = 2 * n + e
    return Fraction((-1)**(a+n) * catalan(a - 1) * catalan(n) * numerator(e, n),
                    3 * prod(denominator_factors(e, n)))


def check_identities():
    # Each equality below is polynomial of degree at most six in n.
    for n in range(7):
        a = 2 * n
        q0 = -2 * (63 * n**2 + n - 2)
        assert x1(a, n) == (2 * n - 1) * q0
        bracket = (4 * n * (n + 2) * q0
                   - (n + 1) * (3 * n - 2) * (3 * n - 1) * x1(a, n + 1))
        assert bracket == 6 * n * (n - 1) * p0(n)

        a = 2 * n - 1
        q1 = -2 * (63 * n**2 - 65 * n + 12)
        assert x1(a, n) == (2 * n - 1) * q1
        bracket = (12 * n * (n + 2) * q1
                   - (n + 1) * (3 * n - 2) * (3 * n - 4) * x1(a, n + 1))
        assert bracket == 2 * (3 * n + 1) * p1(n)
    print('Four polynomial identities certified at seven arguments each')


def carry(n, q):
    return (2 * n) // q - n // q - (n + 1) // q


def check_residues():
    expected = {
        0: {2: (3, 3, 6, 3, 2, 3, 6, 2), 5: (1, 3, 4), 7: (2, 5), 11: (3,), 13: ()},
        -1: {2: (4, 2, 2, 4, 3, 1, 2, 4), 5: (0, 2, 3), 7: (5, 6), 11: (9,), 13: ()},
    }
    total = 0
    for e in (0, -1):
        for p, powers in ((2, (2, 4, 8)), (5, (5,)), (7, (7,)), (11, (11,)), (13, (13,))):
            deficits = []
            for n in range(powers[-1]):
                loss = sum(sum(factor % q == 0 for factor in denominator_factors(e, n))
                           - carry(n, q) - carry(2 * n + e - 1, q) for q in powers)
                deficits.append(max(loss, 0))
            if p == 2:
                assert tuple(deficits) == expected[e][p]
            else:
                assert tuple(i for i, d in enumerate(deficits) if d) == expected[e][p]
                assert max(deficits) <= 1
            modulus = max(powers[-1], p**max(deficits))
            for n in range(modulus):
                deficit = deficits[n % powers[-1]]
                assert numerator(e, n) % p**deficit == 0, (e, p, n, deficit)
            total += modulus

    residues = ((7, 3, 0, 7, 6, 6, 7, 0, 3), (3, 0, 0, 0, 0, 3, 6, 0, 6))
    for e, expected_residues in zip((0, -1), residues, strict=True):
        assert tuple(numerator(e, n) % 9 for n in range(9)) == expected_residues
    print(f'{total} lifted small-prime residues and 18 residues modulo nine checked')


def check_kernel_controls():
    path = Path(__file__).with_name('verify.py')
    interpolated_limit = run_path(str(path))['interpolated_limit']
    count = 0
    for e in (0, -1):
        for n in range(3 - e, 33):
            a, b = 2 * n + e, n + 2
            scaled = scaled_kernel(e, n)
            assert scaled.denominator == 1, (a, b, scaled)
            assert scaled == 2**(2 * a + 2 * b - 2) * interpolated_limit(a, b), (a, b)
            count += 1

    assert scaled_kernel(0, 3) == -50456
    assert scaled_kernel(0, 10).numerator % 2 == 1
    print(f'{count} closed-form values matched exact interpolation from (5.4)')


if __name__ == '__main__':
    check_identities()
    check_residues()
    check_kernel_controls()
