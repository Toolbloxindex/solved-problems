#!/usr/bin/env python3
"""Independent checks of the eta arithmetic and peripheral basis changes."""

from fractions import Fraction
from math import ceil, fsum, gcd, isclose, pi, tan


def fourier_cosecant(order, frequency):
    """DFT of csc^2(pi*j/order) over 1 <= j < order."""
    return Fraction(order * order - 1, 3) - 2 * frequency * (order - frequency)


def cotangent_eta(n, q, residue):
    order = 3 * n
    return -fsum(
        1 / (tan(pi * j / order) * tan(pi * ((q * j) % order) / order))
        for j in range(residue, order, 3)
    ) / n


def check_eta():
    samples = 0
    for n in [*range(1, 129), 200, 201, 301, 1001]:
        order = 3 * n
        # Each nonzero coset has the same csc^2 sum by j -> -j.
        # The real character with frequency n has values 1, -1/2, -1/2.
        cosecant_sum = (fourier_cosecant(order, 0) - fourier_cosecant(order, n)) / 3
        cases = [(1, 1 - cosecant_sum / n)]
        if n % 2:
            cases.append((2, 1 - cosecant_sum / (2 * n)))
        for q, exact in cases:
            assert exact == 1 - Fraction(4 * n, 3 * q)
            if q == 2 and n >= 5:
                rounding_bound = ceil(Fraction(3, 4) * (abs(exact) - Fraction(5, 3)))
                assert rounding_bound == (n - 3) // 2
                assert 3 + 3 * rounding_bound == 3 * (n - 1) // 2
            for residue in (1, 2):
                numerical = cotangent_eta(n, q, residue)
                assert isclose(numerical, exact, abs_tol=1e-10, rel_tol=1e-11), (n, q, residue)
                samples += 1
    print(f"eta: {samples} direct rotation sums agree with exact Fourier arithmetic")


def check_slopes():
    samples = 0
    for d in (1, 3):
        for a in range(-24, 25):
            if gcd(a, d) != 1:
                continue
            for epsilon in (-1, 1):
                # Old covering longitude projects to d*lambda. In the handle
                # angular coordinates the lifted meridian is (1,0) and the
                # deck translation is (epsilon,-a*epsilon)/3 for d=3.
                deck_step = Fraction(epsilon, 3) if d == 3 else 0
                handle_step = (deck_step, -a * deck_step)
                # Coordinates in the original peripheral lattice (alpha, lambda).
                def project(core_angle, normal_angle):
                    return a * core_angle + normal_angle, d * core_angle

                assert project(1, 0) == (a, d)  # One turn on the outgoing meridian.
                assert all(angle % 1 == 0 for angle in project(*handle_step))
                if d == 3:
                    assert all((power * angle) % 1 for angle in handle_step for power in (1, 2))
                    # A generator of the quotient outgoing longitude lifts to
                    # 1/3 of the handle longitude, up to a meridian translation.
                    c = 1 if a % d == 1 else -1
                    b = (a * c - 1) // d
                    assert project(Fraction(c, d), Fraction(-1, d)) == (b, c)
                    assert a * c - d * b == 1
                samples += 1
    print(f"peripheral lattices: {samples} signed surgery slope checks")


if __name__ == "__main__":
    check_eta()
    check_slopes()
