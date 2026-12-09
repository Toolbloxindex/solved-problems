"""Floating-point cross-check using direct quadrature and the Möbius sum."""

import json
from math import atan, fsum, log, log1p, sin, sinh


def mobius_by_divisor_sum(limit):
    values = [0] * (limit + 1)
    values[1] = 1
    for d in range(1, limit + 1):
        for multiple in range(2*d, limit + 1, d):
            values[multiple] -= values[d]
    return values


def direct_limit(subdivisions, cutoff=4096):
    alpha = -log(202/203)
    beta = atan(20/99)

    def integrand(t):
        if t == 0:
            return log1p((beta/alpha)**2)/2
        return log1p((sin(beta*t/2)/sinh(alpha*t/2))**2)/2

    def unit_integral(left):
        right = left + 1
        odd = fsum(integrand(left + j/subdivisions) for j in range(1, subdivisions, 2))
        even = fsum(integrand(left + j/subdivisions) for j in range(2, subdivisions, 2))
        return (integrand(left) + integrand(right) + 4*odd + 2*even)/(3*subdivisions)

    tail_integral = [0.0] * (2*cutoff+1)
    for left in range(2*cutoff-1, -1, -1):
        tail_integral[left] = tail_integral[left+1] + unit_integral(left)
    values = mobius_by_divisor_sum(cutoff)
    correction = fsum(
        values[m]/m * (2*tail_integral[m]-tail_integral[2*m])
        for m in range(2, cutoff+1)
    )
    return -tail_integral[0] - correction


if __name__ == "__main__":
    first, second = direct_limit(32), direct_limit(64)
    assert abs(first-second) < 1e-6 and 0.690047 < second < 0.692881
    print(json.dumps({"subdivisions_32": first, "subdivisions_64": second}, indent=2))
