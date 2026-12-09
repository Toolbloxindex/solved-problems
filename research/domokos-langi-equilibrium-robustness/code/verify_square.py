#!/usr/bin/env python3
"""Rational replay of the elementary inequalities and square value bracket."""

import json
from fractions import Fraction as Q


def arctan_bracket(x, terms):
    partial = sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(terms))
    next_sum = partial + (-1)**terms * x**(2*terms+1) / (2*terms+1)
    return min(partial, next_sum), max(partial, next_sum)


def main():
    # Machin's identity and alternating series bounds.
    a, b = arctan_bracket(Q(1, 5), 28)
    c, d = arctan_bracket(Q(1, 239), 10)
    pi_lo, pi_hi = 16*a-4*d, 16*b-4*c
    assert Q(314, 100) < pi_lo < pi_hi < Q(22, 7)
    low, high = Q(9, 10), Q(11, 10)
    assert -(pi_hi/2 - 1) * high > -Q(2, 3)
    assert -Q(2, 3) + 4/high**2 > Q(5, 2)
    assert high - low**2/(2*high) < Q(3, 4)
    assert -Q(2, 3) - high**2/(2*low) > -Q(3, 2)
    assert (2*high**2 + high**3/2 - 4)/high**2 < -Q(3, 4)

    r_lo, r_hi = Q(1), Q(21, 20)
    assert 24 - 3*r_hi**2 > 0
    assert 24*(r_lo-1) - r_lo**3 < 0 < 24*(r_hi-1) - r_hi**3
    assert r_hi**2*(1-pi_lo/4) < Q(24, 100)
    assert Q(24, 376) < Q(1, 10)
    for _ in range(100):
        mid = (r_lo+r_hi)/2
        if 24*(mid-1) - mid**3 < 0:
            r_lo = mid
        else:
            r_hi = mid
    rho_lo, rho_hi = (1-pi_hi/4)*r_lo**2/4, (1-pi_lo/4)*r_hi**2/4
    denominator = 10**17
    lo = rho_lo * denominator
    hi = rho_hi * denominator
    lower = lo.numerator // lo.denominator
    upper = -(-hi.numerator // hi.denominator)
    assert lower < upper and upper - lower == 1
    print(json.dumps({'square_robustness_lower': f'0.{lower:017d}',
                      'square_robustness_upper': f'0.{upper:017d}',
                      'derivative_bounds': 'passed'}, indent=2))


if __name__ == '__main__':
    main()
