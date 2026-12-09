#!/usr/bin/env python3
"""Check elementary constants and published decimal thresholds using rationals."""

from fractions import Fraction as Q
from math import factorial, isqrt

TABLE = {
    2: '1.299038105676658',
    4: '2.658283776100125',
    6: '5.412519474140316',
    8: '10.93208547970192',
    10: '22.00126183851497',
    12: '44.19316043036512',
}


def alternating_bounds(first_magnitude, ratio, terms):
    total = sum((-1) ** j * first_magnitude(j) for j in range(terms))
    assert ratio < 1 and terms % 2 == 0
    return total, total + first_magnitude(terms)


def atan_bounds(x, terms):
    return alternating_bounds(lambda k: x ** (2 * k + 1) / (2 * k + 1), x * x, terms)


def sin_bounds(x, terms=20):
    return alternating_bounds(lambda k: x ** (2 * k + 1) / factorial(2 * k + 1), x * x, terms)


def cos_bounds(x, terms=20):
    return alternating_bounds(lambda k: x ** (2 * k) / factorial(2 * k), x * x, terms)


def decimal_bound(q, digits, upper=False):
    scaled = q * 10 ** digits
    quotient, remainder = divmod(scaled.numerator, scaled.denominator)
    integer = quotient + int(upper and remainder != 0)
    whole, fractional = divmod(integer, 10 ** digits)
    return f"{whole}.{fractional:0{digits}d}"


def main():
    # Machin's identity follows from the tangent addition formula on (0, pi/2).
    l5, h5 = atan_bounds(Q(1, 5), 30)
    l239, h239 = atan_bounds(Q(1, 239), 10)
    lo_pi, hi_pi = 16 * l5 - 4 * h239, 16 * h5 - 4 * l239
    assert Q(314, 100) < lo_pi < hi_pi < Q(22, 7) and hi_pi ** 2 < 10
    resolution = 10 ** 42
    sqrt_low = Q(isqrt(2 * resolution ** 2), resolution)
    sqrt_high = sqrt_low + Q(1, resolution)
    assert sqrt_low ** 2 < 2 < sqrt_high ** 2

    assert sqrt_high * 3 * hi_pi / 20 < Q(7, 10)
    assert Q(71, 32) ** 2 < 5  # tan(pi/5)^2=5-2*sqrt(5)<(3/4)^2
    assert 2 * Q(3, 4) ** 4 < lo_pi / 4
    assert 2 * Q(5, 7) ** 6 < lo_pi / 4
    assert 1 + Q(7, 10) ** 5 < 3 * lo_pi / 8
    assert Q(13, 32) > sqrt_high / 4
    assert 1 - Q(30, 288) - Q(1, 27) > sqrt_high / 2
    assert Q(15, 16) * Q(7, 8) - Q(1, 25) > Q(3, 4)
    assert Q(126, 125) * hi_pi / 8 < Q(3, 4)
    assert 7 * Q(3, 7) ** 5 < Q(11, 56)
    assert Q(23, 5) ** 2 > 5
    print('Proof constants: exact rational checks passed.')
    for n, expected in TABLE.items():
        k = n + 1
        b_lo, b_hi = lo_pi / (4 * k), hi_pi / (4 * k)
        sin_lo, sin_hi = sin_bounds(b_lo)[0], sin_bounds(b_hi)[1]
        cos_lo, cos_hi = cos_bounds(b_hi)[0], cos_bounds(b_lo)[1]
        if n % 4 == 2:
            h_lo, h_hi = cos_lo ** k + sin_lo ** k, cos_hi ** k + sin_hi ** k
        else:
            h_lo, h_hi = cos_lo ** k - sin_hi ** k, cos_hi ** k - sin_lo ** k
        scale = 2 ** (n // 2 - 1)
        lo, hi = scale * sqrt_low * h_lo, scale * sqrt_high * h_hi
        digits = len(expected.split('.')[1])
        assert round(lo, digits) == round(hi, digits) == Q(expected)
        print(f'N={n}: [{decimal_bound(lo, 32)}, {decimal_bound(hi, 32, True)}] -> {expected}')


if __name__ == '__main__':
    main()
