"""Rational bounds for the complex-modulus limit in RESULT-1.md."""

from fractions import Fraction as Q
import json

POINT = (198, 40, 203, 202)
TERMS = 4096
ROUNDING = 10**18
ZETA_TERMS = 100_000


def floor_at_precision(value):
    return value.numerator * ROUNDING // value.denominator


def enclose_sum(sum_of_floors, terms):
    return Q(sum_of_floors, ROUNDING), Q(sum_of_floors + terms, ROUNDING)


def product_bounds(first, second):
    products = [x * y for x in first for y in second]
    return min(products), max(products)


def mobius(limit):
    values = [1] * (limit + 1)
    composite = [False] * (limit + 1)
    for p in range(2, limit + 1):
        if composite[p]:
            continue
        for m in range(p, limit + 1, p):
            values[m] *= -1
            if m > p:
                composite[m] = True
        for m in range(p * p, limit + 1, p * p):
            values[m] = 0
    return values


def dirichlet_weights(limit):
    """Return g(k) = sum_{d|k, d>=2} d*mu(d)."""
    values = [0] * (limit + 1)
    for d, mu in enumerate(mobius(limit)[2:], 2):
        for k in range(d, limit + 1, d):
            values[k] += d * mu
    return values


def log_and_angle_bounds(denominator, radius_numerator):
    # -log(r) = sum_{j>=1} x^j/j, where x = 1-r.
    x = 1 - Q(radius_numerator, denominator)
    lower_u = sum(x**j / j for j in range(1, 21))
    upper_u = lower_u + x**21 / (21 * (1 - x))

    # atan(20/99) by its alternating Maclaurin series.
    t = Q(20, 99)
    upper_v = sum((-1)**j * t**(2*j + 1) / (2*j + 1) for j in range(21))
    lower_v = upper_v - t**43 / 43
    return (lower_u, upper_u), (lower_v, upper_v)


def power_sums(terms):
    real, imag, denominator, radius_numerator = POINT
    assert real**2 + imag**2 == radius_numerator**2 < denominator**2
    weights = dirichlet_weights(terms)
    real_power, imag_power = 1, 0
    denominator_power = radius_power = 1
    r_sum = re_sum = im_sum = 0
    for k in range(1, terms + 1):
        real_power, imag_power = (
            real * real_power - imag * imag_power,
            imag * real_power + real * imag_power,
        )
        denominator_power *= denominator
        radius_power *= radius_numerator
        common = denominator_power**2 * k*k
        weight = ROUNDING * weights[k]
        r_sum += weight * (2*radius_power*denominator_power - radius_power**2) // common
        re_sum += weight * (
            2*real_power*denominator_power - real_power**2 + imag_power**2
        ) // common
        im_sum += weight * (2*imag_power*denominator_power - 2*real_power*imag_power) // common
    return tuple(enclose_sum(total, terms) for total in (r_sum, re_sum, im_sum))


def zeta_bounds():
    total = sum(ROUNDING // (j*j) for j in range(1, ZETA_TERMS + 1))
    lower, upper = enclose_sum(total, ZETA_TERMS)
    return lower + Q(1, ZETA_TERMS + 1), upper + Q(1, ZETA_TERMS)


def certify():
    _, _, denominator, radius_numerator = POINT
    (u0, u1), (v0, v1) = log_and_angle_bounds(denominator, radius_numerator)
    total_low, total_high = zeta_bounds()
    radial, real, imag = power_sums(TERMS)
    a = (1/u1, 1/u0)
    b = (u0/(u1*u1 + v1*v1), u1/(u0*u0 + v0*v0))
    c = (v0/(u1*u1 + v1*v1), v1/(u0*u0 + v0*v0))
    low_a, high_a = product_bounds(a, (-total_high-radial[1], -total_low-radial[0]))
    low_b, high_b = product_bounds(b, (total_low+real[0], total_high+real[1]))
    low_c, high_c = product_bounds(c, (-imag[1], -imag[0]))
    r = Q(radius_numerator, denominator)
    tail = 6 * r**(TERMS + 1) / (u0 * (1-r))
    lower = low_a + low_b + low_c - tail
    upper = high_a + high_b + high_c + tail
    assert lower > Q(69, 100) and upper < Q(7, 10)
    return {
        "point_real_imag_denominator_radius_numerator": POINT,
        "dirichlet_terms": TERMS,
        "zeta_terms": ZETA_TERMS,
        "floor_denominator": ROUNDING,
        "tail_ceiling_micro": -((-tail.numerator * 10**6) // tail.denominator),
        "limit_lower_microunits": (lower.numerator * 10**6) // lower.denominator,
        "limit_upper_microunits": -((-upper.numerator * 10**6) // upper.denominator),
    }


if __name__ == "__main__":
    print(json.dumps(certify(), sort_keys=True, indent=2))
