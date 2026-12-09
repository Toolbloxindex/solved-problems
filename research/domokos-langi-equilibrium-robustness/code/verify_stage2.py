#!/usr/bin/env python3
"""Check rational proof margins and independently integrate sample corner caps."""

import json
import math
import runpy
from fractions import Fraction
from pathlib import Path


Q = Fraction


def verify_rational_margins():
    square = runpy.run_path(str(Path(__file__).with_name('verify_square.py')))
    square['main']()
    bracket = square['arctan_bracket']
    lo5, hi5 = bracket(Q(1, 5), 28)
    lo239, hi239 = bracket(Q(1, 239), 10)
    pi_lo = 16 * lo5 - 4 * hi239
    pi_hi = 16 * hi5 - 4 * lo239
    assert 3 < pi_lo < pi_hi < Q(22, 7)

    r_hi = Q(21, 20)
    a_hi = Q(11, 10)
    a_lo = Q(9, 10)
    d_odd_hi = Q(27, 20)
    assert Q(24) * (r_hi - 1) > r_hi**3
    assert 1 - r_hi**2 / 8 > 0
    assert r_hi**2 * (1 - pi_lo / 4) / 4 < Q(3, 50)
    assert Q(3, 2) * Q(3, 47) < Q(1, 10)
    assert r_hi**2 / 12 < Q(1, 10)
    assert Q(3, 2) * r_hi**3 / 12 < 1
    assert 1 - (pi_hi / 5)**2 / 2 > Q(4, 5)
    assert a_hi**3 / 6 < Q(1, 4)
    assert 1 - (2 + Q(1, 4)) / 4 == Q(7, 16)
    assert 1 - ((Q(9, 4)**3 / 4) + Q(1, 4)) / 5 == Q(487, 1280)

    mixed_a = 3 / a_hi**2 - 2 * a_hi * (Q(11, 7) - 1) - a_hi**2 / (2 * a_lo)
    even_b = Q(21, 16) / a_hi**2 - a_hi / 2
    odd_b = Q(1461, 1280) / d_odd_hi**2 - a_hi / 2
    assert min(mixed_a, even_b, odd_b) > 0
    assert Q(3, 2) * r_hi**2 < 3
    assert 4 * Q(3, 50) < 1
    return {
        'mixed_a_lower_margin': str(mixed_a),
        'even_negative_mixed_b_margin': str(even_b),
        'odd_negative_mixed_b_margin': str(odd_b),
    }


def simpson(integrand, lo, hi, panels=1024):
    width = (hi - lo) / panels
    endpoints = integrand(lo) + integrand(hi)
    inner = math.fsum(
        (4 if j % 2 else 2) * integrand(lo + j * width)
        for j in range(1, panels)
    )
    return width * (endpoints + inner) / 3


def polar_cap(a, b, alpha):
    """Integrate radial moments between the circle and the two side lines."""
    c, s = math.cos(alpha), math.sin(alpha)
    vertex_ray = math.atan2(b - a * c, a * s)
    circle_exit = alpha - math.acos(b / a)

    def integrate(power, projection):
        def integrand_first(phi):
            radius = a / math.cos(phi)
            return projection(phi) * (radius**power - a**power) / power

        def integrand_second(phi):
            radius = b / math.cos(alpha - phi)
            return projection(phi) * (radius**power - a**power) / power

        return (
            simpson(integrand_first, 0, vertex_ray)
            + simpson(integrand_second, vertex_ray, circle_exit)
        )

    return (
        integrate(2, lambda phi: 1),
        integrate(3, math.cos),
        integrate(3, lambda phi: math.cos(alpha - phi)),
    )


def boundary_derivatives(a, b, alpha):
    c, s = math.cos(alpha), math.sin(alpha)
    theta = alpha - math.acos(b / a)
    z = (b / a - c) / s
    length = (a - b * c) / s - math.sqrt(a**2 - b**2)
    da = (
        a * (z - theta),
        a**2 * (z - math.sin(theta)),
        a**2 * (c * z + s * z**2 / 2 - c * math.sin(theta) - s * (1 - math.cos(theta))),
    )
    db = (length, a * length - s * length**2 / 2, b * length)
    return da, db


def verify_cap_integration():
    maximum_value_error = 0.0
    maximum_derivative_error = 0.0
    angles = (0.25, 0.6, 1.0, math.pi / 2, 1.61)
    step = 1e-5
    for alpha in angles:
        t = math.tan(alpha / 2)
        for radius in (0.94, 1.0, 1.08):
            moment = t * (1 - math.cos(alpha)) * radius**3 / 6
            expected = ((t - alpha / 2) * radius**2, moment, moment)
            values = polar_cap(radius, radius, alpha)
            maximum_value_error = max(
                maximum_value_error, *(abs(x - y) for x, y in zip(expected, values))
            )
            for k in (0.2, 0.5, 0.8):
                b = radius * (1 - k * (1 - math.cos(alpha)))
                analytic_da, analytic_db = boundary_derivatives(radius, b, alpha)
                for expected, minus, plus in (
                    (analytic_da, polar_cap(radius - step, b, alpha), polar_cap(radius + step, b, alpha)),
                    (analytic_db, polar_cap(radius, b - step, alpha), polar_cap(radius, b + step, alpha)),
                ):
                    errors = (abs((hi - lo) / (2 * step) - v) for v, lo, hi in zip(expected, minus, plus))
                    maximum_derivative_error = max(maximum_derivative_error, *errors)
    assert maximum_value_error < 1e-10
    assert maximum_derivative_error < 1e-7
    return {
        'sampled_symmetric_caps': 15,
        'sampled_unequal_caps': 45,
        'maximum_symmetric_area_or_moment_error': maximum_value_error,
        'maximum_partial_derivative_error': maximum_derivative_error,
    }


if __name__ == '__main__':
    print(json.dumps({
        'rational_margins': verify_rational_margins(),
        'polar_quadrature': verify_cap_integration(),
    }, indent=2))
