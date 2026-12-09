"""Replay exact arithmetic for the Stage 1 examples with Python 3.14."""

import json
from fractions import Fraction as Q
from math import prod


def prop_46(a, b):
    """The published positive-flux formula, with its a_+ > 0 hypothesis."""
    a_plus = sum(ai for ai, bi in zip(a, b, strict=True) if ai < bi)
    a_minus = sum(ai for ai, bi in zip(a, b, strict=True) if ai > bi)
    b_changed = sum(bi for ai, bi in zip(a, b, strict=True) if ai != bi)
    assert a_plus > 0
    return max(a_minus, b_changed - a_plus) + 2


def bracket(f, left, right, steps=48):
    """Keep exact opposite signs while narrowing a rational interval."""
    f_left, f_right = f(left), f(right)
    assert f_left * f_right < 0
    for _ in range(steps):
        middle = (left + right) / 2
        f_middle = f(middle)
        if f_middle == 0:
            return middle, middle
        if f_middle * f_left > 0:
            left, f_left = middle, f_middle
        else:
            right, f_right = middle, f_middle
    assert f_left * f_right < 0
    return left, right


def mixed_cubic():
    """Certify using cubic degree, IVT, and rational interval arithmetic."""
    forward, reverse, inflow = Q('0.49353'), Q('0.48908'), Q('0.1')
    centers = tuple(map(Q, ('0.0615', '0.2', '2.0')))
    radius = Q('0.001')

    def flux_residual(t):
        x, y = inflow + t, 5 - t
        return forward * x**2 * y - reverse * x**3 - t

    def determinant(t):
        x, y = inflow + t, 5 - t
        return 1 - forward * (2 * x * y - x**2) + 3 * reverse * x**2

    # Independent expansion of a cubic with leading coefficient -(forward+reverse).
    # The derivative has coefficients in ascending order, so interval evaluation
    # on t >= 0 uses endpoint powers and the sign of each coefficient.
    coeffs = (
        1 - forward * (10 * inflow - inflow**2) + 3 * reverse * inflow**2,
        -2 * forward * (5 - 2 * inflow) + 6 * reverse * inflow,
        3 * (forward + reverse),
    )
    brackets = [(center - radius, center + radius) for center in centers]
    assert all(0 < left < right < 5 for left, right in brackets)
    assert all(left[1] < right[0] for left, right in zip(brackets, brackets[1:]))
    assert forward + reverse != 0
    records = []
    for left, right in brackets:
        left, right = bracket(flux_residual, left, right)
        for endpoint in (left, right):
            assert determinant(endpoint) == sum(c * endpoint**i for i, c in enumerate(coeffs))
        lower = sum(min(c * left**i, c * right**i) for i, c in enumerate(coeffs))
        upper = sum(max(c * left**i, c * right**i) for i, c in enumerate(coeffs))
        assert lower * upper > 0
        records.append({
            'flux_interval': [str(left), str(right)],
            'flux_approx': float((left + right) / 2),
            'det_j_interval': [str(lower), str(upper)],
            'det_j_approx': float((lower + upper) / 2),
            'locally_asymptotically_stable': lower > 0,
        })
    assert [r['locally_asymptotically_stable'] for r in records] == [True, False, True]
    return {
        'forward': str(forward), 'reverse': str(reverse), 'inflow': ['1/10', '5'],
        'outflow': ['1', '1'], 'roots': records,
        'residuals_at_supplied_rounded_fluxes': [str(flux_residual(t)) for t in centers],
    }


def remark_47_witness():
    """Hand-picked rational parameters, checked as exact sign alternations."""
    forward, reverse = Q(1, 1000), Q(1, 10**6)
    points = tuple(map(Q, ('0', '0.01', '0.5', '0.9')))
    residuals = [forward * (1-t)**5 * (1+5*t)**9
                 - reverse * (1-t)**3 * (1+5*t)**11 - t for t in points]
    assert [value > 0 for value in residuals] == [True, False, True, False]
    assert all(value != 0 for value in residuals)
    return {'forward': str(forward), 'reverse': str(reverse),
            'inflow_and_outflow': ['1', '1', '1/5', '1/5'],
            'flux_points': [str(t) for t in points],
            'residuals': [str(value) for value in residuals]}


def sharp_example():
    # Compare coefficients of the steady-state polynomial and its factorization.
    roots = (1, 2, 3)
    coefficients = (prod(roots), -sum(a * b for a, b in ((1, 2), (1, 3), (2, 3))), sum(roots), -1)
    assert coefficients == (6, -11, 6, -1)
    return {'polynomial_ascending': coefficients, 'positive_roots': roots}


def main():
    a, b = (2, 3, 3, 6), (1, 2, 4, 7)
    bounds = [prop_46(a, b), prop_46(b, a)]
    assert bounds == [7, 13]
    print(json.dumps({
        'remark_47_directional_bounds': bounds,
        'remark_47_three_root_witness': remark_47_witness(),
        'two_species_cubic': mixed_cubic(),
        'sharp_one_species_example': sharp_example(),
    }, indent=2))


if __name__ == '__main__':
    main()
