"""Exact replay of the vector field, positivity proof and explicit circles."""

import argparse
import json
from fractions import Fraction as Q
from time import perf_counter

from polynomial import Polynomial, box_coefficients


def field(x, y, z):
    # Castañeda and Rebollo-Perdomo, arXiv:2610.09176v1, equations (1) and (6).
    s = x*x + y*y
    radial = -(21*s*s - 125*s + 400*z*z + 100) / 21000
    angular = 1 + z/10 + s/100
    return radial*x - angular*y, radial*y + angular*x, -z - s/10


def jacobian(vector):
    return tuple(tuple(component.derivative(j) for j in range(3)) for component in vector)


def cubic_conditions(matrix):
    (a, b, c), (d, e, f), (g, h, i) = matrix
    trace_negative = -a - e - i
    principal_minors = a*e - b*d + a*i - c*g + e*i - f*h
    determinant_negative = -a*(e*i - f*h) + b*(d*i - f*g) - c*(d*h - e*g)
    return trace_negative, determinant_negative, trace_negative*principal_minors - determinant_negative


def reduced_conditions():
    x, y, z = Polynomial.coordinates(3)
    a, _, b = Polynomial.coordinates(3)
    conditions = cubic_conditions(jacobian(field(x, y, z)))
    s, w = Polynomial.coordinates(2)
    height = w - Q(1, 2)
    radial = -(21*s*s - 125*s + 400*height*height + 100) / 21000
    angular = 1 + height/10 + s/100
    radial_entry = radial + 2*s*radial.derivative(0)
    angular_entry = angular + 2*s*angular.derivative(0)
    block_determinant = radial_entry*radial + angular*angular_entry
    a1 = 1 - radial_entry - radial
    a2 = block_determinant - radial_entry - radial + s*radial.derivative(1)/5
    a3 = block_determinant - s*(angular*angular.derivative(1) + radial*radial.derivative(1))/5
    direct_formulas = a1, a3, a1*a2-a3
    for condition, formula in zip(conditions, direct_formulas, strict=True):
        on_plane = condition.substitute(a, 0, b - Q(1, 2))
        terms = {}
        for (i, j, k), value in on_plane.coefficients.items():
            assert i % 2 == 0 and j == 0
            terms[i//2, k] = value
        assert terms == formula.coefficients
        yield formula


def certify_box(poly, box, stats, depth=0):
    stats['boxes_tested'] += 1
    stats['depth'] = max(stats['depth'], depth)
    coeffs = box_coefficients(poly, box)
    unbounded = [i for i, (_, high) in enumerate(box) if high is None]
    if all(value >= 0 for value in coeffs.values()):
        minimum = min(value for index, value in coeffs.items() if all(index[i] == 0 for i in unbounded))
        if minimum > 0:
            stats['leaves'].append(dict(box=[[str(lo), str(hi) if hi is not None else None]
                                              for lo, hi in box], minimum=str(minimum)))
            stats['minimum'] = min(minimum, stats.get('minimum', minimum))
            return
    widths = [(high - low, axis) for axis, (low, high) in enumerate(box) if high is not None]
    assert widths and depth < 22, box
    _, axis = max(widths)
    low, high = box[axis]
    mid = (low + high) / 2
    for interval in ((low, mid), (mid, high)):
        child = box[:axis] + (interval,) + box[axis + 1:]
        certify_box(poly, child, stats, depth + 1)


def spectral_certificate(cutoff):
    bounded = Q(0), Q(cutoff)
    upper_tail = Q(cutoff), None
    full_quadrant = ((Q(0), None), (Q(0), None))
    boxes = ((bounded, bounded), (bounded, upper_tail), (upper_tail, bounded))
    s, w = Polynomial.coordinates(2)
    results = {}
    for name, condition in zip(('a1', 'a3', 'a1*a2-a3'), reduced_conditions(), strict=True):
        stats = dict(boxes_tested=0, leaves=[], depth=0)
        for box in boxes:
            certify_box(condition, box, stats)
        tail_leaves = []
        for coordinates in ((cutoff + s + w, cutoff + w), (cutoff + s, cutoff + w + s)):
            certify_box(condition.substitute(*coordinates), full_quadrant, stats)
            tail_leaves.append(stats['leaves'].pop())
        stats['tail_leaves'] = tail_leaves
        stats['leaf_count'] = len(stats['leaves']) + len(tail_leaves)
        stats['minimum'] = str(stats['minimum'])
        results[name] = stats
    return results


def realization_and_orbits():
    x, y, z = Polynomial.coordinates(3)
    common = 1 + x + y + z
    shift = (Q(3), Q(3), Q(1, 2))
    translated = field(x - shift[0], y - shift[1], z - shift[2])
    reaction_rates = []
    for concentration, component in zip((x, y, z), translated, strict=True):
        positive, negative = (component - 1 + concentration).split_signs()
        rates = common + positive, common + negative
        reaction_rates.append(rates)
        for rate in rates:
            assert rate.coefficients[(0, 0, 0)] >= 1
            assert all(value > 0 for value in rate.coefficients.values())
            assert all(rate.coefficients[exponent] >= 1 for exponent in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
        assert (1 - concentration + rates[0] - rates[1] - component).coefficients == {}
    # Reduce each circular orbit parametrization modulo u²+v²-r².
    a, b, _ = Polynomial.coordinates(3)
    transverse = []
    for r in (1, 2):
        circle = (a, b, -Q(r*r, 10))
        components = field(*circle)
        residuals = components[0] + b, components[1] - a, components[2]
        for residual in residuals:
            remainder = 0 * a
            for (p, q, k), value in residual.coefficients.items():
                assert k == 0
                remainder += value * a**p * b**(q % 2) * (r*r - a*a)**(q//2)
            assert remainder.coefficients == {}
        assert r < min(shift[:2]) and shift[2] > Q(r*r, 10)
        squared_radius = r*r
        p = -Q(2*squared_radius*(42*squared_radius - 125), 21000)
        q = Q(160*squared_radius**2, 21000)
        trace, determinant = p - 1, -p + q/10
        assert trace < 0 and determinant == Q(squared_radius*(2*squared_radius - 5), 420)
        transverse.append(dict(radius=r, trace=str(trace), determinant=str(determinant)))
    # Independently reducing the first two outflow rates modifies only two diagonal entries.
    point = tuple(tuple(entry.substitute(*shift) for entry in row) for row in jacobian(translated))
    assert point == ((-Q(1, 210), -1, 0), (1, -Q(1, 210), 0), (0, 0, -1))
    return dict(species=3, reactions=12, paired_rate_terms=[[len(p.coefficients) for p in pair]
                                                           for pair in reaction_rates],
                transverse_circles=transverse, time_scale='any positive common scalar for outflows and nonflows',
                inflows='independent positive constants',
                independent_outflow_countertest_rate='209/210')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cutoff', type=int, default=16)
    args = parser.parse_args()
    if args.cutoff <= 0:
        parser.error('--cutoff must be positive')
    start = perf_counter()
    realization = realization_and_orbits()
    spectral = spectral_certificate(args.cutoff)
    print(json.dumps(dict(realization=realization, spectral=spectral, cutoff=args.cutoff,
                          wall_seconds=perf_counter() - start), indent=2))


if __name__ == '__main__':
    main()
