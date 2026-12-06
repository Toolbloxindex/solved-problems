#!/usr/bin/env python3
"""Bound the meridian span of any positive-order right factor of P."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from math import comb
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / 'data'


def lower_edges(points):
    vertices = []
    for i, exponent in sorted(points.items()):
        while len(vertices) >= 2:
            h, a = vertices[-2]
            j, b = vertices[-1]
            if (j-h)*(exponent-b) > (i-j)*(b-a):
                break
            vertices.pop()
        vertices.append((i, exponent))
    return [(i, j, Fraction(b-a, j-i))
            for (i, a), (j, b) in zip(vertices, vertices[1:])]


def root_valuations(coefficient_valuations):
    return sorted(-slope for i, j, slope in lower_edges(coefficient_valuations)
                  for _ in range(j-i))


def endpoint_options(row):
    minima = {}
    for q_degree, q_meridian_degree, _ in row:
        meridian_degree = 2*q_meridian_degree
        minima[meridian_degree] = min(q_degree, minima.get(meridian_degree, q_degree))
    roots = root_valuations(minima)
    assert len(roots) == max(minima)-min(minima)
    return roots


def edges_at(rows, side):
    # Use X=M^side near zero, so the automorphism sends X to q^(side/2) X.
    valuations = []
    for row in rows:
        minima = {}
        for q_degree, q_meridian_degree, _ in row:
            exponent = 2*side*q_meridian_degree
            minima[exponent] = min(q_degree, minima.get(exponent, q_degree))
        valuations.append(minima)
    vertices = {i: min(v) for i, v in enumerate(valuations)}
    edges = []
    for i, j, slope in lower_edges(vertices):
        assert slope.denominator == 1
        height = vertices[i]-slope*i
        coefficients = {k: v[int(height+slope*k)] - Fraction(side*slope*comb(k, 2), 2)
                        for k, v in enumerate(valuations) if height+slope*k in v}
        roots = root_valuations(coefficients)
        assert len(roots) == j-i
        edges.append((int(slope), roots))
    return edges


def local_options(edges, order, side):
    # Map a selected slope polygon to the minimum and maximum possible v(c),
    # where c is the leading coefficient of the local endpoint ratio R_0/R_r.
    for counts in product(*(range(len(roots)+1) for _, roots in edges)):
        if sum(counts) != order:
            continue
        start = 0
        lower = upper = Fraction(0)
        for (slope, roots), count in zip(edges, counts):
            if count:
                twist = Fraction(-side*slope*(comb(start+count, 2)-comb(start, 2)), 2)
                lower += sum(roots[:count]) + twist
                upper += sum(roots[-count:]) + twist
                start += count
        total_slope = sum(slope*count for (slope, _), count in zip(edges, counts))
        positive_slope = sum(max(0, slope)*count for (slope, _), count in zip(edges, counts))
        yield total_slope, positive_slope, lower, upper


def span_bounds(rows):
    trailing, leading = endpoint_options(rows[0]), endpoint_options(rows[-1])
    at_zero, at_infinity = edges_at(rows, 1), edges_at(rows, -1)
    print('endpoint valuations and multiplicities')
    for roots in (trailing, leading):
        print([(str(root), roots.count(root)) for root in sorted(set(roots))])
    print('local slope and root valuations')
    for edges in (at_zero, at_infinity):
        print([(s, [str(root) for root in roots]) for s, roots in edges])
    # A finite determinant multiplier has numerator and denominator supported
    # on these endpoint roots. For fixed degrees, bound its coefficient ratio.
    minimum_ratio = defaultdict(list)
    for d in range(len(trailing)+1):
        for e in range(len(leading)+1):
            den = sum(leading[:e])
            num = sum(trailing[len(trailing)-d:])
            minimum_ratio[d-e].append(den-num)
    minimum_ratio = {difference: min(values) for difference, values in minimum_ratio.items()}

    bounds = {}
    for order in range(1, len(rows)-1):
        maxima = []
        for s0, loss0, lower0, _ in local_options(at_zero, order, 1):
            for si, lossi, _, upperi in local_options(at_infinity, order, -1):
                # val_X(R_0/R_r) is minus the sum of slopes at each end.
                # deg D-deg E = -val_0(a)-val_infty(a).
                difference = s0+si
                if difference not in minimum_ratio:
                    continue
                g_span = 2*(upperi-lower0-minimum_ratio[difference])
                maxima.append(g_span+loss0+lossi)
        bound = max(maxima)
        bounds[order] = bound
        print(f'order {order}: meridian span at most {bound}')
    return bounds


def main():
    operator = json.loads((DATA / 'stage2-candidate77.json').read_text())
    rows = operator['coefficients_by_shift']
    # Each endpoint stays nonzero at every positive color: its simultaneous
    # maximum in both variables survives uniquely under Q=q^n.
    for row in (rows[0], rows[-1]):
        assert len({(a, b) for a, b, _ in row}) == len(row)
        corner = max(a for a, _, _ in row), max(b for _, b, _ in row)
        assert any((a, b) == corner and c for a, b, c in row)
        print(f'endpoint positive-color corner: {corner}')
    bounds = span_bounds(rows)
    assert bounds == {1: 108, 2: 122, 3: 122, 4: 136, 5: 162, 6: 190, 7: 220}


if __name__ == '__main__':
    main()
