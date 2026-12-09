"""Reproduce the controls, exact test cases, and single-process timings."""

import json
import platform
import sys
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from math import sqrt
from random import Random
from statistics import median
from time import process_time

from parallel_probe import (
    box_inclusion_exclusion, box_knots, box_piece, collinear_ball_piece,
    curvature, disc_control, evaluate, nonpositive_from, simplex_shifts,
    triangle_piece, triangle_slice_area,
)


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def cantorset(digits, depth):
    """Integer embedding of a base-seven prefix cloud."""
    return sorted({
        tuple(sum(digit[j] * 7 ** i for i, digit in enumerate(word))
              for j in range(len(digits[0])))
        for word in product(digits, repeat=depth)
    })


def staggered_cloud(n, size):
    random = Random(7109 + 97 * n + size)
    points = set()
    while len(points) < size:
        x = random.randrange(1024)
        offsets = [random.randrange(17) for _ in range(n - 1)]
        coords = [x, *(1023 - x + offset + 160 * (len(points) % 3)
                       for offset in offsets)]
        points.add(tuple(coords))
    return sorted(points)


def controls():
    discs = {str(t): disc_control(t)[-1] for t in (0.25, 0.6, 1, 5, 10, 100)}
    disc_grid_max = max(disc_control(i / 100)[-1] for i in range(60, 501))
    require(round(discs["0.25"], 5) == 0.85565, discs)
    require(round(disc_grid_max, 5) == -0.00263, disc_grid_max)

    points = [(0, 0), (1, 0), (0, 1)]
    shifts = simplex_shifts(points)
    expected = {
        Fraction(1, 2): [0, 0, Fraction(3, 2)],
        Fraction(3, 2): [Fraction(-3, 2), 3, 0],
        Fraction(5, 2): [Fraction(1, 2), 1, Fraction(1, 2)],
    }
    simplex = {}
    for t, target in expected.items():
        poly = triangle_piece(shifts, t)
        require(poly == target, (t, poly))
        volume = evaluate(poly, t)
        require(volume == triangle_slice_area(points, t), (t, volume))
        numerator = evaluate(curvature(poly, 2), t)
        second = float(numerator) / (4 * float(volume) ** 1.5)
        simplex[str(t)] = {"coefficients": poly, "signed_numerator": numerator,
                           "root_second_derivative": second}
    require(abs(simplex["3/2"]["root_second_derivative"] + sqrt(3) / 4) < 1e-14,
            simplex)
    require(simplex["5/2"]["root_second_derivative"] == 0, simplex)
    return {"disc_second_derivative": discs, "disc_grid_max_0.60_to_5_step_0.01":
            disc_grid_max, "simplex": simplex}


def analyse(points, shape, exhaustive):
    dim = len(points[0])
    if shape == "triangle":
        shifts = simplex_shifts(points)
        knots = sorted(shift for shift in shifts if shift > 0)

        def piece(sample):
            return triangle_piece(shifts, sample)

        def check(sample, volume):
            if exhaustive:
                require(volume == triangle_slice_area(points, sample),
                        (shape, points, sample))
    else:
        knots = box_knots(points)

        def piece(sample):
            return box_piece(points, sample)

        def check(sample, volume):
            if exhaustive:
                require(volume == box_inclusion_exclusion(points, sample),
                        (shape, points, sample))

    last = max(knots, default=0)
    chambers = list(zip([0, *knots], knots))
    if not exhaustive:
        chambers = chambers[-3:]
    samples = [Fraction(a + b, 2) for a, b in chambers]
    samples.extend([last + 1, 2 * last + 1, 16 * last + 1, 256 * last + 1])
    numerators = []
    for sample in samples:
        poly = piece(sample)
        value = evaluate(poly, sample)
        check(sample, value)
        numerators.append(evaluate(curvature(poly, dim), sample))

    tail = piece(last + 1)
    raw = curvature(tail, dim)
    lead = next((c for c in reversed(raw) if c), 0)
    require(lead <= 0 and all(z <= 0 for z in numerators[-4:]), (shape, points))
    shift = last
    if not nonpositive_from(raw, shift):
        shift = max(1, shift)
        while not nonpositive_from(raw, shift):
            shift *= 2
    return {"shape": shape, "points": points, "knot_count": len(knots),
            "last_knot": last, "samples": samples,
            "curvature_numerators": numerators, "eventual_volume": tail,
            "eventual_curvature_numerator": raw, "certified_from": shift,
            "fixed_radius_cross_checks": len(samples) if exhaustive else 0}


def ball_controls():
    centres = sorted({x for x, in cantorset([(0,), (2,), (6,)], 4)})
    span = centres[-1] - centres[0]
    knots = sorted({Fraction(b - a, 2) for a, b in zip(centres, centres[1:])})
    tail = collinear_ball_piece(centres, span)
    expected = [-sum(Fraction((b - a) ** 3, 12)
                     for a, b in zip(centres, centres[1:])), 0,
                span, Fraction(4, 3)]
    require(tail == expected, tail)
    polynomial = curvature(tail, 3)
    require(nonpositive_from(polynomial, span), polynomial)
    samples = [Fraction(a + b, 2) for a, b in zip([0, *knots], knots)]
    samples.extend([span, 16 * span, 256 * span])
    for t in samples:
        # Integrate each ball's cross-section on its Voronoi interval.
        integral = 0
        for i, centre in enumerate(centres):
            left = max(-t, Fraction(centres[i - 1] - centre, 2)) if i else -t
            right = min(t, Fraction(centres[i + 1] - centre, 2)) if i + 1 < len(centres) else t
            integral += t ** 2 * (right - left) - Fraction(right ** 3 - left ** 3, 3)
        require(evaluate(collinear_ball_piece(centres, t), t) == integral, t)
    return {"centres": centres, "knots": knots, "eventual_volume_over_pi": tail,
            "eventual_curvature_numerator_using_volume_over_pi": polynomial,
            "certified_from": span, "fixed_radius_cross_checks": samples}


def timing(shape, n, size):
    points = staggered_cloud(n, size)
    times = []
    expected = None
    for _ in range(3):
        start = process_time()
        if shape == "triangle":
            shifts = simplex_shifts(points)
            result = triangle_piece(shifts, max(shifts) + 1)
        else:
            result = box_piece(points, 2048)
        times.append(process_time() - start)
        require(expected is None or expected == result, (shape, n, size))
        expected = result
    numerator = curvature(expected, n)
    require(next((v for v in reversed(numerator) if v), 0) <= 0,
            (shape, n, size, expected))
    return {"shape": shape, "n": n, "points": size,
            "cpu_seconds_median": round(median(times), 6), "eventual_volume": expected}


def experiments():
    plane = [(0, 0), (2, 6), (6, 1)]
    space = [(0, 0, 6), (2, 6, 0), (6, 2, 1)]
    exact = []
    for n, digits in ((2, plane), (3, space)):
        for depth in (1, 2, 3):
            points = cantorset(digits, depth)
            for shape in (("square", "triangle") if n == 2 else ("cube",)):
                exact.append(analyse(points, shape, depth < 3))
    exact.extend(analyse(staggered_cloud(n, 12), shape, True)
                 for shape, n in (("square", 2), ("triangle", 2), ("cube", 3)))
    separated = []
    for n, shape in ((2, "square"), (2, "triangle"), (3, "cube")):
        cluster = [(0, 0), (0, 1), (1, 0)] if shape == "triangle" else list(product((0, 1), repeat=n))
        points = [*cluster, (10, *((0,) * (n - 1)))]
        row = analyse(points, shape, True)
        require(any(z > 0 for z in row["curvature_numerators"][:-4]), row)
        separated.append(row)
    return {"controls": controls(), "exact_cases": exact, "separated_cases": separated,
            "ball_case": ball_controls()}


def benchmarks():
    return {"python": sys.version.split()[0], "machine": platform.machine(),
            "benchmarks": [timing(shape, n, size)
                           for shape, n in (("square", 2), ("triangle", 2), ("cube", 3))
                           for size in (8, 16, 32, 64, 128)]}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", action="store_true")
    args = parser.parse_args()
    result = benchmarks() if args.benchmark else experiments()
    print(json.dumps(result, indent=2, default=str))
