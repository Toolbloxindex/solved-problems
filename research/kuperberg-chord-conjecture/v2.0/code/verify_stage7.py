"""Rational checks for aligned supports in the normalized chord problem."""

import argparse
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys
from time import perf_counter

# Permit the isolated-mode replay of the preceding stage's geometry helpers.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_stage6 as model


RADIUS = F(99702, 50000)
OFFSET = model.T - 2 * model.S - RADIUS
AXES = ((F(1, 2), F(-1, 2)), (F(1, 2), F(1, 2)))


def scaled(point, factor):
    return tuple(factor * coordinate for coordinate in point)


def translate(point, direction, distance):
    return tuple(value + distance * component for value, component in zip(point, direction))


def strip(interval, slope, intercept, limit):
    """Intersect an interval with slope*t + intercept <= limit."""
    lo, hi = interval
    if slope > 0:
        hi = min(hi, F(limit - intercept, slope))
    elif slope < 0:
        lo = max(lo, F(limit - intercept, slope))
    elif intercept > limit:
        return None
    return (lo, hi) if lo <= hi else None


def quadrilateral_outer(inner, outer):
    """Apply det(a-c, x-y) in absolute value < 8 for all four points of P."""
    for a, c in combinations(inner, 2):
        n = model.normal(a, c)
        low, high = model.span(inner, n)
        if high - low >= 8:
            return None
        outer = model.clip(outer, n, low + 8)
        outer = model.clip(outer, scaled(n, -1), 8 - high)
    boundary = model.hull(outer)
    return boundary if len(boundary) >= 3 else None


def aligned_range(inner, outer, budget, axis, paired=True):
    """Return the allowed translations for one aligned support segment."""
    direction = AXES[axis]
    base = scaled(AXES[1 - axis], RADIUS)
    opposite = scaled(base, -1)
    interval = -OFFSET, OFFSET
    for a, b in model.edges(outer):
        n = model.normal(a, b)
        interval = strip(interval, model.dot(n, direction), abs(model.dot(n, base)),
                         model.dot(n, a))
        if interval is None:
            return None
    if not paired:
        return interval

    plus = [(F(0), F(0))]
    minus = [(F(0), F(0))]
    for n, off in model.chains(inner):
        slope = model.dot(n, direction)
        value = model.dot(n, base)
        plus.append((slope, value - off))
        minus.append((slope, -value - off))

    # The sum of two maxima is the maximum of all pairs of rows. The pair
    # is rational and the feasible set on the translation line is an interval.
    for a, b in plus:
        for c, d in minus:
            interval = strip(interval, a + c, b + d, budget)
            if interval is None:
                return None
    return interval


def aligned_core(inner, ranges):
    """Find points present for every actual translation in each range."""
    points = list(inner)
    for axis, (lo, hi) in enumerate(ranges):
        shift = F(lo + hi, 2)
        error = F(hi - lo, 4)
        factor = model.S / (model.S + error)
        base = scaled(AXES[1 - axis], RADIUS)
        for sign in (-1, 1):
            nominal = translate(scaled(base, sign), AXES[axis], shift)
            points.append(scaled(nominal, factor))
    return model.hull(points)


def tilt_bound(contacts, error):
    """Uniform bound from two tilted parallelograms and the four cap budget."""
    heights = contacts[0][0], contacts[1][1], -contacts[2][0], -contacts[3][1]
    tangent = contacts[0][1], contacts[1][0], contacts[2][1], contacts[3][0]
    alpha = [height - error - model.S for height in heights]
    if min(alpha) <= 0:
        return None
    admissible = [a / (2 - model.S + abs(t) + error)
                  for a, t in zip(alpha, tangent)]
    p = min(F(1), admissible[0], admissible[2])
    r = min(F(1), admissible[1], admissible[3])
    theta = max(2 * p / alpha[0], 2 * r / alpha[1],
                2 * p / alpha[2], 2 * r / alpha[3])
    x_upper = heights[0] + heights[2] + 2 * error
    y_upper = heights[1] + heights[3] + 2 * error
    z_lower = max(sum(heights) - 4 * error, model.AREA)
    z_upper = min(x_upper + y_upper, model.T)
    if z_lower > z_upper:
        return F(0)
    dx, dy = tangent[0] - tangent[2], tangent[1] - tangent[3]
    dx_values = dx - 2 * error, dx + 2 * error
    dy_values = dy - 2 * error, dy + 2 * error
    product_lower = min(a * b for a in dx_values for b in dy_values)
    k = max(x_upper + p * max(map(abs, dx_values)), y_upper + r * max(map(abs, dy_values)))

    def errors(z):
        bound = theta * model.S * (model.T - z)
        return k * bound / 2 + bound**2 / 8

    # XY <= z^2/4. The averaged error bound plus either product bound is
    # convex in z, so checking the ends suffices.
    pr = p * r
    products = []
    for upper, constant in ((1, -pr * product_lower), (1 - pr, 8 * pr)):
        from_sum = max(upper * z**2 / 4 + constant + errors(z)
                       for z in (z_lower, z_upper))
        products.append(min(from_sum, upper * x_upper * y_upper + constant + errors(z_lower)))
    return min(products) / (1 + pr)


def improve(inner, outer, budget):
    outer = quadrilateral_outer(inner, outer)
    if outer is None:
        return 'inscribed quadrilateral', inner, None, budget
    ranges = [aligned_range(inner, outer, budget, axis, paired=False) for axis in range(2)]
    if None in ranges:
        return 'unaligned opposite supports', inner, None, budget
    ranges = [aligned_range(inner, outer, budget, axis) for axis in range(2)]
    if None in ranges:
        return 'joint aligned area', inner, None, budget
    inner = aligned_core(inner, ranges)
    budget = 2 * model.AREA - model.doubled_area(inner)
    if budget <= 0:
        return 'aligned core area', inner, None, budget
    outer = model.illumination(inner, outer, budget)
    outer = quadrilateral_outer(inner, outer)
    if outer is None:
        return 'aligned inscribed quadrilateral', inner, None, budget
    return None, inner, outer, budget


def box_model(contacts, radius, endpoints):
    a, b, d, e = endpoints
    core = [(-a, -a), (d, -d), (model.C**2 - b, model.C**2 - b),
            (e - model.C**2, model.C**2 - e)]
    return model.outer_model(contacts, core, radius)


def shear_bound(inner, outer, budget, n, error, quadrilateral_limit):
    """Bound all actual contact chords without dividing by a perturbed norm."""
    nx, ny = n
    if abs(ny) > abs(nx):
        nx, ny = ny, nx
        inner = [(y, x) for x, y in reversed(inner)]
        outer = [(y, x) for x, y in reversed(outer)]
    if nx < 0:
        nx, ny = -nx, -ny
    if nx <= error:
        return None
    ratios = [F(num, den) for num in (ny - error, ny + error)
              for den in (nx - error, nx + error)]
    t_min, t_max = min(ratios), max(ratios)
    lo_outer = min(x + t * y for x, y in outer for t in (t_min, t_max))
    hi_outer = max(x + t * y for x, y in outer for t in (t_min, t_max))
    lo_inner = min(max(x + t_min * y, x + t_max * y) for x, y in inner)
    hi_inner = max(min(x + t_min * y, x + t_max * y) for x, y in inner)
    left = (lo_outer + hi_inner) / 2
    right = (hi_outer + lo_inner) / 2
    if left > right:
        return F(0)
    if left < -model.S or right > model.S:
        return None

    def rows(inequalities):
        top, bottom = [], []
        for (a, b), c in inequalities:
            low, high = sorted((b - a * t_min, b - a * t_max))
            if low > 0:
                top.append((a, low, c))
            if high < 0:
                bottom.append((a, -high, c))
        return top, bottom

    top, bottom = rows((model.normal(a, b), model.dot(model.normal(a, b), a))
                       for a, b in model.edges(outer))
    lines = [(F(-a, b) - F(d, e), F(c, b) + F(f, e))
             for a, b, c in top for d, e, f in bottom]
    top, bottom = rows(model.chains(inner))
    lines.extend((F(-a, b) - F(d, e), F(c, b) + F(f, e) + F(budget, min(b, e)))
                 for a, b, c in top for d, e, f in bottom)
    if not lines:
        return None
    runs = list(model.lower_envelope(lines))
    width_lines = [(F(2), -2 * lo_outer), (F(-2), 2 * hi_outer)]
    if quadrilateral_limit:
        width_lines.append((F(0), F(8, nx - error)))
    widths = list(model.lower_envelope(width_lines))
    largest = F(0)
    for i, (slope, intercept, start) in enumerate(runs):
        lo = left if start is None else max(left, start)
        hi = right if i + 1 == len(runs) else min(right, runs[i + 1][2])
        for j, (a, b, begin) in enumerate(widths):
            u = lo if begin is None else max(lo, begin)
            v = hi if j + 1 == len(widths) else min(hi, widths[j + 1][2])
            if u <= v:
                largest = max(largest, model.quadratic_max(a, b, slope, intercept, u, v))
    return largest


def classify(inner, outer, budget, directions, error, method):
    if outer is None or budget <= 0:
        return 'initial core'
    if method == 'enhanced':
        reason, inner, outer, budget = improve(inner, outer, budget)
        if reason is not None:
            return reason
    support = min(model.span(outer, n)[1] for n in model.DIAGONALS)
    if support <= 0 or support**2 < 2 * model.C**2:
        return 'diagonal support'
    if model.short_parallelogram(outer):
        return 'parallelogram'
    for n in directions:
        if method == 'baseline':
            gain = model.trapezoid_bound(outer, inner, budget, n, True, 2 * error)
        else:
            gain = shear_bound(inner, outer, budget, n, 2 * error, method == 'enhanced')
        if gain is not None and gain < model.TARGET:
            return 'chord trapezoid'
    return None


def cover(contacts, radius, depth_limit, method):
    if method == 'enhanced':
        tilt = tilt_bound(contacts, radius)
        if tilt is not None and tilt < model.TARGET:
            return {'tilted parallelogram': 1}, []
    directions = [model.normal(a, b) for a, b in combinations(contacts, 2) if a != b]
    stack = [(model.S, F(1), model.S, F(1), 0)]
    excluded = {}
    failures = []
    while stack:
        a, b, d, e, depth = stack.pop()
        bounds = a, b, d, e
        inner, outer, budget = box_model(contacts, radius, bounds)
        reason = classify(inner, outer, budget, directions, radius, method)
        if reason is not None:
            excluded[reason] = excluded.get(reason, 0) + 1
            continue
        if depth == depth_limit:
            failures.append(bounds)
        elif b - a >= e - d:
            mid = (a + b) / 2
            stack.extend([(a, mid, d, e, depth + 1), (mid, b, d, e, depth + 1)])
        else:
            mid = (d + e) / 2
            stack.extend([(a, b, d, mid, depth + 1), (a, b, mid, e, depth + 1)])
    return excluded, failures


def fixtures(indices):
    rng = model.Random(141)
    for i in range(max(indices) + 1):
        point = model.draw(rng)
        if i in indices:
            assert point is not None
            yield i, [tuple(F(round(z * 10**6), 10**6) for z in contact) for contact in point[0]]


def balanced_control():
    """Uniform exclusion in terms of just the two minimum cap heights."""
    low, high = F(12, 5), F(331, 100)
    gamma = F(69, 250)
    scale = 4 - 2 * model.S
    slope = gamma / (scale - gamma)
    rho = (model.T**2 / 4 - model.TARGET) / (2 * model.TARGET - 8)
    assert 0 < low < model.T / 2 < high
    assert low * (model.T - low) < model.TARGET
    assert high * (model.T - high) < model.TARGET
    theta = F(13, 5) / scale
    k = high + F(3, 10) * (4 - low)
    d_max = model.S * (model.T - model.AREA)
    # This implies the error term is no larger than (T^2-z^2)/4.
    assert 0 < slope < F(3, 10) < 1
    assert k * theta * model.S / 2 + theta**2 * model.S * d_max / 8 < (
        model.T + model.AREA) / 4
    assert slope**2 > rho
    print(f'Uniform cap control: radius-free threshold gamma={gamma}, '
          f'tilt-product threshold={rho} PASS')


def tilt_survey():
    indices = {27, 159, 528, 1234, 1408, 1598, 1658, 2300, 2449, 2469,
               2598, 2881, 2992, 3154, 3252, 3444, 3701, 3795, 3956}
    radii = [F(x) for x in ('0.08', '0.07', '0.06', '0.04', '0.02', '0.01', '0.005',
                             '0.002', '0.001', '0')]
    totals = [0] * len(radii)
    hardest = []
    examples = dict(fixtures(indices))
    for i, points in examples.items():
        bounds = [tilt_bound(points, radius) for radius in radii]
        passed = [bound is not None and bound < model.TARGET for bound in bounds]
        totals = [total + outcome for total, outcome in zip(totals, passed)]
        largest = next((j for j, outcome in enumerate(passed) if outcome), None)
        if largest is None:
            hardest.append(i)
            print(f'  draw={i} no tilt certificate for the exact contact tuple')
        else:
            bound = bounds[largest]
            ceiling = -(-bound.numerator * 10**8 // bound.denominator)
            print(f'  draw={i} radius={radii[largest]} upper={ceiling}/100000000')
    print('Tilt survey at descending radii:', list(zip(radii, totals)))
    assert totals[-1] >= 16
    assert hardest == [528, 2598, 3444], hardest
    points = examples[27]
    bound = tilt_bound(points, F(3, 50))
    assert bound < F(794457, 100000) < model.TARGET
    middle = (model.S + 1) / 2
    inner, outer, budget = box_model(points, F(3, 50), (middle,) * 4)
    directions = [model.normal(a, b) for a, b in combinations(points, 2)]
    assert classify(inner, outer, budget, directions, F(3, 50), 'baseline') is None
    print('At the radius-3/50 control, Stage 6 leaves the central midpoint pair unresolved.')

    # A separate rational bound for the control uses fixed tilt slopes and
    # dominates the entire error term by (T^2-z^2)/4.
    p, r, error = F(91, 500), F(137, 1000), F(3, 50)
    for (x, y), height, tangent, slope in zip(
            points, (1, 1, -1, -1), (False, True, False, True), (p, r, p, r)):
        radial = height * (y if tangent else x)
        transverse = x if tangent else y
        alpha = radial - error - model.S
        assert slope * (2 - model.S + abs(transverse) + error) <= alpha
        assert 2 * slope <= F(3, 2) * alpha
    theta, k = F(3, 2), F(361, 100)
    assert F(331, 100) + max(p, r) * F(8, 5) <= k
    d_max = model.S * (model.T - model.AREA)
    assert k * theta * model.S / 2 + theta**2 * model.S * d_max / 8 < (
        model.T + model.AREA) / 4
    assert (model.T**2 / 4 + p * r * (8 - model.TARGET)) / (1 + p * r) < model.TARGET
    print('Fixed-slope cross-check for the radius-3/50 control PASS')

    rescues = {528: F(1, 500), 2598: F(1, 100), 3444: F(1, 100),
               2469: F(1, 1000), 3154: F(1, 1000)}
    for i, radius in rescues.items():
        counts, failures = cover(examples[i], radius, 5, 'enhanced')
        assert not failures
        print(f'  draw={i} additional certificate radius={radius} excluded={counts}')
    assert sum(tilt_bound(points, F(1, 1000)) < model.TARGET
               for points in examples.values()) == len(examples) - len(rescues)
    print('All 19 contact boxes at radius 1/1000 excluded for every midpoint offset.')


def controls():
    assert RADIUS**2 < 2 * model.C**2
    assert 0 < OFFSET < 2 * model.S
    # Symmetric strips force the contact offsets to be exactly zero.
    diamond = [scaled(point, RADIUS / 2) for point in model.DIAMOND]
    for axis in range(2):
        direction = AXES[axis]
        base = scaled(AXES[1 - axis], RADIUS)
        narrow = model.clip(diamond, scaled(direction, 2), F(0))
        narrow = model.clip(narrow, scaled(direction, -2), F(0))
        assert aligned_range(model.SQUARE, narrow, F(10), axis, paired=False) == (0, 0)
        centered = [base, scaled(base, -1)]
        required = (model.doubled_area(model.hull(model.SQUARE + centered))
                    - model.doubled_area(model.SQUARE))
        # For this symmetric core the joint cost is even convex and minimized
        # at zero. Each point alone costs exactly half of the joint cost.
        assert required > 0
        assert aligned_range(model.SQUARE, diamond, required / 2, axis) is None
        interval = aligned_range(model.SQUARE, diamond, required, axis)
        assert interval is not None and interval[0] <= 0 <= interval[1]
        assert base in aligned_core(model.SQUARE, [(0, 0), (0, 0)])

    # A skew quadrilateral has all four required support values for the test
    # directions but no aligned pair on the left and right sides of the square.
    a, b = AXES
    outer = model.hull([translate(scaled(a, t), b, u) for t, u in
                        ((-RADIUS, -1), (RADIUS, 1), (0, -RADIUS), (0, RADIUS))])
    assert all(model.span(outer, n) == (-RADIUS, RADIUS) for n in model.DIAGONALS)
    assert aligned_range(model.SQUARE, outer, F(10), 1, paired=False) is None
    # The horizontal and vertical chords of this diamond give determinant 16.
    assert quadrilateral_outer(model.DIAMOND, model.DIAMOND) is None
    # Exact trapezoid control with the same section geometry in two coordinates.
    inner = [(F(x), F(y)) for x, y in ((-1, -1), (1, -1), (1, 1), (-1, 1))]
    outer = [(F(x), F(y)) for x, y in ((-1, -3), (1, -3), (1, 3), (-1, 3))]
    assert shear_bound(inner, outer, F(4), (1, 0), F(0), False) == 8
    assert shear_bound(inner, outer, F(4), (5, 0), F(0), True) == F(32, 5)
    print('Exact controls: pair clipping, strict joint area, four-support separation, '
          'inscribed quadrilateral, rational radius and normalized shear PASS')
    balanced_control()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--index', type=int, default=1408)
    parser.add_argument('--radius', type=F, default=F(1, 500))
    parser.add_argument('--depth', type=int, default=6)
    parser.add_argument('--method', nargs='+', choices=('baseline', 'shear', 'enhanced'),
                        default=['enhanced'])
    parser.add_argument('--survey', action='store_true')
    args = parser.parse_args()
    controls()
    if args.survey:
        tilt_survey()
        return
    points = dict(fixtures({args.index}))[args.index]
    for method in args.method:
        start = perf_counter()
        counts, failures = cover(points, args.radius, args.depth, method)
        print(f'draw={args.index} radius={args.radius} depth={args.depth} '
              f'method={method} excluded={counts} unresolved={len(failures)} '
              f'first={next(iter(failures), None)} seconds={perf_counter()-start:.3f}', flush=True)


if __name__ == '__main__':
    main()
