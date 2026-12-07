"""Exact pointwise tests for the 141/100 contact-hull reduction."""

import argparse
from fractions import Fraction as F
from itertools import combinations
from random import Random
from time import perf_counter


C = F(141, 100)
AREA = 4 * C
TARGET = 4 * C**2
S = C**2 - 1
T = (AREA + 8 * (1 - S)**2) / S
DIAGONALS = ((1, 1), (-1, 1), (-1, -1), (1, -1))
DIAMOND = [(2, 0), (0, 2), (-2, 0), (0, -2)]
SQUARE = [(-S, -S), (S, -S), (S, S), (-S, S)]


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def difference(a, b):
    return a[0] - b[0], a[1] - b[1]


def normal(a, b):
    return b[1] - a[1], a[0] - b[0]


def edges(polygon):
    return zip(polygon, polygon[1:] + polygon[:1])


def hull(points):
    ordered = sorted(set(points))
    if len(ordered) <= 1:
        return ordered
    boundary = []
    for order in (ordered, reversed(ordered)):
        chain = []
        for p in order:
            while len(chain) > 1 and cross(difference(chain[-1], chain[-2]),
                                           difference(p, chain[-1])) <= 0:
                chain.pop()
            chain.append(p)
        boundary.extend(chain[:-1])
    return boundary


def doubled_area(polygon):
    return sum(cross(a, b) for a, b in edges(polygon))


def clip(polygon, n, upper):
    """Clip a counterclockwise polygon by n·p <= upper."""
    result = []
    for a, b in edges(polygon):
        da, db = dot(n, a) - upper, dot(n, b) - upper
        if da <= 0:
            result.append(a)
        if da * db < 0:
            weight = F(da, da - db)
            result.append(tuple(a[i] + weight * (b[i] - a[i]) for i in range(2)))
    return result


def chains(inner):
    """Each row represents twice the signed added area, n·p-offset."""
    for i, start in enumerate(inner):
        offset = 0
        for length in range(1, len(inner)):
            j = (i + length) % len(inner)
            a, b = inner[j - 1], inner[j]
            offset += cross(a, b)
            yield normal(start, b), offset


def illumination(inner, polygon, budget):
    for n, offset in chains(inner):
        polygon = clip(polygon, n, offset + budget)
    return hull(polygon)


def span(polygon, n):
    coordinates = [dot(n, p) for p in polygon]
    return min(coordinates), max(coordinates)


def short_parallelogram(outer):
    widths = []
    for a, b in edges(outer):
        n = normal(a, b)
        low, high = span(outer, n)
        widths.append((n, high - low))
    return any(s * t < TARGET * abs(cross(n, m))
               for (n, s), (m, t) in combinations(widths, 2))


def affine_section_bounds(outer, inner, budget, n, paired, error=0):
    """Return affine upper bounds on section length in v = det(n,p)."""
    v = (-n[1], n[0])
    gram = dot(n, n)
    upper, lower = [], []
    for a, b in edges(outer):
        k = normal(a, b)
        alpha, beta, gamma = dot(k, n), dot(k, v), dot(k, a) * gram
        if beta > 0:
            upper.append((F(-alpha, beta), F(gamma, beta)))
        elif beta < 0:
            lower.append((F(alpha, beta), F(-gamma, beta)))
    # Points of the radius-two diamond move by at most 2*error in
    # each projected coordinate when the normal moves by error in max norm.
    slack = 2 * error
    lines = [(a + b, c + d + slack * (abs(a) + abs(b) + 2))
             for a, c in upper for b, d in lower]
    if paired:
        positive, negative = [], []
        for k, off in chains(inner):
            alpha, beta = dot(k, n), dot(k, v)
            if beta > 0:
                positive.append((alpha, beta, off))
            elif beta < 0:
                negative.append((alpha, -beta, off))
        for a, b, e in positive:
            for d, f, g in negative:
                slope = F(-a, b) - F(d, f)
                intercept = gram * (F(e, b) + F(g, f) + F(budget, min(b, f)))
                intercept += slack * (abs(F(a, b)) + abs(F(d, f)) + 2)
                lines.append((slope, intercept))
    return lines


def lower_envelope(lines):
    """Yield the lower envelope in increasing order of the argument."""
    segments = []
    for slope, intercept in sorted(set(lines), key=lambda row: (-row[0], row[1])):
        if segments and slope == segments[-1][0]:
            continue
        start = None
        while segments:
            prev_slope, prev_intercept, prev_start = segments[-1]
            start = F(intercept - prev_intercept, prev_slope - slope)
            if prev_start is None or start > prev_start:
                break
            segments.pop()
        segments.append((slope, intercept, start))
    return segments


def quadratic_max(a, b, c, d, left, right):
    """Maximum of (a u+b)(c u+d) on a closed interval."""
    points = [left, right]
    if a * c < 0:
        stationary = F(-(a * d + b * c), 2 * a * c)
        if left < stationary < right:
            points.append(stationary)
    return max((a * u + b) * (c * u + d) for u in points)


def trapezoid_bound(outer, inner, budget, n, paired, error=0):
    gram_lower = sum(max(0, abs(value) - error)**2 for value in n)
    if gram_lower == 0:
        return None
    slack = 2 * error
    low, high = span(outer, n)
    h_low, h_high = span(inner, n)
    left, right = F(low + h_high, 2) - slack, F(high + h_low, 2) + slack
    low, high = low - slack, high + slack
    center = F(low + high, 2)
    lines = affine_section_bounds(outer, inner, budget, n, paired, error)
    runs = lower_envelope(lines)
    largest = 0
    for i, (slope, intercept, start) in enumerate(runs):
        u = left if start is None else max(left, start)
        v = right if i + 1 == len(runs) else min(right, runs[i + 1][2])
        for a, b, g, h in ((2, -2 * low, u, min(v, center)),
                           (-2, 2 * high, max(u, center), v)):
            if g <= h:
                largest = max(largest, quadratic_max(a, b, slope, intercept, g, h))
    return F(largest, gram_lower)


def subdivision_verifies(outer, inner, budget, n, error):
    """Use interval endpoints to check the product without quadratic maxima."""
    gram = sum(max(0, abs(value) - error)**2 for value in n)
    if gram == 0:
        return False
    slack = 2 * error
    low, high = span(outer, n)
    h_low, h_high = span(inner, n)
    left, right = F(low + h_high, 2) - slack, F(high + h_low, 2) + slack
    low, high = low - slack, high + slack
    center = F(low + high, 2)
    lines = affine_section_bounds(outer, inner, budget, n, True, error)
    cells = 128
    for i in range(cells):
        a = left + F(i, cells) * (right - left)
        b = left + F(i + 1, cells) * (right - left)
        u = min(b, max(a, center))
        width = 2 * min(u - low, high - u)
        length = min(max(slope * a + off, slope * b + off) for slope, off in lines)
        if width * length >= TARGET * gram:
            return False
    return True


def outer_model(contacts, core, error=0):
    if error:
        factor = S / (S + error)
        inner = hull(core + [(factor * x, factor * y) for x, y in contacts])
    else:
        inner = hull(core + contacts)
    budget = 2 * AREA - doubled_area(inner)
    if budget < 0:
        return inner, None, budget
    outer = DIAMOND
    for n, p in zip(((1, 0), (0, 1), (-1, 0), (0, -1)), contacts):
        outer = clip(outer, n, dot(n, p) + error)
    if any(cross(difference(b, a), difference(p, a)) < 0
           for p in inner for a, b in edges(outer)):
        return inner, None, budget
    outer = illumination(inner, outer, budget)
    assert all(cross(difference(b, a), difference(p, a)) >= 0
               for p in inner for a, b in edges(outer))
    return inner, outer, budget


def assess(contacts, core):
    inner, outer, budget = outer_model(contacts, core)
    if outer is None:
        return 0
    diagonal_support = min(span(outer, n)[1] for n in DIAGONALS)
    if diagonal_support <= 0 or diagonal_support**2 < 2 * C**2:
        return 1
    if short_parallelogram(outer):
        return 2
    for n in DIAGONALS[:2]:
        bound = min(b for a, b in affine_section_bounds(outer, inner, budget, n, False))
        if 4 * bound < TARGET * dot(n, n):
            return 3
    directions = [normal(a, b) for a, b in combinations(contacts, 2) if a != b]
    values = [trapezoid_bound(outer, inner, budget, n, False) for n in directions]
    if min(values) < TARGET:
        return 4
    values = [trapezoid_bound(outer, inner, budget, n, True) for n in directions]
    if min(values) < TARGET:
        return 5
    return 6


def verify_trapezoid_box(contacts, core, error):
    """Test a common envelope and six uncertain contact-chord directions."""
    factor = S / (S + error)
    common_core = hull(SQUARE + [(factor * x, factor * y) for x, y in core])
    inner, outer, budget = outer_model(contacts, common_core, error)
    if outer is None:
        return None
    certifiable = []
    for i, j in combinations(range(len(contacts)), 2):
        n = normal(contacts[i], contacts[j])
        for paired in (False, True):
            bound = trapezoid_bound(outer, inner, budget, n, paired, 2 * error)
            if bound is not None and bound < TARGET:
                certifiable.append((paired, bound, i, j))
    return min(certifiable, default=None)


def section_core(first, second):
    return [(-first, -first), (second, -second), (C**2 - first, C**2 - first),
            (second - C**2, C**2 - second)]


def cover_endpoint_box(contacts, radius, depth_limit, details=False):
    """Partition both endpoint parameters for a fixed box of contact labels."""
    stack = [(S, F(1), S, F(1), 0)]
    passed = [0] * 4
    deepest = 0
    while stack:
        a, b, d, e, depth = stack.pop()
        core = [(-a, -a), (d, -d), (C**2 - b, C**2 - b), (e - C**2, C**2 - e)]
        inner, outer, budget = outer_model(contacts, core, radius)
        deepest = max(deepest, depth)
        if outer is None:
            passed[0] += 1
            continue
        support = min(span(outer, n)[1] for n in DIAGONALS)
        if support <= 0 or support**2 < 2 * C**2:
            passed[1] += 1
            continue
        if short_parallelogram(outer):
            passed[2] += 1
            continue
        certificate = None
        for i, j in combinations(range(len(contacts)), 2):
            n = normal(contacts[i], contacts[j])
            bound = trapezoid_bound(outer, inner, budget, n, True, 2 * radius)
            if bound is not None and bound < TARGET:
                certificate = i, j, bound
                break
        if certificate is not None:
            if details:
                i, j, bound = certificate
                assert subdivision_verifies(outer, inner, budget, normal(contacts[i], contacts[j]),
                                            2 * radius)
                ceiling = -(-bound.numerator * 10**8 // bound.denominator)
                print(f'  endpoint cell [{a},{b}] x [{d},{e}], chord {(i, j)}, '
                      f'upper bound {ceiling}/{10**8}')
            passed[3] += 1
            continue
        if depth == depth_limit:
            return passed, deepest, (a, b, d, e)
        if b - a >= e - d:
            mid = (a + b) / 2
            stack.extend([(a, mid, d, e, depth + 1), (mid, b, d, e, depth + 1)])
        else:
            mid = (d + e) / 2
            stack.extend([(a, b, d, mid, depth + 1), (a, b, mid, e, depth + 1)])
    return passed, deepest, None


def continuous_control(radius):
    contacts = [(F(x, 10**6), F(y, 10**6)) for x, y in
                [(1501289, -169462), (419726, 1253157), (-1304374, -327083),
                 (150082, -1581944)]]
    assert assess(contacts, SQUARE) == 6
    passed, deepest, unresolved = cover_endpoint_box(contacts, radius, 16, details=True)
    assert unresolved is None, unresolved
    print(f'Continuous control: contact radius {radius}, all midpoint parameters, '
          f'leaf counts {passed}, max bisection depth {deepest} PASS')
    print(f'Continuous cross-check: {128 * passed[3]} rational midpoint subintervals PASS')


def controls():
    square = [(F(-1), F(-1)), (F(1), F(-1)), (F(1), F(1)), (F(-1), F(1))]
    points = [(F(x, 2), F(y, 2)) for x in range(-6, 7) for y in range(-6, 7)]
    rows = list(chains(square))
    for p in points:
        actual = doubled_area(hull(square + [p])) - doubled_area(square)
        assert actual == max(0, *(dot(n, p) - off for n, off in rows))
    for x in (F(-1), F(-1, 3), F(0), F(2, 3), F(1)):
        for p, q in [((x, F(4)), (x, F(-2))), ((x, F(3)), (x, F(-4)))]:
            assert (doubled_area(hull(square + [p, q])) + doubled_area(square)
                    == doubled_area(hull(square + [p])) + doubled_area(hull(square + [q])))
    # Section widths in the box are 6, but the joint extras leave length 4.
    box = [(F(-1), F(-3)), (F(1), F(-3)), (F(1), F(3)), (F(-1), F(3))]
    lines = affine_section_bounds(box, square, F(4), (1, 0), True)
    assert min(b for _, b in lines) == 4
    assert trapezoid_bound(box, square, F(4), (1, 0), False) == 12
    assert trapezoid_bound(box, square, F(4), (1, 0), True) == 8
    lines = [(F(a), F(b)) for a, b in ((2, 1), (2, 3), (0, 0), (-1, 0), (-2, 1))]
    envelope = lower_envelope(lines)
    for i in range(-20, 21):
        x = F(i, 8)
        a, b, _ = [row for row in envelope if row[2] is None or row[2] <= x][-1]
        assert a * x + b == min(a * x + b for a, b in lines)
    assert quadratic_max(2, 0, -2, 4, F(0), F(2)) == 4
    print('Exact controls: 169 illumination points, 10 paired hulls, section-budget witness, '
          '41 envelope values and quadratic maximum PASS')


def draw(rng):
    def between(lo, hi):
        return lo + (hi - lo) * F(rng.randrange(10001), 10000)

    width = between(F('2.34'), F('3.37'))
    if TARGET / width > T - width:
        return None
    height = between(TARGET / width, T - width)
    e = between(max(S, width - 2), min(2, width - S))
    n = between(max(S, height - 2), min(2, height - S))
    heights = e, n, width - e, height - n
    tangent = [between(h - 2, 2 - h) for h in heights]
    w, s = heights[2:]
    a, b, d, f = tangent
    contacts = [(e, a), (-b, n), (-w, -d), (f, -s)]
    return contacts, section_core(between(S, 1), between(S, 1))


def verify_survivors():
    """Replay all centered-core survivors at seed 141 in the sample of 4,096."""
    indices = {27, 159, 528, 1234, 1408, 1598, 1658, 2300, 2449, 2469,
               2598, 2881, 2992, 3154, 3252, 3444, 3701, 3795, 3956}
    rng = Random(141)
    radius = F(1, 100000)
    total = excluded = cells = 0
    for i in range(4096):
        model = draw(rng)
        if i not in indices:
            continue
        assert model is not None
        contacts, _ = model
        assert assess(contacts, SQUARE) == 6
        rounded = [tuple(F(round(z * 10**6), 10**6) for z in point) for point in contacts]
        assert all(abs(z - w) <= radius for p, q in zip(contacts, rounded) for z, w in zip(p, q))
        leaves, depth, failure = cover_endpoint_box(rounded, radius, 10)
        print(f'  survivor {i}: {sum(leaves)} certified cells, depth {depth}, '
              f'first unresolved cell {failure}')
        cells += sum(leaves)
        excluded += int(failure is None)
        total += 1
    assert total == len(indices)
    print(f'Survivor follow-up: {excluded}/{total} whole midpoint domains covered, '
          f'{cells} certified cells, contact radius {radius}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--draws', type=int, default=0)
    parser.add_argument('--seed', type=int, default=141)
    parser.add_argument('--continuous', action='store_true')
    parser.add_argument('--survivors', action='store_true')
    parser.add_argument('--contact-radius', type=F, default=F(1, 1000))
    args = parser.parse_args()
    controls()
    if args.continuous:
        if args.contact_radius <= 0:
            parser.error('--contact-radius must be positive')
        continuous_control(args.contact_radius)
    if args.survivors:
        verify_survivors()
    if args.draws:
        counts = [[0] * 7 for _ in range(2)]
        rng = Random(args.seed)
        start = perf_counter()
        worst = [None, None]
        box_examples = [None, None]
        for i in range(args.draws):
            model = draw(rng)
            if model is None:
                continue
            contacts, core = model
            for j, points in enumerate((SQUARE, core)):
                outcome = assess(contacts, points)
                counts[j][outcome] += 1
                if outcome >= 5 and (worst[j] is None or outcome > worst[j][0]):
                    worst[j] = outcome, i, contacts, points
                if outcome in (4, 5) and box_examples[j] is None:
                    for error in (F(1, 100000), F(1, 1000000)):
                        box = verify_trapezoid_box(contacts, points, error)
                        if box is not None:
                            box_examples[j] = i, error, box
                            break
        print('Categories: incompatible core, diamond support, parallelogram, original section, '
              'single-point contact trapezoid, paired contact trapezoid, unresolved')
        print(f'{args.draws} attempts, centered core: {counts[0]}')
        print(f'{args.draws} attempts, retained sections: {counts[1]}')
        print(f'Wall seconds: {perf_counter() - start:.2f}')
        for label, box_example in zip(('centered', 'retained'), box_examples):
            if box_example is not None:
                draw_id, error, (paired, bound, i, j) = box_example
                ceiling = -(-bound.numerator * 10**8 // bound.denominator)
                print(f'{label} box: draw {draw_id}, radius {error}, contact pair {(i, j)}, '
                      f'paired {paired}, upper bound {ceiling}/{10**8}')
        for label, item in zip(('centered', 'retained'), worst):
            if item is not None:
                outcome, i, contacts, points = item
                printable_contacts = [[str(x), str(y)] for x, y in contacts]
                printable_core = [[str(x), str(y)] for x, y in points]
                print(f'{label} outcome {outcome}, draw {i}, contacts {printable_contacts}, core {printable_core}')


if __name__ == '__main__':
    main()
