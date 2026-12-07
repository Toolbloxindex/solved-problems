"""Exact short-cap subdivision for chord quadrilaterals."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_stage9 as section
import verify_stage10 as tilts

C = F(141, 100)
Q, A, S = section.Q, section.A, section.S
geometry = section.model
ALL_TESTS = False


def mul(left, right):
    values = tuple(a * b for a, b in product(left, right))
    return min(values), max(values)


def corners(x, y):
    return list(product(x, y))


def contract(box, radius, slab):
    """Necessary relations before constructing the inner and outer polygons."""
    (el, eh), (hl, hh), (vl, vh), (tl, th), (bl, bh), (pl, ph) = box
    _, rh = radius
    g, a, total, xl, xh, square_budget, _ = slab
    xl, xh = max(xl, el + hl), min(xh, eh + hh)
    if xl > xh:
        return None
    if tilts.classify(Q, rh, slab, ((xl, xh), (el, eh))) is not None:
        return None
    hl, hh = max(hl, xl - eh), min(hh, xh - el, rh - vl)
    vl, vh = max(vl, F(0)), min(vh, rh - hl)
    if hl > hh or vl > vh:
        return None
    eh = min(eh, hh, xh - hl)
    length = Q / (2 * rh)
    w = max(a, length - eh)
    if eh < el or w > rh / 2:
        return None
    ph = min(ph, eh)
    tau = (ph - a) / a
    tl, th = max(tl, -tau), min(th, tau)
    if tl > th:
        return None
    tau = max(abs(tl), abs(th))
    absolute_low = max(F(0), tl, -th)
    # The east corners (a, +/- a) give p >= a(1+|t|).
    pl = max(pl, a * (1 + absolute_low), el - tau * (rh - el))
    eh = min(eh, (ph + tau * rh) / (1 + tau))
    if eh < el:
        return None
    if pl > ph:
        return None
    tv = mul((tl, th), (vl, vh))
    leak = tau * (rh - hl) + max(F(0), tv[1])
    if hl > a and tau * (2 * rh - hl - a) <= hl - a:
        leak = min(leak, 2 * tau * square_budget / (hl - a))
    dl = max(-hh - tau * (rh - hh), -hh + tv[0] - leak)
    H = a + hl
    B = H - tv[1]
    if B > a * tau:
        weighted = (3 * a * H / 2 + Q / 2 * (1 - (a * tau / B)**2) / (1 + (ph - a + leak) / B)
                    - a * (ph - a) * max(F(1), H / B) / 2)
        if weighted >= 8:
            return None
    dh = -hl + tv[1]
    if dl > dh:
        return None
    m_low, m_high = (pl + dl) / 2, (ph + dh) / 2
    width_high = ph - dl
    if width_high <= 0:
        return None
    half = Q / (2 * width_high)
    y_span = total - el - hl
    if 2 * half > y_span:
        return None
    # y=b+v/2 +/- j. The diamond gives |y| <= (R+M)/(1-|t|).
    ymax = (rh + m_high) / (1 - tau)
    bl = max(bl, half - ymax - vh / 2)
    bh = min(bh, ymax - half - vl / 2)
    if bl > bh:
        return None
    # Stage 9's two individual four-point inequalities, evaluated with the
    # actual width range and the tilt interval of this cell.
    center_low, center_high = bl + vl / 2, bh + vh / 2
    delta_low = (a - ph - tv[1]) / 2
    for sign in (-1, 1):
        y = (center_low + sign * half, center_high + sign * half)
        tilt_lower = max(-tau * ymax, mul((tl, th), y)[0])
        coeff = (a - vh, a - vl) if sign == 1 else (a + vl, a + vh)
        radial = 8 - min(c * (delta_low + tilt_lower) for c in coeff)
        assert coeff[0] >= 0 and radial > 0
        limit = radial / (a + hl) - half - 3 * a / 2
        if sign == 1:
            bh = min(bh, limit)
        else:
            bl = max(bl, -limit)
    if bl > bh:
        return None
    box = (el, eh), (hl, hh), (vl, vh), (tl, th), (bl, bh), (pl, ph)
    return box, (m_low, m_high, pl), half, a, w, (bl + vl / 2, bh + vh / 2), g, total, length


def cap_hulls(data, radius):
    box, mid, half, a, w, center, g, total, _ = data
    (el, eh), (hl, hh), (vl, vh), t, _, _ = box
    _, rh = radius
    core = [(-w, -w), (a, -a), (a, a), (-w, w)]
    inner = [*core, (mid[2], F(0))]
    erange = -(rh - el), rh - el
    if t[0] > 0:
        erange = erange[0], min(erange[1], max((box[-1][1] - el) / v for v in t))
    elif t[1] < 0:
        erange = max(erange[0], min((box[-1][1] - el) / v for v in t)), erange[1]
    if erange[0] > erange[1]:
        return 'east support', None, None, None
    east_zone = corners((el, eh), erange)
    inner.extend(section.previous.common_inner(core, east_zone))
    inner.extend(section.previous.common_inner(core, corners((-hh, -hl), (vl, vh))))
    ordinates = []
    for sign in (-1, 1):
        y = tuple(v + sign * half for v in center)
        ordinates.append(y)
        lo, hi = mul(t, y)
        inner.extend(section.previous.common_inner(core, corners((mid[0] - hi, mid[1] - lo), y)))
    inner = section.round_inner(inner)
    budget = 2 * A - geometry.doubled_area(inner)
    if budget <= 0:
        return 'retained hull area', None, None, None
    y_span = total - el - hl
    lower_n = max(w, ordinates[1][0])
    lower_s = max(w, -ordinates[0][1])
    if lower_n + lower_s > y_span:
        return 'axial section and width sum', None, None, None
    outer = [(rh, 0), (0, rh), (-rh, 0), (0, -rh)]
    for n, b in (((-1, 0), hh), ((1, 0), eh),
                 ((0, 1), y_span - lower_s), ((0, -1), y_span - lower_n)):
        outer = geometry.clip(outer, n, b)
    if not outer or any(geometry.dot(n, p) > geometry.dot(n, u)
                        for u, v in geometry.edges(outer) for n in [geometry.normal(u, v)]
                        for p in inner):
        return 'incompatible hulls', None, None, None
    return None, inner, outer, budget


def swap(poly):
    return [(y, x) for x, y in reversed(poly)]


def outer_trapezoid(inner, outer, slopes, width_cap=None):
    """Use the convex hull of two shears to bound every intermediate section."""
    projected = geometry.hull([(y, x + t * y) for x, y in outer for t in slopes])
    lo, hi = geometry.span(projected, (0, 1))
    ilo = min(max(x + t * y for t in slopes) for x, y in inner)
    ihi = max(min(x + t * y for t in slopes) for x, y in inner)
    left, right = (lo + ihi) / 2, (hi + ilo) / 2
    if left > right:
        return F(0)
    midpoint = (lo + hi) / 2
    if width_cap is None:
        width_cap = hi - lo
    cuts = (midpoint, lo + width_cap / 2, hi - width_cap / 2)
    knots = sorted({left, right, *(y for y in cuts if left < y < right),
                    *(y for _, y in projected if left < y < right)})
    sections = []
    for y in knots:
        start, end = section.previous.slice_x(projected, y)
        sections.append(end - start)
    maximum = max(min(2 * (y - lo), 2 * (hi - y), width_cap) * v
                  for y, v in zip(knots, sections))
    for a, b, ja, jb in zip(knots, knots[1:], sections, sections[1:]):
        c, d = min(((2, -2 * lo), (-2, 2 * hi), (0, width_cap)),
                   key=lambda line: line[0] * (a + b) / 2 + line[1])
        slope = (jb - ja) / (b - a)
        maximum = max(maximum, geometry.quadratic_max(c, d, slope, ja - slope * a, a, b))
    return maximum


def segment_meets(inner, p, q):
    strip = section.alignment.strip
    interval = F(0), F(1)
    delta = (q[0] - p[0], q[1] - p[1])
    for a, b in geometry.edges(inner):
        n = geometry.normal(a, b)
        interval = strip(interval, geometry.dot(n, delta), geometry.dot(n, p), geometry.dot(n, a))
        if interval is None:
            return False
    return True


def paired_width(inner, outer, budget, slopes, parts=4):
    """Share the excess area between the extrema determining the width."""
    normals = [(F(1), t) for t in slopes]
    hi = max(min(geometry.dot(n, p) for n in normals) for p in inner)
    lo = min(max(geometry.dot(n, p) for n in normals) for p in inner)
    positive = geometry.hull([p for t in slopes for p in geometry.clip(outer, (-1, -t), -hi)])
    negative = geometry.hull([p for t in slopes for p in geometry.clip(outer, (1, t), lo)])
    if not positive or not negative:
        return F(0)
    if not all(segment_meets(inner, p, q) for p, q in product(positive, negative)):
        return None
    uppers, lowers = [], []
    for i in range(1, parts + 1):
        allow = budget * i / parts
        pos = geometry.illumination(inner, positive, allow)
        neg = geometry.illumination(inner, negative, allow)
        uppers.append(max((geometry.dot(n, p) for p, n in product(pos, normals)), default=None))
        lowers.append(min((geometry.dot(n, p) for p, n in product(neg, normals)), default=None))
    return max((u - l for u, l in zip(uppers, reversed(lowers))
                if u is not None and l is not None), default=F(0))


def fast_slopes(inner, outer, budget, slopes, depth, use_area=True, use_paired_width=True):
    stack = [(slopes, depth)]
    while stack:
        (lo, hi), level = stack.pop()
        upper = outer_trapezoid(inner, outer, (lo, hi))
        if upper < Q:
            continue
        check_area = use_area and (ALL_TESTS or upper < Q + F(1, 5))
        if check_area:
            value = section.section_bound(inner, outer, budget, (lo, hi), None)
            if value is not None and value < Q:
                continue
        if level == 0 or lo == hi:
            if check_area and use_paired_width:
                width = paired_width(inner, outer, budget, (lo, hi))
                if width is not None and outer_trapezoid(inner, outer, (lo, hi), width) < Q:
                    continue
            return False
        mid = (lo + hi) / 2
        stack.extend([((lo, mid), level - 1), ((mid, hi), level - 1)])
    return True


def exposed(data, inner, outer, budget, depth, radius, use_area=True, use_paired_width=True):
    box, _, _, _, _, _, _, _, _ = data
    _, (hl, hh), tangent, _, _, _ = box
    west = corners((-hh, -hl), tangent)
    swapped_inner, swapped_outer = swap(inner), swap(outer)
    for angle in (F(1), F(1, 5), F(2, 5), F(3, 5)):
        for sign in (-1, 1):
            n = (F(1), sign * angle)
            support = radius[0] if angle == 1 else geometry.span(inner, n)[1]
            face = geometry.clip(outer, (-n[0], -n[1]), -support)
            if not face:
                return 'incompatible exposed face'
            if any(x <= u for x, _ in face for u, _ in west):
                continue
            slopes = [(v - y) / (x - u) for (x, y), (u, v) in product(face, west)]
            if fast_slopes(swapped_inner, swapped_outer, budget, (min(slopes), max(slopes)),
                           depth, use_area, use_paired_width):
                return 'exposed chord'
    return None


def aligned_supports(inner, outer, budget, radius, total):
    reduce = section.alignment
    outer = reduce.quadrilateral_outer(inner, outer)
    if outer is None:
        return 'inscribed quadrilateral', inner, None, budget
    outer = section.round_outer(outer)
    points = list(inner)
    offset = total - 2 * S - radius
    if offset < 0:
        return 'alignment and width sum', inner, None, budget
    assert offset < 2 * S
    for direction, transverse in (reduce.AXES, tuple(reversed(reduce.AXES))):
        base = reduce.scaled(transverse, radius)
        interval = -offset, offset
        for a, b in geometry.edges(outer):
            n = geometry.normal(a, b)
            interval = reduce.strip(interval, geometry.dot(n, direction),
                                    abs(geometry.dot(n, base)), geometry.dot(n, a))
            if interval is None:
                return 'unaligned opposite supports', inner, None, budget
        rows = [((F(0), F(0)), F(0)), *geometry.chains(inner)]
        active = []
        for sign in (-1, 1):
            lines = [(-geometry.dot(n, direction), off - sign * geometry.dot(n, base))
                     for n, off in rows]
            active.append([(-a, -b) for a, b, _ in geometry.lower_envelope(lines)])
        for (a, b), (c, d) in product(*active):
            interval = reduce.strip(interval, a + c, b + d, budget)
            if interval is None:
                return 'joint aligned area', inner, None, budget
        for sign in (-1, 1):
            alts = [reduce.translate(reduce.scaled(base, sign), direction, t) for t in interval]
            points.extend(section.previous.common_inner(inner, alts))
    inner = section.round_inner(points)
    budget = 2 * A - geometry.doubled_area(inner)
    if budget <= 0:
        return 'aligned core area', inner, None, budget
    outer = reduce.quadrilateral_outer(inner, geometry.illumination(inner, outer, budget))
    if outer is None:
        return 'aligned inscribed quadrilateral', inner, None, budget
    return None, inner, section.round_outer(outer), budget


def classify(data, radius, depth, use_paired_width=True):
    reason, inner, outer, budget = cap_hulls(data, radius)
    if reason is not None:
        return reason
    g, total, length = data[-3:]
    outer = section.round_outer(geometry.illumination(inner, outer, budget))
    if len(outer) < 3:
        return 'illumination body'
    if section.smaller_parallelogram(outer, g):
        return 'parallelogram'
    if ALL_TESTS:
        reason = exposed(data, inner, outer, budget, depth, radius, use_area=False)
        if reason is not None:
            return reason
    inner = section.strengthen_diagonals(inner, outer, length)
    if inner is None:
        return 'insufficient diagonal section'
    budget = 2 * A - geometry.doubled_area(inner)
    if budget <= 0:
        return 'diagonal hull area'
    reason, inner, outer, budget = aligned_supports(inner, outer, budget, radius[0], total)
    if reason is not None:
        return reason
    if section.smaller_parallelogram(outer, g):
        return 'aligned parallelogram'
    reason = exposed(data, inner, outer, budget, depth, radius, use_paired_width=use_paired_width)
    if reason is not None:
        return reason
    for inn, out in ((inner, outer), (swap(inner), swap(outer))):
        for a, b in geometry.edges(inn):
            if abs(a[1] - b[1]) >= F(3, 5):
                side = int(b[1] > a[1])
                slopes, y, x = section.previous.forced_edge(inn, out, a, b, side)
                if section.bound_slopes(inn, out, budget, slopes, depth, (side, y, x)):
                    return 'forced edge'
    return None


def short_cap_projection(a, xl, xh, eh, rh, slab, depth):
    """Project surviving width/height rectangles before geometric subdivision."""
    stack = [(((xl, xh), (a, eh)), 0)]
    survivors = []
    while stack:
        box, level = stack.pop()
        if tilts.classify(Q, rh, slab, box) is not None:
            continue
        if level == depth:
            survivors.append(box)
            continue
        axis = max(range(2), key=lambda k: box[k][1] - box[k][0])
        lo, hi = box[axis]
        mid = (lo + hi) / 2
        for interval in ((lo, mid), (mid, hi)):
            stack.append((box[:axis] + (interval,) + box[axis + 1:], level + 1))
    if not survivors:
        return None
    return tuple((min(b[i][0] for b in survivors), max(b[i][1] for b in survivors))
                 for i in range(2))


def cover(bands, steps, depth, slope_depth, cap, factor, projection_depth, start_slab, stop_slab):
    assert tilts.SQRT2_LOW**2 < 2
    start = tilts.SQRT2_LOW * factor
    reasons, unresolved = Counter(), []
    for i in range(start_slab, stop_slab):
        lo = start + (2 - start) * i / bands
        hi = start + (2 - start) * (i + 1) / bands
        radius = lo, hi
        slab = tilts.slab(Q, A, factor**2 - 1, lo, hi)
        if slab is None:
            reasons['empty radius slab'] += 1
            continue
        g, a, total, xl, xh, _, _ = slab
        eh = F(5, 4) if cap is None else cap
        if cap is None:
            assert tilts.tilt_product_excludes(g, total**2 / 4, tilts.tilt(eh, hi)**2)
        if eh < a:
            reasons['empty height interval'] += 1
            continue
        projection = short_cap_projection(a, xl, xh, eh, hi, slab, projection_depth)
        if projection is None:
            reasons['width and cap projection'] += 1
            continue
        (xl, xh), (el, eh) = projection
        slab = (*slab[:3], xl, xh, *slab[5:])
        hl, hh = max(a, xl - eh), min(hi, xh - el)
        base = ((el, eh), (hl, hh), (F(0), hi-hl), (F(-1, 3), F(1, 3)), (F(-2), F(2)), (a, eh))
        print('slab', i + 1, 'root', [tuple(float(v) for v in interval) for interval in base], flush=True)
        stack = [(base, 0)]
        visited = 0
        while stack:
            box, k = stack.pop()
            visited += 1
            if visited % 256 == 0:
                print(f'slab {i + 1} visited={visited} closed={reasons.total()} unresolved={len(unresolved)}', flush=True)
            data = contract(box, radius, slab)
            if data is None:
                reasons['parameter inequalities'] += 1
                continue
            box = data[0]
            if k >= steps:
                reason = classify(data, radius, slope_depth)
                if reason is not None:
                    reasons[reason] += 1
                    continue
            if k >= depth:
                unresolved.append((i, box))
                continue
            weights = (F(2), F(1), F(1, 4), F(2), F(1, 2), F(2))
            j = max(range(len(box)), key=lambda j: weights[j] * (box[j][1] - box[j][0]))
            l, h = box[j]
            mid = (l + h) / 2
            for child in ((mid, h), (l, mid)):
                stack.append((box[:j] + (child,) + box[j+1:], k + 1))
        print('slab', i + 1, 'closed', reasons.total(), 'unresolved', len(unresolved), flush=True)
    return reasons, unresolved


def controls():
    box = [(F(-1), F(-1)), (F(1), F(-1)), (F(1), F(1)), (F(-1), F(1))]
    big = [(F(-2), F(-1)), (F(2), F(-1)), (F(2), F(1)), (F(-2), F(1))]
    outer = geometry.illumination(box, big, F(1))
    width = paired_width(box, outer, F(1), (F(0), F(0)))
    lo, hi = geometry.span(outer, (1, 0))
    assert hi - lo == 3 and width == F(21, 8)
    assert outer_trapezoid(box, outer, (F(0), F(0))) == 6
    assert outer_trapezoid(box, outer, (F(0), F(0)), width) == F(21, 4)
    assert segment_meets(box, (F(-2), F(0)), (F(2), F(0)))
    assert not segment_meets(box, (F(-2), F(2)), (F(2), F(2)))
    print('Opposite-support area sharing and segment controls: PASS')
    for t0, t1 in ((F(-1, 4), F(-1, 5)), (F(-1, 5), F(1, 5)), (F(1, 7), F(1, 3))):
        upper = outer_trapezoid(box, outer, (t0, t1))
        for k in range(5):
            t = t0 + (t1 - t0) * k / 4
            p = [(y, x + t * y) for x, y in outer]
            lo, hi = geometry.span(p, (0, 1))
            left, right = section.previous.slice_x(p, (lo + hi) / 2)
            assert (hi - lo) * (right - left) <= upper
    print('Shear-hull bound against 15 direct trapezoids: PASS')
    radius = F('1.999'), F(2)
    slab = tilts.slab(Q, A, S, *radius)
    point = tuple(map(F, ('1.1', '1.65', '0', '-.025', '-.03', '1.1')))
    data = contract(tuple((x, x) for x in point), radius, slab)
    assert data is not None
    assert classify(data, radius, 4) == 'exposed chord'
    assert classify(data, radius, 4, use_paired_width=False) is None
    print('Paired width closes a 1.41 control that survives the other tests: PASS')
    tilts.controls()
    section.arithmetic_controls()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bands', type=int, default=32)
    parser.add_argument('--steps', type=int, default=7)
    parser.add_argument('--depth', type=int, default=16)
    parser.add_argument('--slope-depth', type=int, default=2)
    parser.add_argument('--cap', type=F)
    parser.add_argument('--factor', type=F, default=F(1413, 1000))
    parser.add_argument('--projection-depth', type=int, default=13)
    parser.add_argument('--start-slab', type=int, default=0)
    parser.add_argument('--stop-slab', type=int)
    parser.add_argument('--controls', action='store_true')
    parser.add_argument('--all-tests', action='store_true')
    args = parser.parse_args()
    if args.controls:
        controls()
        return
    global Q, A, ALL_TESTS
    ALL_TESTS = args.all_tests
    Q, A = 4 * args.factor**2, 4 * args.factor
    assert C <= args.factor <= F(3533, 2500)
    stop = args.bands if args.stop_slab is None else args.stop_slab
    assert 0 <= args.start_slab < stop <= args.bands
    print(f'factor={args.factor} bands={args.bands} slabs={args.start_slab}:{stop} '
          f'depth={args.depth} projection_depth={args.projection_depth} cap={args.cap}', flush=True)
    count, unresolved = cover(args.bands, args.steps, args.depth, args.slope_depth,
                              args.cap, args.factor, args.projection_depth, args.start_slab, stop)
    print(dict(sorted(count.items())))
    print(f'closed={count.total()} unresolved={len(unresolved)}')
    for i, box in unresolved[:10]:
        print(i, [tuple(map(float, coordinate)) for coordinate in box])
    if unresolved:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
