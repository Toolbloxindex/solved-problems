"""Exact interval tests for a thin coordinate cap at the factor 141/100."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_stage8 as previous
from verify_stage8_tilt import R_LOW, slab

model = previous.model
alignment = previous.previous
S, A, Q = model.S, model.AREA, model.TARGET
GRID = 10**7


def round_inner(polygon):
    weight = 1 - 1 / (GRID * S)
    return model.hull(model.SQUARE + [tuple(F(round(GRID * weight * x), GRID) for x in point)
                                      for point in polygon])


def round_outer(polygon):
    points = []
    for x, y in polygon:
        a = floor(x * GRID)
        b = floor(y * GRID)
        points.extend((F(i, GRID), F(j, GRID)) for i in (a, a + 1) for j in (b, b + 1))
    return model.hull(points)


def parameters(box, alpha, radius):
    """Use the retained diagonal and axial sections to contract a parameter box."""
    (lo, hi), (tl, th), (bl, bh) = box
    _, rhi = radius
    length = Q / (2 * rhi)
    reach = max(S, length - rhi / 2)
    west_reach = max(reach, length - S - alpha)
    height = S + alpha
    if reach > height or west_reach > rhi / 2:
        return None
    lo = max(lo, west_reach)
    hi = min(hi, rhi - tl)
    if lo > hi:
        return None
    th = min(th, rhi - lo)
    assert 0 <= tl <= th < reach
    tilt = alpha / S
    west_slack = tilt * (rhi - lo)
    mlo = (reach - hi - west_slack) / 2
    mhi = (height - lo + tilt * th) / 2
    ymax = (rhi + mhi) / (1 - tilt)
    # Combine the determinants in the translated variable b = center - t_W/2.
    # The ratio (reach+h)/(height+h+tilt*(rhi-h)) increases in h.
    error = (height - reach + tilt * th) / 2 + tilt * ymax
    available = 8 + (reach + th) * error
    available -= Q * (reach + lo) / (2 * (height + lo + tilt * (rhi - lo)))
    hi = min(hi, 2 * available / (3 * reach) - reach)
    limit = available / (reach + lo) - 3 * reach / 2
    bl, bh = max(bl, -limit), min(bh, limit)
    if hi < lo or bl > bh:
        return None
    half = Q / (2 * (height + hi + tilt * (rhi - hi)))
    cl, ch = bl + tl / 2, bh + th / 2
    cl, ch = max(cl, half - ymax), min(ch, ymax - half)
    if cl > ch:
        return None
    lever = reach - (mhi + tilt * ymax)
    if lever > 0:
        up = 8 - (reach - th) * lever
        down = 8 - (reach + tl) * lever
        if up >= 0:
            ch = min(ch, up / (reach + lo) - reach - half)
        if down >= 0:
            cl = max(cl, reach + half - down / (reach + lo))
    if cl > ch:
        return None
    bl, bh = max(bl, cl - th / 2), min(bh, ch - tl / 2)
    if bl > bh:
        return None
    return ((lo, hi), (tl, th), (bl, bh)), (mlo, mhi), half, reach, west_reach, (cl, ch)


def smaller_parallelogram(outer, lower_area):
    directions = set(model.DIAGONALS + ((1, 0), (0, 1)))
    directions.update(model.normal(a, b) for a, b in model.edges(outer))
    widths = [(n, high - low) for n in directions for low, high in [model.span(outer, n)]]
    return any(s * t < lower_area * abs(model.cross(n, m))
               for (n, s), (m, t) in combinations(widths, 2))


def common_hulls(data, alpha, radius, sum_upper):
    box, (mlo, mhi), half, reach, west_reach, (cl, ch) = data
    (lo, hi), (tl, th), _ = box
    _, rhi = radius
    tilt = alpha / S
    core = [(-west_reach, -west_reach), (reach, -reach),
            (reach, reach), (-west_reach, west_reach)]
    points = list(core)
    points.extend(previous.common_inner(core, [(x, y) for x in (-hi, -lo) for y in (tl, th)]))
    for sign in (-1, 1):
        yl, yh = cl + sign * half, ch + sign * half
        slack = tilt * max(abs(yl), abs(yh))
        points.extend(previous.common_inner(core, [(x, y) for x in (mlo - slack, mhi + slack)
                                                   for y in (yl, yh)]))
    inner = round_inner(points)
    budget = 2 * A - model.doubled_area(inner)
    outer = [(rhi, 0), (0, rhi), (-rhi, 0), (0, -rhi)]
    outer = model.clip(outer, (-1, 0), hi)
    outer = model.clip(outer, (1, 0), S + alpha)
    span_y = sum_upper - reach - lo
    outer = model.clip(outer, (0, 1), span_y - max(west_reach, half - ch))
    outer = model.clip(outer, (0, -1), span_y - max(west_reach, half + cl))
    return inner, outer, budget


def strengthen_diagonals(inner, outer, minimum_length):
    """Use outer delimiters to retain the common part of each long section."""
    points = list(inner)
    for sign in (-1, 1):
        projected = [(x, y - sign * x) for x, y in outer]
        if not min(y for x, y in projected) < 0 < max(y for x, y in projected):
            return None
        lo, hi = previous.slice_x(projected, F(0))
        if hi - lo < minimum_length:
            return None
        assert hi - lo <= 2 * minimum_length
        points.extend([(hi - minimum_length, sign * (hi - minimum_length)),
                       (lo + minimum_length, sign * (lo + minimum_length))])
    return round_inner(points)


def aligned_segments(inner, outer, budget, radius, sum_upper):
    """Use both opposite-support alignments at this slab's lower radius."""
    outer = alignment.quadrilateral_outer(inner, outer)
    if outer is None:
        return 'inscribed quadrilateral', inner, None, budget
    outer = round_outer(outer)
    points = list(inner)
    offset = sum_upper - 2 * S - radius
    assert 0 <= offset < 2 * S
    for axis, direction in enumerate(alignment.AXES):
        base = alignment.scaled(alignment.AXES[1 - axis], radius)
        interval = -offset, offset
        for a, b in model.edges(outer):
            n = model.normal(a, b)
            interval = alignment.strip(interval, model.dot(n, direction), abs(model.dot(n, base)),
                                       model.dot(n, a))
            if interval is None:
                return 'unaligned opposite supports', inner, None, budget
        rows = [(F(0), F(0), F(0))]
        for n, off in model.chains(inner):
            rows.append((model.dot(n, direction), model.dot(n, base), off))
        for a, b, c in rows:
            for d, e, f in rows:
                interval = alignment.strip(interval, a + d, b - e - c - f, budget)
                if interval is None:
                    return 'joint aligned area', inner, None, budget
        for sign in (-1, 1):
            endpoints = [alignment.translate(alignment.scaled(base, sign), direction, t)
                         for t in interval]
            points.extend(previous.common_inner(inner, endpoints))
    inner = round_inner(points)
    budget = 2 * A - model.doubled_area(inner)
    if budget <= 0:
        return 'aligned core area', inner, None, budget
    outer = model.illumination(inner, outer, budget)
    outer = alignment.quadrilateral_outer(inner, outer)
    if outer is None:
        return 'aligned inscribed quadrilateral', inner, None, budget
    return None, inner, round_outer(outer), budget


def section_bound(inner, outer, budget, slopes, fixed):
    """Use outer rows and short visible chains on a shear interval."""
    t0, t1 = slopes
    outer_lo = min(x + t * y for x, y in outer for t in slopes)
    outer_hi = max(x + t * y for x, y in outer for t in slopes)
    inner_lo = min(max(x + t * y for t in slopes) for x, y in inner)
    inner_hi = max(min(x + t * y for t in slopes) for x, y in inner)
    if fixed is not None:
        side, y, (xl, xh) = fixed
        yl, yh = sorted((t0 * y, t1 * y))
        if side == 0:
            outer_lo, inner_lo = max(outer_lo, xl + yl), min(inner_lo, xh + yh)
        else:
            inner_hi, outer_hi = max(inner_hi, xl + yl), min(outer_hi, xh + yh)
    left, right = (outer_lo + inner_hi) / 2, (outer_hi + inner_lo) / 2
    if left > right or outer_hi < outer_lo:
        return F(0)
    if left < -S or right > S:
        return None

    def pairs(rows, extra):
        positive, negative = [], []
        for (a, b), c in rows:
            lo, hi = sorted((b - a * t0, b - a * t1))
            if lo > 0:
                positive.append((-a / lo, c / lo, 1 / lo))
            elif hi < 0:
                negative.append((a / hi, -c / hi, -1 / hi))
        for a, b, p in positive:
            for c, d, q in negative:
                yield a + c, b + d + extra * max(p, q)

    outer_rows = [(model.normal(a, b), model.dot(model.normal(a, b), a))
                  for a, b in model.edges(outer)]
    chain_rows = [row for i, row in enumerate(model.chains(inner)) if i % (len(inner) - 1) < 3]
    lines = list(pairs(outer_rows, F(0))) + list(pairs(chain_rows, budget))
    center = (outer_lo + outer_hi) / 2
    upper = None
    for i, (a, b, start) in enumerate(runs := model.lower_envelope(lines)):
        l = left if start is None else max(left, start)
        h = right if i + 1 == len(runs) else min(right, runs[i + 1][2])
        for c, d, lo, hi in ((2, -2 * outer_lo, l, min(h, center)),
                             (-2, 2 * outer_hi, max(l, center), h)):
            if lo <= hi:
                value = model.quadratic_max(c, d, a, b, lo, hi)
                upper = value if upper is None else max(upper, value)
    return upper


def bound_slopes(inner, outer, budget, slopes, depth, fixed=None):
    stack = [(slopes, depth)]
    while stack:
        (lo, hi), remaining = stack.pop()
        upper = section_bound(inner, outer, budget, (lo, hi), fixed)
        if upper is not None and upper < Q:
            continue
        if lo == hi or remaining == 0:
            return False
        mid = (lo + hi) / 2
        stack.extend([((lo, mid), remaining - 1), ((mid, hi), remaining - 1)])
    return True


def exposed_chords(data, inner, outer, budget, depth):
    """Test a chord from the west contact to each of two east exposed vertices."""
    (west, tangent, _), _, _, reach, _, _ = data
    swapped_inner = [(y, x) for x, y in reversed(inner)]
    swapped_outer = [(y, x) for x, y in reversed(outer)]
    tilt = F(1, 5)
    for sign in (-1, 1):
        face_envelope = model.clip(outer, (-1, -sign * tilt), -reach * (1 + tilt))
        if not face_envelope:
            return 'missing exposed support'
        slopes = [F(yw - y, x + h) for x, y in face_envelope for h in west for yw in tangent
                  if x + h > 0]
        if len(slopes) != 4 * len(face_envelope):
            continue
        if bound_slopes(swapped_inner, swapped_outer, budget, (min(slopes), max(slopes)), depth):
            return 'exposed chord'
    return None


def radius_floor(alpha):
    """Round down the bound r^2+2(s+alpha)r >= Q."""
    lo, hi = F(0), F(2)
    for _ in range(20):
        mid = (lo + hi) / 2
        if mid * (mid + 2 * (S + alpha)) < Q:
            lo = mid
        else:
            hi = mid
    return max(R_LOW, 2 * (1 - alpha), lo)


def classify(data, alpha, radius, bounds, forcing_depth):
    lower_area, sum_upper, length = bounds
    inner, outer, budget = common_hulls(data, alpha, radius, sum_upper)
    if budget <= 0:
        return 'retained hull area'
    if any(model.dot(n, p) > model.dot(n, a)
           for a, b in model.edges(outer) for n in [model.normal(a, b)] for p in inner):
        return 'incompatible hulls'
    outer = round_outer(model.illumination(inner, outer, budget))
    if len(outer) < 3:
        return 'empty outer polygon'
    if smaller_parallelogram(outer, lower_area):
        return 'parallelogram'
    inner = strengthen_diagonals(inner, outer, length)
    if inner is None:
        return 'insufficient diagonal section'
    budget = 2 * A - model.doubled_area(inner)
    if budget <= 0:
        return 'diagonal hull area'
    reason, inner, outer, budget = aligned_segments(inner, outer, budget, radius[0], sum_upper)
    if reason is not None:
        return reason
    if smaller_parallelogram(outer, lower_area):
        return 'aligned parallelogram'
    exposed = exposed_chords(data, inner, outer, budget, forcing_depth)
    if exposed is not None:
        return exposed
    for a, b in model.edges(inner):
        if a[1] - b[1] >= F(3, 10):
            slopes, y, x = previous.forced_edge(inner, outer, a, b, 0)
            if bound_slopes(inner, outer, budget, slopes, forcing_depth, (0, y, x)):
                return 'forced western edge'
        elif b[1] - a[1] >= F(3, 10):
            slopes, y, x = previous.forced_edge(inner, outer, a, b, 1)
            if bound_slopes(inner, outer, budget, slopes, forcing_depth, (1, y, x)):
                return 'forced eastern edge'
    return None


def cover(alpha, depth_limit, bands, forcing_depth):
    left = radius_floor(alpha)
    count, unresolved = Counter(), []
    for i in range(bands):
        rlo = left + (2 - left) * i / bands
        rhi = left + (2 - left) * (i + 1) / bands
        radius = rlo, rhi
        bounds = slab(*radius)
        if bounds is None:
            count['radius slab'] += 1
            continue
        lower_area, sum_upper, _ = bounds
        east = S + alpha
        # G <= X(T-X). Over (0,T/2) the right-hand side increases.
        width_lower = F(0)
        width_upper = sum_upper / 2
        for _ in range(16):
            mid = (width_lower + width_upper) / 2
            if mid * (sum_upper - mid) < lower_area:
                width_lower = mid
            else:
                width_upper = mid
        h = max(S, F(12, 5) - east, width_lower - east)
        stack = [(((h, rhi), (F(0), rhi - h), (F(-2), F(2))), 0)]
        while stack:
            box, depth = stack.pop()
            data = parameters(box, alpha, radius)
            if data is None:
                count['parameter inequalities'] += 1
                continue
            reason = classify(data, alpha, radius, bounds, forcing_depth)
            if reason:
                count[reason] += 1
                continue
            box = data[0]
            if depth == depth_limit:
                unresolved.append((radius, box))
                continue
            j = max(range(3), key=lambda k: box[k][1] - box[k][0])
            l, h = box[j]
            middle = (l + h) / 2
            for child in ((l, middle), (middle, h)):
                stack.append((box[:j] + (child,) + box[j+1:], depth + 1))
    return count, unresolved


def arithmetic_controls():
    assert Q / 8 > (2 - S) / 2
    assert F(12, 5) * (F('5.690728') - F(12, 5)) < Q
    a = F(99, 100)
    h, v, j = F(8, 5), F(17, 100), F(3, 2)
    for midpoint, t, b in product((F(-31, 100), F(-3, 10)),
                                  (F(-1, 200), F(0), F(1, 200)),
                                  (F(-1, 50), F(1, 50))):
        for sign in (-1, 1):
            y = b + v / 2 + sign * j
            x = midpoint - t * y
            first = (a + h, sign * a - v)
            second = (x - a, y + sign * a)
            direct = sign * model.cross(first, second)
            delta = (a - h) / 2 - midpoint
            centered = (a + h) * (sign * b + j + 3 * a / 2)
            centered += (a - sign * v) * (delta + t * y)
            assert direct == centered
    print('Translated determinant identity: 24 exact controls PASS')
    polygon = model.hull(model.SQUARE + [(F(-8, 5), F(17, 100)),
                                         (F(-31, 100), F(3, 2))])
    inner, outer = round_inner(polygon), round_outer(polygon)
    budget = model.doubled_area(polygon) - model.doubled_area(inner)
    assert budget >= 0
    for t in (F(-1, 4), F(0), F(1, 4)):
        projected = [(y, x + t * y) for x, y in polygon]
        low, high = model.span(projected, (0, 1))
        left, right = previous.slice_x(projected, (low + high) / 2)
        exact = (high - low) * (right - left)
        upper = section_bound(inner, outer, budget, (t, t), None)
        assert upper is not None and exact <= upper
    print('Shear-section bound: 3 exact area controls PASS')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cap', default='1/200')
    parser.add_argument('--depth', default=10, type=int)
    parser.add_argument('--bands', default=1, type=int)
    parser.add_argument('--forcing-depth', default=2, type=int)
    parser.add_argument('--controls', action='store_true')
    parser.add_argument('--require-cover', action='store_true')
    args = parser.parse_args()
    if args.controls:
        arithmetic_controls()
        return
    alpha = F(args.cap)
    if not 0 <= alpha <= F(1, 10) or args.bands < 1:
        parser.error('require 0 <= cap <= 1/10 and at least one band')
    count, unresolved = cover(alpha, args.depth, args.bands, args.forcing_depth)
    print(f'Cap {alpha}, depth {args.depth}, radius bands {args.bands}')
    print(f'{dict(sorted(count.items()))}, unresolved: {len(unresolved)}')
    for radius, box in unresolved[:10]:
        print(tuple(map(float, radius)), [tuple(map(float, interval)) for interval in box])
    if args.require_cover and unresolved:
        sys.exit(1)


if __name__ == '__main__':
    main()
