"""Certify short caps using a forced polygon edge and its midpoint section."""

import argparse
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_stage6 as model
import verify_stage7 as previous

S, LIMIT, TARGET = model.S, model.AREA, model.TARGET


def slice_x(polygon, y):
    """Return the x bounds on a horizontal section of a convex polygon."""
    xs = []
    for (a, b), (c, d) in model.edges(polygon):
        if b == y:
            xs.append(a)
        if min(b, d) < y < max(b, d):
            xs.append(a + (c - a) * (y - b) / (d - b))
    return min(xs), max(xs)


def forced_edge(inner, outer, a, b, side):
    """Bound the slope of an actual edge at the midpoint ordinate of a,b."""
    if a[1] > b[1]:
        a, b = b, a
    width = b[1] - a[1]
    y = (a[1] + b[1]) / 2
    slope = (a[0] - b[0]) / width
    il, ih = slice_x(inner, y)
    ol, oh = slice_x(outer, y)
    if side == 0:
        rise = min(ih, (a[0] + b[0]) / 2) - ol
        x_bounds = ol, il
    else:
        rise = oh - max(il, (a[0] + b[0]) / 2)
        x_bounds = ih, oh
    rise = max(F(0), rise)
    return (slope - 2 * rise / width, slope + 2 * rise / width), y, x_bounds


def bound_section(inner, outer, budget, slopes, fixed=None):
    """Bound the area for all u=x+t*y base normals for t in slopes."""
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

    def sides(rows):
        positive, negative = [], []
        for (a, b), c in rows:
            l, h = sorted((b - a * t0, b - a * t1))
            if l > 0:
                positive.append((a, l, c))
            elif h < 0:
                negative.append((a, -h, c))
        return positive, negative

    def pairs(pos, neg, extra):
        for a, b, c in pos:
            for d, e, f in neg:
                yield -a / b - d / e, c / b + f / e + extra / min(b, e)

    outer_rows = [(model.normal(a, b), model.dot(model.normal(a, b), a))
                  for a, b in model.edges(outer)]
    lines = list(pairs(*sides(outer_rows), F(0)))
    # The midpoint line contains (M,0) in S. Its top and bottom ordinates
    # have opposite signs, as required by the conservative denominators.
    lines.extend(pairs(*sides(model.chains(inner)), budget))
    if not lines:
        return None
    runs = model.lower_envelope(lines)
    center = (outer_lo + outer_hi) / 2
    maximum = F(0)
    for i, (slope, intercept, start) in enumerate(runs):
        lo = left if start is None else max(left, start)
        hi = right if i + 1 == len(runs) else min(right, runs[i + 1][2])
        for a, b, l, h in ((F(2), -2 * outer_lo, lo, min(hi, center)),
                           (F(-2), 2 * outer_hi, max(lo, center), hi)):
            if l <= h:
                maximum = max(maximum, model.quadratic_max(a, b, slope, intercept, l, h))
    return maximum


def forced_bound(inner, outer, budget, a, b, side, depth=2):
    t, y, x = forced_edge(inner, outer, a, b, side)
    stack = [(t, depth)]
    while stack:
        slopes, remaining = stack.pop()
        bound = bound_section(inner, outer, budget, slopes, (side, y, x))
        if bound is not None and bound < TARGET:
            continue
        if not remaining:
            return False
        mid = sum(slopes) / 2
        stack.extend([((slopes[0], mid), remaining - 1), ((mid, slopes[1]), remaining - 1)])
    return True


def common_inner(core, points):
    """Points present for any apex from the supplied coordinate rectangle."""
    common = None
    for p in points:
        candidate = model.hull(core + [p])
        if common is None:
            common = candidate
        else:
            for a, b in model.edges(candidate):
                n = model.normal(a, b)
                common = model.clip(common, n, model.dot(n, a))
    return common


def clip_parameters(west, tangent, center, alpha):
    """Contract the parameters using the diamond and required section length."""
    lo, hi = west
    tl, th = tangent
    cl, ch = center
    hi = min(hi, 2 - tl)
    if lo > hi:
        return None
    tau = alpha / S
    west_slack = tau * (2 - lo)
    m_lo = (S - hi - west_slack) / 2
    m_hi = (S + alpha - lo + west_slack) / 2
    w_hi = S + alpha + hi + west_slack
    ymax = (2 + m_hi) / (1 - tau)
    half = TARGET / (2 * w_hi)
    cl, ch = max(cl, half - ymax), min(ch, ymax - half)
    off = 2 - lo
    tl, th = max(tl, -off), min(th, off)
    if cl > ch or tl > th:
        return None
    # The pairs W/E_+ and V_+/E_- and their reflected counterpart give
    # two determinants strictly below 8. Here the transverse factors
    # and the horizontal displacement are bounded from below.
    lever = S - (m_hi + tau * ymax)
    if lever > 0 and max(abs(tl), abs(th)) < S:
        upper_numerator = 8 - (S - th) * lever
        lower_numerator = 8 - (S + tl) * lever
        if upper_numerator >= 0:
            ch = min(ch, upper_numerator / (S + lo) - S - half)
        if lower_numerator >= 0:
            cl = max(cl, S + half - lower_numerator / (S + lo))
        if cl > ch:
            return None
    return (lo, hi), (tl, th), (cl, ch), (m_lo, m_hi), half


def short_cap_core(data, alpha):
    """Common inner hull for a box containing a short east cap."""
    (lo, hi), (tl, th), (cl, ch), (m_lo, m_hi), half = data
    tau = alpha / S
    # The two diagonal midpoint sections extend farther west when the east
    # cap is short: an east radius at most S+alpha leaves 1-alpha opposite.
    reach = max(S, 1 - alpha)
    core = [(-reach, -reach), (S, -S), (S, S), (-reach, reach)]
    w_hull = common_inner(core, [(x, y) for x in (-hi, -lo) for y in (tl, th)])
    points = core + w_hull
    for sign in (-1, 1):
        yl, yh = cl + sign * half, ch + sign * half
        slack = tau * max(abs(yl), abs(yh))
        points.extend(common_inner(core, [(x, y) for x in (m_lo - slack, m_hi + slack)
                                    for y in (yl, yh)]))
    return model.hull(points), hi, S + alpha


def short_cap_box(data, alpha, forcing_depth=1, enhanced=True):
    inner, hi, east = short_cap_core(data, alpha)
    budget = 2 * LIMIT - model.doubled_area(inner)
    if budget <= 0:
        return 'core area'
    outer = model.clip(model.DIAMOND, (-1, 0), hi)
    outer = model.clip(outer, (1, 0), east)
    outer = model.illumination(inner, outer, budget)
    if len(outer) < 3:
        return 'outer polygon'
    if enhanced:
        reason, inner, outer, budget = previous.improve(inner, outer, budget)
        if reason is not None:
            return reason
    if model.short_parallelogram(outer):
        return 'parallelogram'
    for a, b in model.edges(inner):
        if a[1] - b[1] >= F(3, 10):
            if forced_bound(inner, outer, budget, a, b, 0, depth=forcing_depth):
                return 'forced western edge'
        elif b[1] - a[1] >= F(3, 10):
            if forced_bound(inner, outer, budget, a, b, 1, depth=forcing_depth):
                return 'forced eastern edge'
    return None


def controls():
    center = tuple(F(x) for x in ('1.60', '0.17', '0.06'))
    for cap, radius in ((F(1, 500), F(1, 250)), (F(1, 200), F(1, 1000))):
        box = [(x - radius, x + radius) for x in center]
        data = clip_parameters(*box, cap)
        assert data is not None
        assert short_cap_box(data, cap, forcing_depth=3) == 'forced western edge'
        print(f'Forced western-edge control: cap at most {cap}, parameter radius {radius} PASS')
    cap, radius = F(1, 100), F(1, 1000)
    data = clip_parameters(*[(x - radius, x + radius) for x in center], cap)
    assert data is not None
    assert short_cap_box(data, cap, forcing_depth=3) is None
    print(f'Control left unresolved by the tests: cap at most {cap}, parameter radius {radius}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cap', default='0')
    parser.add_argument('--depth', default=6, type=int)
    parser.add_argument('--forcing-depth', default=1, type=int)
    parser.add_argument('--point', nargs=3)
    parser.add_argument('--controls', action='store_true')
    args = parser.parse_args()
    if args.controls:
        controls()
        return
    alpha = F(args.cap)
    if not 0 <= alpha < S:
        parser.error('--cap must be in [0,s)')
    lo = F(12, 5) - S - alpha
    root = [(lo, F(2)), (F(0), 2 - lo), (F(-2), F(2))]
    if args.point:
        box = [(F(z), F(z)) for z in args.point]
        data = clip_parameters(*box, alpha)
        print(short_cap_box(data, alpha, forcing_depth=args.forcing_depth) if data else 'parameters')
        return
    stack = [(root, 0)]
    count, unresolved = {}, []
    while stack:
        box, depth = stack.pop()
        data = clip_parameters(*box, alpha)
        result = short_cap_box(data, alpha, forcing_depth=args.forcing_depth) if data else 'parameters'
        if data is not None:
            box = list(data[:3])
        if result is not None:
            count[result] = count.get(result, 0) + 1
        elif depth == args.depth:
            unresolved.append(box)
        else:
            i = max(range(3), key=lambda j: box[j][1] - box[j][0])
            l, h = box[i]
            for interval in ((l, (l + h) / 2), ((l + h) / 2, h)):
                child = list(box)
                child[i] = interval
                stack.append((child, depth + 1))
    print(f'Cap {alpha}, depth {args.depth}: {count}, unresolved {len(unresolved)}')
    for box in unresolved[:4]:
        print('  ', [(float(l), float(h)) for l, h in box])


if __name__ == '__main__':
    main()
