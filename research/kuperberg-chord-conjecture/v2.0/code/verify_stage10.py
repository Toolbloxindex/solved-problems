"""Rational certificate for a uniform chord-quadrilateral bound."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt


TARGET = F(3533, 2500)
SQRT2_LOW = F(1414213562373095, 10**15)
MAX_TILT = F(3, 10)
ROOT_HEIGHT = F(5, 4)


def sqrt_upper(number):
    scale = 10**9
    square = scale**2 * number
    root = isqrt(square.numerator // square.denominator)
    if root**2 < square:
        root += 1
    return F(root, scale)


def tilt(height, radius):
    if height <= radius / 2:
        return F(0)
    return min(MAX_TILT, (height - radius / 2) / (3 * radius / 2 - height))


def slab(q, area, s, rlo, rhi):
    g = max(q, 2 * rlo**2)
    length = q / (2 * rhi)
    a = max(s, length - rhi / 2)
    dent = rhi - length
    assert 0 <= dent <= 1 - s
    total = (area + 8 * dent**2) / a
    for _ in range(3):
        if total**2 < 4 * g:
            return None
        diff = sqrt_upper(total**2 - 4 * g)
        total = (2 * area + 16 * dent**2 + dent * (2 * rhi - 2 * a + diff)) / length
    if total**2 < 4 * g:
        return None
    diff = sqrt_upper(total**2 - 4 * g)
    xl, xh = (total - diff) / 2, (total + diff) / 2
    assert 0 < xl <= xh < 2 * rhi

    # Pay for tilt support gains from the same signed-cap area budget.
    assert total >= area
    k = xh + MAX_TILT * (2 * rhi - xl)
    theta = 2 * (1 + MAX_TILT) / rlo
    beta = length / 2
    error = k * theta * beta / 2 + theta**2 * beta**2 * (total - area) / 8
    assert error <= (1 - MAX_TILT**2) * (total + area) / 4
    z_low = max(area, 2 * SQRT2_LOW * rlo)
    square_budget = area + 8 * dent**2 - a * z_low
    if square_budget < 0:
        return None
    return g, a, total, xl, xh, square_budget, z_low


def axial_determinant(q, radius, a, width_low, height_high, square_budget):
    """Lower bound for the weighted determinant, uniform on this width/height range."""
    h = width_low - height_high
    if h > radius:
        return F(9)
    d = height_high - a
    H = a + h
    assert d >= 0 and H > 0
    D = d / H
    tau = d / a
    Z = tau * (radius - h) / H
    assert D + Z < 1 and d < a
    leak = 2 * tau * (radius - h)
    if h > a and tau * (2 * radius - h - a) <= h - a:
        leak = min(leak, 2 * tau * square_budget / (h - a))
    return (3 * a * H / 2 + q / 2 * (1 - (D / (1 - Z))**2) / (1 + (d + leak) / (H * (1 - Z)))
            - a * d / (2 * (1 - Z)))


def tilt_product_excludes(g, upper_product, tilt_product):
    return (1 + tilt_product) * g > (1 - tilt_product) * upper_product + 8 * tilt_product


def classify(q, rhi, bounds, box):
    g, a, total, _, _, square_budget, z_low = bounds
    (xl, xh), (el, eh) = box
    if xl * (total - xl) < g and xl >= total / 2:
        return 'width product'
    if xh * (total - xh) < g and xh <= total / 2:
        return 'width product'
    xl = max(xl, 2 * el)
    xh = min(xh, rhi + eh)
    if xl > xh:
        return 'width and supports'
    if axial_determinant(q, rhi, a, xl, eh, square_budget) >= 8:
        return 'first axial determinant'
    yl = g / xh
    imbalance = max(F(0), yl - xh, 2 * xl - total)
    upper_product = (total**2 - imbalance**2) / 4
    if upper_product < g:
        return 'width imbalance'
    p = tilt(el, rhi)
    if p == 0:
        return None
    if xh**2 <= g:
        z_low = max(z_low, xh + g / xh)
    elif xl**2 >= g:
        z_low = max(z_low, xl + g / xl)
    adjacent_upper = (8 + rhi**2 - 2 * a**2) / (rhi + a)
    low = max(el, z_low - adjacent_upper - eh)
    if low > rhi:
        return 'adjacent support determinants'
    if tilt_product_excludes(g, upper_product, p * tilt(low, rhi)):
        return 'adjacent support determinants and tilts'
    return None


def cover(c, bands, depth_limit):
    q, area, s = 4 * c**2, 4 * c, c**2 - 1
    radius_low = SQRT2_LOW * c
    assert F(6, 5) < c < SQRT2_LOW and SQRT2_LOW**2 < 2
    count = Counter()
    unresolved = []
    for i in range(bands):
        rlo = radius_low + (2 - radius_low) * i / bands
        rhi = radius_low + (2 - radius_low) * (i + 1) / bands
        bounds = slab(q, area, s, rlo, rhi)
        if bounds is None:
            count['radius slab'] += 1
            continue
        g, a, total, xl, xh, _, _ = bounds
        assert tilt_product_excludes(g, total**2 / 4, tilt(ROOT_HEIGHT, rhi)**2)
        el, eh = a, ROOT_HEIGHT
        for _ in range(10):
            mid = (el + eh) / 2
            if tilt_product_excludes(g, total**2 / 4, tilt(mid, rhi)**2):
                eh = mid
            else:
                el = mid
        stack = [(((xl, xh), (a, eh)), 0)]
        while stack:
            box, depth = stack.pop()
            reason = classify(q, rhi, bounds, box)
            if reason:
                count[reason] += 1
                continue
            if depth == depth_limit:
                unresolved.append((i, box))
                continue
            coordinate = max(range(2), key=lambda j: box[j][1] - box[j][0])
            lo, hi = box[coordinate]
            mid = (lo + hi) / 2
            for child in ((lo, mid), (mid, hi)):
                stack.append((box[:coordinate] + (child,) + box[coordinate + 1:], depth + 1))
    return count, unresolved


def controls():
    """Compare the eliminated expression against direct endpoint determinants."""
    assert TARGET < F('1.414132') < F('1.41421353') < (1 - F(1, 2**216)) * SQRT2_LOW
    print('Earlier-bound comparisons: PASS')
    a, h, v = F(99, 100), F(9, 5), F(1, 10)
    H = a + h
    for t, j, b, n, rho in product((F(-1, 100), F(0), F(1, 100)),
                                    (F(1), F(3, 2)), (F(-1, 10), F(1, 10)),
                                    (F(0), F(1, 100)), (F(-1, 500), F(0))):
        midpoint = (a - h + n + t * v + rho) / 2
        B = H - v * t
        omega = -a * t / B
        weighted = F(0)
        for sign in (-1, 1):
            y = b + v / 2 + sign * j
            x = midpoint - t * y
            determinant = sign * (H * (y + sign * a) - (sign * a - v) * (x - a))
            weighted += (1 + sign * omega) * determinant / 2
        expected = 3 * a * H / 2 + (B - a**2 * t**2 / B) * j - a * H * (n + rho) / (2 * B)
        assert weighted == expected
    print('Weighted identity: 48 direct determinant controls PASS')
    a, r = F(997, 1000), F(2)
    for h, k, v_sign, u_sign in product((F(8, 5), F(9, 5)),
                                        (F(7, 5), F(17, 10)), (-1, 1), (-1, 1)):
        v, u = v_sign * (r - h), u_sign * (r - k)
        determinants = [(-h - a) * (k + a) - (v - sign * a) * (u - sign * a)
                        for sign in (-1, 1)]
        average = -sum(determinants) / 2
        assert average == (h + a) * (k + a) + a**2 + u * v
        assert average >= (a + r) * (h + k) + 2 * a**2 - r**2
    print('Adjacent-contact identity: 16 direct determinant controls PASS')

    # This upper leg fails to support the retained core before truncation.
    upper = F(996, 1000)
    west_upper = F(999, 1000)
    h, t, y = F(1002, 1000), F(997, 1000), F(998, 1000)
    leg_slope = (upper - t) / (h - upper)
    p = tilt(h, r)
    assert upper + (upper + west_upper) * leg_slope < west_upper
    leg_y = t + (h - r / 2) * leg_slope
    area = abs((h - r / 2) * (y - leg_y) - (h - r / 2) * (t - leg_y)) / 2
    assert area > 0 and p * (y - t) <= 2 * p * area / (h - r / 2)
    print('Truncated-leg control with a non-supporting full leg: PASS')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--factor', type=F, default=TARGET)
    parser.add_argument('--bands', type=int, default=128)
    parser.add_argument('--depth', type=int, default=17)
    args = parser.parse_args()
    assert args.bands > 0 and args.depth >= 0
    controls()
    counts, unresolved = cover(args.factor, args.bands, args.depth)
    print(f'factor={args.factor} radius slabs={args.bands} max depth={args.depth}')
    for reason, count in sorted(counts.items()):
        print(f'{reason}: {count}')
    print(f'certified={sum(counts.values())} unresolved={len(unresolved)}')
    for index, box in unresolved[:5]:
        print(index, [tuple(map(float, coordinate)) for coordinate in box])
    if unresolved:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
