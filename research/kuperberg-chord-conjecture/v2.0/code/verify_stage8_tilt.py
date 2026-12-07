"""Exact arithmetic for the retained-section tilt bound at 141/100."""

from fractions import Fraction as F
from itertools import product
from math import isqrt


C = F(141, 100)
A = 4 * C
Q = 4 * C**2
R_LOW = F(997, 500)
R_HIGH = F(2)
S_LOW = C**2 - 1
CAP_FLOOR = F(11, 10)
HEIGHT = F(1197, 1000)
TILT_MAX = F(3, 10)
COUNT = 512


def sqrt_upper(number):
    """Ceil the nonnegative square root to an integer multiple of 10^-8."""
    scale = 10**8
    square = number * scale**2
    root = isqrt(square.numerator // square.denominator)
    if root**2 < square:
        root += 1
    return F(root, scale)


def slab(lo, hi):
    g = max(Q, 2 * lo**2)
    if 2 * hi**2 < Q:
        return None
    length = Q / (2 * hi)
    sigma = length - hi / 2
    dent = hi - length
    assert S_LOW <= sigma and 0 <= dent <= 1 - S_LOW
    t = (A + 8 * dent**2) / sigma
    for _ in range(3):
        if t < A or t**2 < 4 * g:
            return None
        diff = sqrt_upper(t**2 - 4 * g)
        t = min(t, (2 * A + 16 * dent**2 + dent * (2 * hi - 2 * sigma + diff)) / length)
    if t < A or t**2 < 4 * g:
        return None
    return g, t, length


def signed_area_controls():
    length = C**2
    sigma = length - 1
    half_dent = (1 - sigma) / 2
    heights = tuple(F(z) for z in ('1.27', '1.46', '1.35', '1.59'))
    for dx, dy, tangents in product((-half_dent, F(0), half_dent),
                                    (-half_dent, F(0), half_dent),
                                    ((F(1, 5), F(-1, 3), F(1, 7), F(-1, 4)),
                                     (F(-1, 5), F(1, 3), F(-1, 7), F(1, 4)))):
        ne, sw = length / 2 + dx, length / 2 - dx
        se, nw = length / 2 + dy, length / 2 - dy
        he, hn, hw, hs = heights
        te, tn, tw, ts = tangents
        cycle = [(se, -se), (he, te), (ne, ne), (tn, hn),
                 (-nw, nw), (-hw, tw), (-sw, -sw), (ts, -hs)]
        shoelace = sum(x * v - y * u for (x, y), (u, v) in zip(cycle, cycle[1:] + cycle[:1]))
        m1, m2 = he - hw - tn - ts, hn - hs - te - tw
        assert shoelace == length * sum(heights) + (dx + dy) * m1 + (dx - dy) * m2
        assert (abs(dx + dy) + abs(dx - dy)) <= 1 - sigma
    print('Signed-area identity: 18 exact shoelace controls PASS')


def controls():
    assert R_LOW**2 < Q / 2 < R_HIGH**2
    assert (2 * C)**2 == Q
    d = 1 - S_LOW
    gap = CAP_FLOOR - R_HIGH / 2
    min_leg = 1 - 2 * d / gap
    max_leg = 2 / gap
    assert 0 < min_leg and S_LOW + 2 * S_LOW * min_leg > 1
    assert S_LOW - max_leg * d > 0 and R_HIGH - CAP_FLOOR < S_LOW
    for k in (0, 1, 2, 3, 5, 6, 9, 10, 479, 480, 481):
        number = F(k, 3)
        b = sqrt_upper(number)
        assert b**2 >= number and (b == 0 or (b - F(1, 10**8))**2 < number)


def check():
    controls()
    signed_area_controls()
    count = 0
    max_t = max_prod = max_error = F(0)
    min_gap = None
    for i in range(COUNT):
        lo = R_LOW + (R_HIGH - R_LOW) * i / COUNT
        hi = R_LOW + (R_HIGH - R_LOW) * (i + 1) / COUNT
        data = slab(lo, hi)
        if data is None:
            continue
        g, t, length = data
        # Widths have sum at most t and product at least g.
        low_width, high_width = F(12, 5), F(331, 100)
        assert low_width < t / 2 < high_width
        assert low_width * (t - low_width) < g
        assert high_width * (t - high_width) < g
        k = high_width + TILT_MAX * (2 * hi - low_width)
        theta = 2 * (1 + TILT_MAX) / lo
        beta = length / 2
        d_max = beta * (t - A)
        error = k * theta * beta / 2 + theta**2 * beta * d_max / 8
        error_ratio = error / ((1 - TILT_MAX**2) * (t + A) / 4)
        assert error_ratio < 1
        denominator = g + t**2 / 4 - 8
        assert denominator > 0
        product = (t**2 / 4 - g) / denominator
        p = min(TILT_MAX, (HEIGHT - hi / 2) / (3 * hi / 2 - HEIGHT))
        gap = p**2 - product
        assert gap > 0, (i, float(p**2), float(product))
        max_t, max_prod, max_error = max(max_t, t), max(max_prod, product), max(max_error, error_ratio)
        min_gap = gap if min_gap is None else min(gap, min_gap)
        count += 1
    assert count == 509
    assert max_t < F('5.690728') and max_prod < F('0.011882')
    fixed_tilt = (HEIGHT - R_HIGH / 2) / (3 * R_HIGH / 2 - HEIGHT)
    assert max_prod < fixed_tilt**2
    print(f'Radius certificate: {count} feasible slabs checked, {COUNT - count} excluded')
    print(f'Width-sum upper bound: {float(max_t):.10f}')
    print(f'Tilt-product upper bound (when all heights >= {CAP_FLOOR}): {float(max_prod):.10f}')
    print(f'Maximum relative error allowance used: {float(max_error):.10f}')
    print(f'Minimum gap at height {HEIGHT}: {float(min_gap):.10f}')
    print(f'Uniform short-cap result: min h_i < {HEIGHT} PASS')


if __name__ == '__main__':
    check()
