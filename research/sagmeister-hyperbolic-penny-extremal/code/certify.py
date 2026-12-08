"""Directed fixed-point verification for the boundary-angle bound.

Endpoints are integers in units of 10**-32. No floating-point operation
enters the certificate. Run with python3 -B and without -O.
"""

from decimal import Decimal
from functools import cache
from math import isqrt
from time import process_time
import argparse

SCALE = 10**32
DBAR_LO = "0.762173254820933"
DBAR_HI = "0.762173254820935"


def ceiling(numerator, denominator):
    return -((-numerator) // denominator)


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert self.lo <= self.hi

    def __add__(self, other):
        other = exact(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-exact(other))

    def __rsub__(self, other):
        return exact(other) + (-self)

    def __mul__(self, other):
        other = exact(other)
        ends = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(ends) // SCALE, ceiling(max(ends), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = exact(other)
        assert other.lo > 0
        numerators = [self.lo * SCALE, self.hi * SCALE]
        denominators = [other.lo, other.hi]
        return Interval(
            min(n // d for n in numerators for d in denominators),
            max(ceiling(n, d) for n in numerators for d in denominators),
        )

    def sqrt(self):
        assert self.lo >= 0
        upper = isqrt(self.hi * SCALE)
        return Interval(isqrt(self.lo * SCALE), upper + (upper**2 < self.hi * SCALE))

    def __str__(self):
        def display(endpoint):
            whole, fraction = divmod(abs(endpoint), SCALE)
            sign = "-" if endpoint < 0 else ""
            return f"{sign}{whole}.{fraction:032d}"

        return f"[{display(self.lo)}, {display(self.hi)}]"


def exact(value):
    if isinstance(value, Interval):
        return value
    num, den = Decimal(value).as_integer_ratio()
    assert num * SCALE % den == 0
    return Interval(num * SCALE // den)


def between(lo, hi):
    return Interval(exact(lo).lo, exact(hi).hi)


def greater(left, right):
    assert exact(left).lo > exact(right).hi, (str(left), str(right))


def arctan_reciprocal(q):
    # Alternating series. Term 30 is below one unit for q >= 5.
    result = exact(0)
    for k in range(30):
        result += exact((-1)**k) / ((2 * k + 1) * q ** (2 * k + 1))
    return result + Interval(0, 1)


PI = 16 * arctan_reciprocal(5) - 4 * arctan_reciprocal(239)


def cosine(z):
    # Alternating series at 0 <= z <= 1. Term 24 is below one unit.
    assert 0 <= z.lo <= z.hi <= SCALE
    square = z * z
    term = exact(1)
    result = term
    for k in range(1, 24):
        term = -term * square / ((2 * k - 1) * (2 * k))
        result += term
    return result + Interval(0, 1)


def sine(z):
    # Alternating series at 0 <= z <= 1. Term 24 is below one unit.
    assert 0 <= z.lo <= z.hi <= SCALE
    square = z * z
    term = z
    result = term
    for k in range(1, 24):
        term = -term * square / (2 * k * (2 * k + 1))
        result += term
    return result + Interval(0, 1)


def hyperbolic(z, odd):
    # Positive cosh/sinh series on [0,1]. After term 23 the tail is < 1 unit.
    assert 0 <= z.lo <= z.hi <= SCALE
    square = z * z
    term = z if odd else exact(1)
    result = term
    for k in range(1, 24):
        term = term * square / ((2 * k + odd - 1) * (2 * k + odd))
        result += term
    return result + Interval(0, 1)


def arcsine(z):
    # The coefficient of x^(2k+1) is binom(2k,k)/(4^k*(2k+1)) <= 1.
    # For 0 <= x <= 3/4 the tail from k=140 is < one unit.
    assert 0 <= z.lo <= z.hi <= 3 * SCALE // 4
    square = z * z
    term = z
    result = term
    for k in range(1, 140):
        term = term * square * (2 * k - 1)**2 / (2 * k * (2 * k + 1))
        result += term
    return result + Interval(0, 1)


@cache
def geometry(lower, upper):
    d = Interval(lower, upper)
    c = hyperbolic(d / 2, odd=0)
    t = hyperbolic(d / 2, odd=1) / c
    alpha = 2 * arcsine(exact("0.5") / c)
    beta = 2 * arcsine(exact(2).sqrt() / (2 * c))
    return alpha, beta, PI - 3 * alpha, t, 2 * arcsine(t)


def geometry_at(value):
    d = exact(value)
    return geometry(d.lo, d.hi)


GOLD = (7 - exact(5).sqrt()) / 2


def run_controls():
    known = [
        ("d(7)", "1.09054966350708", "1.09054966350710",
         lambda d: geometry_at(d)[0] - 2 * PI / 7),
        ("dbar(6)", DBAR_LO, DBAR_HI,
         lambda d: 5 * geometry_at(d)[0] + geometry_at(d)[1] - 2 * PI),
        ("gamma_5 crossing", "0.66113808717104", "0.66113808717108",
         lambda d: exact(8) / 3 - 4 * geometry_at(d)[2] /
         (3 * (exact(d) + geometry_at(d)[2])) - GOLD),
    ]
    for name, lo, hi, residual in known:
        greater(residual(lo), 0)
        greater(0, residual(hi))
        print(f"{name}: {lo} < root < {hi}")
    a = 2 * PI / 7
    ratio = PI / a
    gamma_one = ratio - ((ratio - 1) * (ratio - 3)).sqrt()
    assert (gamma_one - GOLD).lo <= 0 <= (gamma_one - GOLD).hi
    print(f"gamma_1(d(7)) and (7-sqrt(5))/2: {GOLD}")


def check_box(d, target, charge_cap, corner_penalty, isolated=False):
    a, beta, area, t, length = geometry(d.lo, d.hi)
    greater(7 * a, 2 * PI)
    greater(2 * PI, 6 * a)
    if isolated:
        p, r = 1, 3
        excess = 26 * a - 8 * PI
        greater(excess, 0)
    else:
        p, r = 2, 5
        greater(5 * a + beta, 2 * PI)
        greater(2 * PI, 4 * a + beta)
        # A full-charge corner is gamma = 2*pi - 5*alpha.
        # Write the other angle delta = pi - 2*omega, where
        # tan(omega) = cosh(d)*tan(gamma/2).
        half_gamma = PI - 5 * a / 2
        scaled_sine = hyperbolic(d, odd=0) * sine(half_gamma)
        cos_half = cosine(half_gamma)
        sin_omega = scaled_sine / (scaled_sine * scaled_sine + cos_half * cos_half).sqrt()
        excess = exact("0.038")
        greater(16 * a - 6 * PI + 4 * arcsine(sin_omega), excess)

    # Every boundary angle k*alpha has a circular distance > .45
    # from pi-L, as checked for all k allowed by 7*alpha > 2*pi.
    margin = exact("0.45")
    for k in range(1, 7):
        mismatch = PI - length - k * a
        if mismatch.lo > margin.hi:
            greater(2 * PI - margin, mismatch)
        else:
            greater(-margin, mismatch)
            greater(mismatch, -2 * PI + margin)
    greater(4 * t * (1 - cosine((margin - corner_penalty) / 2)),
            2 * corner_penalty)

    # The lower bound on the master inequality is worst at b = b_max.
    b_max = (3 * charge_cap - 1 - charge_cap * target) / (charge_cap - 1)
    s_max = 3 - target - b_max
    greater(area + length - (r - p) * excess - 4 * corner_penalty, 0)
    gap = ((2 - b_max) * area + (p * (1 - b_max) - r * s_max) * excess
           - b_max * length + (1 - 4 * s_max) * corner_penalty)
    greater(gap, 0)
    greater(GOLD, target)
    return gap.lo


def check_generic(splits):
    start, stop = exact("0.621").lo, exact("0.662").lo
    width = stop - start
    minimum = SCALE
    for i in range(splits):
        box = Interval(start + i * width // splits, start + (i + 1) * width // splits)
        minimum = min(minimum, check_box(box, exact("2.3819"), 3, exact("0.014")))
    print(f"generic: {splits} closed boxes; minimum certified gap >= {Interval(minimum)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boxes", type=int, nargs="+", default=[400, 800, 1600])
    arguments = parser.parse_args()
    run_controls()
    gap = check_box(between(DBAR_LO, DBAR_HI),
                    exact("2.38"), 4, exact("0.015"), isolated=True)
    print(f"dbar(6): certified gap >= {Interval(gap)}")
    diameter = between(DBAR_LO, DBAR_HI)
    _, _, area, _, _ = geometry(diameter.lo, diameter.hi)
    published = 2 + 3 * (diameter - area) / (4 * (diameter + area))
    greater(exact("2.39698265738620"), published)
    print(f"published gamma_3(dbar(6)): {published}")
    for splits in arguments.boxes:
        started = process_time()
        check_generic(splits)
        print(f"CPU seconds: {process_time() - started:.4f}")


if __name__ == "__main__":
    main()
