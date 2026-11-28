"""Rational interval certificate and scalar controls for the quartic guard."""

from fractions import Fraction as F
from functools import cache
from math import isqrt


SCALE = 2**56


class Interval:
    def __init__(self, lo, hi=None):
        lo = F(lo) * SCALE
        hi = lo if hi is None else F(hi) * SCALE
        assert lo <= hi
        self.lo = F(lo.__floor__(), SCALE)
        self.hi = F(hi.__ceil__(), SCALE)

    def __add__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        bounds = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(bounds), max(bounds))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo * self.hi > 0
        return Interval(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other)
        return self * other.reciprocal()

    def __rtruediv__(self, other):
        return other * self.reciprocal()

    def __pow__(self, degree):
        assert degree >= 0
        lo, hi = self.lo**degree, self.hi**degree
        if degree % 2:
            return Interval(lo, hi)
        return Interval(0 if degree and self.lo <= 0 <= self.hi else min(lo, hi),
                        max(lo, hi))


def sqrt_bracket(x):
    k = isqrt((x * SCALE**2).__floor__())
    return Interval(F(k, SCALE), F(k + 1, SCALE))


def log_series(x):
    assert 1 <= x <= 2
    b = (x - 1) / (x + 1)
    count = 24
    partial = 2 * sum(b**(2*j+1) / (2*j+1) for j in range(count))
    error = 2 * b**(2*count+1) / ((2*count+1) * (1-b*b))
    return Interval(partial, partial + error)


LOG2 = log_series(F(2))


def log_bracket(x):
    if x < 1:
        return -log_bracket(1/x)
    k = 0
    while x > 2:
        x /= 2
        k += 1
    return log_series(x) + k*LOG2


def atan_bracket(x):
    assert 0 <= x <= F(1, 2)
    partial = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(28))
    return Interval(partial, partial + x**57/57)


PI = 16*atan_bracket(F(1, 5)) - 4*atan_bracket(F(1, 239))


@cache
def exterior_point(u):
    root = sqrt_bracket(u)
    angle = PI/2 - Interval(atan_bracket(root.lo).lo, atan_bracket(root.hi).hi)
    return log_bracket(1+1/u), 1-root*angle


def product(a, b):
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(4)]


def quotient(a, b):
    c = []
    for k in range(4):
        c.append((a[k]-sum(c[j]*b[k-j] for j in range(k))) / b[0])
    return c


def normalized_guard(l, d):
    numerator = product(product(l, l), product(l, l))
    denominator = product(product(d, d), d)
    f = quotient(numerator, denominator)
    return 2 - (5*f[1] + 24*f[2] + 16*f[3])/f[0]


def exterior_bounds(left, right):
    la, da = exterior_point(left)
    lb, db = exterior_point(right)
    # Both monotonicities follow from their positive integral representations.
    l, d = [Interval(lb.lo, la.hi)], [Interval(db.lo, da.hi)]
    h = 1 / (1 + Interval(left, right))
    a = 1-h
    for j in range(3):
        l.append((-1)**j * (a**(j+1)-1)/(j+1))
        d.append(((1-2*j)*d[j]-(-a)**j*h)/(2*(j+1)))
    return normalized_guard(l, d), l[0]**4/(27*d[0]**3)


def cover(left, right, threshold, evaluate, depth_limit):
    pending = [(left, right, 0)]
    accepted = []
    while pending:
        a, b, depth = pending.pop()
        bounds = evaluate(a, b)
        if bounds.lo >= threshold:
            accepted.append((bounds.lo, a, b))
        else:
            assert depth < depth_limit, (a, b, bounds.lo)
            mid = (a+b)/2
            pending.extend(((mid, b, depth+1), (a, mid, depth+1)))
    assert accepted[0][1] == left and accepted[-1][2] == right
    assert all(a[2] == b[1] for a, b in zip(accepted, accepted[1:]))
    return len(accepted), min(accepted)


@cache
def density_point(v):
    l = log_bracket((1-v*v)/(v*v))
    return l, 1-v*log_bracket((1+v)/(1-v))/2


def density(left, right, weighted):
    a, b = density_point(left), density_point(right)
    v = Interval(left, right)
    l, A = (Interval(y.lo, x.hi) for x, y in zip(a, b))
    p2 = PI**2
    b2 = (PI*v/2)**2
    real_log4 = l**4 - 6*p2*l**2 + p2**2
    real_beta3 = A*(A**2-3*b2)
    imag_beta3_over_pi = (v/2)*(3*A**2-b2)
    numerator = 4*l*(l**2-p2)*real_beta3 - real_log4*imag_beta3_over_pi
    value = numerator/(27*(A**2+b2)**3)
    return v**4*value if weighted else value


def verify_intervals():
    left, right = F(1, 2048), F(1, 128)
    count, (low, a, b) = cover(left, right, F(2, 25),
                               lambda a,b: exterior_bounds(a,b)[0], 20)
    print("quartic cells", count, "minimum floor ppm", int(low*10**6), "on", a, b)
    for u, lo, hi in ((left, 623869, 623870), (right, 85520, 85521),
                      (F(1, 64), -63113, -63112)):
        guard, transform = exterior_bounds(u, u)
        assert F(lo, 10**6) < guard.lo <= guard.hi < F(hi, 10**6)
        assert transform.lo > 1
        print("quartic endpoint", u, "in ppm", (lo, hi))
    for low, left, weighted in ((F(1, 4), F(1, 256), False),
                                (F(7, 10000), F(177, 2048), True)):
        count, (value, a, b) = cover(left, F(31, 32), low,
                                    lambda a,b: density(a,b,weighted), 20)
        print("density weighted", weighted, "cells", count, "minimum floor ppb",
              int(value*10**9), "on", a, b)


def check_chebyshev_specialization():
    # For rational rho, lambda and u are rational and R has a simple rational form.
    rho = F(7, 8)
    lam = (1-rho)/(1+rho)
    u = (1-rho)**2/(4*rho)
    assert lam**2 == u/(1+u)
    m = 6
    for s in (F(0), F(3, 4), F(1)):
        x = 2*s-1
        t = [F(1), x]
        for _ in range(m):
            t.append(2*x*t[-1]-t[-2])
        den = 1-2*rho*x+rho*rho
        r = u/(1-s+u)
        assert r == lam*(1-rho*rho)/den
        # Independently sum the k-weighted geometric series by differentiating in rho.
        ksum = rho*(x*(1+rho*rho)-2*rho)/den**2
        rhs = -2*lam**2*r - 8*lam**2*ksum
        assert 2*r-4*r*r == rhs
        truncated = -2*lam**3 - sum(
            2*lam*rho**k*(2*lam**2+4*k*lam)*t[k] for k in range(1,m+1))
        tail = (1+lam)*rho**(m+1)*(2*lam**2+4*lam*(m+1)+2*(1-lam))
        assert abs(rhs-truncated) <= tail
        if s == 1:
            assert rhs-truncated == -tail


def verify_budgets():
    rank_exponent = 130000
    m = 1600
    assert 1-F(1, 8)+F(1, 2*m) <= F(31, 32)**2
    assert F(1, 128)-F(1, 2*m) >= F(177, 2048)**2
    assert 1-F(31, 32)**2 < F(1, 16)
    assert F(1, 256)**2 <= F(1, 2**15)
    assert F(1, 128)-F(1, 2**15) >= F(1, 256)
    central = F(17, 18)*m*F(7, 10000)
    leakage = F(2*(2**16+2**2), m*m)
    compact_score = central-leakage-F(1, 1024)
    assert compact_score > F(2011,2000)
    assert 15 + (4*m-2)*18 + (2*m-2)*4 + (m*m).bit_length() + 10 < rank_exponent
    print("compact degree", 4*m-2, "score margin floor ppm",
          (10**6*(compact_score-1)).__floor__())

    assert F(69, 100) < LOG2.lo and LOG2.hi < F(7, 10)
    assert 4/(12*F(69, 100)) < F(99, 200)
    assert F(3, 128)*(PI.lo/2-F(2, 32)) > F(69, 2048)
    assert 4/(11*F(69, 100))-F(69, 2048) < F(99, 200)
    assert (11*F(69, 100))**4/27 > 1
    l = 17*LOG2.lo
    assert l > 8 and 2*l**3*(l-8)/27 > 400
    m = 6144
    assert 14 + 21*m + 40 < rank_exponent
    for power, root_bound, margin_multiplier in (
        (19, 725, F(400)),
        (17, 363, F(1, 50)),
    ):
        lo = F(1, root_bound)
        u = F(1, 2**power)
        assert lo**2 < u/(1+u)
        rho = (1-lo)/(1+lo)
        tail = F(17, 8)*(1+2*(m+1)*lo)*power_upper(rho, m+1)
        error = 3*tail + F(1, 2**40)
        assert error < margin_multiplier*u
        print("quadratic join", u, "error/margin upper ppm",
              (10**6*error/(margin_multiplier*u)).__ceil__())

    m = 512
    assert F(1,128) < F(1,32)
    assert F(1,46)**2 < F(1,2049)
    assert F(9,8)*power_upper(F(45,47),m+1) < F(1,2**30)
    assert 2 + 10*2 + 72*2**2 + 64*2**3 < 1024
    norm = sum(abs(c)*3**j for j,c in enumerate((0,2,5,-24,16)))
    assert norm < 2**11 and 24 + 21*4*m + 40 < rank_exponent
    assert F(3*1024, 2**30) + F(1, 2**40) < F(2, 25*2048)
    assert (7*LOG2.lo)**4/27 > 1
    print("quartic exterior degree", 4*m)
    check_chebyshev_specialization()


def power_upper(base, exponent):
    """Binary powering of a nonnegative rational with upward rounding."""
    unit = 2**64

    def round_up(value):
        return F((unit*value).__ceil__(), unit)

    out = F(1)
    base = round_up(base)
    while exponent:
        if exponent % 2:
            out = round_up(out*base)
        exponent //= 2
        base = round_up(base*base)
    return out


def verify_inner():
    a0 = 89000
    n0 = F(a0**3,6)
    v0 = 2**21*a0
    cap = F(1,724)
    ell = F(329,50)
    assert 130000*LOG2.lo > a0 > 24
    assert cap**2 > F(1,2**19)
    assert n0**2 > 2**19 * 10**6
    assert F(19,2)*LOG2.lo-F(1,1000) > ell
    assert 8*cap+F(66,a0*a0) < F(3,250)
    assert (1+1/n0)**4 < 2 and (1+F(3,250))**4 < 2
    assert 6*(F(1,8)+cap)**2 < F(1,4)
    assert cap/4 < F(1,2) and n0 > 4
    assert 2*(1+F(3,250))**4 < 4
    assert F(16,3)*(1+F(3,250))**4 < 12
    assert 10*2*LOG2.lo > 10 and 8*2*LOG2.lo > 10
    assert n0**8 > 200000
    assert (1+F(1,24))**2 < 4

    assert 8*2**21+10+F(2,a0) < 17000000
    assert 1+2**21*a0 < 17000000*a0
    b0 = log_bracket(F(17000000*a0)).hi + 2
    assert F(1,a0) < 1
    assert (b0+7)/(a0-b0) < F(1,1000)
    assert 1+F(7,a0) < 7
    assert F(17000000*24,a0**3) < F(1,1000)
    assert 5+7*5**2+6*5**3+5**4 < 7**4

    lower_cut, lower_ref = F(39,25), F(313,200)
    upper_cut, upper_ref = F(159,100), F(79,50)
    assert F(v0,8) > 101 and lower_ref*cap < F(1,128)
    assert upper_cut*cap < F(1,128)
    # Keep the exact rational correction as a function of t=z/n. Its
    # derivative numerator is nu-1+2*eps, so use t at its upper endpoint.
    eps, nu = 1/n0, F(56,v0)
    assert nu - 1 + 2*eps < 0
    t = lower_ref*cap
    correction = (1+t-eps)/(1+2*t+nu)
    lower = (PI.lo*correction/(2*lower_ref))**2
    spacing = 1+1/(upper_ref*v0-1)
    upper = (PI.hi*spacing/2)**2*(1/upper_ref+cap)**2+(1+eps)*cap**2
    fallback = 6*(129*cap)**2
    ql, qr = F(401,400), F(199,200)
    assert lower > ql and max(upper,fallback) < qr
    assert ql**2/(1-1/ql) < 404
    assert qr**-2/(1-qr) < 203
    assert 2**21*(lower_ref-lower_cut)*(ql-1)/ql > 26
    assert 2**21*(upper_cut-upper_ref)*(1-qr) > 100
    assert n0**6 > 404
    print("directional ratios at least", (lower*10**6).__floor__(),
          "and at most", (max(upper,fallback)*10**6).__ceil__(), "ppm")
    print("upper bound outside saddle range ppm", (fallback*10**6).__ceil__())

    R_lower, R_upper = F(1241,1250), F(509,500)
    assert 2/PI.hi*(lower_cut-F(2,v0)) > R_lower
    assert 2/PI.lo*(upper_cut+F(7,v0)+2*upper_cut**2*cap) < R_upper
    mark_prefactor = F(5011,5000)
    assert 1+upper_cut*cap < mark_prefactor
    lower_loss = R_upper-1+F(5,2)/(R_lower*v0)
    upper_loss = (1-R_lower)/R_lower+upper_cut*cap+F(1,v0)
    upper_loss += (R_upper*cap)**2/2+1/(R_lower*v0)
    assert lower_loss < F(19,1000) and upper_loss < F(1,100)
    low, high = F(988,1000), F(1016,1000)
    for lower, upper in (
        (F(999,1000)**4,F(1001,1000)**8),
        ((1-F(19,1000)/ell)**4,mark_prefactor**4*(1+F(1,100)/ell)**4),
    ):
        assert lower*(1-F(1,10000)) > low
        assert upper+F(1,10000) < high
    assert 1+F(1,2**19) < F(1001,1000)
    assert log_bracket(F(3,2)).hi/2 < F(203,1000)
    secant = F(1001,1000)*high/low*(1+F(203,1000)/ell)**4
    assert secant < F(7,6)
    half_envelope = F(1001,1000)*high/low*(1+LOG2.hi/(2*ell))**4
    half_floor = F(1001,1000)*high/low*(1+LOG2.lo/(2*ell))**4
    assert half_floor > F(5,4)
    print("rank n >= 2^130000, inner guard uses log n >= 89000")
    print("two-thirds secant upper ppm", (secant*10**6).__ceil__())
    print("half-step envelope exceeds 5/4, ppm", (half_envelope*10**6).__ceil__())


if __name__ == "__main__":
    verify_intervals()
    verify_budgets()
    verify_inner()
    print("PASS")
