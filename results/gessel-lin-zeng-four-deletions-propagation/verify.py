"""Rational interval certificate and scalar controls for the quartic guard."""

from fractions import Fraction as F
from functools import cache
from math import factorial, isqrt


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
    rank_exponent = 1300000
    m = 1700
    assert 1-F(1, 8)+F(1, 2*m) <= F(31, 32)**2
    assert F(1, 128)-F(1, 2*m) >= F(177, 2048)**2
    assert 1-F(31, 32)**2 < F(1, 16)
    assert F(1, 256)**2 <= F(1, 2**15)
    assert F(1, 128)-F(1, 2**15) >= F(1, 256)
    central = F(17, 18)*m*F(7, 10000)
    leakage = F(2*(2**16+2**2), m*m)
    assert central-leakage-F(1, 128) > 1
    assert 15 + (4*m-2)*18 + (2*m-2)*4 + (m*m).bit_length() + 7 < rank_exponent
    print("compact degree", 4*m-2, "contribution", central, "leakage", leakage)

    assert F(69, 100) < LOG2.lo and LOG2.hi < F(7, 10)
    assert 4/(12*F(69, 100)) < F(99, 200)
    assert F(3, 128)*(PI.lo/2-F(2, 32)) > F(69, 2048)
    assert 4/(11*F(69, 100))-F(69, 2048) < F(99, 200)
    assert (11*F(69, 100))**4/27 > 1
    for power, multiplier in ((25, 3500), (20, 1000)):
        l = power*F(69, 100)
        assert 2*(1-8/l)*l**4/27 > multiplier
    m = 61440
    # e^{-y} is enclosed via a finite lower sum for e^y.
    for y, power, multiplier in ((F(149, 10), 26, 3500),
                                 (F(21), 25, 1000),
                                 (F(100), 20, F(1, 50))):
        assert 2*(m+1)*sqrt_bracket(F(1, 2**power+1)).lo > y
        exp_lower = sum(y**j/factorial(j) for j in range(48))
        assert 3*F(17, 8)*(1+y)/exp_lower + F(1, 2**40) < multiplier*F(1, 2**power)
    assert 14 + 21*m + 40 < rank_exponent
    print("quadratic exterior degree", m)

    m = 2048
    assert F(1, 128) < F(1, 32)
    # rho=(1-lambda)/(1+lambda), and lambda>=1/sqrt(2049).
    assert 2*m*sqrt_bracket(F(1, 2049)).lo > 64
    assert (1+F(1, 8))*sum(F(64)**j/factorial(j) for j in range(48))**-1 < F(1, 2**64)
    # Quartic Lipschitz bound for R and a truncation with |J_m|<=2.
    assert 2 + 10*2 + 72*2**2 + 64*2**3 < 1024
    norm = sum(abs(c)*3**j for j,c in enumerate((0,2,5,-24,16)))
    assert norm < 2**11 and 24 + 21*4*m + 40 < rank_exponent
    assert F(3*1024, 2**64) + F(1, 2**40) < F(2, 25*2048)
    print("quartic exterior degree", 4*m)

    a0 = 890000
    assert rank_exponent*LOG2.lo > a0
    b0 = log_bracket(F(17000000*a0)) + 2
    assert b0.hi < 33 and F(40, a0-33) < F(1, 1000)
    assert F(a0+7, a0) < 7
    assert 8*2**21 + 10 + F(2,a0) < 17000000
    assert F(8, 2**13) + F(72, a0*a0) < F(1, 1000)
    assert a0**3//6 > 2**13
    assert (7*LOG2.lo)**4/27 > 1
    check_chebyshev_specialization()
    print("rank n >= 2^1300000, inner guard uses log n >= 890000")


if __name__ == "__main__":
    verify_intervals()
    verify_budgets()
    print("PASS")
