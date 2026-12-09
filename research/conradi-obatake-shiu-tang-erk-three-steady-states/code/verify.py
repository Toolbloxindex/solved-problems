"""Exact rational replay for the enzyme-ratio reduction and the published witness."""

import argparse
from fractions import Fraction as F
import json
from random import Random
import sys
from time import perf_counter


class Poly(tuple):
    """Polynomial with rational coefficients in ascending order."""

    def __new__(cls, coeffs):
        coeffs = list(map(F, coeffs))
        while len(coeffs) > 1 and not coeffs[-1]:
            coeffs.pop()
        return tuple.__new__(cls, coeffs)

    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly([other])
        coeffs = [F(0)] * max(len(self), len(other))
        for index, value in enumerate(self):
            coeffs[index] += value
        for index, value in enumerate(other):
            coeffs[index] += value
        return Poly(coeffs)

    def __neg__(self):
        return Poly(-value for value in self)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly(value * other for value in self)
        coeffs = [F(0)] * (len(self) + len(other) - 1)
        for i, left in enumerate(self):
            for j, right in enumerate(other):
                coeffs[i + j] += left * right
        return Poly(coeffs)

    def __truediv__(self, scalar):
        return self * (1 / F(scalar))

    def __call__(self, argument):
        value = F(0)
        for coefficient in reversed(self):
            value = value * argument + coefficient
        return value

    __radd__ = __add__
    __rmul__ = __mul__


R = Poly([0, 1])


def equation6(rates, initial):
    """COST Proposition 3.1, without using the effective equations."""
    k1, k3, kc, kon, koff, l1, l3, lc, loff, m2, m3, n1, n3 = rates
    x1, x2, x3 = initial
    denominator = kc * kon * x2 + (kc + koff) * n1 * x3
    common = k1 * (kon * x2 + n1 * x3) * x1 * x2 / denominator
    return (
        x1, x2, x3,
        kc * (lc + loff) * common / (l3 * lc),
        kc * common / lc,
        n1 * k1 * koff * x1 * x2 * x3 / (n3 * denominator),
        common,
        kc * loff * common / (lc * m3),
        k1 * koff * x1 * x2 / denominator,
        kc * loff * common / (lc * m2 * x2),
        k1 * x1 * x2 / k3,
        kc * (lc + loff) * common / (lc * l1 * x3),
    )


def rhs(rates, x, deleted_reverse=(0, 0, 0, 0, 0)):
    """OSTT (10), which specializes to COST (4) with five reverse rates zero."""
    k1, k3, kc, kon, koff, l1, l3, lc, loff, m2, m3, n1, n3 = rates
    k2, l2, lon, m1, n2 = deleted_reverse
    x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12 = x
    return (
        -k1*x1*x2+k2*x11+lc*x5+n3*x6,
        -k1*x1*x2-kon*x2*x9-m2*x2*x10+k2*x11+(kc+koff)*x7+(m1+m3)*x8,
        -l1*x3*x12-lon*x3*x10-n1*x3*x9+l2*x4+(lc+loff)*x5+(n2+n3)*x6,
        l1*x3*x12-(l2+l3)*x4,
        lon*x3*x10+l3*x4-(lc+loff)*x5,
        n1*x3*x9-(n2+n3)*x6,
        kon*x2*x9+k3*x11-(kc+koff)*x7,
        m2*x2*x10-(m1+m3)*x8,
        -kon*x2*x9-n1*x3*x9+koff*x7+n2*x6,
        -lon*x3*x10-m2*x2*x10+loff*x5+m1*x8,
        k1*x1*x2-(k2+k3)*x11,
        -l1*x3*x12+kc*x7+l2*x4+m3*x8,
    )


def totals(x):
    x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12 = x
    return (
        x1+x4+x5+x6+x7+x8+x9+x10+x11+x12,
        x2+x7+x8+x11,
        x3+x4+x5+x6,
    )


def effective_rates(rates, reverse=(0, 0, 0, 0, 0)):
    k1, k3, kc, kon, koff, l1, l3, lc, loff, m2, m3, n1, n3 = rates
    k2, l2, lon, m1, n2 = reverse
    return (
        lc/kc, m3/lc, l3/lc, n3/kc, k3/kc, lon/m3, loff/m3,
        kon/n3, koff/n3, k1/(k2+k3), m2/(m1+m3), l1/(l2+l3), n1/(n2+n3),
    )


def proposition71(a, initial):
    """Direct transcription of COST (18)–(20)."""
    a1, a2, a3, a4, a5, _, a7, a8, a9, a10, a11, a12, a13 = a
    x1, x2, x3 = initial
    denominator = a8*x2 + a13*x3 + a4*a9*a13*x3
    return (
        x1-x2-x3 + a5*a9*a10*x1*x2/denominator
        + a5*a7*a10*x1*(a8*x2+a13*x3)/(a1*a11*denominator)
        + a5*a10*x1*x2*(a8*x2+a2*a7*a8*x2+a13*x3+a2*a7*a13*x3)
        / (a1*a3*a12*x3*denominator),
        x2 + a5*a10*x1*x2*(a8*x2+a13*x3)/denominator
        + a5*a7*a10*x1*x2*(a8*x2+a13*x3)/(a1*denominator) + a10*x1*x2,
        x3 + a5*a10*x1*x2*(a8*x2+a2*a7*a8*x2+a13*x3+a2*a7*a13*x3)
        / (a1*a3*denominator) + a5*a10*x1*x2*(a8*x2+a13*x3)/(a1*denominator)
        + a5*a9*a10*a13*x1*x2*x3/denominator,
    )


def full_state(rates, reverse, initial):
    """Independent flux solution in the original rates of OSTT (10)."""
    k1, k3, kc, kon, koff, l1, l3, lc, loff, m2, m3, n1, n3 = rates
    k2, l2, lon, m1, n2 = reverse
    x1, x2, x3 = initial
    x11 = k1*x1*x2/(k2+k3)
    loss9 = n1*x3*n3/(n2+n3)
    x7 = k3*x11/(kc + koff*loss9/(kon*x2+loss9))
    x9 = koff*x7/(kon*x2+loss9)
    x6 = n1*x3*x9/(n2+n3)
    x5 = kc*x7/lc
    x10 = loff*x5/(lon*x3 + m3*m2*x2/(m1+m3))
    x8 = m2*x2*x10/(m1+m3)
    x4 = (lc*x5 + m3*x8)/l3
    x12 = (l2+l3)*x4/(l1*x3)
    return x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12


def ratio_polynomials(a):
    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13 = a
    d0 = a8*R + a13 + a4*a9*a13
    n = a5*a10*(a8*R + a13)
    v = a5*a9*a10
    if a6:
        u, t, w = a11*R + a6, a7*a11*R, a7*R
    else:
        u, t, w = F(1), a7, a7/a11
    d = d0*u
    a = (n+a10*d0)*u + n*t/a1
    b = a13*v*u + n*((1+a3)*u+a2*t)/(a1*a3)
    c = d0*u + R*v*u + n*w/a1 + R*n*(u+a2*t)/(a1*a3*a12)
    return d, a, b, c


def eliminant(polynomials, conserved):
    _, a, b, c = polynomials
    substrate, kinase, phosphatase = conserved
    q = a - R*b
    h = phosphatase*a - kinase*b
    delta = substrate - kinase - phosphatase
    p = (kinase-phosphatase*R)*c*q - (R+1)*R*h*h - delta*R*h*q
    return p, q, h


def random_positive(rng, bits):
    return F(rng.getrandbits(bits) + 1, rng.getrandbits(bits) + 1)


def verify_samples():
    rng = Random(620510)
    for _ in range(200):
        rates = tuple(random_positive(rng, 8) for _ in range(13))
        initial = tuple(random_positive(rng, 8) for _ in range(3))
        state = equation6(rates, initial)
        assert all(value > 0 for value in state)
        assert rhs(rates, state) == (0,) * 12
        assert state == full_state(rates, (0,) * 5, initial)
        s, e, f = totals(state)
        assert proposition71(effective_rates(rates), initial) == (s-e-f, e, f)
        for reverse in [(0,) * 5, tuple(random_positive(rng, 8) for _ in range(5))]:
            state = full_state(rates, reverse, initial)
            assert all(value > 0 for value in state)
            assert rhs(rates, state, reverse) == (0,) * 12
            s, e, f = totals(state)
            r = state[1]/state[2]
            polynomials = ratio_polynomials(effective_rates(rates, reverse))
            d, a, b, c = (poly(r) for poly in polynomials)
            x1, x2, x3 = initial
            assert (x2*(1+x1*a/d), x3*(1+r*x1*b/d), x1*c/d-x2-x3) == (e, f, s-e-f)
            p, q, h = eliminant(polynomials, (s, e, f))
            assert len(p) == (8 if reverse[2] else 6)
            assert p[0] > 0 and p[-1] > 0 and p(r) == 0
            assert p(e/f) == -(e/f)*f*s*q(e/f)**2
            assert h(r)/q(r) == x3 and (e-r*f)*d/(r*h(r)) == x1
    return {"equation_6": 200, "proposition_7_1": 200, "ratio_per_network": 200}


def verify_exceptional_fibres():
    """Exercise e=1 with H identically zero and with H nonzero."""
    for full in (False, True):
        for identical in (False, True):
            a = [F(1)] * 13
            a[5] = F(full)
            if not identical:
                a[2] = F(3, 4) if full else F(4, 5)
                a[3] = F(2)
            polys = ratio_polynomials(a)
            d, _, b, c = (poly(F(1)) for poly in polys)
            # E=F=1, e=1, x1=1. The exceptional reconstruction gives x2=x3.
            z = 1/(1+b/d)
            s = 2-2*z+c/d
            p, q, h = eliminant(polys, (s, F(1), F(1)))
            assert p(1) == q(1) == h(1) == 0
            assert (h == (0,)) == identical
            quotient = divisible_by_linear(divisible_by_linear(p, Poly([-1, 1])), Poly([-1, 1]))
            assert len(quotient) == (6 if full else 4) and quotient[0] > 0 and quotient[-1] > 0
    return 4


def witness():
    rates = tuple(map(F, ("2", "11/10", "1", "5", "15", "2", "11/10", "1", "10",
                         "20", "10", "20", "10")))
    conserved = tuple(map(F, (46, 13, 13)))
    p, q, h = eliminant(ratio_polynomials(effective_rates(rates)), conserved)
    intervals = [(F(9, 100), F(1, 10)), (F(21, 10), F(3)), (F(35), F(36))]
    # q and h are decreasing for r >= 0. Check uniform admissibility by endpoints.
    assert q[1] < 0 and q[2] < 0 and h[1] < 0
    values = []
    for left, right in intervals:
        assert p(left)*p(right) < 0
        assert (right < 1 and q(right) > 0 and h(right) > 0
                or left > 1 and q(left) < 0 and h(left) < 0)
        values.append({"ends": [str(left), str(right)], "p": [str(p(left)), str(p(right))]})
    return {"p": list(map(str, p)), "q": list(map(str, q)), "h": list(map(str, h)),
            "intervals": values}


def divisible_by_linear(poly, linear):
    """Exact quotient after division by a nonconstant linear polynomial."""
    constant, leading = linear
    residual = list(poly)
    quotient = [F(0)] * (len(poly) - 1)
    for index in range(len(quotient)-1, -1, -1):
        quotient[index] = residual[index+1]/leading
        residual[index] -= quotient[index]*constant
    assert residual[0] == 0
    return Poly(quotient)


def corollary75(b, a9, substrate, kinase, phosphatase):
    """Eliminate x2 with x3 fixed, independently of the supplement."""
    a = [b] * 13
    a[5], a[8] = F(0), a9
    _, (a0, a1), (b0, b1), (c0, c1, c2) = ratio_polynomials(a)
    z = R
    delta = substrate-kinase-phosphatase
    # In y=x2, use g = (F-z)A_h-(E-y)B_h, with A_h=z A(y/z).
    lead = b1
    mid = (phosphatase-z)*a1-kinase*b1+b0*z
    const = ((phosphatase-z)*a0-kinase*b0)*z
    # The second y-polynomial is (delta+y+z)yz A_h-(E-y)C_h,
    # where C_h=z^2 C(y/z).
    cubic = z*a1+c2
    quad = z*(a1*(delta+z)+a0*z)-kinase*c2+c1*z
    linear = a0*z*z*(delta+z)-kinase*c1*z+c0*z*z
    free = -kinase*c0*z*z
    # Remainder u*y+v of the cubic modulo the quadratic g.
    u = cubic*(mid*mid-lead*const)/(lead*lead)-quad*mid/lead+linear
    v = cubic*mid*const/(lead*lead)-quad*const/lead+free
    resultant = lead*lead*(u*u*const-u*v*mid+v*v*lead)
    assert resultant[:2] == (0, 0)
    factor = Poly([(2*b+1)*kinase, a9*b+2*b+1])
    relevant = -divisible_by_linear(Poly(resultant[2:]), factor)
    assert len(relevant) == 6 and relevant[-1] > 0
    # Normalize to C5 as printed in COST (24), then check the printed C0.
    c5 = 2*a9*b**5*(b-1)*(b+1)*(a9*b+2*b+1)
    relevant = relevant * (c5/relevant[-1])
    expected_c0 = -phosphatase*(b*b+1)*(kinase-phosphatase)*(
        a9*b**4*phosphatase-a9*b**3*kinase+a9*b**3*phosphatase-a9*b*b*phosphatase
        -b**3*kinase+2*b**3*phosphatase-b*b*phosphatase-b*phosphatase+kinase
    )
    assert relevant[0] == expected_c0
    return relevant


def benchmark():
    result = []
    rng = Random(20261209)
    for full in (False, True):
        for bits, count in [(8, 200), (8, 2000), (8, 10000), (24, 2000), (64, 2000)]:
            parameters = []
            for _ in range(count):
                a = [random_positive(rng, bits) for _ in range(13)]
                if not full:
                    a[5] = F(0)
                c = tuple(random_positive(rng, bits) for _ in range(3))
                parameters.append((a, c))
            start = perf_counter()
            for a, c in parameters:
                p, _, _ = eliminant(ratio_polynomials(a), c)
                assert len(p) == (8 if full else 6) and p[0] > 0 and p[-1] > 0
            result.append({"network": "full" if full else "minimal", "input_bits": bits,
                           "count": count, "seconds": round(perf_counter()-start, 6)})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", action="store_true")
    args = parser.parse_args()
    start = perf_counter()
    result = {"python": sys.version.split()[0], "checks": verify_samples()}
    result["checks"]["exceptional_fibres"] = verify_exceptional_fibres()
    result["witness"] = witness()
    specialization = []
    for t in (3, 10, 100, 1000):
        relevant = corollary75(*map(F, [t*t, t, 1, t, 1]))
        assert relevant[5] > 0 and relevant[1] < 0 and relevant[0] < 0
        specialization.append({"t": t, "C5": str(relevant[5]), "C1": str(relevant[1]),
                               "C0": str(relevant[0])})
    result["corollary_7_5_ray"] = specialization
    result["replay_seconds"] = round(perf_counter()-start, 6)
    if args.benchmark:
        result["benchmark"] = benchmark()
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
