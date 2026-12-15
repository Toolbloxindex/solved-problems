#!/usr/bin/env python3
"""Exact arithmetic certificates and independent finite checks for the accompanying paper."""
import resource

# Limit even virtual memory, including native allocations, before other imports.
CAP = 240_000_000
for limit in (resource.RLIMIT_AS, resource.RLIMIT_DATA):
    soft, hard = resource.getrlimit(limit)
    ceiling = min(i for i in (CAP, soft, hard) if i != resource.RLIM_INFINITY)
    resource.setrlimit(limit, (ceiling, ceiling))

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial

count = 0


def check(ok, label):
    global count
    if not ok:
        raise ArithmeticError("FAILED " + str(label))
    count += 1


def exp_pair(x):
    """Enclose exp(x) by a positive series and a geometric tail."""
    x = F(x)
    if x < 0:
        lo, hi = exp_pair(-x)
        return 1 / hi, 1 / lo
    if x > 4:
        raise ValueError("outside certificate range")
    term = total = F(1)
    for k in range(1, 41):
        term *= x / k
        total += term
    return total, total + term * x / 41 / (1 - x / 42)


class Interval:
    """Closed rational intervals. Reject division through zero."""
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(hi) if hi is not None else self.lo
        if self.lo > self.hi:
            raise ValueError("reversed endpoints")

    @staticmethod
    def box(x):
        return x if isinstance(x, Interval) else Interval(x)

    def __add__(self, other):
        y = self.box(other)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        y = self.box(other)
        opts = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(opts), max(opts))

    __rmul__ = __mul__

    def inverse(self):
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("interval includes zero")
        return Interval(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        return self * self.box(other).inverse()

    def __rtruediv__(self, other):
        return self.inverse() * other

    def rounded(self):
        scale = 10**26
        return Interval(F(self.lo * scale // 1, scale),
                        F(-((-self.hi) * scale // 1), scale))


def exp(x):
    arg = Interval.box(x).rounded()
    return Interval(exp_pair(arg.lo)[0], exp_pair(arg.hi)[1]).rounded()


def trig(x, shift):
    """Alternating Taylor sums for sin (shift 1) and cos (shift 0)."""
    x = F(x)
    if not 0 < x < F(6, 5) or shift not in (0, 1):
        raise ValueError("trig input")
    s = sum((-1)**i * x**(2*i+shift) / factorial(2*i+shift)
            for i in range(17))
    return Interval(s - x**(34+shift) / factorial(34+shift), s).rounded()


def constants():
    E = F(63, 23)
    check(exp(F(400, 397)).hi < E < exp(F(4000, 3969)).lo and
          exp(F(4_000_000, 3_969_670)).hi < E < exp(F(4_000_000, 3_969_669)).lo,
          "3.969669 < 4/log(63/23) < 3.969670")
    check(E**2 < 9 and (9 / E - 1) / 8 == F(2, 7) == 1 / F(7, 2),
          "Y(2) positive, Y(1)/exp(b) = a/exp(b) = x/b")
    check(7**2 > 9 and F(7, 2) < F(3969, 1000), "curvature and b < 1")
    check(exp(F(3, 5)).hi < 2 < exp(F(7, 10)).lo, "log 2")
    check(1-F(1, 3)*(2-1) == F(2, 3) and 1-F(1, 3)*(4-1) == 0,
          "complex endpoint limits")
    x, b, a, m, ell, delta = (F(10, 39), F(17, 20), F(707, 1000),
                             F(3, 4), F(7, 20), F(2, 5))
    u = x / 2
    check((x * exp(b) / b).hi < a, "tree invariant")
    j = exp(u) * (1 + u * (exp(b-u)-1)/(b-u)) - 1
    check(j.hi < delta, "auxiliary disk")
    check(x * (m-x/2+(1-delta)/a) > ell, "size two gain")
    check(0 < u < 1 and 2*u-b+ell < 0 and b < 1, "concavity")
    for c, gain, lower1, lower2 in [(m, 0, 714, 190), (1, ell, 709, 230)]:
        A = u*c
        for t, lower in [(1, lower1), (2, lower2)]:
            v = (exp((b+A)*t)-1)/(b+A)
            correction = ((A*t-1)*exp(A*t)+1)/(A*A)
            y = exp(-A*t)*(1-u*(v-gain*correction))
            check(y.lo > F(lower, 1000), ("triangle-free Y", c, t))
        check(F(lower1, 1000) > a, "lower invariant")
    print("PASS  continuous bounds and both triangle-free phases")


def prior_criterion():
    for girth, lo, hi, low_c, high_c in [
            (3, "0.73912274", "0.73912276", "4.24759", "4.24760"),
            (4, "0.76400768", "0.76400769", "4.01176", "4.01177")]:
        for b in map(F, (lo, hi)):
            e = exp(-b)
            derivative = 1/b - 1 - e + e*(1-b)*(exp(b*e) if girth == 4 else 1)
            check(derivative.lo > 0 if b == F(lo) else derivative.hi < 0,
                  ("prior maximum bracket", girth, b))
        b = Interval(lo, hi)
        e = exp(-b)
        lam = b*e
        h = lam if girth == 3 else exp(lam)-1
        peak = lam*exp(e-1+h)
        lo_x, hi_x = 1/F(high_c), 1/F(low_c)
        check((lo_x*exp(lo_x)).hi < peak.lo <= peak.hi < (hi_x*exp(hi_x)).lo,
              ("prior asymptotic coefficient", girth))
    print("PASS  optimized large-degree comparison at girths three and four")


def discrete():
    def certify(d, r, B, c, M):
        y = F(1)
        check(0 < B and 0 <= r*c < 1, "discrete parameters")
        for i in range(d+1):
            if i == d:
                lhs, rhs = r*(1+B)**d, B*y
                check(lhs == rhs if c == 0 else lhs <= rhs, ("branch condition", d, c))
            y = (1-r*c)*y - r*M*(1+B)**i
            check(y > 0, ("vertex bound", d, i, c))
        return y

    for degree, radius, B, prior in [
            (3, F(32, 5), F(4, 5), 2321), (4, F(52, 5), F(5, 12), 2816),
            (5, F(72, 5), F(7, 25), 3107), (6, F(92, 5), F(1, 5), 3298),
            (20, 74, F(1, 21), 3965), (100, 393, F(1, 114), 4192)]:
        certify(degree-1, F(1)/radius, B, F(1, 2), F(1, 2))
        check(radius < degree*F(prior, 1000), ("strict comparison", degree))
    for d, B, r, thresholds in [
            (2, F(7, 10), F(35, 239), (F(5, 11), F(3, 11))),
            (3, F(3, 8), F(96, 1075), (F(13, 22), F(5, 11)))]:
        den = 2*(1+B)**d - 1
        check(B/den == r, "lens radius")
        check(certify(d, r, B, 0, 1) == (1-B)*(1+B)**d/den, "lens identity")
        lenses = (F(105,239), F(140,239)) if d == 2 else (F(288,1075), F(384,1075))
        for q, th, width in zip((3, 4), thresholds, lenses):
            check(1-F(6*q, 11*(d+1)) == th and q*r == width, "activity interval")
    print("PASS  six degree certificates and four Fisher comparisons")


def bipartite():
    left, right = F("1.13267249760"), F("1.13267249761")
    for y in (left, right):
        si, co = trig(y, 1), trig(y, 0)
        a = y*co/si
        val = (y/si) * exp(1-a)
        check(0 < a.lo < a.hi < 1, "radial access")
        check(val.hi < 2 if y == left else val.lo > 2, "critical bracket")
    # Sin(y)/y decreases on this interval.
    check((2*trig(right, 1)/right).lo > F("1.5989603"), "lower obstruction")
    check((2*trig(left, 1)/left).hi < F("1.5989604"), "upper enclosure")
    # Independent combinatorial confirmation of (9). On the left count
    # partitions into i nonempty labeled colors via inclusion-exclusion.
    def onto(n, i):
        return sum((-1)**(i-j)*comb(i, j)*j**n for j in range(i+1))

    for n in range(1, 8):
        for q in range(1, 12):
            direct = sum(comb(q, i)*onto(n, i)*(q-i)**n
                         for i in range(min(q, n)+1))
            coefficient = sum(comb(q, i)*comb(q-i, j)*onto(n, i)*onto(n, j)
                              for i in range(q+1) for j in range(q-i+1))
            check(direct == coefficient, ("two-side EGF", n, q))
    print("PASS  accessible singularity bracket and 77 exact coefficient checks")


def claw_identities():
    # Clear p=1/(h+2L). Each polynomial identity has degree <= 3
    # in each argument, so the four-point tensor grid is unisolvent.
    grid = range(1, 5)
    for h, L, k in product(grid, repeat=3):
        check((h+2*L)*L-(L+k)*(h+L-k) == L*L-k*(h-k), "clique identity")
    for h, L, a, b in product(grid, repeat=4):
        d = a+b
        t = h+2*L
        twice = (2*(t-1)*(L+a)*(L+b)-a*(2*t-b)*(L+b)-b*(2*t-a)*(L+a))
        check(twice == 2*(t-1)*L**2-2*d*L+a*b*(2*L+d-2-2*t),
              "bipartite symmetrization")
    for h, L, d in product(grid, repeat=3):
        t = h+2*L
        check(2*(t-1)*L**2-2*d*L+L**2*(2*L+d-2-2*t)
              == L*(2*L+d)*(L-2), "last factorization")
    rt = Interval(F(14142135623, 10**10), F(14142135624, 10**10))
    check(rt.lo**2 < 2 < rt.hi**2, "sqrt 2")
    check((2/(rt+2)+1/(rt+3)).hi < (1-1/(3+2*rt)).lo, "cubic inequality")
    # 2(3+2L) - (2+2L)(L+1) = 2(2-L^2).
    for L in grid:
        check(2*(3+2*L)-(2+2*L)*(L+1) == 2*(2-L**2), "degree two at h=3")
    print("PASS  polynomial identities and exceptional small-degree inequalities")


def claw_graphs():
    # All simple labeled graphs on six vertices. At h=2,3,4,5 evaluate
    # (h+2L)^n I_G(-1/(h+2L)) in the ring Z[L]/(L^2-floor(h^2/4)).
    n = 6
    edges = list(combinations(range(n), 2))
    hits = 0
    for mask in range(1 << len(edges)):
        adj = [0]*n
        for j, (a, b) in enumerate(edges):
            if mask >> j & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        independent = [True]
        coeff = [1]+[0]*n
        for subset in range(1, 1 << n):
            first = subset & -subset
            rest = subset ^ first
            ok = independent[rest] and not (adj[first.bit_length()-1] & rest)
            independent.append(ok)
            if ok:
                coeff[subset.bit_count()] += 1
        if any(independent[t] and t.bit_count() == 3 and
               any((t & v) == t for v in adj) for t in range(1 << n)):
            continue
        hits += 1
        h = max(2, max(v.bit_count() for v in adj))
        square = h*h // 4
        a, b = 1, 0
        for i in range(1, n+1):
            a, b = (h*a+2*square*b+(-1)**i*coeff[i], h*b+2*a)
        if b >= 0:
            positive = a > 0 or square*b*b > a*a
        else:
            positive = a > 0 and a*a > square*b*b
        check(positive, ("negative activity", mask, h, a, b))
    check(hits == 15_272, "labeled claw-free graph count")
    print(f"PASS  {hits} labeled claw-free graphs on six vertices")


def edge_identities():
    # Compute c(S) and Z from the defining edge-subset sums without (1).
    # All graphs on five vertices, holding edge 01 out for the update.
    # Six distinct q values suffice for degree at most five.
    n = 5
    universe = (1 << n)-1
    edges = list(combinations(range(n), 2))
    roots = (2, -3, 5, 0, 1, 7)

    def partition(vertices, selected, weights):
        z = [0]*len(roots)
        c = 0
        allowed = [(i, j, weights[k]) for k, (i, j) in enumerate(edges)
                   if selected >> k & 1 and vertices >> i & 1 and vertices >> j & 1]
        for subset in range(1 << len(allowed)):
            labels = list(range(n))
            components = vertices.bit_count()
            weight = 1
            for k, (i, j, w) in enumerate(allowed):
                if not (subset >> k & 1):
                    continue
                weight *= w
                a, b = labels[i], labels[j]
                if a != b:
                    labels = [a if v == b else v for v in labels]
                    components -= 1
            if components == 1:
                c += weight
            for j, q in enumerate(roots):
                z[j] += weight*q**components
        return c, z

    for weights in [(-1,)*len(edges), (-2, -1, 2, -3, 4, -2, 1, -1, 3, 2)]:
        for mask in range(0, 1 << len(edges), 2):
            initial = partition(universe, mask, weights)[1]
            final = partition(universe, mask | 1, weights)[1]
            original = [0]*len(roots)
            increment = [0]*len(roots)
            for s in range(1, universe+1, 2):
                c = partition(s, mask, weights)[0]
                if not c:
                    continue
                rest = partition(universe ^ s, mask, weights)[1]
                g = 0 if s & 2 else 1
                for j, (a, b) in enumerate(edges):
                    if a == 1 and mask >> j & 1 and s >> b & 1:
                        g *= 1 + weights[j]
                for j, q in enumerate(roots):
                    original[j] += q*c*rest[j]
                    increment[j] += weights[0]*g*c*rest[j]
            check(original == initial, ("component sum", mask))
            check([a+b for a, b in zip(original, increment)] == final,
                  ("edge update", mask))
    print("PASS  1024 edge updates, each as a polynomial of degree at most five")


def main():
    check(all(0 < bound <= CAP
              for key in (resource.RLIMIT_AS, resource.RLIMIT_DATA)
              for bound in resource.getrlimit(key)), "memory limits")
    constants()
    prior_criterion()
    discrete()
    bipartite()
    claw_identities()
    claw_graphs()
    edge_identities()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"{count} checks, 0 failures. Peak RSS (Linux) {rss} KiB. AS cap {CAP} bytes.")


if __name__ == "__main__":
    main()
