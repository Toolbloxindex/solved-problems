"""Exact certificate for the inequalities in PROOF.md. No data files."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, lcm


def need(test, message):
    if not test:
        raise ArithmeticError(message)


def inv(x):
    return F(x) ** (-1)


class Poly:
    """Ascending rational coefficients."""
    def __init__(self, a):
        if isinstance(a, Poly):
            self.c = a.c
            return
        if not isinstance(a, list):
            a = [a]
        while len(a) > 1 and not a[-1]:
            a.pop()
        self.c = tuple(map(F, a))

    def __add__(self, other):
        a, b = self.c, Poly(other).c
        c = [F(0)] * max(len(a), len(b))
        for t in (a, b):
            for i, v in enumerate(t):
                c[i] += v
        return Poly(c)

    __radd__ = __add__

    def __neg__(self):
        return Poly([-x for x in self.c])

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return Poly(other) - self

    def __mul__(self, other):
        a, b = self.c, Poly(other).c
        c = [F(0)] * (len(a) + len(b) - 1)
        for i, v in enumerate(a):
            if v:
                for j, w in enumerate(b):
                    if w:
                        c[i + j] += v*w
        return Poly(c)

    __rmul__ = __mul__

    def __call__(self, x):
        y = F(0)
        for v in reversed(self.c):
            y = y*x + v
        return y


X = Poly([0, 1])


def tay(z, n):
    # Taylor polynomial of exp(-z). Even n gives an upper bound.
    p = F(1)
    for k in range(n, 0, -1):
        p = 1 - z*p*F(1, k)
    return p


def bernstein(p, left, right):
    # Common positive scaling by denominator, endpoint denominator^n, n!
    n = len(p.c) - 1
    den = lcm(*(c.denominator for c in p.c))
    a = [int(c*den) for c in p.c]
    b = lcm(left.denominator, right.denominator)
    u, w = int(left*b), int((right-left)*b)
    need(w > 0, "empty interval")
    t = [sum(a[i]*comb(i, j)*u**(i-j)*b**(n-i)
             for i in range(j, n+1))*w**j*factorial(j)*factorial(n-j)
         for j in range(n+1)]
    return [sum(t[j]*comb(i, j) for j in range(i+1)) for i in range(n+1)]


def certify(p, left, right, strict=True):
    def split(c, depth):
        if min(c) >= int(strict):
            return 1
        need(depth > 0 and min(c[0], c[-1]) >= int(strict),
             "Bernstein check failed on " + str((left, right, depth)))
        a, b = [], []
        while c:
            a.append(c[0] << (len(c)-1))
            b.append(c[-1] << (len(c)-1))
            c = [x+y for x, y in zip(c, c[1:])]
        return split(a, depth-1) + split(b[::-1], depth-1)
    row = bernstein(p, left, right)
    # Independent Horner check of endpoints and midpoint, including scaling.
    n = len(row)-1
    scale = (factorial(n)*lcm(*(v.denominator for v in p.c)) *
             lcm(left.denominator, right.denominator)**n)
    need(row[0] == scale*p(left) and row[-1] == scale*p(right),
         "endpoint transformation")
    need(sum(comb(n, i)*v for i, v in enumerate(row)) ==
         2**n*scale*p((left+right)*F(1, 2)), "midpoint transformation")
    return split(row, 24)


def iid():
    a, d = F(464, 1000), F(1464, 1000)
    h, y = F(695, 10000), F(502, 1000)
    u, k, ell = F(1853, 1000), F(2169, 1000), F(534, 100)
    b = (h*(k-1)+y*(k-u))*inv(ell-k)
    rates = (F(1), u, k, ell)
    weights = (1-h, -y, h+y+b, -b)
    need(1 < u < k < ell and inv(d) == F(125, 183), "rates and ratio")
    need(F(1, 2) < tay(a, 9) < tay(a, 10) < F(3, 4), "target interval")
    need(F(1, 2)*a*inv(1+a) > F(1, 10) and
         F(1, 4)-F(1, 10**10) > F(1, 5), "cutoff stability")
    need(10*F(1, 10**10) < F(1, 10**8), "weight loss")
    need(sum(weights) == 1 and sum(t*w for t, w in zip(rates, weights)) == 1,
         "two moments")
    need(sum(map(abs, weights)) < 3 and b > 0, "coefficients")
    for v in [F(0)] + [inv(t) for t in rates]:
        val = sum(w*min(1, v*t) for t, w in zip(rates, weights))
        need(v <= val <= d*v, "hinge test")
    # For x >= 10 only the positive coefficients can raise the sum.
    need(10*a > 1+a, "tail monotonicity")
    tail = sum(w*(10*t-1)*inv(tay(-10*a*t, 12))
               for t, w in zip(rates, weights) if w > 0)
    need(1+tail < d, "tail bound")
    leaves = cases = 0
    for m in range(5):
        left = inv(rates[m]) if m < 4 else F(0)
        right = inv(rates[m-1]) if m else F(10)
        base = [t*X if i < m else Poly(1) for i, t in enumerate(rates)]
        target = d*base[0]
        slack = target - sum(w*q for w, q in zip(weights, base))
        extra = []
        for i, (t, w) in enumerate(zip(rates, weights)):
            even = (w < 0) == (i < m)
            order = (96 if m == 0 else 24) - int(not even)
            z = a*t
            poly = Poly([(-z)**j * F(1, factorial(j)) for j in range(order+1)])
            extra.append(w*(1+(t*X-1)*poly-base[i]))
        for low in range(m+1):
            for high in range(m, 5):
                p = slack - sum(extra[low:high])
                leaves += certify(p, left, right, False)
                cases += 1
    need(cases == 35, "case coverage")
    need(inv(d)-F(1, 10**8) > F(68306, 100000), "iid budget")
    eta = F(4776, 10000)
    need(eta*eta < tay(1+eta, 15) and inv(1+eta) < F(6768, 10000),
         "old constant")
    print("IID 35 cases,", leaves, "Bernstein leaves, tail and hinges OK")


def general():
    theta, a0 = F(3687, 10000), F(632508, 10**6)
    s, end = F(2426, 1000), F(107, 100)
    delta = F(43, 1000)
    time = 1-delta
    left, right = inv(end), F(1)
    aend = a0-theta*(end-1)
    need(F(3, 5) < aend < a0 < F(2, 3) and s > 2, "range")
    need(1-tay(left, 18) > aend, "endpoint continuation")
    # X is reciprocal scale, U = X*a, den = U*(U+s*X).
    U = (a0+theta)*X-theta
    den = U*(U+s*X)
    E = tay(s, 24)
    num = X*X*(s*(X-U)+theta)-X*U*U*E-theta*(U+s*X)
    h = num-F(2, 10**5)*den
    leaves = certify(h, left, right) + certify(den-num, left, right)
    L = time*X
    Alo, Ahi = tay(L, 17), tay(L, 18)
    Bhi = tay(L+delta*X*(1+L), 18)
    leaves += certify(Alo-Bhi, left, right)
    p = (X-U-X*Ahi)*(1+L)*den + X*(den+L*h)*(Alo-Bhi)
    leaves += certify(p, left, right)
    # Error allowances for the finite input algorithm.
    eps = F(1, 10**9)
    need(end*F(5, 3) < 2 and F(2, 3)*end < 1, "potential ceiling")
    need((7*end+1)*eps*2 < F(1, 10**6) and
         2*eps*inv(1-eps) < 3*eps < F(1, 10**6), "local accuracy")
    need(4*(F(2, 4)+1+F(4, 100))+F(1, 4) < 10, "offer rounding")
    need(F(3, 10000)+F(10, 100) < 2, "clock and offer budgets")
    need(F(3, 5)*(F(9, 10**6)-F(1, 10**6)) > 2*end*eps, "prices")
    need(a0-4*F(1, 10**7) > F(632507, 10**6), "finite margin")
    gain = F(632507, 10**6)-1+tay(F(1), 17)
    need(gain > F(3864, 10**7) and gain > 338*F(114, 10**8), "improvement")
    print("General", leaves, "Bernstein leaves, endpoint and margins OK")


def exchange_test():
    # Cycle matroid of the complete graph on four vertices.
    edges = list(combinations(range(4), 2))
    ranks = {}
    for mask in range(1 << len(edges)):
        comp = list(range(4))
        for i, (u, v) in enumerate(edges):
            if mask & (1 << i):
                old, new = comp[u], comp[v]
                comp = [new if x == old else x for x in comp]
        ranks[mask] = 4-len(set(comp))
    bases = [s for s in ranks if s.bit_count() == ranks[s] == 3]
    need(len(bases) == 16, "tree count")
    bits = [1 << i for i in range(len(edges))]
    for source in bases:
        for target in bases:
            work = source
            match = {b: b for b in bits if b & source & target}
            while work != target:
                i = min(b for b in bits if b & work & ~target)
                choices = [b for b in bits if b & target & ~work and
                           (target ^ b ^ i) in bases and
                           (work ^ i ^ b) in bases]
                need(choices, "missing exchange")
                match[i] = min(choices)
                work ^= i ^ match[i]
            need(set(match) == {b for b in bits if b & source} and
                 set(match.values()) == {b for b in bits if b & target},
                 "exchange bijection")
            for i, b in match.items():
                after = target ^ b ^ i
                need(after in bases and (after & source & target) ==
                     (source & target) and (after & i), "replay")
        for t in ranks:
            if ranks[source & t] != ranks[t]:
                continue
            for subset in ranks:
                closed = sum(i for i in bits if ranks[subset | i] == ranks[subset])
                need(ranks[subset] >= ranks[subset & t] +
                     (source & ~t & closed).bit_count(), "layer deficit")
    print("K4 all 256 ordered basis pairs and layer deficits OK")


if __name__ == "__main__":
    iid()
    general()
    exchange_test()
    print("PASS")
