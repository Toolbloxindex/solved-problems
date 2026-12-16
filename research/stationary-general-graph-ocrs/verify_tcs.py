#!/usr/bin/env python3
"""Exact arithmetic certificates for the stationary matching paper. Python 3.8+, POSIX."""
import resource

# Respect any smaller inherited limits. Set both limits before other imports.
CAP = 235_000_000
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
limit = min([CAP] + [v for v in (soft, hard) if v != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

from fractions import Fraction as Q
from math import isqrt
from itertools import combinations, product

checks = 0


def check(ok, label):
    global checks
    if not ok:
        raise ArithmeticError(label)
    checks += 1


def ceilroot(q):
    """Round sqrt(q) upward at denominator 10^10, with exact comparisons."""
    scale = 10**10
    n = isqrt(q.numerator * scale**2 // q.denominator)
    u = Q(n + 1, scale)
    check(0 <= q < u*u, 'square root enclosure')
    return u


s = Q(733, 2000)
b = 1 - 2*s
t = b/s
gamma = Q(521, 500)
gmax = 1 + (gamma-1)/3
T = s*(3*s-1)/(b*b)
floor_f = Q('0.49575')
general = Q('0.526')
second = Q('0.5285')
small = Q('0.51154')


def envelope(g, F):
    # W = U - Vh, L = 1 - F(1+h), C e <= W-L, e = d^2/z.
    B = b/g
    N = 1 + 2*t*F/g
    U = (s-B*(1-F))/(B*N)
    V = (s+B*F)/(B*N)
    C = 1 + 1/N
    check(B > 0 and N >= 1 and C > 1 and 0 < F < V, 'envelope signs')
    check(B*(1-F+N*U) == s and B*N*V == s+B*F, 'capacity coefficients')
    return U, V, C


def row(g, F, h_bound, z_bound, d_bound, certify_heavy):
    U, V, C = envelope(g, F)
    H = (U-1+F)/(V-F)
    E = (U-1+F)/C
    check(0 < H < h_bound and H < 1, 'h maximum')
    check(1-F*(1+H) > z_bound > 0, 'z minimum')
    check(0 < E*U < d_bound**2, 'd maximum')
    if not certify_heavy:
        return
    # Cover the full closed h interval. All endpoints are rationals.
    slices = 128
    last = Q(0)
    margin = Q(1)
    for k in range(slices):
        lo, hi = H*k/slices, H*(k+1)/slices
        check(lo == last and lo < hi, 'cover')
        last = hi
        W = U - V*lo
        L = 1 - F*(1+hi)
        emax = (W - (1-F*(1+lo)))/C
        check(0 < emax <= W/4 and W < 1, 'monotonicity domain')
        D = ceilroot(W*emax)
        m = L + emax - D
        M = W + D
        check(0 < m <= M < 1, 'partner interval')
        X = t*m*(1 + t*(1-M)/(g*g*(1+hi)))
        check(X > Q(1, 3), 'heavy edge on slice %d' % k)
        margin = min(margin, X-Q(1, 3))
    check(last == H, 'last endpoint')
    print('Heavy-edge certificate, g = %s, %d intervals, x > 1/3 + %d/10^6'
          % (g, slices, margin*10**6 // 1))


def tilted():
    check(Q(1, 3) < s < Q(3, 8), 'target range')
    check(gamma*s < b+s/3 and 2*s/3 < b, 'weight caps')
    check(1 < gamma < Q(11, 10) and gmax == Q('1.014'), 'tilt')
    check(T*gmax*gmax < general and T < small < second, 'thresholds')
    row(gmax, general, Q('.087'), Q('.428'), Q('.128'), True)
    U, V, C = envelope(Q(1), floor_f)
    check(U < 1-floor_f, 'strict floor')
    row(Q(1), second, Q('.069'), Q('.435'), Q('.112'), True)
    row(Q(1), small, Q('.035'), Q('.46'), Q('.08'), False)
    check(envelope(Q(1), second)[0] < Q('.51'), 'single row weight')
    check(Q('.51')*floor_f + Q('.49')*second > T, 'two strong rows')
    bonus = (gamma-1)*(Q('.435')-Q('.08')*Q('.112')/Q('.46'))/Q('1.035')
    check(bonus > 0 and floor_f+bonus > T, 'opposite pair')
    check(s-Q('.3445') == Q('.022'), 'general comparison')
    check(2*(s-Q('.00047'))**2 + 2*(s-Q('.00047')) > 1, 'Gibbs gap')
    print('Tilted selectability =', s, ' T =', T)
    print('Final strict excess above T > %d/10^6' % ((floor_f+bonus-T)*10**6//1))


def local_identities():
    # After clearing denominators the degrees in z,d are <=2 and those
    # in k,n,r are <=1. The Cartesian grid proves polynomial identity.
    for z, d, k, n, r in product(range(3), range(3), range(2), range(2), range(2)):
        left, right = z+d, z-d
        weighted = left*k + right*n
        base = 2*z*(1-z) + 2*d*d
        check(left*(1-right)+right*(1-left) == base, 'partner identity')
        check(left*(1-right-r*k)+right*(1-left-r*n) == base-r*weighted,
              'internal occupancy identity')
    for z, d, Z, D in product(range(2), repeat=4):
        check((z+d)*(Z-D)+(z-d)*(Z+D) == 2*(z*Z-d*D), 'bonus identity')
    for g, F in ((gmax, general), (Q(1), floor_f), (Q(1), second), (Q(1), small)):
        U, V, C = envelope(g, F)
        N = 1+2*t*F/g
        for h, z, e in product(range(2), repeat=3):
            rhs = s*h+(b/g)*(1+z+e-(1-h)*F)+(2*b*t/g**2)*z*F
            check(rhs-s == (b/g)*(N*(z-U+V*h)+e), 'row rearrangement')


def example():
    # Exact stationarity check on K4, including every individual update.
    cycle = {(0, 1), (1, 2), (2, 3), (0, 3)}
    edges = list(combinations(range(4), 2))
    weight = {e: Q(181, 500) if e in cycle else Q(1, 10000) for e in edges}
    mass = {}
    for size in range(3):
        for M in combinations(edges, size):
            if len({v for e in M for v in e}) == 2*size:
                a = gamma if size == 2 and all(e in cycle for e in M) else Q(1)
                for e in M:
                    a *= weight[e]
                mass[frozenset(M)] = a
    Z = sum(mass.values())
    mu = {M: a/Z for M, a in mass.items()}
    x = {e: sum(v for M, v in mu.items() if e in M)/s for e in edges}
    check(len(mu) == 10 and sum(mu.values()) == 1, 'sample space')
    check({e for e in edges if x[e] > Q(1, 3)} == cycle, 'marks')
    for i in range(4):
        check(sum(x[e] for e in edges if i in e) == Q(997195706000, 997354876249),
              'incident sum')
    for e in edges:
        after = {M: Q(0) for M in mu}
        for M, a in mu.items():
            B = M - {e}
            C = B | {e}
            coin = mu.get(C, 0)/(x[e]*(mu[B]+mu.get(C, 0)))
            check(0 <= coin <= 1, 'legal acceptance coin')
            after[B] += a*(1-x[e]*coin)
            if C in mu:
                after[C] += a*x[e]*coin
        check(after == mu, 'stationary coordinate update')
        check(sum(v for M, v in after.items() if e in M) == s*x[e], 'selection')


def six_vertex_dual():
    # Coordinates are (#triangle, #spokes, #hub). Upper-bound LP at the limit.
    # Check each actual matching in the support graph, without symmetry assumptions.
    edges = [(i, j, 0) for i, j in combinations(range(3), 2)]
    edges += [(i, j, 1) for i in range(3) for j in (3, 4)]
    edges += [(i, 5, 2) for i in (3, 4)]
    odds = (Q(1, 2), Q(1, 5), Q(1))
    # (base orbit, inserted type, multiplier)
    cuts = [((0, 0, 1), 1, 365), ((0, 1, 0), 1, 215),
            ((1, 0, 1), 1, 415), ((1, 1, 0), 2, 86)]
    orbits = set()
    count = 0
    for size in range(4):
        for matching in combinations(edges, size):
            used = {u for i, j, _ in matching for u in (i, j)}
            if len(used) != 2*size:
                continue
            count += 1
            r = tuple(sum(e[2] == k for e in matching) for k in range(3))
            orbits.add(r)
            triangle, spokes, hub = r
            lhs = 86*(spokes-hub)
            for base, kind, mult in cuts:
                plus = tuple(base[i]+(i == kind) for i in range(3))
                if r == plus:
                    lhs += mult*r[kind]
                if r == base:
                    add = sum(k == kind and i not in used and j not in used
                              for i, j, k in edges)
                    lhs -= mult*odds[kind]*add
            lhs += 602*(3*hub-int(3 in used and 4 in used))
            lhs += 204*(3*hub-Q(hub*(2*triangle+spokes), 3))
            check(lhs >= 2113*hub, 'six-vertex dual coefficient')
    check(len(orbits) == 9 and 602+204 == 806, 'LP orbits and RHS')
    check(Q(806, 2113)**2-3*Q(806, 2113)+1 > 0, 'strict benchmark separation')
    print('Six-vertex dual, %d matchings in 9 orbits, bound 806/2113' % count)


# Arithmetic in Q[sqrt(n)]. Coefficients and signs are exact.
class Quad:
    def __init__(self, n, a, b=0):
        self.n, self.a, self.b = n, Q(a), Q(b)

    def lift(self, v):
        if isinstance(v, Quad):
            if self.n != v.n:
                raise ValueError('incompatible fields')
            return v
        return Quad(self.n, v)

    def __add__(self, v):
        v = self.lift(v)
        return Quad(self.n, self.a+v.a, self.b+v.b)

    __radd__ = __add__

    def __neg__(self):
        return Quad(self.n, -self.a, -self.b)

    def __sub__(self, v):
        return self + (-self.lift(v))

    def __rsub__(self, v):
        return self.lift(v) - self

    def __mul__(self, v):
        v = self.lift(v)
        return Quad(self.n, self.a*v.a+self.n*self.b*v.b, self.a*v.b+self.b*v.a)

    __rmul__ = __mul__

    def __truediv__(self, v):
        v = self.lift(v)
        d = v.a*v.a-self.n*v.b*v.b
        return self * Quad(self.n, v.a/d, -v.b/d)

    def __rtruediv__(self, v):
        return self.lift(v)/self

    def sign(self):
        a, b = self.a, self.b
        if b == 0:
            return (a > 0)-(a < 0)
        if b < 0:
            return -(-self).sign()
        if a >= 0:
            return 1
        return 1 if self.n*b*b > a*a else -1

    def __eq__(self, v):
        return (self-self.lift(v)).sign() == 0

    def __lt__(self, v):
        return (self-self.lift(v)).sign() < 0

    def __gt__(self, v):
        return (self-self.lift(v)).sign() > 0


def ordinary():
    c = (Quad(3, 0, 1)-1)/2
    B = 1-2*c
    check(c > Q('.36602540') and c < Q('.36602541'), 'ordinary constant')
    check(B == 2*c*c and B*B/(2*c) == 3*c-1, 'crossing identities')
    check(B + B*B/(2*c) == c and c+B/2 == Q(1, 2), 'capacity identity')
    check(B+B*B/c < 1, 'h coefficient')
    Z = 1+4*c+2*c*c
    check(1/Z == c and (c+c*c)/Z == c/2, 'four-cycle equality')
    check(2*c*c+2*c-1 == 0 and s > c, 'sharp root')
    print('Ordinary Gibbs threshold lies in (0.36602540, 0.36602541)')


def stationary_limit():
    r = (Quad(5, 0, 1)-1)/2
    alpha = 1-r
    check(r*r == alpha and alpha == (1-alpha)*(1-alpha), 'two tail thresholds')
    check(r > Q('.618') and r < Q('.619'), 'r enclosure')
    a = r/(2+r)
    lam = (3*a-a*a)/2
    D = (1-a)*(1-a)*(2-a-a*(1-a))/(2*(3-2*a))
    check(a > 0 and a < Q(1, 3) and D > 0, 'dual domain')
    check(lam > 0 and lam < 1 and 3+D-lam > 0, 'limit signs')
    # Insertion constraints for the five possible spoke/hub count pairs.
    # Check identities at two R endpoints, which suffices for affine expressions.
    for R in (Q(0), Q(1)):
        for S in range(3):
            for P in range(min(1, 2-S)+1):
                X, Y = int(S == P == 1), int(S == 2)
                check(X+Y == int(S+P == 2), 'both centers')
                check((2+R)*X-R*P == 2*X-R*int(P == 1 and S == 0), 'SP')
                check((4+2*R)*Y-R*(S-X) == 4*Y-R*int(P == 0 and S == 1), 'SS')
                check((2+R)*S-R*(2-P) == 2*S-R*(2-P-S), 'all spokes')
                check(S+3*P-X-2 == P-(2-P-S)*(1-P), 'all hub edges')
    # After clearing 3-2y, the dual identities have degree at most two.
    # Check three distinct points. Numerators of the multipliers are affine.
    for y in (a, Quad(5, Q(1, 3)), Quad(5, Q(3, 8))):
        k = 1-(y+a)/2
        w2 = (k-y/2)/(3-2*y)
        w1 = Q(1, 2)-w2
        check(w1 > 0 and w2 > 0 and y*w1+(3-y)*w2 == k, 'dual mixing')
        check(2*y*w1+2*w2 == (2-y-a*(1-y))/(3-2*y), 'support value')
        check(1-a > 0 and 2-y-a*(1-y) > 0, "positive decreasing numerator")
    upper = (1+D*(1-r))/(3+D-lam)
    check(upper > Q('.37451430') and upper < Q('.37451431'), 'limit upper bound')
    check(upper == (9069-2605*Quad(5, 0, 1))/8662, 'closed form')
    check(s < upper and upper < Q(806, 2113) and upper < alpha, 'order')
    L = alpha/(1-2*alpha)
    check(L*(1+L) < 5 and 3*(1+2*r) > 5, 'vanishing constants')
    print('Stationary upper bound lies in (0.37451430, 0.37451431)')


def efficiency():
    # Ratios y range from 1/(1+1/N)^(2N) to 1.
    check(s/gamma > Q(1, 4), 'optimizer in box')
    check(1/(2+gamma-1) > Q(1, 3), 'recursive free probability')
    # (W+3d)/(1+W/3) <= 9/10 for 0<=W<=1, d<=gamma-1.
    for W in (Q(0), Q(1)):
        check(W+3*(gamma-1) < Q(9, 10)*(1+W/3), 'expected children')
    check(5*gamma < 8 and 2*gamma/s < 6 and gamma*(6+6*gamma) < 14, 'rounding loss')


if __name__ == '__main__':
    check(resource.getrlimit(resource.RLIMIT_AS)[1] <= CAP, 'address space')
    ordinary()
    local_identities()
    tilted()
    example()
    six_vertex_dual()
    stationary_limit()
    efficiency()
    print('PASS: %d exact checks, 0 failures. RLIMIT_AS = %d bytes.' % (checks, limit))
