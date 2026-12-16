#!/usr/bin/env python3
"""Exact certificates for RANDOMIZED_MAKESPAN_RESULTS.md. Linux, Python 3.10+."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from math import factorial, lcm
from itertools import combinations_with_replacement
from bisect import insort

checks = 0


def require(test, *info):
    global checks
    checks += 1
    if not test:
        raise ArithmeticError(*info)


# Upper bound parameters. Capitals K,L are upper endpoints of rank fractions.
T, W = F(913, 1000), F(11, 20)
C1, X = F(361, 200), F(9533, 10000)
K, L = F(3, 10), F(39, 100)
TA, TB = F(53, 50), F(453, 500)
A, B = 1 - 1/(2*TA), 1 - 1/(2*TB)
EPS = F(1, 10**4)
C = (1 + T - W*C1)/(1-W)
D = (1 + T - W*(1+X))/(1-W)
XMIN = 1 - (1-T)/W
CUT = F(911, 1000)
GAMMA = F(44, 25)
RESERVE = F(195, 1000)
HALF = F(1, 2)
ZERO = F(0)
UNIT = F(1)
SCALE = 10**13


def down(z):
    return F((z*SCALE).__floor__(), SCALE)


def positive(z):
    return max(ZERO, z)


def exp_lower(t):
    require(0 <= t <= 1, 'exp domain', t)
    # Horner form of degree ten, rounding the argument down first.
    t = down(t)
    v = UNIT
    for i in range(10, 0, -1):
        v = 1 + t*v/i
    return down(v)


def linear_flow(v, n, z, c):
    require(v*c >= z, 'growth', v, n, z, c)
    return down(v + (v-z/c)*(exp_lower(c*n)-1))


def flow(v, n, z, e, cap):
    """Lower bound on the solution at n of u' = max(Du,min(eu,cap)) - z."""
    require(0 <= n <= L and e >= D and D*v > z and cap > z,
            'flow domain', v, n, z, e, cap)
    if n == 0:
        return v
    if e*v < cap:
        # Upper bound on time until e*u = cap via the atanh series.
        a = (cap-e*v)/(cap+e*v-2*z)
        require(0 < a < 1, 'log domain')
        a = -down(-a)
        a2 = a*a
        s = 1/(11*(1-a2))
        for i in (9, 7, 5, 3, 1):
            s = F(1, i) + a2*s
        until = -down(-2*a*s/e)
        if until >= n:
            return min(cap/e, linear_flow(v, n, z, e))
        n -= until
        v = cap/e
    if D*v < cap:
        until = (cap/D-v)/(cap-z)
        if until >= n:
            return down(v + n*(cap-z))
        n -= until
        v = cap/D
    return linear_flow(v, n, z, D)


def rate(x):
    return min(C, F(1985, 1000) + F(83, 100)*(x-F(842, 1000)))


def y_of(x):
    return (T-W*x)/(1-W)


def a_start(x0, x1, t):
    """Lower bounds for A at the two endpoints of the convexity test."""
    require(0 < t < x0)
    k = K-EPS
    r = k*min(1, x1*(1-A)/(x1-t))
    s = max((1-K)*x0+K*t, x0*(1-K*(1-A)))
    slope = (x0-t)*(1+(1-2*K)/(K*A))
    return (s+slope*(r-EPS) > 1 and
            linear_flow(s-slope*EPS, r, x1, C1) > 1)


def parameters():
    require(C == F(409, 200) and D == F(167737, 90000), C, D)
    require(1 < D < C and XMIN < CUT < X < 1)
    require(0 < K < L < HALF and RESERVE < 1-2*L)
    require(C1 > F(3, 2) and D > F(3, 2) and W/K > 1+T-W)
    require(W*C1 + (1-W)*C == 1+T and W*(1+X)+(1-W)*D == 1+T)
    require((C1*(1-K*(1-A))-1)*CUT > HALF)
    require(HALF*(1+(1-2*K)/(K*A)) >= GAMMA)
    require(HALF*(1+(1-2*L)/(L*B)) >= F(112, 100))
    require(a_start(X, X, X-HALF), 'A terminal test')
    # For 0 <= t <= L, exp(C*t) <= 1+C*t+3*t^2.
    b = sum((C**i*L**(i-2)/factorial(i) for i in range(2, 11)), ZERO)
    b += C**11*L**9/factorial(11)/(1-C*L/12)
    require(C*L < 1 and b < 3)
    # B start with the extra omitted ranks. Divide the linear and
    # quadratic coefficients by y, and use j/y >= 1/(2*TB).
    q = 1-(L-EPS)/(2*TB)
    require((1+(1-2*L-RESERVE)/(L*B))/(2*TB) > C*q-1)
    require((RESERVE/L)/(2*TB*L*B) > 3*(q-1/C))
    require(1+T < F(1915, 1000) < F(1916, 1000))


# x and remaining-rank intervals are closed. Subdivision proves the continuum.
leaves = [0, 0, 0]


def joint(data, a, b, depth):
    y, e, cap, p, q, r, rr, s = data
    # [a,b] contains the B fraction still to cross at the joint time.
    v = flow(q, positive(p-b-EPS), y, e, cap)
    d = RESERVE-EPS
    h = min(F(1, 10), positive(rr-a))
    gain = (d-h)/(b+d)
    start = v+gain*positive(s-v)
    credit = min(HALF, gain*GAMMA)*min(F(1, 10)-EPS,
                   positive(r-b-positive(v-s)/GAMMA))
    if flow(start, a, y, e, cap) + credit > 1:
        leaves[2] += 1
        return True
    if depth <= 0:
        return False
    mid = (a+b)/2
    return joint(data, mid, b, depth-1) and joint(data, a, mid, depth-1)


def cell(lo, hi, depth):
    y, yl = y_of(lo), y_of(hi)
    e = rate(lo)
    cap = D*(1-K)*lo/(1-K*X)
    p = (L-EPS)*min(UNIT, yl/TB)
    q = yl*(1-L/(2*TB))
    theta = (1-e*(1-(K-EPS)*X)/D)/(K-EPS)
    if not a_start(lo, hi, theta*q):
        return False
    if not (cap > HALF+(1-L*yl)/(1-L) and (e*(1-L*(1-B))-1)*yl > HALF):
        return False
    if flow(q, p-EPS, y, e, cap) > 1:
        leaves[0] += 1
        return True
    if lo < CUT:
        return False
    r = (K-EPS)*lo/TA
    rr = K*hi/TA
    s = lo*(1-K/(2*TA))-GAMMA*EPS
    # B cannot have so few machines left when its critical suffix begins.
    g = F(112, 100)
    if not (p > rr+EPS and q+g*(p-EPS) > 1 and
            linear_flow(q+g*(p-rr-EPS), rr, y, D) > 1):
        return False
    data = (y, e, cap, p, q, r, rr, s)
    if not joint(data, ZERO, L, min(13, depth+2)):
        return False
    leaves[1] += 1
    return True


def cover(lo, hi, depth=0):
    if cell(lo, hi, depth):
        return
    require(depth < 14, 'unresolved x interval', lo, hi)
    mid = (lo+hi)/2
    cover(lo, mid, depth+1)
    cover(mid, hi, depth+1)


# Lin's construction with adjusted fractions.
U, V = F(38228, 10**6), F(60663, 10**6)
LOWER = F(158337666416, 10**11)
M0 = 10000


def eneg(t):
    require(0 <= t <= 1)
    upper = sum(((-t)**i/factorial(i) for i in range(19)), ZERO)
    return upper - t**19/factorial(19), upper


def lin_interval(u, v):
    a0, a1 = eneg(HALF-v)
    p0, p1 = eneg(1-v-u)
    q0, q1 = 1-u*a1-(1-v)*p1, 1-u*a0-(1-v)*p0
    z = u/(1-u)
    require(0 < z < 1 and q0 > 0 and 4*q0 < 3)
    h0 = 2*sum((z**i/i for i in range(1, 18, 2)), ZERO)
    h1 = h0 + 2*z**19/(19*(1-z*z))
    return (1+4*h1)/(q1+3*h1), (1+4*h0)/(q0+3*h0)


def lower_certificate():
    lo, hi = lin_interval(U, V)
    oldlo, oldhi = lin_interval(F(19, 500), F(3, 50))
    require(LOWER < lo <= hi < LOWER+F(1, 10**11))
    require(F(15833765815, 10**10) < oldlo <= oldhi < F(15833765816, 10**10))
    require(oldhi + F(82, 10**9) < LOWER)
    e0, e1 = eneg(UNIT)
    require(1/(1-e1) + F(1, 715) < oldlo)
    # Finite rounding in the box a=h/m, u=K/m, v=D/m.
    a, u, v = HALF-EPS/2, U-EPS, V-EPS
    require(0 < u <= U < v <= V < a and a+V < 1)
    aa, ab = eneg(1-a-v)[0], eneg(HALF-V)[1]
    pa, pb = eneg(1-u-v)[0], eneg(1-U-V)[1]
    g = 3*LOWER-4
    require(0 < g < F(76, 100))
    require(LOWER*(aa+(1-V)*pa)-g/(a-U) > -F(1, 100))
    require(LOWER*(ab+(1-v)*pb)-g/(HALF-u) < F(1, 100))
    require(LOWER*(u*aa-V*pb) > -F(1, 100))
    require(LOWER*(U*ab-v*pa) < F(1, 100))
    require(LOWER*U*ab+g*U/(a*(a-U)) < F(1, 5))
    require(U/(a*(a-U)) < F(18, 100))
    mass = U*ab+(1-v)*pb
    require(mass < F(41, 100) and 1-mass+6*u > F(4, 5))
    require(F(M0, 2*(M0-1)) < F(51, 100))
    loss = F(12, 100)+LOWER*F(51, 100)*mass+g*F(18, 100)
    require(loss < F(4, 5))


def prefix_test(m):
    """Integer job sizes in units of 1/N. Check all stops and both suffixes."""
    h, k, d = m//2, (m*U).__floor__(), (m*V).__floor__()
    require(1 <= k <= d <= h and k < h)
    q = F(m-1, m)
    N = m**m * lcm(*range(1, h+1))

    def scale(p):
        z = N*p
        require(z.denominator == 1 and z > 0)
        return z.numerator

    big = q**(m-h-d)
    a = (1-F(d, m))*big
    b = a*q**h
    sand = m*scale(b)
    jobs = [scale(a*q**(h-i) if i <= h else big if i <= h+d else q**(m-i))
            for i in range(1, m+1)]
    require(jobs == sorted(jobs) and sand+sum(jobs) == m*N)
    # Distribute the unit jobs in round robin, in compressed form.
    low, r = divmod(sand, m)
    base = [low]*(m-r)+[low+1]*r
    stops = []
    cost = opt = 0
    for i, p in enumerate(jobs, 1):
        # Each of the i jobs gets its own machine, then fill unit jobs.
        free = [p-v for v in jobs[:i]]+[p]*(m-i)
        require(min(free) >= 0 and sum(free) >= sand)
        insort(base, base.pop(0)+p)
        stops.append(base[-1])
        if k < i <= h or i > h+k:
            cost += base[-1]
            opt += p
    require(all(v <= z for v, z in zip(base, stops)) and sum(base) == m*N)

    def pack(slots):
        require(len(slots) == m and min(slots) >= 0)
        for p in reversed(jobs):
            j = slots.index(max(slots))
            slots[j] -= p
            require(slots[j] >= 0)
        require(sum(slots) >= sand)

    num = m*N
    for r in range(1, k+1):
        n = m-h+r
        p = scale(F(m, h-r))
        pack([0]*n+[p]*(m-n))
        pack([0]*h+[0]*(n//2)+([p] if n%2 else [])+[2*p]*(m-h-(n+1)//2))
        rhs = 4*p+base[r-1]+base[h+r-1]
        # Three choices online, including a deliberate collision.
        for mode in range(3):
            loads = base.copy()
            for j in range(n):
                if mode == 0:
                    insort(loads, loads.pop(0)+p)
                elif mode == 1:
                    loads[j//2] += p
                else:
                    loads[(3*j+1) % m] += p
            loads.sort()
            first = loads[-1]
            for j in range(h):
                insort(loads, loads.pop(0)+2*p)
            require(first+loads[-1] >= rhs)
            if mode == 0:
                cost += first+loads[-1]
        opt += 3*p
        num += 4*p
    H = sum((F(1, h-r) for r in range(1, k+1)), ZERO)
    Q = 1-F(k, m)*big-(1-F(d, m))*q**(m-d-k)
    require(cost >= num and F(num, opt) == (1+4*H)/(Q+3*H))
    return m+2*k


def potential_tests():
    # Exhaust all rank movements in small sorted integer load vectors.
    for m in (5, 6, 7):
        for k in range(1, (m-1)//2+1):
            for state in combinations_with_replacement(range(5), m):
                z = state[k]
                for n in range(1, m-k+1):
                    before = sum(state)-sum(state[k:k+n])+n*z
                    for j in (0, k):
                        for p in (1, 3, 6):
                            s = list(state)
                            insort(s, s.pop(j)+p)
                            after = sum(s)-sum(s[k:k+n-1])+(n-1)*z
                            require(after-before >= p+state[k]-z)
                            same = sum(s)-sum(s[k:k+n])+n*z
                            require(same >= before)


class Schedule:
    def __init__(self, m, fraction, alpha):
        self.m = m
        self.k = (m*fraction).__floor__()
        self.alpha = alpha
        self.loads = [0]*m
        self.bottom = self.ranked = self.blocked = 0

    def assign(self, job, cap):
        k, a, s = self.k, self.alpha, self.loads
        critical = self.bottom*a.denominator > k*a.numerator*s[2*k]
        if critical and s[k]+job <= cap:
            insort(s, s.pop(k)+job)
            self.ranked += 1
        else:
            self.blocked += int(critical)
            p = s.pop(0)
            self.bottom += min(p+job, s[k-1])-p
            insort(s, p+job)


def online_tests():
    counts = [0]*4
    for m in (M0, M0+3):
        for batches in ([(m*3, 1), (m//2, 5), (m//2, 8), (1, 14)],
                        [(m-1, 3), (m//3, 2), (m//3, 5), (1, 6)],
                        [(m, 1), (m, 2), (m, 4), (m, 8), (1, 16)]):
            a, b = Schedule(m, K, A), Schedule(m, L, B)
            volume = maxp = 0
            for n, p in batches:
                for _ in range(n):
                    volume += p
                    maxp = max(maxp, p)
                    v = F(volume, m)
                    a.assign(p, C1*v)
                    cap = min(C*v, max(D*v, D*(volume-a.bottom)/(m-a.k*X)))
                    b.assign(p, cap)
                for sch in (a, b):
                    require(sum(sch.loads) == volume and sch.loads == sorted(sch.loads))
                    require(sch.bottom == sum(sch.loads[:sch.k]))
                # On these test inputs even the volume and largest job suffice.
                require(W*a.loads[-1]+(1-W)*b.loads[-1] <= (1+T)*max(v, maxp))
            for j, n in enumerate((a.ranked, b.ranked, a.blocked, b.blocked)):
                counts[j] += n
    require(min(counts) > 0, 'coverage', counts)


def main():
    require(M0*EPS == 1 and M0*K >= 1 and M0*L >= 1)
    require(resource.getrlimit(resource.RLIMIT_AS) == (235_000_000, 235_000_000))
    parameters()
    cover(XMIN, CUT)
    cover(CUT, X)
    print('Upper bound R_m <=', 1+T, 'for m >=', M0)
    print('Accepted direct and joint x intervals, successful joint boxes:', *leaves)
    lower_certificate()
    print('Lower bound R_m >=', LOWER, '- 1/m for m >=', M0)
    print('Certified liminf >=', LOWER, 'and limsup <=', 1+T)
    print('Offline schedules tested:', sum(prefix_test(m) for m in (53, 128, 255, 256)))
    potential_tests()
    online_tests()
    print('Checks:', checks, ' failures: 0')
    print('Peak RSS (KiB):', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == '__main__':
    main()
