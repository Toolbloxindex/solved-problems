#!/usr/bin/env python3
"""Finite certificates and exact spectral tests for the square-energy paper.

Run with Python 3 on Linux. No downloads, external packages or floating point.
A positive-probability certificate is checked without generating the large graph.
"""
import resource

_CAP = 232_000_000
_soft, _hard = resource.getrlimit(resource.RLIMIT_AS)
_limit = min([_CAP] + [v for v in (_soft, _hard) if v != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (_limit, _limit))

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, isqrt

count = 0


def check(ok, label):
    global count
    count += 1
    if not ok:
        raise ArithmeticError(label)


def prime(q):
    return q >= 2 and all(q % j for j in range(2, isqrt(q) + 1))


# Bias 0 rounds down and UNIT-1 rounds up. The mantissa can have any
# number of integer bits. The number of fractional bits stays fixed.
UNIT = 1 << 128


def power(x, exponent, bias):
    y = UNIT
    while exponent:
        if exponent & 1:
            y = (y * x + bias) // UNIT
        exponent >>= 1
        if exponent:
            x = (x * x + bias) // UNIT
    return y


def certificate():
    q, t, j, w = 569, 8600, 3750, 12_150_000
    n, h = q**4, q**3
    d = (q - 1) * (q*q + 1)
    k = 1 + 4*d
    check(prime(q) and n == 104_821_185_121 and k == 735_587_265, "parameters")
    check(1 < j < t < h < n and (q-1) >= 1, "container parameters")
    check((n-h) == (q-1)*h, "binomial lift")
    # Tangent lower bound for i(i-1)/2 at the two integers j and j+1.
    e = j*(j+1)//2
    for i in range(t+1):
        gap = i*(i-1)//2 - j*i + e
        check(gap >= 0 and 2*gap == (i-j)*(i-j-1), "tangent identity")
    def first_moment(size, up):
        bias = UNIT-1 if up else 0
        a = power((q*UNIT + (q-2 if up else 0))//(q-1), e, bias)
        b = power(((q-1)*UNIT + (q-1 if up else 0))//q, j, bias)
        c = power(UNIT + (q-1)*b, size, bias)
        # F_size^4 / binom(n,size)^3, with outward rounding.
        return (h**size*a*c)**4, (factorial(size)*UNIT**2)**4 * comb(n, size)**3

    for size, exponent in ((t, -36), (8550, 110)):
        lo, denominator = first_moment(size, False)
        hi, _ = first_moment(size, True)
        unit = F(10)**exponent
        check(unit*denominator < lo <= hi < 10*unit*denominator,
              "outward first moment bracket")
        if size == t:
            check(10**30*hi < denominator, "independent set first moment")
        else:
            check(lo > denominator, "smaller threshold fails (13)")
        print("t =", size, "first moment bound in (10^%d, 10^%d)" %
              (exponent, exponent+1))
    p, z = F(d, n-1), F(q-7, q)
    bias = 4*z*F(q-1, q*q)
    probs = [comb(4,i)*p**i*(1-p)**(4-i) for i in range(5)]
    check(sum(probs) == 1 and sum(i*v for i,v in enumerate(probs)) == 4*p,
          "edge multiplicity distribution")
    error = sum(v*(bias + int(i>0) - z*i)**2 for i,v in enumerate(probs))
    mean = n*(1 + 4*z*(q-1) + bias)**2 + n*(n-1)*error
    check(1_271_413_240_470_914_000 < mean < 1_271_413_240_470_915_000,
          "mean residual")
    check(F(1000,1001) + F(1,10**30) < 1, "joint success")
    # The planted clique is disjoint from the complement of the union.
    cap = (F(1001,1000)*mean + 2*n*t + t) / w**2
    check(cap < 8634, "residual incl. planted clique")
    check(F(667, 10**7) < 1-cap/8634 < F(668, 10**7), "relative margin (16)")
    # The s padding blocks include one matching. Extra edges there decrease
    # the residual and increase B. The scaling factor ceil(2k/w) suffices.
    check((2*k+w-1)//w == 122, "matching scale")
    s0 = k-1-t
    slope = 2*F(n+t,w) - 1 - 8634 - (t+19)
    check(F(51748, 10**5) < slope < F(51749, 10**5), "margin g")
    check(slope > 0 and s0*slope > 8634*(t+19), "uniform linear bound")
    check(3**56+1 > 7*10**17*k, "rank comparison")
    print("Mean residual in (1271413240470914000, 1271413240470915000)")
    print("Core cost < 8634 w^2, K =", k, "and denominator gain >= 18 per core")


def polar_checks():
    # Compute the convolution square of the actual looped Cayley kernel.
    # This tests all entries since they depend only on a difference.
    for q in (3, 5, 7):
        a = next(i for i in range(2,q) if pow(i,(q-1)//2,q)==q-1)
        def zero(x,y,u,v):
            return (x*y-u*u+a*v*v) % q == 0
        points = list(product(range(q),repeat=4))
        cone = [x for x in points if zero(*x)]
        n, d = q**4, (q-1)*(q*q+1)
        check(len(cone) == d+1, "cone size")
        # M = q^2 P = q I + (q-1)/q^2 J - C
        # C^2 = (2q-q^2)C + (q^3-q^2)I + c J.
        c = F((d+1-q)*(d+1-q+q*q), n)
        for x,y,u,v in points:
            actual = sum(zero(x-i,y-j,u-k,v-l) for i,j,k,l in cone)
            expect = ((2*q-q*q)*zero(x,y,u,v)
                      + (q**3-q*q)*int((x,y,u,v)==(0,0,0,0)) + c)
            check(actual == expect, "convolution identity")
        check(n*(q-1+F(q-1,q*q)) == d*q*q, "projector trace")
    # Degree <= 8 polynomial identities checked by interpolation at 9 points.
    for q in range(2,11):
        n = q**4
        d = (q-1)*(q*q+1)
        f = n-1-d
        pos = d*d+f*(q-1)**2
        neg = d*(q*q-q+1)**2
        check(1+f+d == n and d+f*(q-1)-d*(q*q-q+1) == 0, "spectral trace")
        check(pos+neg == n*d, "spectral squares")
        check(pos == (q-1)**2*(2*q**4-q**3+3*q*q-q+1), "positive polynomial")
    print("Polar kernels and spectral polynomials passed")


def matrix_checks():
    # Build every adjacency row independently from the vertex definition.
    # Bit intersections compute all entries of A^2 exactly for symmetric A.
    def verify(rows, degree, lam, mu, q=None):
        n = len(rows)
        check(all(row.bit_count() == degree and not (row >> i & 1)
                  for i, row in enumerate(rows)), "regular, loopless")
        for i, row in enumerate(rows):
            for j in range(i+1):
                edge = row >> j & 1
                check(edge == (rows[j] >> i & 1), "adjacency symmetry")
                common = (row & rows[j]).bit_count()
                check(common == (degree if i == j else lam if edge else mu),
                      "strongly regular matrix square")
                if q is not None:
                    # T = q^4 Pi = q^2 ((q-1)I - A) + (q-1)J.
                    c, b, a = q-1, -q*q, q*q*(q-1)
                    entry = a*(i == j) + b*edge + c
                    square = (a*a*(i == j) + 2*a*b*edge + b*b*common
                              + 2*c*(a+b*degree) + n*c*c)
                    check(square == n*entry, "projector idempotence (10)")
        if q is not None:
            check(a+b*degree+n*c == 0 and a+c == degree,
                  "projector row sums and trace")

    pairs = list(map(set, combinations(range(5), 2)))
    verify([sum(1 << j for j, v in enumerate(pairs) if u.isdisjoint(v))
            for u in pairs], 3, 0, 1)
    for q in (3, 5):
        points = list(product(range(q), repeat=4))
        # 2 is a nonsquare in both fields.
        rows = [sum(1 << j for j, (a,b,c,d) in enumerate(points)
                    if i != j and ((x-a)*(y-b)-(u-c)**2+2*(v-d)**2) % q == 0)
                for i, (x,y,u,v) in enumerate(points)]
        degree = (q-1)*(q*q+1)
        verify(rows, degree, q-2, q*(q-1), q)
        if q == 3:
            neg = degree*(q*q-q+1)**2
            ratio = F(neg, q*(len(points)*degree-neg))
            check(F(5104, 10000) < ratio < F(5105, 10000), "polar ratio")
    print("Full adjacency matrices for Petersen and polar q = 3, 5 passed")


def polar_energy():
    # Exact entries for Y and X from (10), grouped into three orbits.
    # This includes examples where the LHS of (1) is large and positive.
    for q in (3, 5, 7, 17, 47, 101, 569, 1009):
        check(prime(q), "prime field")
        n = q**4
        d = (q-1)*(q*q+1)
        b = n*d
        pos = d*d + (n-1-d)*(q-1)**2
        neg = (q*q-q+1)**2*d
        scale = F(q*q-q+1,q*q)
        bias = F(q-1,q*q)
        diag = scale*(q-1+bias)
        y = [diag, scale*(bias-1), scale*bias]
        x = [diag, 1+y[1], y[2]]
        weights = [n,b,n*(n-1-d)]
        def moment(values, power):
            return sum(w*v**power for w,v in zip(weights,values))
        check(moment(x,2) == pos and moment(y,2) == neg, "entry energies")
        check(moment(y,3) >= 0 and b*x[1] == pos, "cube test and spectral pairing")
        upper = moment(list(map(abs,x)),3)/diag
        check(b*(1-x[1])**3/diag <= upper <= pos, "weighted cubes")
        check(max(b-2*pos,0)**3 <= upper**2 * b * diag**2, "inequality (1)")
        check(max(b-2*pos,0)**3 <= pos**3*d, "inequality (2)")
        check(neg > pos, "negative energy exceeds positive energy")
    print("Exact weighted cube tests through q = 1009 passed")


def charpoly(a):
    # Newton identities from integer power traces, descending order.
    n = len(a)
    c, traces, power = [1], [0], a
    for k in range(1,n+1):
        traces.append(sum(power[i][i] for i in range(n)))
        v = -sum(c[k-j]*traces[j] for j in range(1,k+1))
        check(v % k == 0, "Newton divisibility")
        c.append(v//k)
        if k < n:
            power = [[sum(x*y for x,y in zip(row,col)) for col in a] for row in power]
    return tuple(c)


def above(c, x, scale):
    # Signs of the coefficients of scale^n f((X+x)/scale).
    # All roots real, so Descartes gives the exact number above x/scale.
    prev = changes = 0
    n = len(c)-1
    for j in range(n,-1,-1):
        v = sum(c[i]*comb(n-i,j)*x**(n-i-j)*scale**i for i in range(n-j+1))
        if v:
            if prev*v < 0:
                changes += 1
            prev = v
    return changes


def positive_intervals(c):
    n, scale = len(c)-1, 1 << 32
    out = []
    for rank in range(1, above(c,0,scale)+1):
        lo, hi = 0, n*scale
        while hi-lo>1:
            mid = (lo+hi)//2
            if above(c,mid,scale) >= rank:
                lo = mid
            else:
                hi = mid
        out.append((F(lo,scale), F(hi,scale)))
    return out


def graph_tests():
    seen = set()
    for n in range(2,7):
        pairs = list(combinations(range(n),2))
        for mask in range(1,1<<len(pairs)):
            a = [[0]*n for _ in range(n)]
            for j,(u,v) in enumerate(pairs):
                a[u][v] = a[v][u] = (mask>>j)&1
            seen.add(charpoly(a))
    for c in sorted(seen):
        b = -2*c[2]
        bounds = positive_intervals(c)
        rev = tuple(v*(-1)**i for i,v in enumerate(c))
        neg = positive_intervals(rev)
        check(sum(l*l for l,h in bounds+neg) <= b <= sum(h*h for l,h in bounds+neg),
              "square sum enclosure")
        p = sum(l*l for l,h in bounds)
        check(max(b-2*p,0)**3 <= p**3*bounds[0][0], "edge estimate")
        check(p**7 >= F(b,3)**6, "headline edge estimate")
        # Compare (N_-/P)^4/n to 1/2, the value for K2, using enclosures.
        if len(c) == 3:
            check(c == (1, 0, -1), "K2 equality witness")
        else:
            check(2*(b-p)**4 < (len(c)-1)*p**4, "normalized ratio through n=6")
    # C7 refutes the untruncated clique bound.
    c7 = [[int((i-j)%7 in (1,6)) for j in range(7)] for i in range(7)]
    roots = positive_intervals(charpoly(c7))
    check(len(roots)==3 and sum(l*l for l,h in roots)>7, "C7")
    print(len(seen), "distinct characteristic polynomials through order 6, plus C7")


def scalar_checks():
    # Sharp limiting envelopes switch at t=1/2. Their fourth powers have
    # derivatives t^2(3-4t) and (1-t)^2(1-4t), respectively.
    for j in range(5):
        t = F(j,4)
        check(3*t**2-4*t**3 == t**2*(3-4*t), "left derivative")
        check(1-6*t+9*t**2-4*t**3 == (1-t)**2*(1-4*t), "right derivative")
        check((1-t)**3-1+3*t == t*t*(3-t), "cube expansion")
    check(F(1,2)**4 == F(1,16), "switch value")
    # Exponent arithmetic in the spectral split.
    check(F(3,2)/6 == F(1,4) and F(1,2)+2*F(1,16)<F(3,4), "error powers")
    check(F(7,6)*F(3,4) + F(1,2)*F(1,4)==1, "interpolation")
    check(F(7,6)*F(3,2)==F(7,4), "stability scale")
    # Section 3.2. Differentiate t^4 (1-t)^3 by coefficient arithmetic.
    coef = [0]*4 + [1,-3,3,-1]
    deriv = [j*coef[j] for j in range(1,len(coef))]
    factored = [0]*7
    for j,c in enumerate([1,-2,1]):
        factored[j+3] += 4*c
        factored[j+4] -= 7*c
    check(deriv == factored, "t^3 (1-t)^2 (4-7t)")
    extremum = F(4,7)**4 * F(3,7)**3
    check(1/extremum == F(7**7,4**4*3**3), "optimized coefficient")
    check(F(19796,10000)**7 < 1/extremum < F(19797,10000)**7, "fixed size constant")
    check(1+(F(7,6)-F(3,4))/4 < F(7,6), "exceptional degree loss")
    check(F(3,4)+F(7,6)-1+F(4,96) == F(23,24) < 1, "restricted diagonal error")


if __name__ == "__main__":
    check(resource.getrlimit(resource.RLIMIT_AS)[1] <= _CAP, "address space")
    certificate()
    polar_checks()
    polar_energy()
    matrix_checks()
    graph_tests()
    scalar_checks()
    print("Address space limit =", _limit, "bytes")
    print(count, "checks, 0 failures")
