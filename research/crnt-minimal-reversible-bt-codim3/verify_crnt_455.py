#!/usr/bin/env python3
"""Exact classification of conservative rank-three bimolecular five-cycles.

Run with python3 -I -B verify_crnt_455.py on Linux.
Indices start at zero. Species order is X,Y,Z,W. Matrices are row lists.
The proof and notation are in paper.tex.
"""
import resource
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
cap = min(v for v in (soft, hard, 256000000) if v >= 0)
resource.setrlimit(resource.RLIMIT_AS, (cap, hard))
from math import gcd, prod, isqrt, comb
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from collections import Counter


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)

R = range(3)
S = range(4)
T = range(5)


def det(A):
    a, b, c = A
    return sum(a[i] * (b[j] * c[k] - b[k] * c[j]) for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)))


def cross4(rows):
    return tuple((-1)**i * det([r[:i] + r[i + 1:] for r in rows]) for i in S)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def diffs(C):
    return [tuple(y - x for x, y in zip(u, v)) for u, v in zip(C, C[1:] + C[:1])]


def law(C):
    """Return rank and, for conservative rank three, primitive weights."""
    N = diffs(C)
    for triple in combinations(N[:4], 3):
        w = cross4(triple)
        if any(w):
            if any(dot(n, w) for n in N):
                return 4, None
            if min(w) * max(w) <= 0:
                return 3, None
            return 3, tuple(abs(x) // gcd(*w) for x in w)
    check(any(u[i] * v[j] != u[j] * v[i] for u, v in combinations(N, 2)
              for i, j in combinations(S, 2)))
    return 2, None


def canonical(C):
    def rotate(p):
        A = tuple(tuple(u[i] for i in p) for u in C)
        j = A.index(min(A))
        return A[j:] + A[:j]
    return min(map(rotate, permutations(S)))


def enumerate_cycles():
    complexes = [u for u in product(R, repeat=4) if sum(u) <= 2]
    stats = Counter()
    orbits = Counter()
    for C in combinations(complexes, 5):
        r, w = law(C)
        stats[r, tuple(sorted(w)) if w else (), all(sum(u) == 2 for u in C)] += 24
        if w:
            for tail in permutations(C[1:]):
                orbits[canonical((C[0],) + tail)] += 1
    check(stats == {(4, (), False):37152, (3, (), False):26424,
                  (3, (1, 1, 1, 1), True):5472, (3, (1, 1, 1, 2), False):1440,
                  (3, (1, 1, 2, 2), False):144, (2, (), False):864, (2, (), True):576})
    check(sum(stats.values()) == comb(15, 5) * 24 and len(orbits) == 294)
    check(set(orbits.values()) == {24})
    check(sum(n for (rank, weights, _), n in stats.items() if weights) == 7056)
    print('Five-cycle census', dict(stats))
    return sorted(orbits)


def rays(C):
    """Signed minors in projected coordinates give the two cone rays."""
    z = cross4(list(zip(*diffs(C)[:4]))[:3]) + (0,)
    g = gcd(*z)
    return tuple((x - min(z)) // g for x in z), tuple((max(z) - x) // g for x in z)


def name(C):
    return ' '.join(''.join(i * j for i, j in zip('XYZW', u)) or '0' for u in C)


OPEN = [
    '0 YZ XZ XX XY', 'Z ZZ Y XZ X', 'Z ZZ YZ X Y',
    'Z ZZ YZ XZ X', 'Z ZZ YZ XX Y', 'Z ZZ YY XZ X',
    'Z Y XY ZZ XZ', 'Z Y XY ZZ XX', 'Z Y XX YY XZ',
    'Z Y XX XY XZ', 'Z YZ XZ XX XY'
]


def lift(i):
    return tuple(tuple(s.count(a) for a in 'XYZ') + (2 - len(s.strip('0')),) for s in OPEN[i - 1].split())


def flux(C, t):
    e, f = rays(C)
    return [x * t + y for x, y in zip(e, f)]


def jbase(C, v):
    N = diffs(C)
    return [[sum(n[i] * q * u[j] for n, q, u in zip(N, v, C)) for j in S] for i in S]


def invs(C, t):
    """Principal minors and square-free coefficients of the Hurwitz determinant."""
    J = jbase(C, flux(C, t))
    a = [-J[i][i] for i in S]
    b = {(i, j):J[i][i] * J[j][j] - J[i][j] * J[j][i] for i, j in combinations(S, 2)}
    c = {I:-det([[J[i][j] for j in I] for i in I]) for I in combinations(S, 3)}
    h = {I: sum(a[i] * b[tuple(l for l in I if l != i)] for i in I) - c[I] for I in c}
    return a, b, c, h


def cubic(vals):
    u, v, w, x = vals
    b = (v + w) // 2 - u
    c = (x - u - 4 * b - v + w) // 6
    coeff = (u, (v - w) // 2 - c, b, c)
    check(all(sum(q * t**j for j, q in enumerate(coeff)) == y
              for t, y in zip((0, 1, -1, 2), vals)))
    return coeff


IDS = (1, 2, 3, 4, 6, 7, 8, 12, 13)
PARENTS = {1:[1, 5], 2:[2], 3:[3, 11], 4:[4], 6:[6], 7:[7, 10], 8:[8, 9], 12:[], 13:[]}


def network(i):
    if i < 12:
        return lift(i)
    words = 'W YZ XZ XY YY' if i == 12 else 'W YZ XZ XX XY'
    return tuple(tuple(s.count(a) for a in 'XYZW') for s in words.split())


def weight(i):
    return 2 if i >= 12 else 1


def flow(i, t):
    e, f = rays(network(i))
    if i == 12:
        e, f = f, e
    return [t * a + b for a, b in zip(e, f)]


def classify():
    """Check coefficients for every orbit and identify the nine exceptions."""
    E = enumerate_cycles()
    lifted = {i:canonical(lift(i)) for i in range(1, 12)}
    expected = {canonical(network(i)):i for i in IDS}
    check(len(expected) == 9)
    check(Counter(weight(i) for i in BOXES) == {1: 6, 2: 1})
    for C, i in expected.items():
        check([j for j in lifted if lifted[j] == C] == PARENTS[i])
        check(law(network(i)) == (3, (1, 1, 1, weight(i))))
    counts = Counter()
    exceptions = set()
    for C in E:
        e, f = rays(C)
        for v in (e, f):
            check(min(v) == 0 < max(v) and all(dot(row, v) == 0 for row in zip(*diffs(C))))
        a, b, c, h = zip(*(invs(C, t) for t in (0, 1, -1, 2)))

        def coefficients(M):
            return [cubic([m[k] for m in M]) for k in (S if M is a else M[0])]
        for M in (a, c):
            for p in coefficients(M):
                check(min(p) >= 0 and max(p) > 0)
        stable = all(min(p) >= 0 for M in (b, h) for p in coefficients(M))
        if stable:
            check(any(max(p) > 0 for p in coefficients(b)))
        else:
            exceptions.add(C)
        counts[sum(law(C)[1]), stable] += 1
    check(exceptions == set(expected), exceptions)
    check(counts == {(4, True):221, (4, False):7, (5, True):58, (5, False):2, (6, True):6})
    check(sum(counts.values()) == 294 and sum(v for (_, stable), v in counts.items() if stable) == 285)
    print('Rank 3 by primitive weight sum and Hurwitz test', dict(counts))
    for i in IDS:
        print(i, name(network(i)), 'parents', PARENTS[i], 'flux at 10', flow(i, 10))


def field(i, t, d):
    """Reduced Jacobian and Hessian in XYZ, with equilibrium flux w*flow."""

    C = network(i)
    v = flow(i, t)
    w = weight(i)
    J = jbase(C, v)
    A = [[w * J[r][j] * d[j] - J[r][3] * d[3] for j in R] for r in R]
    N = diffs(C)
    terms = []
    for u, n, q in zip(C, N, v):
        if sum(u) == 2:
            p, l = [j for j in S for _ in range(u[j])]
            check(w == 1 or l < 3)
            terms.append((p, l, w * q * d[p] * d[l], n))

    def B(u, v):
        # If w=2 no quadratic source involves W, so slot 3 is unused.

        U = list(u) + [-sum(u)]
        V = list(v) + [-sum(v)]
        terms2 = [(c * (U[p] * V[l] + U[l] * V[p]), n) for p, l, c, n in terms]
        return [sum(c * n[r] for c, n in terms2) for r in R]
    return A, B


def adj(M):
    def co(i, j):
        a, b = (j + 1) % 3, (j + 2) % 3
        k, l = (i + 1) % 3, (i + 2) % 3
        return M[a][k] * M[b][l] - M[b][k] * M[a][l]
    return [[co(i, j) for j in R] for i in R]


def tr(A):
    return sum(A[i][i] for i in R)


def spec(A):
    a, b, c = -tr(A), tr(adj(A)), -det(A)
    return a, b, c, a * b - c


def mv(M, u):
    return [dot(row, u) for row in M]


def lin(a, u, b, v):
    return [a * x + b * y for x, y in zip(u, v)]


def shift(M, h):
    return [[M[i][j] + h if i == j else M[i][j] for j in R] for i in R]


def first(A, B, idx=0):
    """Return numerator and denominator for L, using the row formula.

    Each pair of real arrays stores the coefficients of 1 and tau,
    with tau squared equal to -b. The pair (U,V) represents T(q).
    """
    a, b, c, H = spec(A)
    J = adj(A)
    E, F = shift(A, a), shift(J, -b)
    u, v = ([row[idx] for row in M] for M in (F, E))
    p, r = F[idx], E[idx]
    s, t, z = B(u, u), B(v, v), B(u, v)
    m = mv(J, lin(1, s, b, t))
    f = lin(1, s, -b, t)
    G = shift(J, -4 * b)
    n = lin(1, mv(G, f), -4 * b, mv(E, z))
    o = lin(2, mv(G, z), 2, mv(E, f))
    U = lin(6 * a, B(u, m), -12 * b, B(v, m))
    V = lin(6 * a, B(v, m), 12, B(u, m))
    U = lin(1, U, -a, lin(1, B(u, n), b, B(v, o)))
    V = lin(1, V, -a, lin(1, B(u, o), -1, B(v, n)))
    x, y = dot(p, U) - b * dot(r, V), dot(p, V) + dot(r, U)
    r0 = -3 * a * u[idx] - (a * a - 2 * b) * v[idx]
    w0 = (a * a - 2 * b) * u[idx] - 3 * a * b * v[idx]
    return x * r0 + y * w0, 6 * a * b * (b * r0 * r0 + w0 * w0) * (dot(u, u) + b * dot(v, v))


class P(dict):
    """Sparse integer polynomials. Key = sum(exponent[j] << (8*j))."""

    def __init__(self, src=0):
        if isinstance(src, int):
            if src:
                self[0] = src
        else:
            super().__init__((k, v) for k, v in src.items() if v)

    def __add__(self, q):
        if not isinstance(q, P):
            q = P(q)
        d = dict(self)
        for k, v in q.items():
            d[k] = d.get(k, 0) + v
        return P(d)
    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, q):
        return self + (-q)

    def __rsub__(self, q):
        return -self + q

    def __mul__(self, q):
        if not isinstance(q, P):
            check(type(q) is int)
            return P({k:v * q for k, v in self.items()})
        if not self or not q:
            return P()
        if len(self) > len(q):
            return q * self
        # The exponent bytes must add without carries.
        for bit in (0, 8, 16, 24):
            check(max((i >> bit) & 255 for i in self) + max((i >> bit) & 255 for i in q) < 256)
        d = {}
        for i, v in self.items():
            for j, w in q.items():
                k = i + j
                d[k] = d.get(k, 0) + v * w
        return P(d)
    __rmul__ = __mul__

    def __pow__(self, n):
        check(type(n) is int and n >= 0)
        return prod([self] * n, start=P(1))

    def split(self, j):
        """Coefficients in variable j, with other slots left in place."""
        l = [{} for _ in range(1 + max(((k >> (8 * j)) & 255 for k in self), default=0))]
        for k, v in self.items():
            n = k >> (8 * j) & 255
            l[n][k - (n << (8 * j))] = v
        return list(map(P, l))


X, U, Ratio, Z = (P({1 << (8 * j):1}) for j in S)


def positive(p):
    return bool(p) and min(p.values()) > 0


def exclude4():
    # d=(X,U,1,Z), t=Ratio. Substitute Z -> Z/t and group Laurent powers.
    A, B = field(4, Ratio, [X, U, 1, Z])

    def group(poly):
        out = {}
        for k, v in poly.items():
            i = (k >> 16 & 255) - (k >> 24)
            j = k & 0xff00ffff
            part = out.setdefault(i, P())
            check(j not in part)
            part[j] = v
        return out
    H = group(spec(A)[-1])
    check(set(H) == {0, 1} and positive(H[0]) and H[1] == X * (X + 2 + Z - U))
    x, y, z = X, U, Z
    check(H[0] == (x + y + 2 + z) * (x * y + x + 2 * y + z * (2 * x + y + 2)) - 2 * z * (x * y + x + y))

    def translate(poly):
        out = P()
        for v in reversed(poly.split(1)):
            out = out * (X + 2 + Z + U) + v
        return out
    h, g = translate(H[0]), -translate(H[1])
    check(positive(h) and g == X * U)
    parts = group(first(A, B)[0])
    check((min(parts), max(parts)) == (-4, 8))
    res = P()
    for j in range(8, -5, -1):
        res = res * h + translate(parts.get(j, P())) * g**(8 - j)
    check(len(res) == 10494 and positive(-res))
    print('4 all negative', len(res))


def trace_numerator(A, B, idx):
    """P_star in formula (4), no choice of left eigenvector needed."""
    a, b, c, H = spec(A)
    J = adj(A)
    E, F = shift(A, a), shift(J, -b)
    u, v = ([row[idx] for row in M] for M in (F, E))
    # trace M * (6(a+2tau)B(., J B(q,qbar))-a B(qbar, G B(.,q)))
    s = lin(1, B(u, u), b, B(v, v))
    m = mv(J, s)
    G = shift(J, -4 * b)
    x = y = 0
    for i in R:
        e = [int(j == i) for j in R]
        l, r = B(e, u), B(e, v)
        n = lin(1, mv(G, l), -2 * b, mv(E, r))
        o = lin(1, mv(G, r), 2, mv(E, l))
        f = B(e, m)
        h = lin(6 * a, f, -a, lin(1, B(u, n), b, B(v, o)))
        k = lin(12, f, -a, lin(1, B(u, o), -1, B(v, n)))
        x += dot(F[i], h) - b * dot(E[i], k)
        y += dot(F[i], k) + dot(E[i], h)
    p = -3 * a * x + (a * a - 2 * b) * y
    return p


def divt(p):
    # Exact division by U+5.
    L = p.split(1)
    g = out = P()
    for c in L[:0:-1]:
        g = c - 5 * g
        out = U * out + g
    check(g * 5 == L[0])
    return out


def exclude13():
    # d=(x,1,s,r*s), t=5+u. First rule out t<=5 using positive coefficients.
    H = spec(field(13, U, [X, 1, Z, Z * Ratio])[0])[-1]
    check(len(H.split(1)) <= 4)
    Q0 = sum(p * 5**i * (1 + U)**(3 - i) for i, p in enumerate(H.split(1)))
    check(positive(Q0) and Q0.split(1)[0])
    A, B = field(13, U + 5, [X, 1, Z, Z * Ratio])
    H = spec(A)[-1]
    x, r, s, t = X, Ratio, Z, U + 5
    k = (t + 3) * x + t + 1 + (2 * x + 1) * r
    rhs = ((2 * x + 1 + t + t * (1 + r) * s) * (-U * x + k * s + t * r * s * s)
         - t * ((8 + 2 * r) * x * s + 2 * r * (x + 1) * s * s))
    check(H == 8 * t * rhs and all(v % 8 == 0 for v in H.values()))
    d, c, b, a = divt(P({k:v // 8 for k, v in H.items()})).split(3)
    d = -d
    n = X * U * (U + 5) * (1 + Ratio)
    m = c + n
    check(all(positive(q) for q in (a, b, d, n, m)))
    L = divt(trace_numerator(A, B, 2)).split(3)
    check(len(L) == 13)
    h, g, f = L[-3:]
    power = P(1)
    for k in reversed(L[:-3]):
        power *= a
        h, g, f = power * k + d * f, a * h - c * f, a * g - b * f
    # Change basis from (1,s,s^2) to (1,s,s*(a*s+b)), clearing a.
    h, g, f = a * h, a * g - b * f, f
    for j in range(10):
        # Multiply by (a*s+b)*(a*s^2+b*s+m), subtracting a*d on last step.
        h, g, f = (b * (m * h + d * g + b * d * f) + a * n * d * f + (a * d * h if j < 9 else 0),
               a * (n * h + (b * d - n * c) * f + (d * g if j < 9 else 0)),
               b * (h + n * f) + n * g + (a * d * f if j < 9 else 0))
    counts = tuple(map(len, (h, g, f)))
    check(counts == (84898, 74211, 75592) and all(positive(-q) for q in (h, g, f)), counts)
    print('13 all negative', counts, 'degree in s', len(L) - 1)


# Real enclosures [lo,hi]/UNIT. Only integer operations on endpoints.
UNIT = 1 << 448


class I:
    """Closed dyadic interval, supplied endpoints are in units of 2**-448."""
    __slots__ = ('lo', 'hi')

    def __init__(self, a, b=None):
        self.lo = a
        self.hi = a if b is None else b
        check(self.lo <= self.hi and type(self.lo) is int and type(self.hi) is int)

    def __add__(self, y):
        if type(y) is int:
            y = I(y * UNIT)
        if not isinstance(y, I):
            return NotImplemented
        return I(self.lo + y.lo, self.hi + y.hi)
    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if type(y) is int:
            a, b = self.lo * y, self.hi * y
            return I(min(a, b), max(a, b))
        if not isinstance(y, I):
            return NotImplemented
        prods = [x * z for x in (self.lo, self.hi) for z in (y.lo, y.hi)]
        return I(min(prods) // UNIT, -((-max(prods)) // UNIT))
    __rmul__ = __mul__

    def inv(self):
        check(self.lo * self.hi > 0, 'zero in divisor')
        return I(UNIT**2 // self.hi, -((-UNIT**2) // self.lo))

    def __truediv__(self, y):
        return self * interval(y).inv()

    def sqrt(self):
        check(self.lo > 0, 'sqrt')
        return I(isqrt(UNIT * self.lo), isqrt(UNIT * self.hi) + 1)

    def zero(self):
        return self.lo <= 0 <= self.hi

    def bounds(self):
        return self.lo // UNIT, -((-self.hi) // UNIT)


def interval(x):
    return x if isinstance(x, I) else I(x * UNIT)


class Rect:
    """Complex enclosure using two independent real intervals."""
    __slots__ = ('x', 'y')

    def __init__(self, x=0, y=0):
        self.x = interval(x)
        self.y = interval(y)

    def bar(self):
        return Rect(self.x, -self.y)

    def __add__(self, v):
        if not isinstance(v, Rect):
            v = Rect(v)
        return Rect(self.x + v.x, self.y + v.y)
    __radd__ = __add__

    def __neg__(self):
        return Rect(-self.x, -self.y)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return -self + v

    def __mul__(self, v):
        if not isinstance(v, Rect):
            return Rect(self.x * v, self.y * v)
        return Rect(self.x * v.x - self.y * v.y, self.x * v.y + self.y * v.x)
    __rmul__ = __mul__

    def __truediv__(self, v):
        if not isinstance(v, Rect):
            return Rect(self.x / v, self.y / v)
        return (self * v.bar()) / (v.x * v.x + v.y * v.y)


def normal_form(A, B, degree=5):
    """Cubic and optionally quintic resonant coefficients, using rectangles."""
    # Ordinary powers, q[0]=1. Spectral projector onto +i*sqrt(b).
    a, b, c, H = spec(A)
    tau = Rect(0, b.sqrt())
    E, F = shift(A, a), shift(adj(A), -b)
    M = [[F[i][j] + tau * E[i][j] for j in R] for i in R]
    rho = [v / (2 * tau * (a + tau)) for v in M[0]]
    q = [row[0] / M[0][0] for row in M]

    def bar(v):
        return [s.bar() for s in v]
    qb, rhob = bar(q), bar(rho)
    h = {(1, 0):q, (0, 1):qb}
    g = {}
    for n in range(2, degree + 1):
        for k in range(n // 2 + 1):
            j = n - k
            d = j - k
            if n == 5 and d != 1:
                continue
            rhs = [Rect() for _ in R]
            for (p, l), v in h.items():
                if (j - p, k - l) in h:
                    rhs = [r + u / 2 for r, u in zip(rhs, B(v, h[j - p, k - l]))]
            for m, s in g.items():
                if (j - m, k - m) in h:
                    rhs = lin(1, rhs, -((j - m) * s + (k - m) * s.bar()), h[j - m, k - m])
            zp, zm = dot(rho, rhs), dot(rhob, rhs)
            if d == 1:
                g[k] = zp
                if n == degree:
                    return g, dot(qb, q).x
            u = []
            for l in R:
                p, m = q[l] * zp, qb[l] * zm
                x = m / ((d + 1) * tau) + (rhs[l] - p - m) / (a + d * tau)
                if d != 1:
                    x += p / ((d - 1) * tau)
                u.append(x)
            h[j, k] = u
            if k != j:
                h[k, j] = bar(u)
    raise ArithmeticError('normal form degree')


def bi(poly, t, z, axis=None):
    # Polynomial in first two exponent slots or one of its partials.
    tp, zp = [I(UNIT)], [I(UNIT)]
    out = I(0)
    for k, v in poly.items():
        check(k < 65536)
        a, b = k & 255, k >> 8
        if axis == 0:
            if a == 0:
                continue
            v *= a
            a -= 1
        if axis == 1:
            if b == 0:
                continue
            v *= b
            b -= 1
        while len(tp) <= a:
            tp.append(tp[-1] * t)
        while len(zp) <= b:
            zp.append(zp[-1] * z)
        out += v * tp[a] * zp[b]
    return out


BOXES = {
    1: ((1, 1, 0, 1), 1131127536344976770420847754592944730),
    2: ((20, 20, 1, 0), 2316186003174495319591139906319190044),
    3: ((0, 1, 10000, 200), 3650916906372339191730644076662063209),
    6: ((2, 1, 1, 0), 7810224778314700741635544971430334666),
    7: ((1, 0, 20, 3), 165459135175926839294174000317068408),
    8: ((1, 0, 3, 1), 77597467862719945134358880093621749),
    12:((0, 1, 6, 6), 2555368273440600538112703947881771664)
}


def bautin(i):
    """Enclose the Hopf branch and the simple cubic zero in a dyadic box."""
    template, n = BOXES[i]

    def state(z):
        return [d or z for d in template]
    A, B = field(i, X, state(U))
    H = spec(A)[-1]
    P0 = first(A, B)[0]
    coeffs = H.split(1)
    check(len(coeffs) == 3)

    def evaluate(t, sign):
        h0, h1, h2 = [bi(p, t, I(0)) for p in coeffs]
        check(t.lo > 0 and h0.hi < 0 < h2.lo)
        z = ((h1 * h1 - 4 * h0 * h2).sqrt() - h1) / (2 * h2)
        A, B = field(i, t, state(z))
        a, b, c, h = spec(A)
        p, den = first(A, B)
        hz = bi(H, t, z, 1)
        check(min(x.lo for x in (a, b, c, hz, den, z)) > 0 and h.zero())
        check((p - bi(P0, t, z)).zero())
        if sign:
            check((sign * p).lo > 0, i, 'endpoint')
            return
        dp = bi(P0, t, z, 0) - bi(P0, t, z, 1) * bi(H, t, z, 0) / hz
        check(p.zero() and (direction * dp).lo > 0, i, 'simple root')
        g, norm = normal_form(A, B)
        check(norm.lo > 0 and g[1].x.zero() and
              (p / den - 2 * g[1].x / norm).zero() and not g[2].x.zero())
        check((hz.bounds(), g[2].x.bounds()) == BOUNDS[i])
        sign32 = 1 if i in (2, 6) else -1
        check((sign32 * g[2].x).lo > 0)
        if i in (7, 12):
            scaled = {7: (-346, -345), 12: (-192, -191)}
            check((1000 * g[2].x).bounds() == scaled[i])
        print('Bautin', i, 'H_z', hz.bounds(), 'dP/dt', dp.bounds(),
              'Re g32', g[2].x.bounds(), '1000 Re g32', (1000 * g[2].x).bounds())
    unit = UNIT >> 112
    direction = -1 if i == 3 else 1
    evaluate(I(n * unit), -direction)
    evaluate(I((n + 1) * unit), direction)
    evaluate(I(n * unit, (n + 1) * unit), 0)


BOUNDS = {
    1: ((320567930, 320567931), (-4, -3)),
    2: ((3412412, 3412413), (124082201, 124082202)),
    3: ((18053047861402, 18053047861403), (-8004479394, -8004479393)),
    6: ((1616234, 1616235), (2782769, 2782770)),
    7: ((40192444, 40192445), (-1, 0)),
    8: ((1101589, 1101590), (-3, -2)),
    12:((6934475, 6934476), (-1, 0))
}


SUPER = {
    1: (25, (10, 5, 2, 1)),
    2: (45, (26, 28, 20, 1)),
    3: (18, (2, 4, 1, 1)),
    4: (132, (132, 660, 66, 1)),
    6: (60, (20, 20, 20, 1)),
    7: (15, (5, 1, 2, 5)),
    8: (17, (6, 1, 2, 6)),
    12: (70, (1, 30, 35, 35)),
    13:(15, (6, 3, 1, 2))
}


def witness(i, t, d, direction):
    """Check all rates and a finite-difference reconstruction of A and B."""
    C = network(i)
    N = diffs(C)
    w = weight(i)
    v = [w * f for f in flow(i, t)]
    k = tuple(f * prod(x**j for x, j in zip(d, u)) for f, u in zip(v, C))
    star = [Q(1, x) for x in d]
    check(min(k) > 0 and min(d) > 0 and all(type(z) is int for z in k))
    check(all(dot(n, (1, 1, 1, w)) == 0 for n in N))

    def rhs(y):
        x = lin(1, star, 1, list(y) + [-Q(sum(y), w)])
        q = [r * prod(xi**j for xi, j in zip(x, u)) for r, u in zip(k, C)]
        return [dot(row, q) for row in zip(*N)]
    check(rhs([0] * 3) == [0] * 4)
    A, B = field(i, t, d)
    std = [[int(j == h) for h in R] for j in R]
    for e in std:
        u = rhs(e)[:3]
        v = rhs([-x for x in e])[:3]
        check(lin(1, u, -1, v) == [2 * x for x in mv(A, e)])
        for f in std:
            s = rhs(lin(1, e, 1, f))[:3]
            check(lin(1, s, -1, lin(1, u, 1, rhs(f)[:3])) == B(e, f))
    j = {1:2, 2:3, 3:0, 4:3, 6:3, 7:1, 8:1, 12:0, 13:2}[i]
    a, b, c, h = spec(A)
    check(a > 0 and b > 0 and h == 0 and c == a * b)
    y = list(d)
    y[j] += X
    pol = spec(field(i, t, y)[0])[-1]
    # X here is the additive change to the inverse concentration.
    hp = pol[1]
    check(hp != 0)
    p, den = first(A, B)
    L = Q(p, den)
    check(den > 0 and direction * L > 0)
    J = adj(A)
    F, E = shift(J, -b), shift(A, a)
    nq = sum(F[l][2]**2 + b * E[l][2]**2 for l in R)
    check(nq > 0)
    check(trace_numerator(A, B, 2) == L * 6 * a * b * (9 * a * a * b + (a * a - 2 * b)**2) * nq)
    g, norm = normal_form([[interval(x) for x in row] for row in A], B, 3)
    check(norm.lo > 0 and (g[1].x * 2 * L.denominator - norm * L.numerator).zero())
    check((direction * g[1].x).lo > 0)
    print(i, t, d, k, 'XYZW'[j], a, b, hp, L)
    return k, a, b, hp, L


SUB = {
    1: (236, (588, 476, 85, 504)),
    2: (747, (99, 99, 11, 1)),
    3: (80, (12, 10, 1445, 285)),
    6: (930, (100, 20, 30, 1)),
    7: (111, (1221, 981, 10175, 4884)),
    8: (76, (9, 7, 6, 8)),
    12:(1953, (1, 93, 93, 93))
}


# Rates, a, b, H derivative and the reduced rational L from the tables.
EXPECTED = {
    -1:((25, 10, 500, 100, 1250), 300, 3000, 3575000, Q(-95256875, 186558)),
    -2:((900, 400, 28, 23400, 26), 180, 8184, 979824, Q(-284026294152612, 24771146165)),
    -3:((18, 1, 72, 36, 4), 132, 108, 53136, Q(-18307985, 1690864)),
    -4:((8712, 4356, 43560, 1149984, 132), 1056, 1472328, 304745760, Q(-24499123705056, 10301987)),
    -6:((1200, 400, 400, 24000, 20), 240, 18400, 3408000, Q(-396280800, 27569)),
    -7:((150, 5, 75, 60, 10), 190, 225, 125625, Q(-267910575, 19246438)),
    -8:((408, 12, 204, 72, 72), 510, 1936, 2391424, Q(-1365449924559528, 56363362207625)),
    -12:((70, 147000, 70, 4200, 1800), 520, 93100, 38542000, Q(-33572035723430050, 1099153161847)),
    -13:((60, 6, 180, 72, 540), 210, 2160, 2084400, Q(-6113660193, 32153527)),
    1: ((59947776, 40460, 11795280, 345744, 66053568), 609824, 153754944, 104606468988672, Q(1787995228397212101534837696, 121682899260336002545)),
    2: ((8217, 121, 99, 813483, 99), 990, 180774, 280116936, Q(9728657034206, 303041511539)),
    3: ((32946000, 2088025, 1156000, 273600, 2850), 27460, 4320000, 51310560000, Q(375352731347018252625, 28442520295993756)),
    6: ((27900, 900, 400, 2790000, 100), 1230, 396800, 784920000, Q(46377324683496000, 61969329813157)),
    7: ((5516111700, 4791204, 132955911, 11491899375, 12423675), 3638802, 863196939, 459532537708761, Q(7820652431759968812637605523216563, 18690456661171273585505020)),
    8: ((7296, 112, 9576, 2772, 162), 5280, 44080, 831264896, Q(57430139947846557879, 14462796423818242)),
    12: ((186, 33782994, 186, 363258, 17298), 5022, 5327784, 44728684056, Q(376095526481232813, 2683400000534)),
}


# Two auxiliary counts outside the rank-three connected table.


def disconnected():
    """Check the separate rank-three census of triangle plus pair."""
    pool = [u for u in product(R, repeat=4) if sum(u) <= 2]

    def normal(A, B):
        def rotate(p):
            x = tuple(tuple(u[i] for i in p) for u in A)
            y = tuple(tuple(u[i] for i in p) for u in B)
            j = x.index(min(x))
            return x[j:] + x[:j], tuple(sorted(y))
        return min(map(rotate, permutations(S)))
    orbits = Counter()
    for A in combinations(pool, 3):
        for B in combinations([u for u in pool if u not in A], 2):
            w = cross4(diffs(A)[:2] + diffs(B)[:1])
            if min(w) * max(w) > 0:
                orbits[normal(A, B)] += 1
                orbits[normal(A[::-1], B)] += 1
    check(Counter(orbits.values()) == {24:413, 12:24} and sum(orbits.values()) == 10200)
    check(len(orbits) == 437)
    print('3+2, rank 3, labeled and orbits', sum(orbits.values()), len(orbits), Counter(orbits.values()))


def ray2(C):
    """All two- and three-element positive circuits in a rank-two projection."""
    N = diffs(C)
    a, b = next((x, y) for x, y in permutations(S, 2) if any(v[x] * w[y] != v[y] * w[x] for v, w in combinations(N, 2)))

    def d(i, j):
        return N[i][a] * N[j][b] - N[i][b] * N[j][a]
    out = []
    for i, j in combinations(T, 2):
        p, q = N[i], N[j]
        if d(i, j) == 0 and dot(p, q) < 0:
            out.append([dot(q, q) if k == i else (-dot(p, q) if k == j else 0) for k in T])
    for i, j, k in combinations(T, 3):
        v = (d(j, k), d(k, i), d(i, j))
        if min(v) * max(v) > 0:
            out.append([sum(abs(x) for x, o in zip(v, (i, j, k)) if l == o) for l in T])
    return out


def det2(C, v):
    J = jbase(C, v)
    return sum(J[i][i] * J[j][j] - J[i][j] * J[j][i] for i, j in combinations(S, 2))


def lower_rank():
    """Rank-two supplement for the alphabet including unused species."""
    pool = [u for u in product(R, repeat=4) if sum(u) <= 2]
    orbits = Counter()
    for C in combinations(pool, 5):
        if law(C)[0] != 2:
            continue
        if not all(sum(u) == 2 for u in C):
            check(len([i for i in S if any(u[i] for u in C)]) == 2)
            continue
        check(len([i for i in S if any(u[i] for u in C)]) == 3)
        for tail in permutations(C[1:]):
            orbits[canonical((C[0],) + tail)] += 1
    check(len(orbits) == 24 and set(orbits.values()) == {24})
    saddles = {}
    for C in orbits:
        V = ray2(C)
        for v in V:
            check(min(v) >= 0 and max(v) > 0 and all(dot(row, v) == 0 for row in zip(*diffs(C))))
        co = [det2(C, v) for v in V]
        co.extend(det2(C, [a + b for a, b in zip(u, v)]) - det2(C, u) - det2(C, v)
                  for u, v in combinations(V, 2))
        if min(co) < 0:
            v = next(v for v in V if det2(C, v) < 0)
            q = tuple(1 + 10 * z for z in v)
            saddles[name(C)] = (q, det2(C, q))
        else:
            check(max(co) > 0)
    check(saddles == {'WW ZW YW YY YZ':((11, 1, 11, 1, 11), -198),
                    'WW ZW YY ZZ YW':((1, 21, 11, 1, 21), -933)})
    print('Rank two, 22 Hurwitz and 2 saddle-capable', saddles)


def main():
    classify()
    disconnected()
    lower_rank()
    check(set(SUPER) == set(IDS) and set(SUB) == set(BOXES) == set(IDS) - {4, 13})
    for sign, table in ((-1, SUPER), (1, SUB)):
        print('Supercritical' if sign < 0 else 'Subcritical')
        print('ID t d k axis a b H_derivative L')
        for i in table:
            check(witness(i, *table[i], sign) == EXPECTED[sign * i], i)
    for i in BOXES:
        bautin(i)
    exclude4()
    exclude13()
    print('Peak RSS in KiB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print('294 rank-three cycles, 285 Hurwitz, 9 Hopf, 7 Bautin, 0 undecided, 0 failures')


if __name__ == '__main__':
    main()
