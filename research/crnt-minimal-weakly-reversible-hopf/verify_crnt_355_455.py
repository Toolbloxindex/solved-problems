#!/usr/bin/env python3
"""Exact verification of RAW 8. Uses only the Python standard library.

Run with python3 verify_crnt_355_455.py. All certificate checks are active
even under python3 -O. The symbolic part uses sparse integer polynomials.
The normal-form checks use outward-rounded dyadic intervals.
"""
import resource

CAP = 256_000_000
if __name__ == "__main__":
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    limit = min([CAP] + [n for n in (soft, hard) if n != resource.RLIM_INFINITY])
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt


def check(ok, label):
    if not ok:
        raise AssertionError(label)


# Sparse polynomials in (t,y,x). The basis variables get reused in
# separate calculations. Tuples of ordinary integers encode exponents.
ZERO = (0, 0, 0)


class Poly:
    def __init__(self, value=0):
        self.data = value if isinstance(value, dict) else ({ZERO: value} if value else {})

    def __add__(self, other):
        out = self.data.copy()
        for key, c in poly(other).data.items():
            value = out.get(key, 0) + c
            if value:
                out[key] = value
            else:
                out.pop(key, None)
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.data.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Poly):
            if not other:
                return Poly()
            return Poly({k: c * other for k, c in self.data.items()})
        out = {}
        for (i, j, k), a in self.data.items():
            for (l, m, n), b in other.data.items():
                key = (i+l, j+m, k+n)
                out[key] = out.get(key, 0) + a*b
        return Poly({k: v for k, v in out.items() if v})

    __rmul__ = __mul__

    def __pow__(self, n):
        check(isinstance(n, int) and n >= 0, "power")
        if not n:
            return Poly(1)
        if n == 1:
            return self
        h = self ** (n // 2)
        return h*h*self if n % 2 else h*h

    def __eq__(self, other):
        return self.data == poly(other).data

    def degree(self, axis):
        return max((k[axis] for k in self.data), default=-1)

    def coeff(self, axis, degree):
        return Poly({k[:axis] + (0,) + k[axis+1:]: v for k, v in self.data.items()
                     if k[axis] == degree})

    def positive(self):
        return bool(self.data) and min(self.data.values()) > 0

    def shift_t(self, h):
        out = Counter()
        for (i, j, k), c in self.data.items():
            for l in range(i+1):
                out[l, j, k] += c*comb(i, l)*h**(i-l)
        return Poly({k: v for k, v in out.items() if v})

    def fold_t(self):
        # t^2 = 6t + 4 + x, where x is a fresh positive variable.
        check(self.degree(2) <= 0, "eliminate x before reusing its slot")
        d = Counter(self.data)
        for i in range(self.degree(0), 1, -1):
            for key in [k for k in d if k[0] == i]:
                _, j, k = key
                v = d.pop(key)
                d[i-1, j, k] += 6*v
                d[i-2, j, k] += 4*v
                d[i-2, j, k+1] += v
        return Poly({k: v for k, v in d.items() if v})


def poly(a):
    return a if isinstance(a, Poly) else Poly(a)


T, Y, X = (Poly({k: 1}) for k in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def scale(s, a):
    return tuple(s*x for x in a)


def cross(a, b):
    return tuple(a[i-2]*b[i-1] - a[i-1]*b[i-2] for i in range(3))


def det(a, b, c):
    return dot(a, cross(b, c))


def transpose(A):
    return tuple(zip(*A))


def mv(A, u):
    return tuple(dot(row, u) for row in A)


def adj(A):
    return transpose([cross(A[i-2], A[i-1]) for i in range(3)])


def shift(A, s):
    return tuple(tuple(x+s if i == j else x for j, x in enumerate(row))
                 for i, row in enumerate(A))


def minors(A):
    return (tuple(-A[i][i] for i in range(3)),
            tuple(cross(A[i-2], A[i-1])[i] for i in range(3)), -det(*A))


def char(A):
    a, b, c = minors(A)
    return sum(a), sum(b), c


def hurwitz(A):
    a, b, c = char(A)
    return a*b-c


LABELS = (
    "", "0 YZ XZ XX XY", "Z ZZ Y XZ X", "Z ZZ YZ X Y", "Z ZZ YZ XZ X",
    "Z ZZ YZ XX Y", "Z ZZ YY XZ X", "Z Y XY ZZ XZ", "Z Y XY ZZ XX",
    "Z Y XX YY XZ", "Z Y XX XY XZ", "Z YZ XZ XX XY"
)


def parse(text, species="XYZ"):
    return tuple(tuple(s.count(a) for a in species) for s in text.split())


CYCLES = tuple(map(parse, LABELS))


def steps(c):
    return tuple(sub(p, s) for s, p in zip(c, c[1:]+c[:1]))


def rays(c):
    # The last reaction vector is minus the sum of the first four.
    a, b, d, e, _ = steps(c)
    z = (det(b, d, e), -det(a, d, e), det(a, b, e), -det(a, b, d), 0)
    g = gcd(*z)
    if not g:
        return None
    return (tuple((u-min(z))//g for u in z), tuple((max(z)-u)//g for u in z))


def flux(c, s, t):
    r, u = rays(c)
    return add(scale(s, r), scale(t, u))


def mono(d, source):
    v = 1
    for x, n in zip(d, source):
        for _ in range(n):
            v = v*x
    return v


def rates(c, v, d):
    return tuple(a*mono(d, src) for a, src in zip(v, c))


def jet(c, v, d):
    """Jacobian and Hessian in concentration coordinates at x*=1/d.
    For four species use the affine chart with w=T-x-y-z.
    """
    n = len(d)
    R = steps(c)
    A = [tuple(sum(r[i]*s[j]*q for r, s, q in zip(R, c, v))*d[j]
               for j in range(n)) for i in range(3)]
    if n == 4:
        A = [tuple(row[j]-row[3] for j in range(3)) for row in A]
    terms = []
    for r, s, q in zip(R, c, v):
        if sum(s) == 2:
            i, j = (a for a, h in enumerate(s) for _ in range(h))
            terms.append((i, j, scale(q*d[i]*d[j], r[:3])))

    def B(u, w):
        if n == 4:
            u, w = (*u, -sum(u)), (*w, -sum(w))
        b = ZERO
        for i, j, r in terms:
            b = add(b, scale(u[i]*w[j]+u[j]*w[i], r))
        return b

    return tuple(A), B


def check_point(c, d, k, v):
    check(min(d) > 0 and min(k) > 0 and min(v) > 0, "positive point")
    state = tuple(Q(1, x) for x in d)
    actual = tuple(r*mono(state, s) for r, s in zip(k, c))
    check(actual == v and not any(mv(transpose(steps(c)), actual)), "steady state")
    return state


def canonical(c):
    def relabel(p):
        t = tuple(tuple(a[j] for j in p) for a in c)
        h = t.index(min(t))
        return t[h:]+t[:h]
    return min(map(relabel, permutations(range(3))))


def classify():
    verts = [x for x in product(range(3), repeat=3) if sum(x) <= 2]
    orbits = Counter()
    rank_two = 0
    for S in combinations(verts, 5):
        for order in permutations(S[1:]):
            c = (S[0],)+order
            if rays(c) is None:
                check(any(any(cross(a, b)) for a, b in combinations(steps(c), 2)), "rank 2")
                rank_two += 1
            else:
                orbits[canonical(c)] += 1
    check((rank_two, sum(orbits.values()), len(orbits)) == (576, 5472, 912)
          and set(orbits.values()) == {6}, "orbits")
    exceptions = []
    for c in sorted(orbits):
        r, u = rays(c)
        for e in (r, u):
            check(min(e) == 0 < max(e) and not any(mv(transpose(steps(c)), e)), "flux ray")
        A, _ = jet(c, flux(c, T, 1), (1, 1, 1))
        a, b, C = minors(A)
        # a1, a3, and H/(d1*d2*d3) = dot(a,b)-C + sum_{i!=j} a_i*b_j*d_i/d_j.
        check(all(poly(t).positive() for t in (*a, C)), "a1 and a3")
        terms = [dot(a, b)-C] + [a[i]*b[j] for i, j in permutations(range(3), 2)]
        if not any(poly(t).positive() for t in terms) or any(
                n < 0 for t in terms for n in poly(t).data.values()):
            exceptions.append(c)
    check(tuple(exceptions) == CYCLES[1:], "exceptional list")
    print("6048 labeled, 576 rank two, 5472 rank three. 912 orbits, 901 Hurwitz, 11 exceptional.")


def first(A, B):
    """Return P,D,N,b where 2*omega*l1 = P/(D*N), b = omega^2.
    Identities use tau^2=-b, q = u+tau*v, adj(tau I-A)[0,:] = p+tau*r.
    See the derivation in crnt_355_455_COMPLETION.md. No division in this function.
    """
    a, b, _ = char(A)
    J = adj(A)
    E = shift(A, a)
    F = shift(J, -b)
    G = shift(J, -4*b)
    u, v = transpose(F)[0], transpose(E)[0]
    p, r = F[0], E[0]
    uu, vv, uv = B(u, u), B(v, v), scale(2, B(u, v))
    m = mv(J, add(uu, scale(b, vv)))
    g = sub(uu, scale(b, vv))
    f = sub(mv(G, g), scale(2*b, mv(E, uv)))
    j = add(mv(G, uv), scale(2, mv(E, g)))
    # X0 + tau*X1 is 3*a*b*(a+2*tau) times the vector in the cubic formula.
    x, y = B(u, m), B(v, m)
    X0 = sub(scale(6, sub(scale(a, x), scale(2*b, y))),
             scale(a, add(B(u, f), scale(b, B(v, j)))))
    X1 = sub(scale(6, add(scale(a, y), scale(2, x))),
             scale(a, sub(B(u, j), B(v, f))))
    re = dot(p, X0)-b*dot(r, X1)
    im = dot(r, X0)+dot(p, X1)
    h = a*a-2*b
    R = -3*a*u[0]-h*v[0]
    I = h*u[0]-3*b*a*v[0]
    return re*R+im*I, 6*a*b*(b*R*R+I*I), dot(u, u)+b*dot(v, v), b


def coefficient(A, B):
    a, b, c = char(A)
    P, D, N, w2 = first(A, B)
    check(a > 0 and b == w2 > 0 and a*b == c and D > 0 and N > 0, "simple Hopf pair")
    return Q(P, D*N)


# Entries are (cycle, flux multipliers, inverse concentrations, a1, a2,
# partial derivative of H, numerator and denominator of 2*omega*l1).
TABLE = (
    (1, 14, 1, (6, 2, 1), 56, 336, 89376, -2133549, 53630),
    (2, 15, 1, (2, 3, 1), 9, 20, -12, -115182, 53429),
    (3, 10, 1, (Q(5, 2), 1, 2), 40, 25, 1850, -766476, 71825),
    (4, 57, 1, (1, 6, 1), 9, 76, -3, -6058342, 1400597),
    (5, 7, 1, (1, 4, 5), 70, 112, 22736, -1362313792, 22051905),
    (6, 15, 1, (2, 1, 1), 10, 24, -16, -1244, 651),
    (7, 26, 3, (26, 7, 9), 1638, 4056, 15765672, -60438327305148, 16699291675),
    (8, 16, 1, (280, 55, 42), 17160, 250880, 2297559040,
     -15322134499447047943372800, 18914393114157395647),
    (9, 1, 9, (3, 5, 3), 310, 324, 143248, -13126155381000, 336619836059),
    (10, 1, 6, (3, 5, 1), 90, 12, 8112, -666253377, 67508896),
    (11, 51, 1, (25, 1, 23), 1275, 2346, 3370896, -571217988725669, 55510887008716),
    (8, 16, 1, (27, 11, 20), 3432, 11520, 105500160, 116048654271138880, 71599678537491),
    (11, 51, 1, (720, 9, 212), 12720, 561816, 940777416,
     24303691691197578946728, 2848787022065664437),
)
# Index of d_j varied in the transverse test. None means vary the first flux multiplier.
AXIS = (None, 2, None, 0, None, 0, None, 1, 1, 2, 2, 2)


def table():
    signs = set()
    for i, s, t, d, a, b, derivative, num, den in TABLE:
        c = CYCLES[i]
        v = flux(c, s, t)
        k = rates(c, v, d)
        check(all(x.denominator == 1 for x in k), ("integer rates", i))
        state = check_point(c, d, k, v)
        A, B = jet(c, v, d)
        L = coefficient(A, B)
        check(char(A) == (a, b, a*b) and L == Q(num, den) != 0, ("table", i))
        cross_check(c, d, k, v, state, L)
        signs.add((i, L > 0))
        dd = list(d)
        if AXIS[i] is None:
            v = flux(c, s+T, t)
        else:
            dd[AXIS[i]] += T
        H = hurwitz(jet(c, v, dd)[0])
        check(H.coeff(0, 1) == derivative != 0, ("transverse", i))
        print(f"{i:2}  {LABELS[i]:16}  k={','.join(map(str,k))}  H'={derivative}  2w*l1={L}")
    check(signs == {(i, False) for i in range(1, 12)} | {(8, True), (11, True)}, "sign list")


def flagships():
    c = parse("X Y Z ZZ YZ")
    check(canonical(c) == CYCLES[3], "flagship label")
    v = (10, 1, 10, 1, 10)
    d = (Q(5, 2), 1, 2)
    k = (25, 1, 20, 4, 20)
    check(check_point(c, d, k, v) == (Q(2, 5), 1, Q(1, 2)), "flagship state")
    ds = (T*Q(1, 10), 1, 2)
    check(rates(c, v, ds) == (T, 1, 20, 4, 20), "flagship rates")
    J, _ = jet(c, v, ds)
    check(char(J) == (T+15, 5*T-100, 40*T) and hurwitz(J) == 5*(T-25)*(T+12), "flagship H")
    A, B = jet(c, v, d)
    check(A == ((-25, 10, 20), (25, -11, -16), (0, -9, -4)), "flagship A")
    check(coefficient(A, B)/10 == Q(-383238, 359125), "flagship l1")
    check(Q(-5*(25+12), 2*(40**2+25)) == Q(-37, 650), "flagship crossing")
    print("Flagship 3D: spectrum -40, +/-5i. Re lambda'=-37/650. l1=-383238/359125.")

    c = parse("XW YW ZW ZZ YZ", "XYZW")
    check(all(sum(z) == 2 for z in c) and all(sum(r) == 0 for r in steps(c)), "total mass")
    check(rays(tuple(s[:3] for s in c)) is not None, "mass rank")
    # At y=1 the Jacobian is affine in k1=T. At general y it scales by y.
    v0 = (200, 25, 200, 25, 200)
    ds = (T*Q(1, 40), 1, Q(6, 5), Q(1, 5))
    check(rates(c, v0, ds) == (T, 5, 48, 36, 240), "mass rates")
    J, _ = jet(c, v0, ds)
    check(char(J) == (325+5*T, 625*T-13600, 82000*T+480000), "mass cubic")
    check(hurwitz(J) == 3125*(T-32)*(T+49), "mass H")
    state = (15, 12, 10, 60)
    k = (32, 5, 48, 36, 240)
    d = tuple(Q(1, a) for a in state)
    v = scale(12**2, v0)
    check(check_point(c, d, k, v) == state and sum(state) == 97, "mass state")
    A, B = jet(c, v, d)
    check(A == ((-1440, 2880, 3360), (1500, -3120, -2580), (-540, -2640, -1260)), "mass A")
    check(char(A) == (5820, 960**2, 5820*960**2), "mass spectrum")
    L = coefficient(A, B)/(2*960)
    check(L == Q(-95697761, 38720618880), "mass l1")
    cross_check(c, d, k, v, state, L)
    deriv = 12**3*3125*(32+49)
    speed = Q(-deriv, 2*(5820**2+960**2))
    check(deriv == 437400000 and speed == Q(-12150, 1933), "mass crossing")
    d2, v2 = scale(60, d), scale(Q(1, 3600), v)
    check(sum(check_point(c, d2, k, v2)) == Q(97, 60), "rescaled mass")
    A2, B2 = jet(c, v2, d2)
    check(char(A2) == (97, 256, 24832) and coefficient(A2, B2)/32 == 3600*L, "rescaling")
    print(f"Mass 4D: spectrum on T=97 is -5820, +/-960i. H'={deriv}. Re lambda'={speed}. l1={L}.")


def reduce_quadratic(P, A, B, C):
    """At A*x^2+B*x+C=0 return L,M with L*x+M=A^(deg_x P-1)*P."""
    n = P.degree(2)
    check(n >= 1, "degree")
    L, M, factor = P.coeff(2, n), P.coeff(2, n-1), Poly(1)
    for k in reversed(range(n-1)):
        factor = factor*A
        L, M = A*M-B*L, factor*P.coeff(2, k)-C*L
    return L, M


def axial(i, x, y):
    j = AXIS[i]
    d = [1, 1, 1]
    d[j], d[(j+1) % 3] = x, y
    return tuple(d)


def universal_signs():
    """Exclude any other criticality changes, over full positive parameter spaces."""
    for i in (2, 4, 6):
        c = CYCLES[i]
        # d_z = 1. H(s,1,d) = h - s*g with h>0.
        d = (T, Y, 1)
        H = hurwitz(jet(c, flux(c, X, 1), d)[0])
        h, g = H.coeff(2, 0), -H.coeff(2, 1)
        check(H == h-X*g and h.positive(), ("linear H", i))
        check(g == {2: 2*T*Y, 4: T*(Y-T-2), 6: 8*T*Y}[i], ("g", i))
        if i == 4:
            d = (T, T+2+Y, 1)
            H = hurwitz(jet(c, flux(c, X, 1), d)[0])
            h, g = H.coeff(2, 0), -H.coeff(2, 1)
        check(g.positive() and h.positive(), "linear domain")
        J, B = jet(c, flux(c, h, g), d)
        P = first(J, B)[0]
        check(hurwitz(J) == 0 and (-P).positive(), ("linear case", i))
        print(f"Cycle {i}: negative terms P={len(P.data)}.")

    for i in (1, 3, 5, 7, 8, 9, 10, 11):
        c, j = CYCLES[i], AXIS[i]
        v = flux(c, 1, T) if i in (9, 10) else flux(c, T, 1)
        J0, _ = jet(c, v, (1, 1, 1))
        a, b, delta = minors(J0)
        l, r = (j+1) % 3, (j+2) % 3
        h, m, p, k = a[j], a[l]*Y+a[r], -b[j], b[l]+b[r]*Y
        check(all(poly(q).positive() for q in (h, m, k, delta)), ("positive data", i))
        check(p == (4*(T*T-6*T-4) if i in (8, 9) else T*(T-5)), ("minor", i))
        mixed = a[l]*b[l]+a[r]*b[r]-delta
        if i == 1:
            check(mixed == T*((T-1)**2+4), "mixed 1")
        else:
            check(poly(mixed).positive(), ("mixed", i))
        J, Bform = jet(c, v, axial(i, X, Y))
        A, B, C = h*k, m*k-(h*p+delta)*Y, -m*p*Y
        check(hurwitz(J) == A*X*X+B*X+C, ("quadratic H", i))
        if i in (8, 11):
            continue
        P = first(J, Bform)[0]
        L, M = reduce_quadratic(P, A, B, C)
        # Multiply the linear remainder by A*x + m*k - delta*y, reducing
        # at every step. This factor is positive for all x,y,t > 0.
        for _ in range(6):
            L, M = h*p*Y*L+A*M, -C*L+(m*k-delta*Y)*M
        if i == 9:
            L, M = L.fold_t(), M.fold_t()
        else:
            L, M = L.shift_t(5), M.shift_t(5)
        check((-L).positive() and (-M).positive(), ("global sign", i))
        print(f"Cycle {i}: negative terms L={len(L.data)}, M={len(M.data)}.")


# Closed dyadic intervals with integer endpoints in units of 2^-320.
# All rounded operations enclose their mathematical result, also for
# negative arguments. The sqrt operation is used only on positive inputs.
UNIT = 1 << 320


class Box:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        check(type(lo) is int and type(hi) is int and lo <= hi, "dyadic endpoints")
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, z):
        if type(z) is int:
            z = box(z)
        if not isinstance(z, Box):
            return NotImplemented
        return Box(self.lo+z.lo, self.hi+z.hi)

    __radd__ = __add__

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return -self + z

    def __mul__(self, z):
        if type(z) is int:
            z = box(z)
        if not isinstance(z, Box):
            return NotImplemented
        p = (self.lo*z.lo, self.lo*z.hi, self.hi*z.lo, self.hi*z.hi)
        return Box(min(p)//UNIT, -((-max(p))//UNIT))

    __rmul__ = __mul__

    def reciprocal(self):
        check(self.lo*self.hi > 0, "box excludes zero")
        return Box(UNIT**2//self.hi, -((-UNIT**2)//self.lo))

    def __truediv__(self, z):
        return self*box(z).reciprocal()

    def sqrt(self):
        check(self.lo > 0, "positive radicand")
        return Box(isqrt(self.lo*UNIT), isqrt(self.hi*UNIT)+1)

    def bounds(self, digits):
        return self.lo*10**digits//UNIT, -((-self.hi*10**digits)//UNIT)


def box(x):
    return x if isinstance(x, Box) else Box(UNIT*x)


class ComplexBox:
    __slots__ = ("re", "im")

    def __init__(self, a, b=0):
        self.re, self.im = box(a), box(b)

    def __add__(self, z):
        if isinstance(z, ComplexBox):
            return ComplexBox(self.re+z.re, self.im+z.im)
        return ComplexBox(self.re+z, self.im)

    __radd__ = __add__

    def __neg__(self):
        return ComplexBox(-self.re, -self.im)

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return -self + z

    def __mul__(self, z):
        a, b = self.re, self.im
        if isinstance(z, ComplexBox):
            return ComplexBox(a*z.re-b*z.im, a*z.im+b*z.re)
        return ComplexBox(a*z, b*z)

    __rmul__ = __mul__

    def conj(self):
        return ComplexBox(self.re, -self.im)

    def reciprocal(self):
        return self.conj()*(self.re*self.re+self.im*self.im).reciprocal()


def conj(v):
    return tuple(z.conj() for z in v)


def contains_zero(z):
    return z.lo <= 0 <= z.hi


def normal_form(A, B):
    """Ordinary power series (no factorials), q[0]=1.
    Return real parts of the resonant cubic and quintic coefficients.
    """
    a, b, _ = char(A)
    w = b.sqrt()
    tau = ComplexBox(0, w)
    # P+ = adj(tau I-A)/chi'(tau) = q*r, with row r and r*q=1.
    mat = [sub(scale(tau, e), row) for e, row in zip(
        ((1, 0, 0), (0, 1, 0), (0, 0, 1)), A)]
    F = adj(mat)
    q = scale(F[0][0].reciprocal(), transpose(F)[0])
    r = scale((2*tau*(a+tau)).reciprocal(), F[0])
    err = dot(r, q)-1
    check(contains_zero(err.re) and contains_zero(err.im), "projector normalization")
    qb, rb = conj(q), conj(r)
    h = {(1, 0): q, (0, 1): qb}
    g = {}
    for n in range(2, 6):
        for k in range(n//2+1):
            j = n-k
            d = j-k
            if n == 5 and d != 1:
                continue
            # R is the known part of f(h)-Dh*zdot at degree (j,k).
            R = ZERO
            for (l, t), hlt in h.items():
                target = j-l, k-t
                if target in h:
                    R = add(R, B(hlt, h[target]))
            R = scale(Box(UNIT//2), R)
            for m, gm in g.items():
                if (j-m, k-m) in h:
                    R = sub(R, scale((j-m)*gm+(k-m)*gm.conj(), h[j-m, k-m]))
            plus = dot(r, R)
            if d == 1:
                g[k] = plus
                if n == 5:
                    break
            # Partial inverse of d*tau I-A, omitting P+ in resonance.
            v1 = scale(plus, q)
            v2 = scale(dot(rb, R), qb)
            v3 = sub(sub(R, v1), v2)
            result = add(scale(((d+1)*tau).reciprocal(), v2),
                         scale((a+d*tau).reciprocal(), v3))
            if d != 1:
                result = add(result, scale(((d-1)*tau).reciprocal(), v1))
            h[j, k] = result
            if j != k:
                h[k, j] = conj(result)
    # Check cubic by an independent computation allowing for the q normalization.
    P, D, N, _ = first(A, B)
    check(D.lo > 0 and N.lo > 0, "cubic denominator")
    check(contains_zero(P*dot(q, qb).re - 2*D*N*g[1].re), "cubic consistency")
    return g[1].re, g[2].re


def cross_check(c, d, k, v, state, lyapunov):
    """Recover the jet by polarizing the original field, then check cubic sign."""
    A, B = jet(c, v, d)

    def field(u):
        if len(d) == 4:
            u = (*u, -sum(u))
        flows = [ki*mono(add(state, u), src) for ki, src in zip(k, c)]
        return mv(transpose(steps(c)), flows)[:3]

    for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
        z, w = field(e), field(scale(-1, e))
        check(sub(z, w) == scale(2, mv(A, e)) and add(z, w) == B(e, e), "polarization")
    dd = tuple(box(x.numerator)/x.denominator for x in d)
    cubic, _ = normal_form(*jet(c, v, dd))
    check(cubic.lo > 0 if lyapunov > 0 else cubic.hi < 0, "normal-form sign")


def gradient(f, y, x):
    """Partial derivatives of a two-variable polynomial on a box."""
    def powers(z, n):
        out = [box(1)]
        for _ in range(n):
            out.append(out[-1]*z)
        return out
    yp, xp = powers(y, f.degree(1)), powers(x, f.degree(2))
    fy, fx = box(0), box(0)
    for (i, j, k), v in f.data.items():
        check(i == 0, "specialize flux")
        if j:
            fy += v*j*yp[j-1]*xp[k]
        if k:
            fx += v*k*yp[j]*xp[k-1]
    return fy, fx


BRACKETS = {
    8: (16, 42964298447432984103437679288),
    11: (51, 4014517987169578141694565950917),
}


def bautin(i):
    s, num = BRACKETS[i]
    c, j = CYCLES[i], AXIS[i]
    v = flux(c, s, 1)
    J, Bform = jet(c, v, axial(i, X, Y))
    H, P = hurwitz(J), first(J, Bform)[0]
    a, b, delta = minors(jet(c, v, (1, 1, 1))[0])
    l, r = (j+1) % 3, (j+2) % 3

    def branch(y):
        h, m, k = a[j], a[l]*y+a[r], b[l]+b[r]*y
        A, B, C = h*k, m*k+(h*b[j]-delta)*y, m*b[j]*y
        check(A.lo > 0 and C.hi < 0, "one positive root")
        x = ((B*B-4*A*C).sqrt()-B)/(2*A)
        check(x.lo > 0, "positive d")
        J, Bform = jet(c, v, axial(i, x, y))
        a1, a2, a3 = char(J)
        check(a1.lo > 0 and a2.lo > 0 and contains_zero(a1*a2-a3), "Hopf interval")
        return x, J, Bform

    unit = UNIT >> 96
    y = Box(num*unit, (num+1)*unit)
    for v0, sign in ((y.lo, -1), (y.hi, 1)):
        _, M, F = branch(Box(v0))
        p, d, n, _ = first(M, F)
        check((sign*p).lo > 0 and d.lo > 0 and n.lo > 0, ("bracket", i))
    x, A, B = branch(y)
    Hy, Hx = gradient(H, y, x)
    Py, Px = gradient(P, y, x)
    deriv = Py-Px*Hy/Hx
    check(Hx.lo > 0 and deriv.lo > 0, ("independent crossings", i))
    exponent = {8: 22, 11: 42}[i]
    check(Hx.bounds(0) == {8: (97046, 97047), 11: (7074283, 7074284)}[i], "Hx bounds")
    check(deriv.lo > UNIT*10**exponent, "derivative bound")
    print(f"Cycle {i}: Hx in {Hx.bounds(0)}, dP/dy > 10^{exponent}.")
    cubic, quintic = normal_form(A, B)
    print(f"Cycle {i}: Re(g21) in {cubic.bounds(14)} / 10^14, Re(g32) in {quintic.bounds(12)} / 10^12.")
    check(contains_zero(cubic) and not contains_zero(quintic), ("quintic", i))
    low, high = {8: (-2, -1), 11: (-173879608, -173879607)}[i]
    check(low*UNIT < quintic.lo and quintic.hi < high*UNIT, "reported quintic range")


def main():
    classify()
    table()
    flagships()
    universal_signs()
    for i in BRACKETS:
        bautin(i)
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"Peak RSS (Linux, KiB) {peak}")
    print("PASS. 901 stable, 11 Hopf, 0 undecided. 11 supercritical examples.")
    print("Exactly 2 cycles with Bautin points (8 and 11). 0 failures.")


if __name__ == "__main__":
    main()
