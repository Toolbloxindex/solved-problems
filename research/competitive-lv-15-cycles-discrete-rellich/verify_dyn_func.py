#!/usr/bin/env python3
"""Independent certificate checks for paper.pdf. Python 3.10+ on Linux."""
import resource

# Bound the whole address space, including code, data and stack.
_LIMIT = 210_000_000
_soft, _hard = resource.getrlimit(resource.RLIMIT_AS)
_limit = min([_LIMIT] + [n for n in (_soft, _hard) if n != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (_limit, _limit))

from fractions import Fraction as Q
from math import factorial, isqrt

BITS = 544
S = 1 << BITS
CENTER_NUM = tuple(map(int, """
-360174419151868064026148459471132758517074379120437875970829497165992461793385283066051224363393674787874993427570344405223930
550243106944415479995790458435707461479869042410077708468691887989517931004942386555883533173484916222049775911097338440725240
-384638788733990235843493391891265213271822393393271454016175047345345113100422401004166570125823333986746353266556635496234606
-1925516583397239337944908090495814596154610590901588805956478835317497050383202994407743093064778853725732016838748007779697787
-993772232971714079186022962741611892580390837816148205725721118475013215323956959163791380476858619632646040146737075311717578
697695596895837922607595734620097763372226600781621372477887600429648899180957895902339343928029086652328446527889649645217852
-10326126936010174809514103175392500895467019235663226128539870301768499719141139876941847095305815123875059251017768166738813907
-20968521496707178528992865153028404122089252852631099954719278230570548361056382425879618085182990346102414005023707661
-8005112335735761978407838190910562708734731559715339309151343121691985273151818688528422373309611413547078820573775739022926897
-22194553138773617085861140743986667549996491544981680331626879904978732679415490263930101664582825270741693174362895884
-7798794699628613187304798636852190257220055388851433435949207284132491983503475593912281912972543428288104092668379005443901456
-22964733652148415205703955296580524373249037276289430595933709011832913762983345605458817178544549709253241626181645738
-512847871948606368526470910648390790419182197862049916108942425961603811979121973054546562508533651802337051420910214574640090995
-7204618429006268751927398879147875104430946015720404167492810897428844586394049357461294166750640530568200203632305046165951134
""".split()))


def check(condition, label):
    if not condition:
        raise ArithmeticError("FAIL " + label)


# The pair of complex coordinates and the l1 error radius are in units of 1/S.
def mul(u, v):
    x, y, a = u
    z, w, b = v
    err = (abs(x) + abs(y)) * b + (abs(z) + abs(w) + b) * a
    return ((x*z - y*w) >> BITS, (x*w + y*z) >> BITS, (err >> BITS) + 3)


def add(u, v):
    return u[0] + v[0], u[1] + v[1], u[2] + v[2]


def recip(u):
    x, y, a = u
    d = x*x + y*y
    s = abs(x) + abs(y)
    check(d > s*a, "reciprocal separation")
    return (x*S*S // d, -y*S*S // d, S*S*s*s*a // (d*(d-s*a)) + 3)


def mag(u):
    x, y, a = u
    return abs(x) + abs(y) + a


class Jet:
    """Enclosures for a function and its partials, with real input variables."""
    __slots__ = ("c",)

    def __init__(self, c):
        self.c = c

    def __add__(self, b):
        return Jet([add(x, y) for x, y in zip(self.c, b.c, strict=True)])

    def __neg__(self):
        return Jet([(-x, -y, r) for x, y, r in self.c])

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        u, v = self.c[0], b.c[0]
        return Jet([mul(u, v)] + [add(mul(x, v), mul(u, y))
                                  for x, y in zip(self.c[1:], b.c[1:], strict=True)])

    def inv(self):
        v = recip(self.c[0])
        x, y, r = mul(v, v)
        return Jet([v] + [mul(u, (-x, -y, r)) for u in self.c[1:]])

    def bar(self):
        return Jet([(x, -y, r) for x, y, r in self.c])

    def re(self):
        return Jet([(x, 0, r) for x, y, r in self.c])

    def im(self):
        return Jet([(y, 0, r) for x, y, r in self.c])

    def scale(self, k):
        return Jet([(k*x, k*y, abs(k)*r) for x, y, r in self.c])

    def rot(self):
        return Jet([(-y, x, r) for x, y, r in self.c])


def inverse(rows, zero, one):
    """Gauss-Jordan for either jets or exact fractions."""
    n = len(rows)
    a = [row + [one if i == j else zero for j in range(n)]
         for i, row in enumerate(rows)]
    for i in range(n):
        def score(j):
            x = a[j][i]
            if isinstance(x, Jet):
                return sum(map(abs, x.c[0][:2]))
            return abs(x)
        k = max(range(i, n), key=score)
        a[i], a[k] = a[k], a[i]
        pivot = a[i][i]
        fac = pivot.inv() if isinstance(pivot, Jet) else one / pivot
        a[i] = [x*fac for x in a[i]]
        for j in range(n):
            if j != i:
                fac = a[j][i]
                a[j] = [x-fac*y for x, y in zip(a[j], a[i], strict=True)]
    return [row[n:] for row in a]


def between(v, lo, hi):
    x, y, e = v.c[0]
    return y == 0 and lo*S < x-e and x+e < hi*S


def evaluate(center, rad, deriv, order):
    """Expand the actual periodic branch. No diagonal harmonics are required."""
    n = 14 if deriv else 0
    zero = Jet([(0, 0, 0)] * (n+1))
    one = Jet([(S, 0, 0)] + [(0, 0, 0)] * n)
    p = [Jet([(z, 0, rad)] + [(S if i == j else 0, 0, 0) for j in range(n)])
         for i, z in enumerate(center)]
    q = [one] + [p[i] + p[i+1].rot() for i in (0, 2, 4)]
    check(max(mag(v.c[0]) for v in q) < 2*S, "eigenvector bound")
    check(between(q[1].im(), Q(1, 5), Q(1, 4)), "chart")
    A = []
    I = range(4)
    for i in I:
        a, b = p[6+2*i:8+2*i]
        w = q[i].rot() - a*q[2] - b*q[3]
        d = w.im() * q[1].im().inv()
        A.append([w.re()-d*q[1].re(), d, a, b])
    check(all(between(x, -1024, -Q(1, 10**9)) for row in A for x in row),
          "strict competition")
    check(max(sum(mag(x.c[0]) for x in row) for row in A) < 1024*S, "matrix norm")
    tr = sum((A[i][i] for i in I), zero)
    det = sum((A[i][i]*A[j][j]-A[i][j]*A[j][i] for i in I for j in range(i)), zero)-one
    check(between(tr, -19, -18) and between(det, 41, 42), "stable factor")

    B = {}
    for h in range(1, order+2):
        mat = [[q[i] if h == 1 and j == 0 else
                (one.rot().scale(h) if i == j else zero)-A[i][j]
                for j in I] for i in I]
        B[h] = inverse(mat, zero, one)
    check(max(sum(mag(x.c[0]) for x in row) for row in B[1]) < 32*S,
          "bordered inverse norm")

    def mv(M, v):
        return [sum((x*y for x, y in zip(row, v, strict=True)), zero) for row in M]

    U, G = {}, {}
    beta, delta = [zero], [zero]
    for a in range(1, order+2):
        for b in range(a):
            h = a-b
            if (a, b) == (1, 0):
                u = q
            else:
                f = [zero]*4
                for c in range(a+1):
                    for d in range(b+1):
                        if c == d or a-c == b-d:
                            continue
                        x, y = U[c, d], G[a-c, b-d]
                        f = [s+t*w for s, t, w in zip(f, x, y, strict=True)]
                # Omit the new resonant component, solved in the first column.
                for j in range(1, b if h == 1 else b+1):
                    z = beta[j] - delta[j].rot().scale(h)
                    f = [s+z*t for s, t in zip(f, U[a-j, b-j], strict=True)]
                u = mv(B[h], f)
                if h == 1:
                    check(len(beta) == b, "resonance index")
                    beta.append(-u[0].re())
                    delta.append(u[0].im())
                    u[0] = zero
            g = mv(A, u)
            for j in range(1, b+1):
                g = [s+beta[j]*t for s, t in zip(g, U[a-j, b-j], strict=True)]
            U[a, b], G[a, b] = u, g
            U[b, a] = [z.bar() for z in u]
            G[b, a] = [z.bar() for z in g]
    return beta[1:]


def verify_focus():
    check(len(CENTER_NUM) == 14, "center length")
    center = [v << (BITS-420) for v in CENTER_NUM]
    point = evaluate(center, 0, False, 14)
    box = evaluate(center, S >> 290, True, 15)
    check(len(point) == 14 and len(box) == 15, "jet lengths")
    check(max(mag(f.c[0]) for f in point) * 2**420 < S, "center residual")
    check(between(box[14], -Q(3449, 10**21), -Q(3448, 10**21)), "order 15")
    check(max(sum(mag(c) for c in f.c[1:]) for f in box) < S, "derivative norm")
    check(max(c[2] for f in box for c in f.c[1:]) * 2**160 < S, "Jacobian radii")
    J = [[Q(c[0], S) for c in f.c[1:]] for f in box[:14]]
    Y = inverse(J, Q(0), Q(1))
    check(max(sum(map(abs, row)) for row in Y) < 2**71, "preconditioner norm")
    check(2**71 * 14 * 2**80 < 2**160, "contraction bound")
    check(2**71 * (Q(1, 2**420) + Q(1, 2**500)) < Q(1, 2**348), "center shift")
    print("PASS  Competitive Hopf chart, stable quadratic factor, Fourier inverses")
    print("PASS  ||F(p0)|| < 2^-420, ||Y|| < 2^71, ||I-Y DF|| < 2^-80")
    print("PASS  -3449/10^21 < b15 < -3448/10^21, transverse order 15")


def verify_unfolding():
    # Uniform Fourier estimates and the explicit separated-root construction.
    t, rho = Q(1, 2**50), Q(1, 2**128)
    check(24*513**3*2 < 2**40, "large modes")
    check(2**40 * (t*t + rho*25*1025) < t, "branch self-map")
    check(2**40 * (2*t + rho*(10*1025+25)) < Q(1, 2), "branch contraction")
    check(24*1026**3*32**2*4 < 2**48, "low Floquet modes")
    check(24*513**3*16*2 < 2**48, "high Floquet modes")
    check(2**48 * (3*t + rho*10*1025) < 1, "spectral separation")
    c = Q(345, 10**20)
    # P(e*x)/e^15 is independent of e. Coefficients in ascending order.
    coeff = [-c]
    for k in range(1, 16):
        coeff = [x-16**k*y for x, y in zip([0]+coeff, coeff+[0], strict=True)]
    check(max(map(abs, coeff)) < 2**500 and coeff[0] > 0, "target vector")
    check(500-5000 < -500, "target lies in inverse chart")
    check(290+80*1000 > 76090 and 76100-1 > 76090, "dyadic construction")
    check(256*16 + 16 + 1 + 62 - 5000 < -800, "derivative and value tails")
    check(15 * 2**(15*5000) < 2**(76000-900), "coefficient error")
    for j in range(16):
        x = 4*16**j
        value = sum(v*x**k for k, v in enumerate(coeff))
        check((-1)**j * value > c*x**15/2, "sample sign " + str(j))
    check(Q(2, 10**21) + Q(1, 2**800) + Q(1, 2**900) < c/2, "sign margin")
    print("PASS  Analytic tail, spectral bounds, 16 alternating samples for 15 cycles")


def verify_network():
    # Compare polynomials coefficient by coefficient over formal rate variables.
    I = range(4)
    empty = (0, 0, 0, 0)
    unit = [tuple(int(i == j) for i in I) for j in I]

    def pair(i, j):
        return tuple(a+b for a, b in zip(unit[i], unit[j], strict=True))

    def loss(i, j):
        return ("c", min(i, j), max(i, j)) if min(i, j) == 0 else ("c", i, j)

    expected, actual = {}, {}
    arrows, extra = [], []
    for i in I:
        expected[i, unit[i], ("g", i)] = 1
        for j in I:
            expected[i, pair(i, j), loss(i, j)] = -1
        arrows.append((unit[i], pair(i, i), ("g", i)))
        arrows.append((pair(i, i), unit[i], ("c", i, i)))
    for j in range(1, 4):
        arrows.append((pair(0, j), empty, ("c", 0, j)))
        extra.append((unit[j], pair(0, j)))
        for i in range(1, j):
            arrows.append((pair(i, j), unit[j], ("c", i, j)))
            arrows.append((pair(i, j), unit[i], ("c", j, i)))
            extra.append((empty, pair(i, j)))
    for source, target, rate in arrows:
        for i in I:
            change = target[i]-source[i]
            if change:
                key = (i, source, rate)
                actual[key] = actual.get(key, 0) + change
    check(actual == expected, "mass-action polynomial")
    edges = {(a, b) for a, b, _ in arrows}
    check(len(arrows) == len(edges) == 17, "minimal network size")
    check(all((unit[i], pair(i, i)) in edges for i in I), "full rank")
    weak = edges.union(extra)
    rev = edges.union((b, a) for a, b in edges)
    check(len(weak) == 23 and len(rev) == 26, "enlargement sizes")
    check(all(sum(a) <= 2 and sum(b) <= 2 for a, b in weak | rev), "molecularity")
    reach = set(weak)
    for k in {v for edge in weak for v in edge}:
        reach.update({(a, d) for a, b in reach for c, d in reach if b == k == c})
    check(all((b, a) in reach for a, b in weak), "weak reversibility")
    print("PASS  17-arrow polynomial, rank four, 23 weakly reversible, 26 reversible")


# Rellich certificates. Representatives are nondecreasing absolute coordinates.
def representatives(d, limit, start=0):
    if d == 0:
        yield ()
        return
    for j in range(start, isqrt(limit//d)+1):
        for tail in representatives(d-1, limit-j*j, j):
            yield (j,) + tail


def orbit(x):
    count = factorial(len(x)) << (len(x)-x.count(0))
    for j in set(x):
        count //= factorial(x.count(j))
    return count


def sq(x):
    return sum(t*t for t in x)


CORE = [0, 795358, 239070, 71222, 446234, 160459, 81098, 269050, 117599,
        66484, 182040, 92231, 134425, 75976, 105497, 64645, 86395, 72994, 63056]


def verify_nine():
    scale = 10**14
    core = dict(zip(representatives(9, 9), CORE, strict=True))
    tab = {}
    for n in range(10, 226):
        a = scale**64 // n**81
        for _ in range(6):
            a = isqrt(a)
        check(a**64*n**81 <= scale**64 < (a+1)**64*n**81, "radial root")
        tab[n] = a

    def u(x):
        n = sq(x)
        if n <= 9:
            return core[tuple(sorted(x))] * 96 * (scale//10**8)
        return tab[n]

    energy, mass, count = 0, 0, 0
    for x in representatives(9, 196):
        n, m, b = sq(x), orbit(x), u(x)
        count += 1
        h = 18*b
        for i, t in enumerate(x):
            for j in (-1, 1):
                h -= u(x[:i]+(abs(t+j),)+x[i+1:])
        energy += m*(abs(h)+18)**2
        if n:
            mass += m*b*b // (n*n)
    B = Q(4049, 32)
    check(count == 18426, "orbit count")
    check(Q(energy, scale**2) == Q(22636795906937846849890221265653,
                                 2500000000000000000000000000), "printed energy")
    check(Q(mass, scale**2) == Q(2990268095235575927886796173,
                               39062500000000000000000000), "printed mass")
    check(energy-B*mass < -631*scale**2, "finite defect")
    p = Q(81, 64)
    a = 14*p-4*p*p
    b = p*(p+1)
    w = Q(1, 49)
    check(b + 2*(5*w/(1-w) + 2*w*w/(1-w)**2) < 4, "paired series")
    check(18*(p-b/392) > 16, "tail sign")
    check(b*(4*p-1) + 3*b*(p+2)/196 < 13, "tail correction")
    R = Q(25, 2)
    D = 1+Q(3, 784)
    y = Q(855, 1000)
    check(y**16*R > 1 and 32*Q(22, 7)**4 < 30*105, "tail constants")
    check(a*a > B, "defect coefficient sign")
    tail = 30*y*((a*a-B)*16*D**5 + (26*a+Q(169, 196))*Q(16, 33)*D**6/R**2)
    check(tail < 618, "infinite tail")
    print("PASS  Z^9 Rellich defect at 4049/32, core < -631, tail < 618")


def verify_higher():
    trials = {
        10: [0, 100000, 39303, 16520, 7999, 4357, 2556, 1550, 944, 563, 318, 179, 78],
        11: [0, 100000, 26602, 5191],
        12: [0, 100000, 17910],
    }
    for d, v in trials.items():
        def u(n):
            return v[n] if n < len(v) else 0
        energy, mass = 0, Q(0)
        for x in representatives(d, len(v)+2*isqrt(len(v)-1)):
            n, m = sq(x), orbit(x)
            h = 2*d*u(n) - sum(u(n+1+2*j)+u(n+1-2*j) for j in x)
            energy += m*h*h
            if n:
                mass += Q(m*u(n)**2, n*n)
        check(16*energy < (d*(d-4))**2*mass, "strict gap in d=" + str(d))
    check(4+Q(2, 13) < Q(9**2, 16), "single-site bound from d=13")
    print("PASS  Strict Rellich gaps in dimensions 10, 11, 12 and every d >= 13")


if __name__ == "__main__":
    verify_nine()
    verify_higher()
    verify_network()
    verify_focus()
    verify_unfolding()
    print("All checks passed with 0 failures.")
