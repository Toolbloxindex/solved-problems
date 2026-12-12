#!/usr/bin/env python3
"""Exact complex CHSH certificates. Run with Python 3.10+ and no packages.
All data are integers. No solver, tolerance, network or file input is used.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def tr(a):
    return [list(row) for row in zip(*a, strict=True)]


def mm(a, b):
    bt = tr(b)
    check(len(a[0]) == len(b), "bad matrix product")
    return [
        [sum(x * y for x, y in zip(row, col, strict=True) if x and y) for col in bt] for row in a
    ]


def diag(n, d=1):
    return [[d if i == j else 0 for j in range(n)] for i in range(n)]


def plus(a, b, t=1):
    return [[x + t * y for x, y in zip(u, v, strict=True)] for u, v in zip(a, b, strict=True)]


def scale(a, t):
    return [[t * x for x in row] for row in a]


def unpack(n, entries):
    check(len(entries) == n * (n + 1) // 2, "wrong triangle length")
    z = diag(n, 0)
    k = 0
    for i in range(n):
        for j in range(i, n):
            z[j][i] = z[i][j] = entries[k]
            k += 1
    return z


def minors(a):
    """Fraction-free symmetric Bareiss elimination, all leading minors."""
    b = [row[:] for row in a]
    n = len(b)
    check(b == tr(b), "matrix is not symmetric")
    prev = 1
    for k in range(n):
        d = b[k][k]
        yield d
        check(d != 0, "zero pivot")
        for i in range(k + 1, n):
            for j in range(i, n):
                t = b[i][j] * d - b[i][k] * b[k][j]
                check(type(t) is int and type(prev) is int, "integer matrix required")
                x, rem = divmod(t, prev)
                check(rem == 0, "inexact division")
                b[i][j] = b[j][i] = x
        prev = d


class K:
    """(a + b sqrt(2) + c sqrt(5) + d sqrt(10))/h in the positive embedding."""

    __slots__ = ("v",)

    def __init__(self, a, b=0, c=0, d=0, h=1):
        if not h:
            raise ZeroDivisionError
        g = gcd(a, b, c, d, h)
        g = g if h > 0 else -g
        self.v = a // g, b // g, c // g, d // g, h // g

    def __repr__(self):
        return "K" + repr(self.v)

    def __bool__(self):
        return any(self.v[:4])

    def __eq__(self, x):
        if type(x) is int:
            return self.v == (x, 0, 0, 0, 1)
        return isinstance(x, K) and self.v == x.v

    def __neg__(self):
        a, b, c, d, h = self.v
        return K(-a, -b, -c, -d, h)

    def __add__(self, x):
        a, b, c, d, h = self.v
        if type(x) is int:
            return K(a + h * x, b, c, d, h)
        A, B, C, D, H = x.v
        return K(a * H + A * h, b * H + B * h, c * H + C * h, d * H + D * h, h * H)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return x + (-self)

    def __mul__(self, x):
        a, b, c, d, h = self.v
        if type(x) is int:
            return K(a * x, b * x, c * x, d * x, h)
        A, B, C, D, H = x.v
        return K(
            a * A + 2 * b * B + 5 * c * C + 10 * d * D,
            a * B + b * A + 5 * (c * D + d * C),
            a * C + c * A + 2 * (b * D + d * B),
            a * D + d * A + b * C + c * B,
            h * H,
        )

    __rmul__ = __mul__

    def __truediv__(self, x):
        if type(x) is int:
            a, b, c, d, h = self.v
            return K(a, b, c, d, h * x)
        a, b, c, d, h = x.v
        # First take the norm over sqrt(5), then over sqrt(2).
        u = a * a + 2 * b * b - 5 * c * c - 10 * d * d
        v = 2 * a * b - 10 * c * d
        return self * K(a, b, -c, -d) * K(h * u, -h * v, 0, 0, u * u - 2 * v * v)

    def __rtruediv__(self, x):
        return K(x) / self

    def positive_box(self):
        # Bilinear interpolation at four rational corners certifies the sign.
        a, b, c, d, h = self.v
        D = 10**40
        l, m = isqrt(2 * D * D), isqrt(5 * D * D)
        return all(
            a * D * D + b * x * D + c * y * D + d * x * y > 0
            for x, y in product((l, l + 1), (m, m + 1))
        )


R2, R5 = K(0, 1), K(0, 0, 1)
BEST5 = (2 + 5 * R2 + R5) / 4

# A word is an ordered pair of reduced local words in C_N * C_N.
# Each local syllable stores (setting, exponent). The empty word is the unit.
UNIT = ((), ())


def local(a, b, n):
    out = list(a)
    for i, r in b:
        if out and out[-1][0] == i:
            r += out.pop()[1]
            if n:
                r %= n
        if r:
            out.append((i, r))
    return tuple(out)


def mul(w, v, n):
    return local(w[0], v[0], n), local(w[1], v[1], n)


def dag(w, n):
    return tuple(tuple((i, (-r) % n if n else -r) for i, r in a[::-1]) for a in w)


def single(x, y):
    return (((x, 1),), ((y, 1),))


def terms():
    for x, y in product(range(2), repeat=2):
        yield single(x, y), 1 - 2 * x * y


def support(p):
    return {w: x for w, x in p.items() if x}


# N = 3. Work in the group algebra with scalars a+b*tau, tau^2=-3.
# Replace BOTH real letters in each setting by Fourier powers before
# multiplying. This uses no c,s rewrite rules from the input verifier.
def pairmul(z, w):
    a, b = z
    c, d = w
    return (a * c - 3 * b * d, a * d + b * c)


def fourier3():
    f = [[((), (6, 0))]]
    for x in range(2):
        f.append([(((x, 1),), (3, 0)), (((x, 2),), (3, 0))])
        f.append([(((x, 1),), (0, -1)), (((x, 2),), (0, 1))])
    return [{(a, b): pairmul(x, y) for a, x in u for b, y in v} for u, v in product(f, repeat=2)]


def verify_symmetry():
    def rot(s):
        z = diag(5, 0)
        z[0][0] = 2
        for i in [1, 3]:
            z[i][i] = z[i + 1][i + 1] = -1
            z[i][i + 1], z[i + 1][i] = -3 * s, s
        return z

    a, b = rot(1), rot(-1)
    g = [[Q(a[i // 5][j // 5] * b[i % 5][j % 5], 4) for j in range(25)] for i in range(25)]
    p = [diag(25)[5 * (i % 5) + i // 5] for i in range(25)]
    g2 = mm(g, g)
    check(mm(g, g2) == diag(25) and mm(mm(p, g), p) == g2, "S3 relations")
    va, vb, vp, vm = (DATA3[key] for key in ("V_A", "V_B", "V_Cp", "V_Cm"))
    v = va + vb + vp + vm
    check(list(map(len, (va, vb, vp, vm))) == [7, 2, 8, 8], "ranks")
    check(all(d > 0 for d in minors(mm(v, tr(v)))), "basis")
    check(mm(v, p) == va + scale(vb, -1) + vp + scale(vm, -1), "swap")
    check(
        mm(va + vb, g) == va + vb
        and mm(vp, plus(g, g2, -1)) == vm
        and mm(vp, plus(g, g2)) == scale(vp, -1),
        "gauge basis",
    )


def target3(power, c, a, b):
    # target c I - a X - b Y
    dest = {(power, UNIT, 0): Q(c)}
    for w, h in terms():
        for v, s in [(w, 1), (dag(w, 3), -1)]:
            dest[power, v, 0] = -Q(h * a, 2)
            dest[power, v, 1] = Q(s * h * b, 6)
    return support(dest)


def add3(out, sector, w, degree, numer, den, loc):
    # Integer real and tau parts of W^T ((1,m,...) tensor V) (36 b).
    basis = fourier3()
    group = list(dict.fromkeys(t for row in basis for t in row))
    check(len(group) == 25, "Fourier basis")
    components = [[[row.get(t, (0, 0))[j] for t in group] for row in basis] for j in (0, 1)]
    parts = [[("V_A", 1)], [("V_B", 1)], [("V_Cp", 1), ("V_Cm", 3)]][sector]
    for key, div in parts:
        v = DATA3[key]
        size = len(v)
        check(
            len(w) == (degree + 1) * size and all(len(row) == len(numer) for row in w),
            "W dimensions",
        )
        check(all(type(t) is int for row in v + w for t in row), "noninteger transform")
        cols = []
        for f in components:
            vf = mm(v, f)
            cols.append([mm(tr(w[j * size : (j + 1) * size]), vf) for j in range(degree + 1)])
        real, imag = cols
        norm = den * 36**2 * div
        partial = defaultdict(int)
        for j in range(degree + 1):
            u, vv = mm(numer, real[j]), mm(numer, imag[j])
            for i in range(degree + 1):
                re = plus(mm(tr(real[i]), u), mm(tr(imag[i]), vv), 3)
                im = plus(mm(tr(real[i]), vv), mm(tr(imag[i]), u), -1)
                for k, word in enumerate(group):
                    adj = dag(word, 3)
                    for h, last in enumerate(group):
                        t = mul(adj, last, 3)
                        partial[i + j, t, 0] += re[k][h]
                        partial[i + j, t, 1] += im[k][h]
        for (j, t, k), x in partial.items():
            if x:
                for i, y in enumerate(loc):
                    out[i + j, t, k] += Q(x, norm) * y


def identity_e():
    one = {UNIT: (1, 0)}

    def star(p):
        return {dag(w, 3): (a, -b) for w, (a, b) in p.items()}

    def square(p):
        z = defaultdict(int)
        for a, t in star(p).items():
            for b, u in p.items():
                for j, val in enumerate(pairmul(t, u)):
                    z[0, mul(a, b, 3), j] += val
        return support(z)

    total = defaultdict(int)
    for w, h in terms():
        p = {UNIT: (Q(1, 3), 0), w: (Q(-1, 6), Q(1, 6)), dag(w, 3): (Q(-1, 6), Q(-1, 6))}
        for comp in [False, True]:
            q = (
                {v: tuple(one.get(v, (0, 0))[j] - x for j, x in enumerate(z)) for v, z in p.items()}
                if comp
                else p
            )
            check(q == star(q), "self-adjoint projection")
            sq = square(q)
            check(
                sq == support({(0, v, j): x for v, z in q.items() for j, x in enumerate(z)}),
                "idempotent",
            )
            if comp == (h < 0):
                for v, x in sq.items():
                    total[v] += 3 * x
    check(support(total) == target3(0, 5, 1, 3), "E")


def check3():
    verify_symmetry()
    sizes = dict(A=[7, 2, 8], B=[12, 7, 6, 4, 15, 8], C=[0, 0, 8], D=[6, 2, 7])
    fixed = dict(A=(Q(21, 8), 1, 0), C=(Q(151, 50), 1, 1), D=(10, 3, 4))
    g = [Q(-247, 200), Q(-9, 4), -1]
    count = 0
    for name, dims in sizes.items():
        dest = defaultdict(int)
        for i, (r, packed) in enumerate(zip(dims, DATA3["Cert" + name], strict=True)):
            if not r:
                check(packed is None, "absent block")
                continue
            n, den, entries = packed
            check(
                n == r and type(den) is int and den > 0 and all(type(x) is int for x in entries),
                "packed block",
            )
            numer = unpack(n, entries)
            check(all(d > 0 for d in minors(numer)), (name, i, "Sylvester"))
            count += n
            if name == "B":
                s, w, deg, loc = i // 2, DATA3["WB"][i], 2 - i % 2, g if i % 2 else [1]
            else:
                s, w, deg, loc = i, DATA3["WD"][i] if name == "D" else diag(n), 0, [1]
            check(all(d > 0 for d in minors(mm(tr(w), w))), "column rank")
            add3(dest, s, w, deg, numer, den, loc)
            if name == "B" and i == 5:
                check(
                    den == 672000000000 and entries[16] == numer[2][3] == -15818140800, "B5 patch"
                )
                bad = entries[:]
                bad[16] = -1581814080
                old = unpack(n, bad)
                lead = list(minors(old))
                check(min(lead[:6]) > 0 > lead[6], "old seventh minor")
                defect = defaultdict(int)
                add3(defect, s, w, deg, plus(old, numer, -1), den, loc)
                check(
                    len(support(defect)) == 298
                    and defect[0, UNIT, 0] == Q(-31919454567, 2500000000),
                    "transcription defect",
                )
                print(
                    "N=3   original B[5] rejected, seventh minor negative,",
                    len(support(defect)),
                    "nonzero scalar residuals",
                )
        if name == "B":
            rhs = {}
            for j, args in enumerate([(7, -2, 3), (0, -6, -12), (21, 6, -9), (0, 0, 0), (0, 0, 0)]):
                rhs.update(target3(j, *args))
        else:
            rhs = target3(0, *fixed[name])
        check(support(dest) == rhs, ("N=3 identity", name))
        print(
            "N=3  ",
            name,
            "block sizes",
            [n for n in dims if n],
            "all minors positive, zero word residual",
        )
    identity_e()
    print("N=3   E verified, 13 Gram blocks,", count, "positive leading minors")


def f3(m):
    return 36 * m**3 + 9 * m**2 - 36 * m - 1


def a3(m):
    return 6 * m * m - 6 * m - 2


def b3(m):
    return 1 - 4 * m - 3 * m * m


def d3(m):
    return 1 + 3 * m * m


def geometry3():
    lo, hi = Q(-13, 10), Q(-19, 20)
    l, r = Q(-1121, 1000), Q(-28, 25)
    check(lo < l < r < hi < Q(-2, 3) and f3(l) < 0 < f3(r), "root bracket")
    check(all(f3(x) % 5 for x in range(5)), "irreducibility mod 5")
    check(a3(hi) == Q(1823, 200) > 0 and d3(l) < 5, "denominators")
    check(lo * hi == Q(247, 200) and lo + hi == Q(-9, 4), "localizer")
    # Polynomial identity testing. Each degree is at most four.
    for m in range(5):
        a, b, d = a3(m), b3(m), d3(m)
        check(a * a + 3 * b * b == 7 * d * d and b - d == m * (a - 2 * d), "ellipse and line")
        check((-4 - 6 * m) * a - b * (12 * m - 6) == 14 * d, "slope derivative")
        check(108 * m * m + 18 * m - 36 == 18 * (3 * m + 2) * (2 * m - 1), "cubic derivative")
        # A row combination forces f(m) I to vanish at interior contact.
        w = DATA3["WB"][1]
        weights = [
            -m * (m + 3),
            0,
            -m * (3 * m + 2),
            0,
            2 - 4 * m,
            (2 * m - 1) * (3 * m + 2),
            -3 * m - 2,
        ]
        check(
            mm(plus(w[:7], w[7:], m), tr([weights])) == tr([[2 * f3(m)] + [0] * 6]),
            "contact eliminant",
        )
    u, v = b3(lo) / a3(lo), b3(hi) / a3(hi)
    check(u == Q(113, 1594) and v == Q(837, 3646) and 3 * v * v < 1, "end slopes")
    cuts = [0, u, v, Q(47, 104), Q(1, 2), 1]
    check(all(x < y for x, y in zip(cuts, cuts[1:])), "gap in sector coverage")
    for j, (A, B, C) in {0: (8, 0, 21), 2: (50, 50, 151), 3: (3, 4, 10), 4: (1, 3, 5)}.items():
        for t in cuts[j : j + 2]:
            x = Q(C) / (A + B * t)
            q = x * x * (1 + 3 * t * t)
            check(q == 7 if t == Q(1, 2) else q < 7, "endpoint")
    print("N=3   ellipse, slope, all 5 sectors, cubic and contact eliminant passed")


def classical3():
    scores = set()
    for a, b, c, d in product(range(3), repeat=4):
        t = [((a, b)[i] + (c, d)[j]) % 3 for i, j in product(range(2), repeat=2)]
        x, y = (
            Q(sum(h * tab[k] for h, k in zip([1, 1, 1, -1], t)), 2)
            for tab in [(2, -1, -1), (0, 1, -1)]
        )
        scores.add((x, y))
    check((2, 1) in scores and max(x * x + 3 * y * y for x, y in scores) == 7, "local maximum")
    check(sum(x * x + 3 * y * y == 7 for x, y in scores) == 6, "local contacts")
    l, r = Q(-1121, 1000), Q(-28, 25)
    for x, y in scores:
        for m in (l, r):
            if (x, y) != (2, 1):
                check(x - 2 + 3 * (y - 1) * b3(m) / a3(m) < 0, "local support separation")
    # The projection of (2,1) increases with slope up to 1/2.
    for _ in range(48):
        m = (l + r) / 2
        if f3(m) < 0:
            l = m
        else:
            r = m

    def sq(m):
        return (2 * a3(m) + 3 * b3(m)) ** 2 / (7 * d3(m) ** 2)

    check(
        Q(235185893, 10**8) ** 2 < sq(l) < sq(r) < Q(235185894, 10**8) ** 2 < Q(34, 5) ** 2 / 7,
        "local linear value",
    )
    print("N=3   all 81 local assignments, 6 local contacts, exact support bracket passed")


# N = 5. Turn each algebraic matrix into a small integer core plus
# four rational, diagonally dominant remainders. There is no tolerance.
def pd5(a):
    n = len(a)
    check(a == tr(a), "asymmetry")
    D = 10**40
    u, v = isqrt(2 * D * D), isqrt(5 * D * D)
    check(u * u < 2 * D * D < (u + 1) ** 2 and v * v < 5 * D * D < (v + 1) ** 2, "root box")

    def rounded(t):
        a, b, c, d, h = t.v

        def num(x, y):
            return 10**12 * (a * D * D + b * x * D + c * y * D + d * x * y)

        H = h * D * D
        z = (2 * num(u, v) + H) // (2 * H)
        for x, y in product((u, u + 1), (v, v + 1)):
            check(abs(num(x, y) - z * H) < H, "remainder")
        return z

    core = [[rounded(t) - n * (i == j) for j, t in enumerate(row)] for i, row in enumerate(a)]
    check(all(d > 0 for d in minors(core)), "indefinite rational core")


def decode(t):
    if type(t) is int:
        return K(t, 0, 0, 0, DEN5)
    check(len(t) == 5 and all(type(x) is int for x in t) and t[4] > 0, "field entry")
    return K(*t)


def gram5(k, n):
    indices, rows = W5[k]
    check(len(set(indices)) == len(indices) == len(rows) == n - 12, "basis size")
    free = iter(diag(12))
    w = [
        list(map(decode, rows[indices.index(i)])) if i in indices else next(free) for i in range(n)
    ]
    check(all(len(row) == 12 for row in w), "W5")
    g = unpack(n + 12, list(map(decode, G5[k])))
    l = unpack(12, list(map(decode, L5[k])))
    a, b = OUT5[k]
    r = unpack(n, list(map(decode, a)))
    check(len(b) == n * (n - 1) // 2, "skew size")
    s = diag(n, K(0))
    it = iter(b)
    for i in range(n):
        for j in range(i + 1, n):
            s[i][j] = decode(next(it))
            s[j][i] = -s[i][j]
    pd5(g)
    pd5(l)
    pd5([x + [-z for z in y] for x, y in zip(r, s)] + [y + x for x, y in zip(r, s)])
    h = mm(mm(w, l), tr(w))
    # (W^T b, i t b) is the polynomial column, localizer 1-25 t^2.
    a0 = plus(mm(mm(w, [row[:12] for row in g[:12]]), tr(w)), h)
    cross = mm(w, [row[12:] for row in g[:12]])
    a1 = plus(cross, tr(cross), -1)
    a2 = plus([row[12:] for row in g[12:]], h, -25)
    return a0, a1, a2, r, s


def check5():
    # Compare every group word. Sum four order-preserving or reversing
    # images explicitly, keeping i coefficients in separate dictionaries.
    source = [defaultdict(int) for _ in range(5)]
    letters = [()] + [((x, p),) for x in range(2) for p in range(1, 5)]

    def charge(a):
        return a[0][1] if a else 0

    count = set()
    for k, n in enumerate([17, 16, 16]):
        words = [(a, b) for a, b in product(letters, repeat=2) if (charge(a) - charge(b)) % 5 == k]
        check(len(words) == n, "charge")
        matrices = gram5(k, n)
        for i, v in enumerate(words):
            for j, w in enumerate(words):
                a, b = mul(dag(v, 5), w, 5)
                for dest, matrix in zip(source, matrices, strict=True):
                    for key in ((a, b), (b, a), (a[::-1], b[::-1]), (b[::-1], a[::-1])):
                        dest[key] += matrix[i][j]
                        count.add(key)
    target = [{UNIT: 4 * BEST5}, {}, {UNIT: 4 * BEST5}, {UNIT: K(4 * 279, 0, 0, 0, 100)}, {}]
    for w, sign in terms():
        for key, adj in [(w, 1), (dag(w, 5), -1)]:
            # 4 times beta (1+t^2) + (1-t^2) Re S + 2t Im S,
            # then 4 times 279/100 + (15 Re S+8 Im S)/17.
            vals = (
                2 * sign,
                -4 * sign * adj,
                -2 * sign,
                K(30 * sign, 0, 0, 0, 17),
                K(-16 * sign * adj, 0, 0, 0, 17),
            )
            for d, x in zip(target, vals, strict=True):
                d[key] = x
    for j, (p, q) in enumerate(zip(source, target, strict=True)):
        check(support(p) == q, ("N=5 identity", j))
    check(len(count) == 337, "word count")
    check((R5 + 1 - 4 * K(4, 0, 0, 0, 5)).positive_box(), "cos(pi/5)")
    for t in (Q(1, 5), Q(1, 3)):
        check((15 * (1 - t * t) + 16 * t) * 85 >= 84 * 17 * (1 + t * t), "outer arc")
    check((84 * BEST5 * 100 - 279 * 85).positive_box(), "outer strict margin")
    print(
        "N=5   9 rational core tests and corner remainders passed,",
        len(count),
        "ordered words per comparison, both arcs covered",
    )


def adj_scalar(x):
    return x.star() if hasattr(x, "star") else x


def extension(degree, power, star_coeff, star_exp, base=None):
    """Polynomial arithmetic modulo z^degree = power, z* = star_coeff z^star_exp.
    Nest by embedding coefficients as constants explicitly.
    """

    class Element:
        __slots__ = ("v",)

        def __init__(self, *xs):
            if base is not None:
                xs = tuple(t if isinstance(t, base) else base(t) for t in xs)
            self.v = xs + (0,) * (degree - len(xs))

        def __bool__(self):
            return any(self.v)

        def __eq__(self, x):
            return self.v == (x.v if isinstance(x, Element) else Element(x).v)

        def __neg__(self):
            return Element(*(-t for t in self.v))

        def __add__(self, x):
            if not isinstance(x, Element):
                x = Element(x)
            return Element(*(a + b for a, b in zip(self.v, x.v)))

        __radd__ = __add__

        def __sub__(self, x):
            return self + (-x)

        def __rsub__(self, x):
            return -self + x

        def __mul__(self, x):
            if not isinstance(x, Element):
                x = Element(x)
            out = [0] * degree
            for i, a in enumerate(self.v):
                for j, b in enumerate(x.v):
                    if a and b:
                        out[(i + j) % degree] += a * b * (power if i + j >= degree else 1)
            return Element(*out)

        __rmul__ = __mul__

        def star(self):
            s = Element(*([0] * star_exp + [star_coeff]))
            z = Element(0)
            for x in self.v[::-1]:
                z = z * s + Element(adj_scalar(x))
            return z

    return Element


def star(a):
    return [[adj_scalar(t) for t in row] for row in tr(a)]


def matpow(a, n):
    b = diag(len(a))
    for _ in range(n):
        b = mm(b, a)
    return b


def strategy(n, ops, value):
    a, b, c, d = ops
    size = len(a)
    for m in ops:
        check(mm(star(m), m) == mm(m, star(m)) == diag(size), "unitarity")
        check(matpow(m, n) == diag(size), "root order")
    # Traces give the correlators. At N=5 only the Hermitian part's
    # eigenvalue equation is required (and the stronger claim is false).
    images = []
    for left, right, p, q, z in (
        (a, b, c, d, value),
        (star(a), star(b), star(c), star(d), adj_scalar(value)),
    ):
        out = plus(mm(left, tr(plus(p, q))), mm(right, tr(plus(p, q, -1))))
        check(sum(out[i][i] for i in range(size)) == z * size, "entangled expectation")
        images.append(out)
        check((out == diag(size, z)) == (n != 5), "complex eigenvector test")
    check(plus(*images) == diag(size, value + adj_scalar(value)), "Hermitian eigenvalue")


def qutrit():
    E = extension(2, -3, -1, 1)
    tau = E(0, 1)
    omega = E(Q(-1, 2), Q(1, 2))
    check(omega * omega == omega.star() and omega * omega * omega == 1, "omega")
    # Identify the cubic extension and the precise branch by the slope.
    # After clearing denominators the degrees are at most three.
    for m in range(4):
        z, w = 1 + tau * m, 1 - tau * m
        y = -(2 - tau) * z
        check(y * z == a3(m) + tau * b3(m), "complex parametrization")
        check(y * y * y - (2 + tau) * 7 * w * w * w == (2 - tau) * 2 * f3(m), "phase cubic")
    H = extension(3, (2 + tau) * 7, (2 - tau) * Q(1, 7), 2, E)
    lam = H(0, 1)
    zeta = lam * Q(1, 7)
    check(lam * lam.star() == 7 and lam.star().star() == lam, "phase conjugation")
    check(
        zeta * zeta * zeta == H((2 + tau) * Q(1, 49)) and zeta * zeta.star() == Q(1, 7), "Bob scale"
    )
    I = diag(3)
    G = plus([[Q(2, 3)] * 3 for _ in range(3)], I, -1)
    A = [[1, 0, 0], [0, omega, 0], [0, 0, omega.star()]]
    A1 = scale(mm(A, G), omega)
    M = mm(A, plus(scale(I, 1 - omega.star()), scale(G, 2 * omega)))
    D0 = star(M)
    D1 = scale(mm(G, D0), omega)
    for d in (D0, D1):
        check(mm(d, star(d)) == mm(star(d), d) == diag(3, 7), "unscaled unitary")
        check(matpow(d, 3) == diag(3, (2 - tau) * 7), "unscaled cube")

    def lift(a, s):
        return [[H(t) * s for t in row] for row in a]

    ops = [lift(A, 1), lift(A1, 1), lift(tr(D0), zeta), lift(tr(D1), zeta)]
    strategy(3, ops, lam)
    faces3(ops, E, H, lam)
    print(
        "N=3   exact qutrit matrices including Bob's cubic phase and both eigenvalue equations passed"
    )


def pentagon():
    c, d = (R5 - 1) / 4, (R5 + 1) / 4
    phi = (1 + R5) / 2
    s2 = 1 - d * d
    check(phi * phi * s2 == 1 - c * c and s2.positive_box(), "pentagon lengths")
    T = extension(2, 3, 1, 1)
    E = extension(2, T(-s2), -1, 1, T)
    j = E(0, 1)
    r = E(T(0, 1))
    w = E(c) + j * E(phi)
    check(w * w * w * w * w == 1 and w.star() * w == 1, "fifth root")
    V = [[E(phi), 0], [0, E(-phi)]]
    U = scale([[-1, r], [r, 1]], E(K(1, 0, 0, 0, 2)))
    P = scale(plus(V, U, -1), E(R2 / 2))
    H = scale(plus(V, U), E(-R2 / 2))

    def obs(phase, F, a):
        return scale(plus(diag(2, E(a)), scale(F, j)), phase)

    ops = [obs(w.star(), P, c), obs(-w.star(), H, d), obs(w, V, c), obs(-w, U, d)]
    check(d * d - c * c + 2 * c * d + R2 * (1 - c * c + s2) == BEST5, "candidate value")
    check(
        (BEST5 * BEST5 - (6 + 2 * d)).positive_box() and (2 * R2 - BEST5).positive_box(),
        "strict gaps",
    )
    # Real parts of the five roots give the sharp local value at angle pi.
    re = [K(1), c, -d, -d, c]
    bound = K(1, 0, 0, 0, 2) + R5
    found = False
    for p in product(range(5), repeat=4):
        value = sum(
            (2 * x * y - 1) * re[(p[x] + p[2 + y]) % 5] for x, y in product(range(2), repeat=2)
        )
        found |= value == bound
        check(value == bound or (bound - value).positive_box(), "pentagon support")
    check(found, "sharp pentagon support")
    strategy(5, ops, E(-BEST5))
    print(
        "N=5   exact two-qubit realization, expectation, Hermitian eigenvalue and strict gaps passed"
    )


def null_rows(cols):
    # Rational right kernel with columns supplied as coordinate vectors.
    a = [list(map(Q, row)) for row in tr(cols)]
    n = len(cols)
    piv = []
    for j in range(n):
        k = len(piv)
        h = next((h for h in range(k, len(a)) if a[h][j]), None)
        if h is None:
            continue
        a[h], a[k] = a[k], a[h]
        a[k] = [x / a[k][j] for x in a[k]]
        for i, row in enumerate(a):
            if i != k and row[j]:
                a[i] = [x - row[j] * y for x, y in zip(row, a[k])]
        piv.append(j)
    out = []
    for j in range(n):
        if j in piv:
            continue
        v = [0] * n
        v[j] = 1
        for i, t in enumerate(piv):
            v[t] = -a[i][j]
        out.append(v)
    return out


def separator3(null0, null1):
    # Functional on the 36-scaled Fourier basis, after the gauge and swap averages.
    def code(a):
        return sum((2 * i + p) * 5**k for k, (i, p) in enumerate(a))

    def functional(d, w, q):
        a, b = w
        if (sum(p for i, p in a) - sum(p for i, p in b)) % 3:
            return 0
        # The factor 2 clears the swap denominator.
        i, j = code(a), code(b)
        return SEPARATOR.get((d, i, j, q), 0) + SEPARATOR.get((d, j, i, q), 0)

    rhs = 0
    for d, args in enumerate([(7, -2, 3), (0, -6, -12), (21, 6, -9)]):
        rhs += sum(x * functional(*key) for key, x in target3(d, *args).items())
    check(rhs < 0, "wrong separation direction")
    print("N=3   degree-one separator applied to target =", rhs)
    forms = [diag(25, 0) for _ in range(3)]
    basis = fourier3()
    for i, w in enumerate(basis):
        for j, v in enumerate(basis):
            for x, (a, b) in w.items():
                for y, c in v.items():
                    key = mul(dag(x, 3), y, 3)
                    for q, t in enumerate(pairmul((a, -b), c)):
                        for k in range(3):
                            forms[k][i][j] += t * functional(k, key, q)
    g = [-247, -450, -200]
    for deg, ker in enumerate((null0, null1)):
        m = [
            [
                (
                    sum(g[k] * forms[k][i][j] for k in range(3))
                    if deg == 0
                    else forms[i // 25 + j // 25][i % 25][j % 25]
                )
                for j in range(len(ker[0]))
            ]
            for i in range(len(ker[0]))
        ]
        from math import lcm

        integral = [
            [int(x * h) for x in row] for row in ker for h in [lcm(*(y.denominator for y in row))]
        ]
        a = mm(mm(integral, plus(m, tr(m))), tr(integral))
        check(all(x > 0 for x in minors(a)), "dual separation")
    print("N=3   full rational kernels and strict dual separation passed")


def faces3(ops, E, H, lam):
    # Real rational coefficients on b,m b,... producing zero on Phi.
    # Clear (x-2)^degree from evaluation at m=(y-1)/(x-2).
    x = (lam + lam.star()) * Q(1, 2) - 2
    y = (lam - lam.star()) * H(E(0, Q(-1, 6))) - 1

    def coeff(t):
        return t.v if isinstance(t, E) else (t, 0)

    def vector(t):
        return [v for a in t.v for v in coeff(a)]

    def letters(a, b):
        values = [diag(3)]
        for t in (a, b):
            values += [
                scale(plus(t, star(t)), Q(1, 2)),
                scale(plus(t, star(t), -1), H(E(0, Q(-1, 6)))),
            ]
        return values

    v = [mm(a, tr(b)) for a, b in product(letters(*ops[:2]), letters(*ops[2:]))]
    kernels = []
    for d, scalars in enumerate([[H(1)], [x, y], [x * x, x * y, y * y]]):
        cols = [[z for row in m for t in row for z in vector(r * t)] for r in scalars for m in v]
        ker = null_rows(cols)
        kernels.append(ker)
        check(len(ker) == [6, 27, 48][d], ("kernel", d, len(ker)))
        if d:
            rows = []
            for j, name in enumerate(("V_A", "V_B", "V_Cp", "V_Cm")):
                w = DATA3["WB"][2 * min(j, 2) + 2 - d]
                basis = DATA3[name]
                rows.extend(
                    mm(
                        tr(w),
                        [
                            [0] * (25 * k) + row + [0] * (25 * (d - k))
                            for k in range(d + 1)
                            for row in basis
                        ],
                    )
                )
            check(
                len(rows) == len(ker) and not any(any(r) for r in mm(rows, cols)),
                "facial inclusion",
            )
            check(all(t > 0 for t in minors(mm(rows, tr(rows)))), "facial rank")
    separator3(*kernels[:2])


def all_orders():
    # N=0 in the word routines denotes infinite order, before imposing U^N=1.
    U, V = (((0, -1), (1, 1)), ()), ((), ((0, -1), (1, 1)))
    sums = [list(terms()), [(U, 1), (V, -1)], [(UNIT, 1), (mul(U, V, 0), 1)]]
    z = defaultdict(int)
    for col in sums:
        for (u, p), (v, q) in product(col, repeat=2):
            z[mul(dag(u, 0), v, 0)] += p * q
    check(support(z) == {UNIT: 8}, "free unitary SOS")
    Z, X = [[1, 0], [0, -1]], [[0, 1], [1, 0]]
    strategy(2, [Z, X, scale(plus(Z, X), R2 / 2), scale(plus(Z, X, -1), R2 / 2)], 2 * R2)
    roots = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    values = []
    for a, b, c, d in product(range(4), repeat=4):
        values.append(
            tuple(
                sum(
                    (1 - 2 * i * j) * roots[((a, b)[i] + (c, d)[j]) % 4][k]
                    for i, j in product(range(2), repeat=2)
                )
                for k in (0, 1)
            )
        )
    check(
        (2, 2) in values
        and max(x * x + y * y for x, y in values) == 8
        and max(x for x, y in values) == 2,
        "N=4 local bounds",
    )
    print("All N free unitary SOS passed, even-N qubits and 256 N=4 local assignments passed")


# N >= 7 odd. Construct the actual factors by exact quaternion arithmetic.
# Scalar coefficients use sqrt(2) and delta = sqrt(alpha beta gamma).
# The three imaginary basis units are scaled by sqrt(alpha), sqrt(beta),
# sqrt(gamma) respectively. No approximation to an axis is used.
def odd():
    r = R2
    a = (2 + r) / 4
    ell = (1 + 2 * r) / 4
    A, B, C = a * (6 - r) / 16, a, a * (7 + 4 * r) / 16
    check(all(x.positive_box() for x in (A, B, C)), "positive scales")
    D = A * B * C
    F = extension(2, D, 1, 1)
    delta = F(0, 1)

    def inverse(x):
        u, v = x.v
        d = u * u - v * v * D
        z = F(u, -v) * F(K(1) / d)
        check(x * z == 1, "quadratic inverse")
        return z

    ab, bc, ca = (delta * F(1 / t) for t in (C, A, B))

    def qmul(l, h):
        p, x, y, z = l
        t, u, v, w = h
        return (
            p * t - x * u * A - y * v * B - z * w * C,
            p * u + x * t + (y * w - z * v) * bc,
            p * v + y * t + (z * u - x * w) * ca,
            p * w + z * t + (x * v - y * u) * ab,
        )

    def conj(q):
        p, x, y, z = q
        return (p, -x, -y, -z)

    def add(l, h):
        return tuple(x + y for x, y in zip(l, h))

    def sc(q, k):
        return tuple(t * k for t in q)

    one = (F(1), F(0), F(0), F(0))
    zero = sc(one, 0)

    # Homogeneous polys in c,s are stored by increasing s exponent.
    def conv(u, v):
        h = [0] * (len(u) + len(v) - 1)
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                h[i + j] += x * y
        return h

    def cube(u):
        return conv(u, conv(u, u))

    t = [1, 0, 1]
    c, s = [1, r - 1], [1 - r, 1]
    y = sc(conv(c, c), a)
    y2, t2, yt = conv(y, y), conv(t, t), conv(y, t)
    h = add(
        add(sc(cube(t), (22 + 7 * r) / 8), sc(conv(y, t2), -(17 + 7 * r) / 2)),
        add(sc(conv(y2, t), 10 + 7 * r), sc(cube(y), -4 - 4 * r)),
    )
    f = add(t2, add(sc(y2, 8), sc(yt, -8)))
    polys = (
        conv(c, h),
        conv(conv(f, c), t),
        conv(conv(f, s), add(t, sc(y, -ell))),
        conv(conv(f, s), y),
    )
    initial = [tuple(map(F, col)) for col in zip(*polys, strict=True)]
    q = initial
    norms = [zero] * 15
    for i, x in enumerate(q):
        for j, y0 in enumerate(q):
            norms[i + j] = add(norms[i + j], qmul(x, conj(y0)))
    check(norms == [sc(one, k) for k in conv(cube(t), conv(cube(t), t))], "quaternion norm")
    axes = []
    for m in range(7, 0, -1):
        # q(1,i)=u+i v. Divide on the left by c+s J.
        u, v = zero, zero
        for j, h0 in enumerate(q):
            if j % 2:
                v = add(v, sc(h0, (-1) ** (j // 2)))
            else:
                u = add(u, sc(h0, (-1) ** (j // 2)))
        norm = qmul(u, conj(u))[0]
        if norm:
            axis = sc(qmul(v, conj(u)), inverse(norm))
        else:
            check(u == v == zero, "top pair")
            axis = axes[0]
        check(not axis[0] and qmul(axis, axis) == sc(one, -1), "axis")
        axes.append(axis)
        # Exact left division via the leading c coefficient, then check the tail.
        tail = [q[0]]
        for j in range(1, m):
            tail.append(add(q[j], sc(qmul(axis, tail[-1]), -1)))
        check(q[m] == qmul(axis, tail[-1]), "factorization")
        q = tail
    check(q == [one], "constant factor")

    def cycle(axes):
        # Reverse the factor list into the diagonal, so forward transport
        # gives the displayed product. Test every cyclic starting point.
        n = len(axes)
        for c0, s0 in ((1, 0), (r / 2, r / 2), (r / 2, -r / 2), (0, 1)):
            blocks = [add(sc(one, c0), sc(j, s0)) for j in axes[::-1]]
            check(all(qmul(v, conj(v)) == one for v in blocks), "unitary edge")
            for k in range(n):
                p = one
                for j in range(n):
                    p = qmul(blocks[(j + k) % n], p)
                check(p == one, ("cyclic order", n, k))
        for axis in axes:
            u, v = (sc(add(one, sc(axis, sign)), r / 2) for sign in [1, -1])
            z = add(add(conj(u), conj(v)), qmul(axis, add(conj(u), sc(conj(v), -1))))
            check(z == sc(one, 2 * r), "maximally entangled eigenvalue")

    cycle(axes)
    cycle(axes + [axes[0], sc(axes[0], -1)])
    print("Odd N >= 7   7 exact quaternion factors, order at every offset,")
    print("             inverse-pair extension and entangled eigenvalue passed")


# fmt: off
# Coefficient table for the optional degree-one obstruction.
SEPARATOR = {(0, 0, 0, 0): 24944360241,
 (0, 0, 21, 0): 248936277147,
 (0, 0, 21, 1): 436603987777,
 (0, 1, 1, 0): -14098737485,
 (0, 1, 1, 1): -211484055594,
 (0, 1, 3, 0): -52994795339,
 (0, 1, 3, 1): -15079998336,
 (0, 1, 22, 0): -336752531646,
 (0, 1, 22, 1): -505742589346,
 (0, 3, 3, 0): -11162835748,
 (0, 3, 3, 1): 21480999109,
 (0, 16, 4, 0): 12058294736,
 (0, 16, 4, 1): 203069491970,
 (0, 16, 8, 0): -52966312473,
 (0, 16, 8, 1): 15079979130,
 (0, 16, 16, 0): -103879914031,
 (0, 16, 16, 1): -99405898044,
 (0, 21, 9, 0): 244850896854,
 (0, 21, 9, 1): 142251020419,
 (0, 21, 13, 0): 99720744779,
 (0, 21, 17, 0): -193461642914,
 (0, 21, 21, 0): -50150841869,
 (0, 21, 21, 1): -149176171516,
 (1, 0, 0, 0): -15531996,
 (1, 0, 21, 0): -6949039105,
 (1, 0, 21, 1): -12684096744,
 (1, 1, 1, 0): 879622541,
 (1, 1, 1, 1): 5997136120,
 (1, 1, 3, 0): 4457503380,
 (1, 1, 3, 1): -347001992,
 (1, 1, 22, 0): 11771839600,
 (1, 1, 22, 1): 16297265223,
 (1, 16, 8, 0): 4426406653,
 (1, 16, 8, 1): 347006631,
 (1, 16, 16, 0): 2589172262,
 (1, 16, 16, 1): 4318463505,
 (1, 21, 9, 0): -5619478322,
 (1, 21, 17, 0): 2810667963,
 (1, 21, 21, 0): -55071127,
 (1, 21, 21, 1): -70755521,
 (2, 0, 0, 0): 17310688,
 (2, 0, 21, 0): 87314278,
 (2, 0, 21, 1): 226438346,
 (2, 1, 1, 0): 93981165,
 (2, 1, 1, 1): -297586583,
 (2, 1, 3, 0): -34528587,
 (2, 1, 3, 1): 13282,
 (2, 1, 22, 0): -374205679,
 (2, 1, 22, 1): -714958453,
 (2, 16, 16, 0): -229161962,
 (2, 16, 16, 1): -8221479,
 (2, 21, 21, 0): -155717904,
 (2, 21, 21, 1): 296398933}

# Integer data from the input report with the corrected B[5] numerator.
DATA3 = {'V_A': [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
         [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
         [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
         [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -3, 0, 1, 0, 0, 0, 0, 0, -3, 0, 0],
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -3],
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0]],
 'V_B': [[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -3, 0, -1, 0, 0, 0, 0, 0, 3, 0, 0],
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0]],
 'V_Cp': [[0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
          [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0],
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0],
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3]],
 'V_Cm': [[0, 0, 3, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          [0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          [0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0],
          [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          [0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          [0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 3, 0, 0, 0, -3, 0, 0, 0, 3, 0, 0, 0],
          [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, -1, 0, 0, 0, 0, 0, -3, 0, 0],
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 3, 0]],
 'WD': [[[0, 1, -1, -2, 1, 1], [0, 2, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0], [0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0],
         [0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 2]],
        [[1, 0], [0, 1]],
        [[-1, -1, 1, 1, -1, -1, 1], [1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0],
         [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1]]],
 'WB': [[[0, 0, 0, 0, 0, 0, 7, 1, 7, -12, -6, 12], [1, 0, 0, 1, 0, 0, 3, 7, -4, -1, -11, -19],
         [1, 0, 0, -3, 0, 0, -1, 1, -2, 3, -3, -11], [0, 0, 0, 0, 0, 0, 4, 4, 0, -4, -8, -8],
         [0, 0, 0, 0, 0, 0, 0, 6, -6, 4, -8, -24], [0, 0, 0, 2, 0, 0, -4, 0, -4, 6, 4, -4],
         [2, 0, 0, 0, 0, 0, -2, -4, 2, 0, 6, 14], [0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 12, 36],
         [0, 1, 0, 0, 1, 0, 5, 0, 6, 17, 11, -12], [0, 1, 0, 0, -3, 0, -1, 0, 6, 1, -5, -12],
         [0, 0, 0, 0, 0, 0, 6, 0, 0, 12, 12, 0], [0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 0, -24],
         [0, 0, 0, 0, 2, 0, -6, 0, 6, -4, -10, -12], [0, 2, 0, 0, 0, 0, -2, 0, -6, -10, -4, 12],
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 48], [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 21, 51],
         [0, 0, 1, 0, 0, -3, 0, 0, 0, 0, -7, 79], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, -24],
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 144], [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -22, 94],
         [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -8, -64]],
        [[0, 0, 0, 0, 7, 1, 7], [1, 0, 1, 0, 3, 7, -4], [1, 0, -3, 0, -1, 1, -2], [0, 0, 0, 0, 4, 4, 0],
         [0, 0, 0, 0, 0, 6, -6], [0, 0, 2, 0, -4, 0, -4], [2, 0, 0, 0, -2, -4, 2], [0, 0, 0, 0, 0, 12, 0],
         [0, 1, 0, 1, 5, 0, 6], [0, 1, 0, -3, -1, 0, 6], [0, 0, 0, 0, 6, 0, 0], [0, 0, 0, 0, 0, 0, 12],
         [0, 0, 0, 2, -6, 0, 6], [0, 2, 0, 0, -2, 0, -6]],
        [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0],
         [0, 0, 0, 0, 0, 1]],
        [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
        [[0, 1, 11, 8, 4, 7, -1, 26, -18, -16, -21, 14, 27, -16, 78],
         [0, -7, 3, 12, -8, -21, -5, -26, 6, 24, -5, -54, -1, -52, 18],
         [0, 4, 8, -1, -5, 7, 1, 11, 4, -26, 20, 3, 23, -29, -27],
         [0, -8, 12, -15, 5, 21, -13, -19, -4, 2, -24, 21, -107, -3, 43],
         [2, -4, 10, 6, 0, 2, -6, 2, -8, 0, -22, -12, -10, -34, 68],
         [-1, -3, 12, 5, -4, 0, -4, 1, -2, -8, -4, -16, 2, -47, 32],
         [3, 5, 0, -3, -8, 0, 4, 1, 14, -16, 32, -12, 26, -23, -68],
         [2, -2, -8, 0, 10, 2, -2, 0, -12, 20, -32, 18, -26, 48, 54],
         [0, 0, 24, 0, 0, 0, 0, 0, 24, 24, 24, 24, 48, 96, -72],
         [0, 24, 0, 0, 0, 0, 0, -24, 0, 24, -24, 0, -48, -24, 48],
         [0, 0, 0, 24, 0, 0, -24, -24, 24, 0, 0, 48, -72, 48, -24],
         [0, 0, 0, 0, 24, 0, 0, 0, 0, -24, 24, -24, 24, -72, -72],
         [0, 0, 0, 0, 0, 24, 24, 24, 48, 0, 0, -48, 24, 0, 0],
         [0, 0, 0, 0, 0, 0, 0, 48, 48, 0, 0, -48, 0, 0, 0], [0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 48, -48, 0, 48],
         [0, 0, 0, 0, 0, 24, 0, -48, -24, 0, 0, 0, 48, 0, -24], [0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0],
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 288, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, -96],
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 288, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 96, 96],
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, -192], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576],
         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, -192, 96]],
        [[0, 1, 11, 8, 4, 7, -1, 26], [0, -7, 3, 12, -8, -21, -5, -26], [0, 4, 8, -1, -5, 7, 1, 11],
         [0, -8, 12, -15, 5, 21, -13, -19], [2, -4, 10, 6, 0, 2, -6, 2], [-1, -3, 12, 5, -4, 0, -4, 1],
         [3, 5, 0, -3, -8, 0, 4, 1], [2, -2, -8, 0, 10, 2, -2, 0], [0, 0, 24, 0, 0, 0, 0, 0],
         [0, 24, 0, 0, 0, 0, 0, -24], [0, 0, 0, 24, 0, 0, -24, -24], [0, 0, 0, 0, 24, 0, 0, 0],
         [0, 0, 0, 0, 0, 24, 24, 24], [0, 0, 0, 0, 0, 0, 0, 48], [0, 0, 0, 0, 0, 0, 48, 0],
         [0, 0, 0, 0, 0, 24, 0, -48]]],
 'CertA': [(7, 30000,
            [15956, -5262, 0, -6275, 0, 7287, 0, 3378, 0, 1686, 0, 0, 0, 6, 0, 0, 0, 0, 2568, 0, -3432, 0, 6, 0,
             0, 6870, 0, 6]),
           (2, 5000, [428, 0, 1]),
           (8, 30000,
            [7314, 0, -4248, 0, -6606, -3000, 0, -610, 14052, 0, 7848, 0, 0, 2874, 0, 4512, 0, 3115, 612, 0,
             1890, 6888, 0, 0, 5142, 0, 6234, 3111, 0, 0, 1866, 0, -606, 5598, 0, 1218])],
 'CertC': [None, None,
           (8, 6000,
            [498, -192, -48, -582, -688, -462, -756, 256, 6366, -300, 510, 1308, -66, -1536, 2268, 2340, 2094,
             -50, -1032, 1848, 757, 2562, 822, -420, 2328, 594, 1158, 646, 720, 0, 984, 0, -768, 2952, -438,
             1398])],
 'CertD': [(6, 6000, [78, 6, -12, 12, 0, 24, 90, -5, 0, 0, 0, 96, 0, 0, 0, 90, 0, 0, 90, 0, 96]),
           (2, 1000, [15, 2, 13]),
           (7, 3000,
            [10575, -1611, -942, 2394, 657, -4098, 3513, 3996, 3444, -507, -1356, 2841, 753, 3363, 306, -672,
             2931, 492, 1998, 1299, 267, 0, 1380, 0, -807, 4140, -1281, 2069])],
 'CertB': [(12, 290304000000000,
            [57471090199283647, 96817727087387859, 40354729680384000, -28766369382115959, -50249074220668998,
             -21714775676135736, 98746202007390, -144124677631090, -203728660988148, 9611384832000,
             -6463154073600, -16763459328000, 163546316503573464, 68330589937646400, -47154034419609600,
             -82534023455385600, -35704724007744000, 123099259511088, -348281056420326, -326502068556672,
             -6570218188800, -12905957836800, -25305102950400, 28617168592857600, -18860628429619200,
             -33098133145190400, -14339001317155200, 39949188595200, -188025997572000, -123939534283200,
             -13069617019200, -4534207070400, -8880386356800, 71499231130682931, 123570493033237863,
             53005890309120000, -61942129486170, 78354164936310, 885560273828940, -117155198361600,
             78245898393600, 73964872396800, 213832906734668472, 91798647079118400, -103179799984560,
             164149998045162, 1491514111217232, -191715164928000, 131472323942400, 124147402444800,
             39433046127148800, -46915051737600, 75184361028000, 630349078190400, -79964220772800,
             54929973268800, 52380100785600, 21736047513600, 3096121190400, -7234143436800, 334110873600,
             3268823040000, -594542592000, 71224627571152, 19486336665600, 12656151244800, -643400755200,
             530617651200, 30413292134400, 442103961600, 693565286400, 2252788070400, 2721135513600,
             -463702579200, -164021760000, 726543820800, 80240025600, 182107699200]),
           (7, 10000000,
            [1577173149, 1241617935, -807951978, -666774665, 8907127, -1933743, -11003426, 983783968,
             -592473535, -490565088, 9173004, -5698067, -9136290, 2010765723, 1649266809, 3321497, -4107895,
             31808512, 1355251713, 1284212, -1136014, 27290471, 2198434, -2951689, -1162694, 5118630, 2027482,
             1637276]),
           (6, 4536000000000,
            [5569354470102484, -727001368901454, 9915932227989816, -1369355754363156, 4332487216176000,
             -620643280877928, 32715522316859913, -1436551556076000, 57243941328737016, -670724003023200,
             24724138663929600, 17659424834806608, -2684048176958400, 7717123620234000, -1210272977894400,
             100199870834941080, -1247102385328800, 43290125622588600, 3372945931152000, -560568982579200,
             18707748077188800]),
           (4, 10000000,
            [9934330552, -1308942519, 8623637726, -1265415597, 58392677577, -1382556410, 49110379703,
             7500246772, -1307409136, 41348521674]),
           (15, 29030400000000000,
            [683452856988715428, -64621801216094925, 11340151850888725, 37512991285130275, 32579277747498375,
             53226439711241950, 69209335297634400, -24683785329533100, 2713979520000000, -497608526925300,
             8090746673921700, -3608017136640000, 583496524800000, 363178444929300, 2413244897280000,
             10617926860800000, -995156305920000, -3180023161120500, -3766824743842650, -5734371471062100,
             -6473741460480000, 1727781995520000, -150383906820000, 283996109970000, -898592486400000,
             750749368320000, -19145548800000, -186653859840000, -220288481280000, 2253835777057000,
             -871589431245750, 1726368215040000, -28169383160700, 509335464960000, -371301719040000,
             452026552320000, -296763161625000, -35808998400000, -69005260800000, 15725955390000,
             -18977172480000, -14146513920000, 4444490373120000, 1301662172160000, 4620875121809750,
             3994135971840000, -1612005857280000, -143450818560000, 534371805765000, 710402918400000,
             -151495142400000, 33347220480000, -50951255040000, 153396633600000, 4705600257676800,
             2809693625091750, 3155497067520000, -1619428930560000, 402001367040000, -89184363108750,
             412954536960000, -178693724160000, 162674749440000, -44901319680000, 107563438080000,
             5721266405855900, 5377893212160000, -2038369536000000, 19589011155000, 342027368077500,
             874379938905000, -326110095360000, 53543669760000, -11150576640000, 190279756800000,
             7455117035520000, -2579859072000000, 160979374080000, -35768355840000, 836177126400000,
             -346887152640000, 84716513280000, 59795991360000, 281615201280000, 1177670430720000,
             -116824135680000, -91651875840000, -305423032320000, 61840558080000, -57988224000000,
             40212910080000, -97112494080000, 94909086720000, -54208870380000, -3660733440000, -6340239360000,
             7623383040000, -7971747840000, 5806080000, 150303508267500, 50618271060000, 27730820880000,
             2585030017500, -30943503360000, 1407974400000, 134786422575000, -51796039680000, 8320112640000,
             986337135000, 30400634880000, 58737208320000, 4203601920000, -16947947520000, -10860272640000,
             9687444480000, -3553320960000, 4511324160000, 14761958400000, 2491050240000, 11719572480000]),
           (8, 672000000000,
            [12878112951564, -1034018361600, 157365398400, 224179401600, 149089651200, 485004017350,
             596771660800, -172276809600, 140420716800, -6788073600, 422352000, -18840259200, -46617173400,
             -45674025600, 4319952000, 31713024000, -15818140800, -1793836800, -1465699200, -8052643200,
             -4315248000, 36870288000, 17940316800, 16432416000, 26690966400, -11283753600, 31142455575,
             15855907200, 15209443200, -10323600000, 24412348800, 27474652800, -7815561600, 38655926400,
             -10253913600, 7826313600])]}

# Five-output certificate. Integers are scaled by DEN5, tuples encode K.
DEN5 = 1000000000
W5 = [([14, 4, 11, 0, 5],
  [[(35, 31, -9, -15, 41), (-2145, -8, -491, 890, 1681), (35, 31, -9, -15, 41), (30, 9, 4, -7, 41),
    (-5, -22, 13, 8, 41), (915, -361, 327, -603, 1681), (-2145, -8, -491, 890, 1681), (-69, 8, -1, 12, 82),
    (-14, 4, -21, 6, 41), (30, 9, 4, -7, 41), (915, -361, 327, -603, 1681), (9, -26, -7, 2, 82)],
   [0, (-23, 30, -14, 4, 41), 0, 1000000000, 0, (23, -30, 14, -4, 41), 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, (-23, 30, -14, 4, 41), 0, 0, 1000000000, (23, -30, 14, -4, 41), 0],
   [(-198, -43, 72, 79, 164), (6176, -2444, 2130, -2108, 1681), (-280, -43, -10, 79, 164), (-19, -18, -8, 14, 41),
    (-83, 176, -63, 18, 164), (-3716, 3182, -1802, 1534, 1681), (6176, -2444, 2130, -2108, 1681),
    (276, -237, 86, -89, 164), (194, -237, 168, -89, 164), (-19, -18, -8, 14, 41), (-3716, 3182, -1802, 1534, 1681),
    (-241, 104, -95, 74, 164)],
   [(-13, -8, 1, -12, 82), (-5819, 4392, -2763, 2242, 1681), (14, -4, 21, -6, 41), (12, -21, 18, -11, 41),
    (37, -34, 35, -10, 82), (5327, -3531, 2025, -1791, 1681), (-5819, 4392, -2763, 2242, 1681),
    (-63, 59, -33, 27, 41), (-63, 59, -33, 27, 41), (12, -21, 18, -11, 41), (5327, -3531, 2025, -1791, 1681),
    (51, -38, 15, -16, 41)]]),
 ([13, 4, 14, 8],
  [[(6313, -4245, -2859, 1957, 431), (913, -915, -467, 367, 431), (6313, -4245, -2859, 1957, 431),
    (3646, -2665, -1737, 1222, 431), (4349, -3235, -1929, 1599, 862), (-7226, 5160, 3326, -2324, 431),
    (3646, -2665, -1737, 1222, 431), (913, -915, -467, 367, 431), 0, (5505, -4580, -2745, 2016, 862),
    (-7226, 5160, 3326, -2324, 431), (5505, -4580, -2745, 2016, 862)],
   [(-6083, 3744, 3153, -2440, 2586), (-600, -61, 170, -33, 1293), (-3497, 5468, 2291, -2440, 2586),
    (-2878, 4605, 2640, -2921, 5172), (-5253, -575, 3277, -735, 5172), (7283, -5346, -2631, 2506, 2586),
    (-9774, 2881, 6088, -1197, 5172), (-169, 370, 601, -464, 1293), (-5, -2, 1, 2, 6), (-894, 422, 986, -450, 1293),
    (4288, -1811, -2393, 1253, 1293), (-729, 428, 185, -150, 431)],
   [(-12551, 9198, 5589, -3856, 1293), (-1854, 1876, 1258, -1020, 1293), (-13844, 8336, 6020, -3856, 1293),
    (-7781, 5610, 3591, -2236, 1293), (-3447, 3785, 1343, -1683, 1293), (15698, -10212, -7278, 4876, 1293),
    (-6057, 6041, 2729, -2667, 1293), (-2285, 1445, 827, -589, 1293), (5, 2, -1, -2, 6),
    (-6357, 4933, 2383, -2037, 1293), (30103, -22148, -12401, 9752, 2586), (-1688, 1357, 938, -679, 431)],
   [(-19553, 13990, 8909, -6478, 862), (-1706, 1325, 900, -555, 431), (-19553, 13990, 8909, -6478, 862),
    (-23679, 16520, 11213, -7554, 1724), (-14880, 8745, 6802, -4525, 1724), (23827, -16640, -10709, 7588, 862),
    (-23679, 16520, 11213, -7554, 1724), (-1706, 1325, 900, -555, 431), -1000000000,
    (-4809, 3375, 2203, -1495, 431), (23827, -16640, -10709, 7588, 862), (-4809, 3375, 2203, -1495, 431)]]),
 ([13, 10, 2, 3],
  [[(3081, 2866, -1552, -1573, 2201), (1429, 267, 201, -711, 2201), (-5355, -3659, 2241, 1731, 2201),
    (-5199, -3291, 2246, 1122, 2201), (5879, 4105, -2845, -1237, 2201), (131, 3413, -151, -977, 4402),
    (-63, -23, 13, 7, 71), (-15571, -6877, 8573, 4365, 8804), (2625, 3822, -3429, -978, 4402),
    (-15223, -15368, 7399, 6054, 8804), (13220, 3137, -2906, -2171, 8804), (5059, 534, -1799, -1422, 4402)],
   [(-655, -8261, 5157, 483, 4402), (-40006, 26569, -17564, 12689, 2201), (15943, -6298, 4137, -5140, 2201),
    (-5397, 11141, -6649, 1641, 4402), (30108, -25820, 16372, -9688, 2201), (9333, -8967, 5590, -2954, 2201),
    (-195, 179, -95, 69, 71), (15393, 3466, -3697, -4432, 8804), (21706, -18438, 11221, -6940, 2201),
    (-73852, 70999, -41590, 23171, 8804), (-27055, 15809, -9911, 8055, 8804),
    (-82213, 53138, -32927, 25378, 4402)],
   [(2245, -517, 1243, -849, 2201), (-38336, 27856, -17708, 12180, 2201), (10187, -9097, 6605, -3325, 2201),
    (-16147, 6494, -3297, 4074, 4402), (35620, -22355, 13614, -11397, 2201), (18605, -14466, 10007, -6982, 4402),
    (-241, 116, -81, 82, 71), (108, -1269, 850, -83, 2201), (25102, -16522, 10314, -7838, 2201),
    (-22668, 13234, -8684, 7394, 2201), (-4787, 5074, -3723, 1376, 2201), (-38336, 27856, -17708, 12180, 2201)],
   [(233, 1114, -571, -444, 2201), (2887, -357, 671, -731, 2201), (-2831, -301, 911, 851, 2201),
    (-3460, -1164, 1300, 132, 2201), (4879, 4850, -4683, -550, 4402), (-1287, 1366, 509, 72, 2201),
    (-19, -114, 49, 10, 142), (-5059, -534, 1799, 1422, 4402), (-234, 1649, -1108, -187, 2201),
    (-383, -2653, 1836, 437, 2201), (5827, 314, -2113, -1034, 4402), (2887, -357, 671, -731, 2201)]])]
G5 = [[10184793, 11608044,
  (-671498986271375816781228028287240042460372884149899723337742037803749980185055081807063753854722784378466650451444155267618840070024415162153,
   424763979126255060715200371569744189439695823227322982575184061067433780353586730635848508532557131953843307386267232989165206455939973013306,
   -263837094554120540792757411007263747279711793969039454287138977291366160069413984935512313952724540246906990515726771762482754121424240668577,
   208961835181217266263573115232689624590533997874509825397205007247813852733756099295996176267227156738530915429199491026658623571539125035334,
   179889320579751525875407223295264667121179878227843676968713278369818139753026422256408774325328668583985045287070086695906354024568000000000),
  152252,
  (58919571638796564685718382853236080528675382426341939064810669848991482501274430761567746413266325266726870245268269285423445768967126643,
   -2315266252690564620755578161672766965896531069669004115954140619800968249286969124935631492968528822068561261061280298097413504831148431654,
   1945579724014964147527061024641187564250510267714658768798323482496736042415946665880668196719779173615643695096082102445862175737330490665,
   -370282615897260336161378732446276193611524921584314732060074413823619304301277431004771237548759210437284961237642992905688089430404600926,
   4387544404384183557936761543786943100516582395801065291919836057800442433000644445278262788422650453267927933830977724290398878648000000000),
  -7906578, 11607726, -13652968,
  (-73523291079872104871159935561350903679399983611831323979082604721694560871908515847971579708031161451769106816717606729438078921140451032744,
   20035729184168105326447318763685890027947675389044049121069335363167609912099748136951556074924309333332191236783578443121715807965265095483,
   -15485866811955070069897777088584853322092539402263989471894276787145898158277099700691571661416789821748895674419934728739901961522274541666,
   25229660578840211054413383809786769044902787566320004839467870849198265262047285273663263773816235427805264596098792344802532779619541956219,
   89944660289875762937703611647632333560589939113921838484356639184909069876513211128204387162664334291992522643535043347953177012284000000000),
  152244, -7906390, 7913907, 181664537, -5684193, 10883085,
  (947505137015580414018221706454186726135824185041449853749804000018485751758251346057918570939673814953,
   -324912769463556427226989698728299658210144496899939523370534895651015732732914277114880829165219760296,
   -3070861023560429464858543257181326264087571576817310277034245555424217032148435722832552599434454322955,
   2016913959135291568636404385274913943632301684425436822262983701958045529994671432405982818084312090106,
   594986785006179160366866623572753014764714433024392799559924691635985341833531941142792354228000000000),
  2747305, -1221731, 2995741, -26743385, 16178964, 10882877, -15421155, 2747245,
  (240522358824175302435017355274601157994465253164729093320344221785694443253575052232996147397847485443,
   -140729654372737225072959262701033648631012750473312513939728500443365018227901389543157164042948511304,
   214634798777318254988236201121668054867943573105999662127470440026217835387981305675797950038094127505,
   -164434517573148913684900022250974874893838098071414788559547521070232274609258270992239746392124622150,
   297493392503089580183433311786376507382357216512196399779962345817992670916765970571396177114000000000),
  2995672, 2666550, 16178586, -57553325, 25900939, 282728, 1142879, -7906426, -10122145,
  (247713095510218683092170048237311995067824312904854159058432329154137547829153158461878030350132967677749724897477923783509795707802810,
   1087324998814956473349084474284315443993689196279397305925501655008327673756905282298894316225508643471484201693110064273087114472161489,
   109972694401823220610354449047141124863197338406142261518102358619212556900713325797488383594572550147315000376005146440745075218759957,
   -639567235019565574848109647011435300433427256896550120583104386490690986836212691061504057500614541354954993493405360221206508129467369,
   2610079955017360831610209127773315348314445208685940090374679391909840828673792055489745858669036557565691810726340109631409208000000000),
  -18024159, -158969, 23188, -2899169, 5483248, 195399070, 5185077, 13229801, -928955, 5142412, -1718203, 6285833,
  -41460424, 40220247, 4325143, 6274339, 558771, 6829411, 477477, 1468849, -322, -85583642, 273204, 13305, -83205,
  54394, 282716,
  (25991486631967963364962834744908909445423140005897318574534382517896721827687173107532882664866579709080594498610372560838950055301711410851,
   8331306741222425204590821580077858676776988389580834589850421387048572052820353115385849469652010442428149580476224795322067078102203778284,
   -9676482414978506369338947854870003747289552988753771437006345137191231465842938892880905467844624262588160600116894906198939327637479300929,
   -5115851299518685473658017706874229034866649052515853727937941742037891924524073424106075214525723780496111251763250344297529957900649639698,
   89944660289875762937703611647632333560589939113921838484356639184909069876513211128204387162664334291992522643535043347953177012284000000000),
  -559,
  (5507350341317298856066871144058682651743818074330537322568246689200018963688217099639271684063495440052475236673262324837131011716987077501,
   -2647605355798137351784061307265587359963467054980827796983525854522974548610883337070973885469911883592487495244532856415654594888290183840,
   843571197928254463197256620962174986949802911098314181872648265252595478425195711257127400868296084440108198379569076486027986406635641785,
   -1154017669147102958849293519319254663976421727423032460303249977876053050007967224620799581077740890918658816656811072914974256179475268434,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  54400, -23626, 2658795, 388426, -38736, -53190, 35185, -36984, 55991, -1176061, 393117, -38743, 999993, 35182,
  136388, 55988, 17128, 393099,
  (1057825350875119920642544514203784694519505684092522496753326654979161702030335828242669447297079393077,
   -753247163276645065182342424649115604010483004370481824915029008180569019771731872090826065019226978761,
   -587639911668803347601041329340793928643422443797623784423533512178876858786945890807464664768625362257,
   417837191202612854214372533205213240513484038639447322985311614829961011721014767174505140199255981945,
   49582232083848263363905551964396084563726202752032733296660390969665445152794328428566029519000000000),
  438849,
  (4058352430615717857945911107988773844053788390134882561761287893073545823185776547053428706046008140993762996957078657239671009055856759955,
   697380573699556949191372491549778426198480808671309305173181878740116566321242474009225595109255237776251568213630465251259077848089929859,
   -1267980431272282051470379470734862241906628115822357909232904831062017941851367957735015721743865810523168899854963882394919973148902322487,
   -698284148737267641219826595866738281881458394237602479502964321889805696893244597225050272232187875982020458534388072163135588584495501413,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  (95345397180648290728261812435917575939382334193546909837698121270454916634222469024493354742940706646935684423025434763874426398665457,
   907890505863689251008131782686647572959188785508011923750496322793374215642340821505729140416576648603130642776727395008076681853933316,
   -252741186695400482041604591102125096812393977238021334240349552992765489215166948863931129063257599098343575271577854104135104809135057,
   -256705775415117671921746420550064312618233392608789500821309235841887976717601093688516235891939992931516280750001483842455676567656422,
   1305039977508680415805104563886657674157222604342970045187339695954920414336896027744872929334518278782845905363170054815704604000000000),
  (-26463380771606487029168530155641809393445368458862525777923905508832133600118920441936396864947664280937932073500743181452541285323252932,
   -29126904653261870666957085268186505532588992180756991984661683723651913642578618720518969333584254036940522937466403558799139047172685343,
   35549041748976130399257311843487658380434988800906596432390742393268447259305125516105948967498331158443042349403972683855863585099655395,
   -3742173158975289533251474566694491735531763505466928515966630819360459294649389092573189324505721138848170707838197697524320421809551967,
   53506639077855897048009287119352964640446126778061771852680927534151736987812737137539790102715249430096682119889972247443888764000000000),
  -966083, 168991,
  (3777082219635394377909140919646621646743263270784745821584429103950864386691355547573181645813764809333581678928659144617079223910647828718,
   -848912507045328510208580777110759453641400667549491002937956690496199528918628391364038780529987090438312323432431768309946660603507559039,
   904668600816902554306378562935958735214056782324179553958732575157432549469898375384248058827830584797479899695491685895619022078521231777,
   -1454459332793050108520678245347094437092650198649036904960919547392018028462558431898275427997718696757359517798120869909089458753676825301,
   4387544404384183557936761543786943100516582395801065291919836057800442433000644445278262788422650453267927933830977724290398878648000000000),
  141391, -1407938, -3672833,
  (6861748377783122102263926441102617487636900393863777934131556745439047689028537006446371588656071802,
   -5346500576051644970753949320462546813529682153417394828277262965048981064182228273922374661797758133,
   25281607944173614365816772442259753278800228182850995550346030248324049497492171010244508636490190852,
   -17632960324549084719164998967777936451835018472465667693741459984539604175928216999945338644567403039,
   14511872805028760008947966428603732067432059342058360964876211991121593703256876613238837908000000000),
  (-929702969180068379163445791622701019059997985108927302896094244215100868540631880150115926537782960,
   781507136018620085338085552923762192298793679465969035137046036183155720792052121554289654012142457,
   -66419018295642195615194377990545013140089401115723870481507926006096939919521030626567975136827578,
   -9001834988059890836866643942099916501203366360921556518875642271557043460835227589039105924219148,
   468124929194476129320902142858184905401034172324463256931490709391019151717963761717381868000000000),
  151845, -216003, -102089, 1221, -4261163, 2132897, (-93016713, 129745845, -60548061, 17299446, 20500000000),
  (-2826666109823583399437561313766499491119256563322566772754632988184402775903792093460514104530296101,
   2750058630397384291182023480802769220287350395499169550430850081443543603793261526452735615773162070,
   958804370269843827763686929137155299340175575135755147272888155291606112938526828437925078066259620,
   -1013260613864251210852936451120778728839044521002123878060085486573170595673084547813662172577843114,
   234062464597238064660451071429092452700517086162231628465745354695509575858981880858690934000000000),
  -13, 520314, (-58336892021, 31414723850, -18443375706, 17429729196, 1681000000000), -676292, -558873, -8098358,
  10184842, 11608081, -7906340, 7913728, 1035652, 519053, 11607994, -13653202, -181665072, 26744639, -16178996,
  1221877, -2995723, 1013244, -2747280, 5682996, -10882890, -16178941, 57555292, -2995713, -2666243, -2747270,
  -4877649, -10882870, 15419397, 25900690, -2899465, 5483422, 1393520, 141366,
  (-230031980621658547936944444311060346527994440863310959020179248756561229022139331228509280605696374976731172666777115308408430918882282,
   -1087324998814956473349084474284315443993689196279397305925501655008327673756905282298894316225508643471484201693110064273087114472161489,
   -109972694401823220610354449047141124863197338406142261518102358619212556900713325797488383594572550147315000376005146440745075218759957,
   639567235019565574848109647011435300433427256896550120583104386490690986836212691061504057500614541354954993493405360221206508129467369,
   2610079955017360831610209127773315348314445208685940090374679391909840828673792055489745858669036557565691810726340109631409208000000000),
  -18024204, -195401104, 41460794, -40219685, 1718343, -6285770, 928830, -5142377, -5185180, -13230017, -379,
  85583939, -477577, -1468679, -558865, -6829657, -4325460, -6273830, 25899992, -18023516, -158994, 1142821,
  -10121922, 5483402, 195395097, 5183957, 4325533, -928960, 558812, -1718140, 477500, -41458522, -367, 13229554,
  6272208, 5142268, 6829139, 6285641, 1468950, 40219009,
  (530260392419503561709026347932192150252493230146426001370132011876793004977638409531614212894998094833,
   -372353589056299550380084176373282237679127393193873762152335249121496959940745891090030477635643138243,
   -241982924355133584912212681372855486741225102808430335212741353619069542191150486262972135582776331805,
   169553563771933266672726343324340896646149581038340506017441053350861999687701796163860414474664481881,
   14511872805028760008947966428603732067432059342058360964876211991121593703256876613238837908000000000),
  23218398,
  (226176256357685737332386121850868284684163863006218198757817867197440396099109198432455156104946244678414579699484086580022094724463361322198,
   92157585711788421300775600989708687842488684056288808309135091678300859290594880334454454996986700830630860127172422777425666957282099745015,
   -100138775608160745787997632609471116896079789785623532098832535897347668624009438516211357854966953960920370686120269886087935019465820925111,
   -41935017977336453557740128998993241796851055520518146363952994566927537519422427985922518746322237507527714348009648986770509714158239078923,
   89944660289875762937703611647632333560589939113921838484356639184909069876513211128204387162664334291992522643535043347953177012284000000000),
  -966064, 5483083,
  (-5063356427230260408274023286486159481592255947127102969997750030386848687622642816772636617362084974046648611577768373354859478515029212335,
   -2339684752960715280440997811002064697773375427664627753699328135063694273437491997993871368798198425483067769623658846128355610977483070216,
   2231595719321653533487912471678621781538665082152578022459253748003596427063304520810954416006295412771463964255334361394139610278919666555,
   1064902108321708706112883089956418945754129250286317988275248352580578178919425961398749880294142087589449467196906975246194023775033419680,
   4387544404384183557936761543786943100516582395801065291919836057800442433000644445278262788422650453267927933830977724290398878648000000000),
  -216511216, -15419713, -7008829, 1000092, -3076771, 2270407, -3905965, 57553430, -24693647, -7008392, -27265075,
  -3076643,
  (2421220409334738949810181753491913642726140289984014776136470607384897488778464387992601833902297841851,
   1357332833710324873568342042413764785986307163729180488882735187738884799142589107046849550995223284500,
   -1130377443853676878523288042912873075171756355115174699138718395067484304506842985796057650261386205077,
   -575059922779746046205229137126398305726028049773105192857342897560596847349131714864973310411837605358,
   594986785006179160366866623572753014764714433024392799559924691635985341833531941142792354228000000000),
  -3905816,
  (385462506938156596612917510144056157202185043555662140049919430723394961523932991739267731621399675871,
   -181606398072520509634930762147514941886513533255475301857000716940083276777135308464100608594510369011,
   -175167748112021087360443304212023047080926818836339820963548264640486190258290737266651096055878209749,
   83182877536259484341392133203152438940142170155869279071165679860201621028798730216613126236123452499,
   14511872805028760008947966428603732067432059342058360964876211991121593703256876613238837908000000000),
  -24692811, 116277160, 391183, 168989, 1393527, -1860804, -14554263,
  (3036417028830957802087351215968720545002055167381275035487826869029115416321907137626508557027674066,
   -1799451054491206867883530289529503802115094641847545972893332463895626340362337955521525056506227755,
   2721434228485696097483925224963032753900929659906175269075240706654222027339957710453765233149477888,
   -2074209147815672166345221845899327914674310448674422091297771605575816388325575730996567724724146578,
   3627968201257190002236991607150933016858014835514590241219052997780398425814219153309709477000000000),
  -2025027, 136397, -257952,
  (26854827888988942865279324210542429331335908669479837276533493758673452735174432039741499619751627795,
   -8760851925144639279123053108367240198167335789698212718048372482027953938403353391941439329674690944,
   -14418874964206051569063065052890903228200959704505850722518211333205753063928156522086056450405338296,
   5621394473105338340787337853480331273925935317640015304400246314829317449216255537822158677802973527,
   3627968201257190002236991607150933016858014835514590241219052997780398425814219153309709477000000000),
  (36878636030770327280390080990243521777587380018435529591422561828000143465042050194872831518622117507,
   -13190577861019317637522996167298717801519493327698809906069065607292125357163420937746472178858965956,
   -18369825439466233239341294677914961866685636602143633558230785764088458218848003414917791899489046105,
   7225589209730944537266761121750328371041596718404009172964868094096394058151935613042332786285476654,
   14511872805028760008947966428603732067432059342058360964876211991121593703256876613238837908000000000),
  -2666426, -223997, -2025046, 10204361, -257958, 172632, -173462, -730611, -224042, -4535181, 438845, 1819916,
  -1407925, -3672887, 4942944, 477493, 151844, -3, -102087, -19480, -4261098, -558826, -3137475, 9588993, -216013,
  520305, 1208, -676285, 2132813, -8098230, 25900609, -18024206, -195398398, 41461157, -310, 1718335, -477521,
  928798, (388346317, -519032640, 242215232, -69204352, 41000000000), -5186091, -4324952, -40219679, 85584639,
  -6285745, -1468545, -5142344, -6829672, -13229834, -6275631, 23218880, 216515557, -57555187, 24693692,
  (4726834959973828711903337639454668147762979844776359718411305379469932804948711862792912218098348137063,
   -2840311131483364250310397456610830548940195837136044431532194857260960785816294486640017409344510074339,
   -1804253856421524898003318418665725522371814628219994712987061033228963176510121392091329580237968443249,
   1051055822331254619906231066591085124228184322413837807570106083837968684734892654666053245260275608503,
   297493392503089580183433311786376507382357216512196399779962345817992670916765970571396177114000000000),
  3905934, -999940, 3076730, 15420839, 7008616, 24693805, -116280204, 3905975, 506957, 3076782, 8943580, 7008962,
  27266390,
  (20815462628842886182993465260257217, -14704844610464569466702217872587150, -8996354350124596950226732347639325,
   6355376751688875419170039599133650, 183089124827565229512000000000),
  (71644993141123087, -51853312225729800, 42883287502388025, -31281522390904150, 14799524000000000),
  (-4417911784973283645974, 3174752885458817544525, 2006029603953656370750, -1439498045036602398025,
   19135784532000000000),
  (-1130778119813684458059, 790642250456105012575, -501650522874867914775, 358542273806361697025,
   24877999844000000000),
  (4727976746650328288630099371, -3339558711870374909162046950, -2106140518355377698446571875,
   1487656591160173785612413450, 676296896929944000000000),
  -22328941, 55240459, -318740038, 281817835, 281817780,
  (-7727769724083195194, -10406693625721348825, -22554916417869152100, 21539295696286709075, 6378594844000000000),
  55239869,
  (2780778162372029980103328757, -2843427672856899077151217650, -2455773005629263814529554025,
   2129893005310983563122823950, 47200083740027128000000000),
  55239698, 76317334, 281814036, -747171031, 181746421,
  (-1788765179163393959882, 1224116725653062142050, -207497375826568579150, 164724350717968881575,
   12527620986000000000),
  7708660,
  (-11620339958211658683, 8293560418649012200, 5230186437837019075, -3732707457195517925, 38893871000000000),
  886875, (-347151148614094664, 246062150373250325, 151207695351521150, -107188455242376425, 3794524000000000),
  -97153558, (-179224723937801386, 125583937974801415, 84648820137238060, -59338770705195875, 1138357200000000),
  -54025930, 341331146, -7182000, (3548103751, -36506063125, 16237332800, 3840487925, 41000000000), -4135271,
  (-343591957269, 2999129784150, -1333679302375, -317071309750, 3362000000000), 11094456, -197844350, 145641328,
  (-82955561960319466759, 63519424142169508950, 43151325624835824425, -32690248426016977100, 6378594844000000000),
  11883274,
  (-463696633148756627057, 323898062258338922975, 207699069678777026225, -145086000047602239175,
   9567892266000000000),
  7425982, 11096446, -43813402, -84676441, -120734286,
  (7326033003, -9428773500, 4400094300, -1257169800, 41000000000),
  (-60737417746867225186341189, 42951174554181698497877600, 27153147641547196659099475, -19201665278461769961923225,
   1374587188882000000000),
  (-3747996807, 4715213250, -2200432850, 628695100, 20500000000),
  (5340155099682021479459329, -3562242344751808472890175, -2435446556907179341589275, 1626539446562024192248775,
   14039287251644000000000),
  72483274, (-322471253654096121, 231753887073820425, 133997044965586025, -96409616643946475, 3794524000000000),
  1242102,
  (-1822419550634088713741, 1297545182420950728100, 824191825715273631925, -586774297452397364650,
   19135784532000000000),
  224324, (-504505379776806381, 361420947262484405, 349451674498222265, -249196175655304835, 23763960800000000),
  886995, -896763, -1861858, (4143428842339, -3010597804200, 1892102757425, -1289606566900, 3362000000000), -410761,
  (52719098634756771, -35721559819530800, 22508034606723125, -16611634577605300, 5651522000000000), -369265,
  (-204373422797, 268708755950, -146209058325, 46156613850, 3362000000000), -896760,
  (-2046673287067, 1505327741900, -949130999975, 645463004800, 1681000000000), 2638347, -369228, 2182040, -4134980,
  7426102, -3533655,
  (-18668256964057661639, 13238753794224426750, 11358613596934196925, -8050954937175024100, 466726452000000000),
  (-219254696743, 123407560000, -71336456000, 64566256000, 336200000000), 1028417,
  (-36528787, 44250000, -20650000, 5900000, 10250000000),
  (-2621112074927720460366485184, 1853565843518505877686650875, 1171765296461892678112806700,
   -828634567933313842789717675, 112716149488324000000000),
  -579996, (-133474985444542589, 855553147335786625, 827884261769594275, -926990298332005675, 466726452000000000),
  1242066, -410724, 7708277, -1861638, -896519, 590557, -369216, -1586844, -410710, 13982, -1861580, 11473603,
  2638357, -7181751, 11883433, -579980, -8003110, -143172, 1363332, -198685, 1028467, -3533742, -14043971,
  181742464, -54024576, 11097801, -197846525, -4134590, -25890413, -7181294, 9102489, -54022003, 341323104,
  145642446, 72482576, 8107240, -580070, 9185453, -3533786, 1898304, -84677709, -120733869, 145641458, -120735832,
  11883267, 1897830, 7425963, 9185904, -43813540, 8109253, 683921256, -14044308, 15697492, -8003693, -48741979,
  8103720, -370288815, 2638328, 1028364, 2182014, 1363407, 7425931, -8002532, 4873551, 1363270, -908924, 9185133,
  -48739905, 2638320, 1028495, 11883192, -14043079, 4873815, 1898454, 15696944, 145640864, -120728807, 683905694],
 [18874610, -15399916,
  (2053794131358965466067236626217085997486422278147101249278522842326346062231069623011534466858001264096913995761223564653822873283155981025,
   3368587296295953519969462128621294810613205247314478765166918461992558393575610768741782378110944215103027840520092555481483599061955668989,
   -1274795497058136884350834208782905734905737045124162705362577012216894119444696936479792927999389500936137544766614647297214058301670223245,
   -1255651765806781616511365776204718971355212383351918353156428491795877283717733357544195991707308014162425738120670058234957546482262945877,
   4387544404384183557936761543786943100516582395801065291919836057800442433000644445278262788422650453267927933830977724290398878648000000000),
  3372543, 2580398, -3001000, 941949, 36660632, 6951494,
  (1894067165603662054640527558038912256369471802840423283006903402996433140568701883948465757512123289351797862718379050361448205394432387,
   1765232279457761462413794986450780119252099207218831208188481286199079898513544571030106336375920899715979672098132719554637531892569262,
   -1371920784001081747493454183986190988547592558122260097997664241125126949578530439846440471967463194501472322985978552038381733522632323,
   -421837670062988990945737230688924183709091386206165016336179969172287310673494099326586168105192498166242155683866958634138683022916460,
   1305039977508680415805104563886657674157222604342970045187339695954920414336896027744872929334518278782845905363170054815704604000000000),
  652248, -3479511, -25051516, 15872992, -61108036, -40383638, -47327361,
  (6278151167818765640047050363485338357228405895712351078221603698617066801553111465426132870690707984179,
   -4577931296226714371409029200264845278881307182881613106173179029127454285907212811596700996156114869486,
   515346456490568322629458338879423138914039612100599152477294462407550224671808164599534715118079468503,
   -303536217013033349266966609244520223997065087009767947357081412951693596029366542470602992159257649250,
   396657856670786106911244415715168676509809622016261866373283127757323561222354627428528236152000000000),
  -11551974, 7332350, 26718084, -47618658, -1096114, -8478370, 13866013,
  (-996060435924297190959994131289680051471588312774793190128486615846282438354549930060425598036459496022,
   710436870486301421216505326692873384509277108528557372568177957763043611616662914971041379955690467655,
   474573717189037855230567336161252536963239042729690026085205656856316149608960232978029994695316145345,
   -337842388074510071455781503723933586300341345478915990129205607826843126638428896203085892283717231502,
   99164464167696526727811103928792169127452405504065466593320781939330890305588656857132059038000000000),
  -701495, -33108313, 133920245, 36662396,
  (-3930434057343311592043779779810218113380424646435703728548855565734280690235021266521906947310292703505564459042952078518668407924667629850,
   -103115158181907608286058814897402305068011118324097009574473332657567583646699154221755510704516504033834908983423521142371099584395030051,
   494658346104844596933950644536516299311185404637202016751186410795382253326981266245052613582524678316210351919920783859520360273232214844,
   931555381223280490080856241583282230237683559898204951843667204275793172923481964461180278562337736279723863396909742690149952193127686515,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  3484516, -2582202, 14844964, -107663745,
  (-3533384352564202205834460810431232783799020023123345660899336639678284906158603163527057932848147991652419171149109859743299577425911180695758048,
   2226436532693583184751739778554090758132825209620090329643987188778269873212957711197298320090230944886475542407411398439788750751905967439066231,
   1178578886842442175200662756168867463467464064852917232602526405789749236008436830291567958389943467646289699930917836036367589643865002520350706,
   -713598013393305710758048002233284135629849307075729557823836615565607916714476461145790784490734102838852386649656425710213599089237970549960855,
   310129188679491630609202052961036286116914110064802499094061691909566472934217551970048726936866624638790218074908829463742554338355232000000000),
  20518076,
  (-779723777043563058069972956058049260018221082698292619490130871522034698903655753676031086572711816873158364384672487579456814220769038188,
   1240065809730081485788944400037711028896631130882824883901746095244392182269381673502773054329667323563723294519994371363956798710047922737,
   -467792399620714900384896955435414003971032102037731824033720713282937651202096873576821310243194614831251255958824605761561301425449832856,
   22830009817880878798413816186245432504522064770850408761730408141137564899511843520393585080206636746103094313759964433949350347069674773,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  -34960778, 60607081, 64939368, -22079925, -13443070, -7504651, 11894325, -24398411, 59352476, 61860308, 30456384,
  (19807587334, -10135728135, -1930211026, 1344307897, 164000000000), 21066286,
  (1089225010130151213675242721915726359748488587074571150016157675423973505929246952117758667262942083126,
   -963298342646780722425346939115923789054996979401977087116039616857490029018205246569901552631406007783,
   324274008349850793871000811590355409694466130080374302643106274233913730305599259368173868043625111064,
   -142451733565298137487627194935137371643516032545287925617502910885812669135586565824315948006720250753,
   198328928335393053455622207857584338254904811008130933186641563878661780611177313714264118076000000000),
  -4885613,
  (-4412496474212983445562369568625452221628977390353279625522902225255729079759793187351111034762934251259,
   2866405655494414580864014995070638816674216727423059329314534865910785382605064888467567316992531217940,
   3091324164482897198854662484120356433957050367962924507532084689620190131617753150275137940675938805219,
   -2060057910214838170019818067895976466133259484824047428182203293732322954644389408048973665344346394204,
   594986785006179160366866623572753014764714433024392799559924691635985341833531941142792354228000000000),
  (-1648792111643201046716357439072011092644770354134683709631861153162943413069979223161385420999875351,
   1682959076219390037794302571976559859343001812497006304789836879737694477184130823549537141130211282,
   -166895867098840402866793585561769923917955934511950878432846365410966931456804299687912865982360477,
   -113618735302845151189444612132058453614237827726436918636844157990767961996899598805000665113968140,
   460159926532234462774065447465392896183073807443459241732347015959772112786954324163025796000000000),
  18875359, 942130, 2580459, 652248, 3372899, -15400867,
  (4355336188443378283828533564305298494347398967223040069990146749474564975041155624519346585131583334985592561483086283673522609046659037432527,
   -3555907971881067656072018624364315183312940518836659190437807776584876917839702522345297434123860698606461387132540648261057899494301445706309,
   -508570978256215955822605348228200838977954190899340895171096698268127553949460497273915080541755654271252768210664357233093832679830932806949,
   573389105649799489363343569437322838730149699401560253020067979656782858704258989953065607500688712410822861767744818326666111254565926285843,
   1891031638289583113470744225372172476322647012590259140817449340911990688623277755914931261810162345358476939481151399169161916697288000000000),
  -3479513,
  (-952111995389429366268880681442540744885519586727938922356952861690656111948551035064786799511618683782505005682875761976935104698090661175,
   -764441415445322850476876454388234527053883305133622652752167014732508080886194168689327219539391448372426689854893248591670577569144999592,
   581977188011936010797027161640826766380652224673502564378670434178515014562832825259668412721138901708547695976187934537573793043688315277,
   229350916327354982729109609729680023158024169872904576254621591627470191915434900942208658417479816815766221436496213352657573034213810074,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  -8577635, 61107462, 47621874, 25054871, -7331611, 702535, 8918408, -13866311, 40384229, 1096968, -15875695,
  -26718962, 33109824, 11552302, -14891541, 47327981, 8478095, 8724061,
  (281274075380206704537380339762113523392216037215893626873967086664563532453973541763419994245885801760155255412310814170187430848048947458,
   225197697234516705132995143464219585312970497952544413051577111254247767714366419757529016730707404625840206201815608363645866193503625131,
   -128141708527309689297381199680277538999136218191514096340011755473463919606477495005983173718154400826955775644430366523060840540531052785,
   -99061843629403788815727955941953592089574166255634305672702129189593455486715809405214460990184078404506016229836459368314393981532360649,
   548443050548022944742095192973367887564572799475133161489979507225055304125080555659782848552831306658490991728872215536299859831000000000),
  2363361, 348630,
  (-677536854853224929938233285499042377340345090925092393905822715187084428881081751339762810047825362263322788038910015856058779451870397881,
   1898669563842233538708141407867308646812379353826882564894565062773850188439363069358433818579532409675553545353267660575574220713671133662,
   -685999602470810289728284189245655443917611460849450068614903038748419473063033360511641236209714260327510377887744402663094752679369625441,
   -139482277338587713476381146795386020539149831747639265972624539535357143773224138750561490272328492362003742873934407854091200454939220812,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  2959067, -4077901,
  (656544331625976374789670102869644884390445240751285254826853461313939284420679998704969549237698548850385255599497035457245165765957780129,
   -596919727459672571460126528837738849208613035872280541166220742585877136977433029754903549755867223786533161345755522046477728838514658520,
   474741069708387280180005292075102491223232287620519697659842002696827612277558839957012127855181635272896352330111036715600837931834870405,
   -276460085353274450313218011790175486644293895122003454122515799133519914049237530157697565573332497568134298007796208771666902262254005730,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  -1172397, -35027002, -31554901, 29951307, 12080063,
  (-777739905272973701542490544870044945109852629903619074805452834657163107308491478676104804140795531,
   46734896650361095574088065011682110237407950677258770581468730865408804901740608793856861020545886,
   -261820126124860604479134574185522215963173223358935130255195386296441471770071516755381810479007538,
   414027563816239028024279348573186287174239599123237174249340848668119713755042436120682045895248249,
   690239889798351694161098171198089344274610711165188862598520523939658169180431486244538694000000000),
  3119639, 12305452, -6088547, -20033221, -45612297, -33067125,
  (134615202166112906727027169422463939623100848449786599028133010129790728399247189813630246758386822,
   42356125345366678869783513017028557672032089359371881396477432085259098728254539189068823506446023,
   -64975184445136807519837535261806785307687765415320258816380703519315140959827722577759315362422442,
   -13887867097566674437542757234609962896516740771234062244556306843339895416257140356862516278827427,
   230079963266117231387032723732696448091536903721729620866173507979886056393477162081512898000000000),
  8342763, -9465379, -3267959, 8257877, 1362871, -227695, -78206,
  (1091872794623835144491197309797009292662285002301020327009293635945430434284765977863528345593379165004670661145003478682477534412196811808,
   -936267797482927286559355371383169540025607258054808367261110942795853610354482034994697114084768044708894086148529818807691909663648850379,
   567122732737950868578895922018374850939158744310997583208602313501662533461328901180773331577489595462405774564278836107607363299062526742,
   -326376573102279101208370657692930927757438448556699717222778954106370280146143356620727615455075707055710972162479410635682175439376102575,
   1096886101096045889484190385946735775129145598950266322979959014450110608250161111319565697105662613316981983457744431072599719662000000000),
  1050248, -1659309, -227693, -1659353, 24861995, -10114786,
  (-257511830090680514031361663861741032648229748417525066367567867926499375679348557910606502278979832,
   214704932281000554371748260929864678123940400565052408248987023478289039841579358646256831341495531,
   -357252850937225214267649601622001559775725399268081874195198304656544190535651034798738989926494338,
   236220452635777594604972495133204163165300774610169348608974803134270357038370379205312590373198593,
   230079963266117231387032723732696448091536903721729620866173507979886056393477162081512898000000000),
  -14771107, -15499645, 0, -4687119, 14771159, 1928066, 10115129, -1927890, 782921, 4687060, -7, 15499712, -782948,
  3860834, -144904, 78933, 2129165, -2665758, -837371, 2924045, -10239008, -50820236, -28446805, -5574850, 1028748,
  4049830, 7106554, -3084173, -23251899, 36189002, -15712768, 6243085, 50, -10831726,
  (-16750202299519751233649657594928650011102022534510907575759220023395018463492014014837154530958924772,
   5669153665404847914356009007012844796528493193082065904839858754165035149932011257222109893429038389,
   122247364971671760710925917613147800839526009043380555915213732575433898547446378069891431941658810452,
   -83512248297112319629805603159652890637943050696322423503956570931251362569147972731304653313488485755,
   99164464167696526727811103928792169127452405504065466593320781939330890305588656857132059038000000000),
  14154664, 8724084, -11093424, 2631181, -1172133,
  (-3653774827042572328571379514723990195048887737296946976330433338225553873926180347385038163638188449252130469924970327871492261005832853,
   -772630119004977647270902804256639150892412292772947905195525854056737781408550128945134909752363991667805350168703506658888116483979124,
   319425758772159304498619201889039081900469661601210905647446052747793471492806673448300739996175495891350618655088425440743881617145995,
   1278891686539488418249848723633061683536712838088997585232283381522167870474572981577156322234721754090965450713220817285156981146142010,
   5089958705782115496446359099520815661852183753829542101995169440603761523202603764823970752230452962027758623933848868086309604000000000),
  -4078296, -29948420, 45610758, 35027634, 6088719, 3268212, -3119503, -8342637, -12078676, 33067027, 31555421,
  20033079, -8257224,
  (-2596417131928665766584704522306128756342452937055316847299338943231525507600345681370813795173694163,
   2112601603295018712283761547637248071726698541021966435215092822026089752597846265347128380745497947,
   -789690915517841263436491826210477523769409818255689510447932254308474135338871065262361479173818334,
   429965115073757588778183447797437096901026938197080370642083434888737584054757904542901111886142753,
   1209322733752396667412330535716977672286004945171530080406350999260132808604739717769903159000000000),
  9464992, -17638307, -23076437, 133917199,
  (-213537112937002950348457474449807273441586301010370594620730268490164998231464154345201019757872625556291487176580283533803950157923108534082108,
   64756079427984577533385222285355186242364973784672647593998195956147441836762664202731102775969716608785077587354064690711342009189395356253223,
   -171558157786717534370517729543764875269991986070991166327977820706204278698395381622597495648793998090105192612061194743317620300552504492026866,
   162725826641789854547311306922861574334914710693212312080628115563670899471107214465830591018079869052765324785224223735426362084508231909833865,
   310129188679491630609202052961036286116914110064802499094061691909566472934217551970048726936866624638790218074908829463742554338355232000000000),
  -34959313, -2582305, 20518898, 22084665, -30459675, -60608744,
  (-2873991555084717033393835587611542316191061208148910093649151962287773418891103975783380584368244512,
   1688991947291422671273339260981041487712762384541530666618339369435053982129732083373531511096415775,
   -898542519213485971119785633234656268016051482318154823671277944173023518631284588974981231316972560,
   780224862381499373437347592855028576718079672999370883103086872618932268598030863415422378058486479,
   460159926532234462774065447465392896183073807443459241732347015959772112786954324163025796000000000),
  -65796511, -11894076, -7775056, 13442497, -32981093, -64934947, -61857520, 2634115, 24397313, 4885270, 7504520,
  -21063145, 15203079, -15979010, -1059292, 8907018, 19846847, 37697880, 9206064, -16303313, -16134998,
  (-52080229830196652311072626100302870014580281778330985203671659613184166551204152395607137951839177183859387,
   36799058134741090298694971709948240205445246856872675908351746624848925427509361197864134802289691247138329,
   24173760476859124778469886546822563955896125091451162186801825796909858080719134726877394480088439059188544,
   -17081264629037901555003165310088802670779098515903596805010175056592769509837517007737517303440741114484345,
   170959536225108812078746343173237699575727947089008864406885028063406454886834844421695669781512000000000),
  -15712777, 3337921, -247, 51290288, -12575614, -883585, -8398512,
  (82372459839931982860354040406943036759779297102669445396314977847256378580842376422539432181754082003576239,
   -58212266844721696008085078935369423672442853505116731943497452842966367722626649479018766233839599987906568,
   -36802821384306870668701890608947381378172045350701331588530939359513432992351120358394852137823329652699863,
   26008399771591038161304291665013005437707083156874364409944769173607995099049941764718119442885844021801320,
   170959536225108812078746343173237699575727947089008864406885028063406454886834844421695669781512000000000),
  3283031, -12182968, 18949752,
  (-44326073334977936969147940949786379171986999935891668423323191778531019719119686306027710136745762687454719095561003262220630051140802888,
   -47283499549799467278931832847583775106088565650700018382912317666898239129823164600523645468208078621504558310542191400661551022520206080,
   -153639015632172307997506408408177763599697308249207468742606327515256031557049174917467347511334916119594418550445568253085559744157568751,
   144816422674565836649039325879151449769107101567482139673297677820079175897265773741166557738055330027864805394564041491547204098892790297,
   1096886101096045889484190385946735775129145598950266322979959014450110608250161111319565697105662613316981983457744431072599719662000000000),
  (-1343857816720397448882418498549172701121285050225671149827891318588465985882223759034577122313284106841799394910028736550088743588351203,
   551022040326738126847661427904827099181618380619731627923413428710427073239619511253759853188702216050986682208297531273381335432660015,
   -367484068262142840837872508502303552704087582146435384384510659955263774423930498167559964228509715769746018249582521710591588659677838,
   422925121138844449857026246383011444767362003684218685705438785942812958227359994034359507451736073930274865435537343010769523734419952,
   5089958705782115496446359099520815661852183753829542101995169440603761523202603764823970752230452962027758623933848868086309604000000000),
  -24882259, -45643982, -2840315, 23076488, 17836051, 782854, 14675228, -8257883, 8131630, -32436498, 26586635,
  -7592775, 303965, 8296151, -13013365, 8780857, 3860882, -2665824, 28447699, -36189923, 10238972, 3084100,
  -5361853, -4049976, 50, 5575083, 15712955, 50821312, 23252265, -14154877, -7106529, 10831726, -1028511, -6243090,
  18950323, 2840323, 32435910, 24879338, 8257218, 13012493, -783015, -303944,
  (-134615190432034780155048368683795029255581995781404509219922345954941821425058313746294980601229024,
   -42356125345366678869783513017028557672032089359371881396477432085259098728254539189068823506446023,
   64975184445136807519837535261806785307687765415320258816380703519315140959827722577759315362422442,
   13887867097566674437542757234609962896516740771234062244556306843339895416257140356862516278827427,
   230079963266117231387032723732696448091536903721729620866173507979886056393477162081512898000000000),
  -26587338, 45644331, -8131062, -8782020, -14675402, -8295841, -17836695, 7592918, 3533791294, -545301502,
  1073958308, 24114975, -108479791, -63386168, -175023323, 1067689256, 35521778, 1952789260, 246987988, -26674557,
  -28847880, -72362597, 1044283199, 273920079, 2931487039, 1952772332, 515664828, 547748871, -64535137, -203455114,
  -348303295, 474956507, -1418881059, 50613568, 113046492, -109072791, 36277626, -457226737, -390822053, 3533806012,
  1067695970, 1044291917, -63381493, -28844703, 24121068, 246979203, -545318059, 35507014, 273934343, -175019703,
  -72366874, -108472473, -26666473, 402181209, 406159620, 1951369, 44270355, -102080904, 15165501, -348315742,
  -16121794, 101955069, -62260440, (97842713846574, -67789704602625, -44838344851750, 31074590528125, 862000000000),
  -138932297, 29307282, 443495813, 11988304, 65325842, -138932282, -41667752, -457242296,
  (66648495549249005423, -47132604907528559000, -29811261270662116025, 21081920141937282850, 2229132000000000),
  147391047, (8825540765943, -7040826306575, -4109405986175, 3193686754725, 5172000000000), -68352621,
  (823470108274538616, -584263327205647955, -368995661635931654, 261793161639792303, 267495840000000), 56497048,
  29725580, 5687524, 1950046, -59258529, -64543255, -59259584, 41483869, 5687835,
  (584994426389, -406037173575, -268413911059, 186251622757, 34480000000), 11986701, 41482681, 70837855, -62261950,
  -85074772, -109075453, (6354929392374, -4505034524625, -2946528966400, 2059598237625, 1724000000000), 30668297,
  20934275, -32720874, -42785619, 54669887, 402178633, -16115383, 515666611, 15168309, 29305968, 44269207,
  -24951902, 406156368, 101949856, 300685172, 50628916,
  (79690145465, -56810409715, -36437139685, 28434117881, 34480000000), -119569877, -53229876, 107968988, -87532789,
  -198316191, 2931518867, 474974665, -390837847, -203455598, 36282205, 547749009, 113034723, 300688063, -198320376,
  -85075015, 107970056, -41664816, -119570360, 175683266, 54670588, -80723183, 56495653, 88887495, 70837238,
  -32720998, 65324686, 30668051, 81821327, -68351353, -80722005, 443491691, 147384736, 175677961],
 [105481221, -25384562,
  (6671560164251220539807859008837256306385151371519561869447784137036252438189346714539825332518873955953380355410924442720937557632536923501,
   -3845953932828878543117668207434578885606761886273506940655506296086066717781370632061998966301772968706278659986042518206386380041872734502,
   2627237434095267194782659727872462948232858037960344168207251509433952778887056596767605976514873298094496218490692152328062676076917776081,
   -2312450141421722337186136194792029833039098044463721246499720046289550311204453390964166402849438689795114383634324581999719496255384969286,
   4387544404384183557936761543786943100516582395801065291919836057800442433000644445278262788422650453267927933830977724290398878648000000000),
  -25170616, -1775300, 15183257, 18046406,
  (-4013803403476684299181228727614618157700352883060786999908991546065542553415336709921134108320524662177270614096354445956233771968126349244,
   2618585540695792004513786406981647246413372939118869053131547834227711906987605571073956992493019242527317361071905233681517871654439565007,
   -1644823095541169548165627127066163531056801374547070708312234344065724618846352749906209828860709642443835071386771848756612982682044427736,
   1284144803909436563163546837183122380477282523160637376146104178880509081105871228975563472833614184725015467469273551889780900453986490055,
   1096886101096045889484190385946735775129145598950266322979959014450110608250161111319565697105662613316981983457744431072599719662000000000),
  29630887, 4706232, 2638143, -8165250, -8125400, 77067989, -174079463, 28801691, 21601007, 117425884, 24387978,
  92808883, -189237, -147571495, 2192468, -56453422, -117777961, -2875128, -15504659, -105213013, 26503729,
  29631423, 9255214, -1626196, -10814554, 5685785, -7282686, -17929541, -7815223,
  (-2541143873198937530833426542038029097364819103738306522244918504873210264109533033710964228909702671503485133966594440476356763837773148367,
   -753119797744031748334136157161948266624621824971276193031393371822368416385024164325754392103709099492710247135021575161196600379225485062,
   645988229676459822297363123104152252564607788851644471990245382601013114198862077768180833767721124212603208661233762406180534145354121883,
   678179271535691647805215539705745097629996548516008849752781627999943479671452953784713366200295410949611614673814140484881524687149989198,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  -10749329, 148501348, 52035617, 146094230, 80799716, 39217450, -24303118, 1326526, -1764361, 40716814, 52100536,
  -13978767, -49365838,
  (232616724904758174809221690617859630216776411672387670381548567176093453976863591264150523423899102,
   -164439729429918946012911377623203682630366017939080474940879740846105588072525255101365638426846509,
   -103973725427720451755477922416110021743628058978755547719814104718057086107047310475368880767489004,
   73596835193091899999253982262390918017608656039358431794949586236846654756297383109685207800867995,
   6593308861894029990435241448706829653535692567950186717344939568887593686168503686160308000000000),
  1541025, 48755158, 4115618, 105480659, 15183420, 2638264, -25170304, 4706272, -38261672, -25384810,
  (2278846979373748067019699103786484712699973810211837701084358638185877419907842759001927613228486359818256812643886491238373853068300878163,
   -1607770348322020707797236561295600691087346018159241851971143223152790413861760166316275914821929847423969824605266143527900918200985267547,
   741991719933271153536450576764550176986632602045560810800501536509341705368767172175478599323084541223906537428615875725993473154866013741,
   -513766346275476256184986602745832028859367547663148778512821029498080584975113759146572853516858255859780767578570886554993327728719242827,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  -1775109, -9655794, -21590162, 56456610, 174086153, 147574080, 8129252, -92808655, 15504280, -117421606,
  117777812, -28797156, -2193157, -77072789, 187642, 105214664,
  (257757101619075701905570063950241668661787064728711984389346295685581556682834410371656558906152285999,
   -208280336781523364982418725976814663348720519974763540696249372187393149764117514610076394387342725944,
   -936348839401141688149389009932706811822599317189056825000186590642272367181486682397378638040929635313,
   672205161306316752405696935320320456706098361305765957446679558402558608280469759446616159203670460832,
   198328928335393053455622207857584338254904811008130933186641563878661780611177313714264118076000000000),
  2874221, 16476992, 11196689,
  (-6821245428090694409496639906126322683120454526418114999719793883060953654946943712061783386024954829891871482930921828649722766098487643772,
   4814712407004863214062404642363507630746011101952690635249298695460689261649581950081469342088858775310311479822653847362372805981230935551,
   -2853378365046375988933652598168415191230871997277521895935885338428813006863930595354450280734077297659517990418024060923308758447093705964,
   2004000748970474379359934113818344294547048270996945339872965856501427262931349418953334259042204006970052747344192660871047486165073024993,
   4387544404384183557936761543786943100516582395801065291919836057800442433000644445278262788422650453267927933830977724290398878648000000000),
  -4271315,
  (4584507862920934253702126958279857979745622693312638286466531551459248223972248665883805125362827633698640792824493185598805008466963210706,
   -3379902947648725199893586730641477071540035653866321819103928174215368722662054978092532726604776134683257053129004481464145757795650319931,
   2083241577554626451445737974149930556174438661946877016285616205432392887939665006143696075805103486855838571653823842454946993433631632324,
   -1419169853569269752901862186385012074111828648964666286200953087181899465083718046198418920061223692957290204866932151850038929345560907545,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  (445914046459253521227715802185228395527666972005528161126093374037174888682866533143573720943227769118120802005749796428571356392782596233,
   -599280025390165500948787128125039139725630416490142524843243296771396896932271510792484879279245161964564116308317998425729026412391529652,
   368611589854431504215095509747226937545085571738753721534311554364737843450067100098626189075743641890670155708803694815517585338454652773,
   -137403133245693713679035807174906124803895511967162194925717608483003080952441870523242995158606965789329800052136211212627063361829656912,
   1096886101096045889484190385946735775129145598950266322979959014450110608250161111319565697105662613316981983457744431072599719662000000000),
  24226, -7367981,
  (2192630664568894913994097419922160907153648024890863308570545265926173273495233480460462524970968899530228535044434534240031818544677792269,
   -420960948473242280157967723489770819143075568043355415223372266023993643087146242460120003140925688616485184908147923849744044553937625802,
   568060819644554962485837922280495201356234087409866143133197813707519425443367388051529937055630132512089137849942560670600053151011871639,
   -904989121932903853813722053188501366781208463144274553287658757637139471455327099018476744985417432197863241588201344194131773589638438454,
   4387544404384183557936761543786943100516582395801065291919836057800442433000644445278262788422650453267927933830977724290398878648000000000),
  44678827, 6857917, 11993921, -38595767, 41643807, -8948714, 19810490, 4862491, 46273881, -2833912, 39652806,
  15482268, 51594922, -8221736, 29469536, -8513459, 16960810, -7367841, 1696897,
  (151432771171213442511286480175610551193863499651249197395324718741005901986268164998099709608771658919411607152417172848825961742806828135,
   -90503238054007651439830324908954285338854843544382732654400827772369608487010439222660375580710559471290826765763837969823963021706275050,
   -47629589704621424648023078266362912085996637355899726606452582304415667436400005827493069545528401353498613041173793152122196473258368633,
   24577392543032736149952587548064928276215298046857651658950156950140418284939175279563449489914514239406226998519982887753553604911907106,
   1096886101096045889484190385946735775129145598950266322979959014450110608250161111319565697105662613316981983457744431072599719662000000000),
  -7818281, 2001756, -316112, -228447, -18796839, -16520550, -29825992, -43659353, 97498411, 24688611, 46450687,
  16278959, 56663501, -20551385, 34544707, 49631331, 15373946, -1665378, -147, -43755030, 16477052,
  (-1827544760520657730411628211839800138866702427782862264489025011112458705245416818760441564139306021945521553179471040203222259100795325016,
   393063697338161989930821666853282801338265603347796968573035674175923000806483584076895693031582546146280932540841857992370851871007548655,
   -528065802050681478535619125066159002131449576608413871486449124472384384202200667132273705484298296008904485449583327697819101270844663890,
   775552716841020689870169291932386196133032034697212141476222798103871149121812423698432871117542451563658921722678444822186777810153307341,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  3451336,
  (301646949989058072413713984917981647732117211866364765008840424907681083744844619698481117510879051283735732102589240208337808733251767573,
   201373494468078951104062285147482172853104049735938051719539488866541581347780018607529512764467159344791006228776213686344545020089619496,
   -200304471336243387255728578489316189771751815908999094628183033818789348711543233360729339899491870415210816760854357798041220496835775479,
   -40599183798478441273578632063740127093850626378358402216956926580842055928754431192997012536767445974381880211162794277900069439451439048,
   1096886101096045889484190385946735775129145598950266322979959014450110608250161111319565697105662613316981983457744431072599719662000000000),
  (179281072479063355472586889829408176793337136381470700544151851978733376422926138871359641958693632167459681345125223079014726462947505550,
   615965692306959966720158911443012752676987893042785821327433508690139950116853585916997010103304797210919571492478504896413960565133344385,
   -552537329084847974907432875502046468081930113989594550505993744714775014054526435499488895763025297527092109098860070145027190073693538476,
   55577944277980854806673516511238147049904447330520024289891072428672096764849378745727441729370101945466867025407254823048055553777512503,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  11196984, 2966114, -41648084, -15483224, -11994893, 2833429, -44679424, -4863359,
  (-1229600892557091276937186183842906591447441007480657327560461356630453637775409423768763732848581765,
   969840865658263109779818425916955015388304981333652047279063411776142985992129161270820534189113996,
   760685874563629624072764376807860204654860191112935520470766820369712976976955950888708875131299053,
   -585297400332467488081608930628829539117045787241504092690661140017733149090178859440915645008059156,
   270325663337655229607844899396980015794963395285957655411142522324391341132908651132572628000000000),
  8947325, -51594114, 38595514, -39653135, -6856778, -46274312,
  (21720504082320919596393265355912460991612004994013808099845018911150890807645787620725866498506750963,
   -13341998765733192631482742562097314293148760162348863935265462094127932036541146534175847704735574956,
   -10610391198570759674345188436054000454269522736987509666208794336115874318478769573510934663486913599,
   6620312306144206037566196856140709299220770850916964990658503201974917547550922187408193635246789012,
   7255936402514380004473983214301866033716029671029180482438105995560796851628438306619418954000000000),
  (2572588782570709776387583695438094662951631022276447273758567250444240707697414702925792849910456663163,
   -1164150972446095754600183900209831651381240822400644100790900224229007014241771729349836016740949148103,
   2105689056132862537037428228408361472327723163153975391190099868191522209690516161976151807869261353739,
   -1785574533313976703042416165758216448787849844758397872375764826852749432361468617906990440820006943113,
   594986785006179160366866623572753014764714433024392799559924691635985341833531941142792354228000000000),
  8221271, 17529338, 11528815, -7815507, -6363110, 2001965, -16070493, 6726713, 22925660, 45694505, 78047378,
  75453304,
  (18819893009689767098949255917620126042908847729369535114988624511905886279064574416552276025568568428,
   -11438794325934219458663712605144615384730705233713608139820164182438406047456000731599749456543864597,
   -9565401425528154891835296823740139171264367716244264564273358926594072810032527428647946389678912008,
   5988467025959367974708065721864599049953250338779984223341323224126519124369680875184111196652046331,
   7255936402514380004473983214301866033716029671029180482438105995560796851628438306619418954000000000),
  27461808, 316437, 47245657,
  (352056433784045244714514489707516413340189300472754527285293963810519801636543704464888617643336979,
   -239860224912520414347549989096871899322350132263215424416620966573392155222586215515532913860830975,
   -155843302450062690322661010315495170887096473054652235206163334567894471243958372555983295738957763,
   106386048606641520964805777796526550141420206663838744821857197397840809151093203937992285436060979,
   51098143679678732425873121227477929814901617401613947059423281658878851067805903567742387000000000),
  -46148396, 24285638, -734, -12505378, -15373812, -50488875, 65494914, 24048101,
  (-1351699001770927509344826112851507904479811593694073238751208602655843835844775676597842886696855542890930183359146761286652690274705697817,
   912822730918686117618581825167639509378320008637550567195794521069865463440570298447362177827119076755390140148633048390716124603440564928,
   -281120217846784546753090414584091409062746546691427788617975023578357644298820794358447734064942082471217987202685300841952729618875162935,
   215537356437823546147301492149833951405266421361865380819301798280837211520594576739265953467240592849450065375780082877591676597496956308,
   1096886101096045889484190385946735775129145598950266322979959014450110608250161111319565697105662613316981983457744431072599719662000000000),
  -15129639, -10581595, 101521074, 145232467, -156677698,
  (10091754829224060507952261540476395122037912817038953064654505094556645568697687109354444292451091,
   -7938405315107077768833313595361120441164994346808479685111359799515841067158928821936780154469134,
   -4103593588943641329580118090494168719840215681822014092517179197050168260668385299937977914885527,
   3260548491258453873409892929322692475582802739126092228075109445480825953309769176777351015455886,
   3296654430947014995217620724353414826767846283975093358672469784443796843084251843080154000000000),
  -79305038, 69679460, -20550971,
  (1338661383386611836996495909000948642623767022336878334177199402428838789044154958673867635474401647,
   -264600035344084539423735151745056124528754192417347272101247631265350640375660205522270356431485180,
   18849960183291362129885641114184114160587543646492152176282746677417306020673261037702004065519740690,
   -13453356302420363393906180578289364893118386814348239270844440510317277496618485807016071792529042182,
   6282579080225865613629912295310152297485830568817948954306164947375811908117306338658277387000000000),
  15437047, -116226422, 1768604, -62824866, -1398168, -68784432, 44978897, -82609992, 26503809, 5685740,
  (1141871989759130147794266215350843395504917794520292910342153767050714509497422408378503869017665888509719888636323443085427544433725916208,
   693648995001879029643184995390839009504751778894404237812273528926599742177915098545109796856062543454398147004901441055272186248366032217,
   -1268823470055472331156092553624529172044043758839362188231261062632579935487197413742599991463688210932286614298045649884213746496665734204,
   224764453710749134518467951795708698553157919211805632326935257109926157252952933439306451459114183258549304030045260819836294695685652845,
   2193772202192091778968380771893471550258291197900532645959918028900221216500322222639131394211325226633963966915488862145199439324000000000),
  9547163, -39217208, 49365104, -146095466, -52102467, -148502840, 1764195, -48755589, 24302954, -46281099,
  -80799787, 13979518, -52034664, -40715126, -4116957, -1326049, -1539774, 17528962, 1696755, 8490312, -75447267,
  -24285151, -45691073, -15436790, -6724890, -315637, 15373641, -26363097, -734, -78044780, 46147887, -22926912,
  -47245339, 50488240, -27459806, 12506232, 16961303, 2025010, -97500212, -49631689, 29828118, 20552864, 18797127,
  -16280051, -147, -24689346, -15373507, 43661344, -34546293, 16520386, -56664681,
  (7436169560524403958447376534806831295566867322299704642654707402777399105273375851194773378149966120894,
   -5160923098221475974184343914218826549607792898314338045265121037836521070154669458773844061934329164892,
   -3361162099563274872949239652839734492321167640035792111460594759128578692324807036731937605374866607640,
   2337328604387351799509622914019442592575135175493620136399656737625485001356167750163200650769452007639,
   297493392503089580183433311786376507382357216512196399779962345817992670916765970571396177114000000000),
  -46451645, 1664877, 17405967, -18107641, -41014416,
  (-802147293053224319666204725472051633489726984787871072577019156054514713742784734747468360338584801743,
   582290751911228219208423222635782537018567408537030708973681433938251263022226037441324649710746652561,
   358416540752999233412809866470425193812817954534644707176178100154598490476165638020689128752091831817,
   -260520126127929848959152738999008009149695173673543238822968034719224885728425597002276105304844731413,
   24058984037051315435098196046331221405751742180450231331591684486870829360828869950798963892000000000),
  -71749549, -36316006, -8514575, -13242651,
  (-1392378183377334263248424568274793784732012916182931669960565865591215154802889381476541011939988387741,
   994340388018825305287223666088417160358610959896224316535942572066432631701874903597954498804683176205,
   673595078275363668906168742168684946324987713769190785787936821861082809148664030840572803037226890655,
   -477998948486951699467540321298574024307543369831547154118784457199940437378235457340755187775076488077,
   1030342969157041960635305616430864976787676213286143628506211051369633152931238239539957491468000000000),
  -54266095, -15560389, 46367780, -19384588, -27800390, 25984060, 5745927, 45251566, 3256204634, 507496262,
  1986431699, 1002881312, 1650580473, 529222561, 267008788, 941209998, -250977233, 893240080, -14445942, -816120527,
  -65773299, 81100502, 1024975980, 184048168, 998337165, -238904713, 199797605, -816136854, -212540717, -322911256,
  169148504, 325678562, -332001210, -81010310, -665937457, 37918469, -218003, 264380302, -345319964, 2673652337,
  1432157804, 1986458950, 233478028, 390292193, 233470013, -233119250, 1432141013,
  (687306694215278499, -489670003016915287, 309634992837583667, -217412069253039893, 775104160000000), -238900393,
  -233135747, (-61145677492063848, 70508276906032615, -44156601688557570, 19507008368722335, 3875520800000000),
  390276860, 391545860, 1161136090, 893281449, 128156155, 160316378, 75342447, 9318041,
  (-6647982805, 132315525464, -31897903193, -1731089832, 176080000000), -426052986, -331998591,
  (-274762404249, -985813839625, 288222332000, 123342493175, 2201000000000), 281005158,
  (14469713538, 16265565821, -4941505828, -4966969351, 88040000000), 28896908, 3256257696, 941235172, 1024998732,
  529216862, -65773116, 1002877241, -14455478, 507507436, -250990887, 184050345, 266995443, 81098851, 466333976,
  331455973, 299905346, -93483582, 75339112,
  (-2111663769569, 2139715379700, -887986596075, 570186061950, 8804000000000), 169156848, -93861859,
  (-1500014215778, -1109240971925, 330190650350, 633707685975, 4402000000000), 108691785,
  (73888145783, 53971622183, -21459614709, -35943373271, 352160000000), 385380738, 108694706, 58368219, 121723575,
  87653519, 264382043, -50048462, 32530225, 7902800, -24598847, 466319497, -93860473, 128143794, 83125961,
  -212531093, -93480548, -32466300, 331444775, -74150911, 523498561, -288213926, 20905174, 37912386, 159077750,
  -17760966, -50044563, -369928935, 1161120076, -426053285, 199804296, 9309750, 28905230, 160300489, 280995639,
  424781445, -81012948, 20910775, 24645933, 87657363, 24651652, 998337834, 325676774, -345324250, -322906585,
  -218470, 523502291, -369932404, 58371543, -17761910, 408812697, -24599860, 55591114, 385372984, 32531406,
  408807876]]
L5 = [[26014364, 4750196, 993717, -485580, -18693000, -3749213, 4763036, 13657787, 363779, -485838, -3762233, -7913000,
  5587078, 157343, -103712, -3751654, -4172127, -3386532, 2242070, 5025, -23147, 2898732, -1837922, 334281, -53363,
  -241265, 30731, 157889, 459251, 561, -53374, 30177, 23480, 234844, -324893, 79645, -23410, -336617, 72184, -7944,
  -141133, -259498, 25998366, 4749276, -3759968, -7914635, -1035083, -324729, 4757669, 13648383, 5588066, 2899902,
  -1836798, -176721, -141424, -3387634, 2241563, 5592260, 2248554, 5073, -104078, -4176201, -1841723, 8228207,
  -80154, -336748, -1843387, -2570181, 383437, 72183, -176770, -581579, 234857, 79994, -259425, 5591008, 2245383,
  8222845],
 [248401429, 10696815, 167201553, 48321843, 17569488, -4702500, 74358891, 108617779, 7354282, -15028919, 1809360,
  15160376, 191729470, 108928730, 16302030, 2726877, -339318, 11146833, -80536400, -5787939, 13140354, -6799327,
  -63623677, 248643291, 74412223, 17574037, 1816589, 48324176, 10560701, -5534437, 15190836, -4713318, -15129268,
  25686264, 5954189, 382763, 12562412, 11116983, -481620, 4080607, -2004105, 1159319, 2369501, -550838, 5953312,
  2717989, -1789326, 1660624, -551173, 1658038, 1695717, -2000981, -6793203, -2128021, 3046600, 837371, 1011502,
  25675054, 16225910, -4756674, 1185211, 381763, 4075590, 191461137, 58722093, -63536862, -346776, 13146933,
  27050397, -26050286, -1561188, -8444803, 27713285, 1014354, 5660174, 1696063, 3049312, 27741737],
 [27585886, 5206435, 3437941, -5064659, 1211325, 564137, -6647583, 20067956, -15966303, -15321967, 8095050,
  11279238, 16986351, -15964662, -2477388, -4626476, 2381316, 8762380, -1019077, -2012435, 1013814, 1489774,
  -8758441, 27583887, 563990, 8094465, -5064340, -15320814, 16233516, 5206307, -6647160, 1211317, 18218455, 1368642,
  114334, -153530, 411760, -3614917, 2381569, 2495727, -1510675, -1298710, 2632533, -1510581, -4508685, 4868762,
  1489730, -2001801, 316112, 5436927, 1368602, 2495512, -2831116, -2477488, 411607, 114379, -2965986, 9840962,
  -11528699, 1014235, 6363110, -2001920, -11892514, 24386340, -4294796, -12955230, 5975336, 16551714, 16987691,
  8763354, -4626957, -2558826, 9841537, -4509021, -9371722, 2632704, 3431362, 15425346]]
OUT5 = [([123640, (18371, 0, 0, 0, 4250000000), (16869, 0, 0, 0, 4250000000), 196, 606, 197, 602, 4322, 3968, 3968,
   (-63607, 0, 0, 0, 17000000000), 602, -809, 602, -808, 3968, -3741, 92943, 1044, 69, 68, 5, 54, 487, 262, 1042, 0,
   66, 0, 56, 0, 264, 0, 94338, 32, 127, 1, 99, 264, -1169, 0, -2403, 0, 78, 0, -152, 0, 1456, 90933, -11, 44, -17,
   5, 1, 32, 0, -11, 0, -17, 0, 1, 0, 90973, -17, 57, 56, 99, 0, -44, 0, -46, 0, -32, 0, -75, 90933, -11, 69, 32, 1,
   0, -17, 0, -11, 0, 32, 0, 90973, 66, 127, 0, -73, 0, -34, 0, -46, 0, -44, 92943, 1042, 264, 0, 56, 0, 66, 0,
   1042, 0, 94338, 0, 1456, 0, -152, 0, 82, 0, -2403, 94338, -2403, 127, 82, 99, -152, -1169, 1456, 95749, -44,
   -164, -73, 348, 1456, -2934, 90973, -46, 57, -34, 99, -73, 90996, -34, 29, -152, 348, 90973, -46, 127, -44,
   90996, 82, -164, 94338, -2403, 95749],
  [(-10583, 0, 0, 0, 3400000000), (-8747, 0, 0, 0, 1700000000), -42, 50, 44, -50, 3115, 5138, -5138,
   (62081, 0, 0, 0, 8500000000), 50, -265, -50, 266, 5138, -7305, 71, 82, 40, 93, -50, 1585, 757, 71, 0, 38, 0, -50,
   0, 757, 0, 57, 253, 61, 232, 757, 1793, 0, -136, 0, -232, 0, -262, 0, -1125, -16, 8, 14, 93, 59, -55, 0, -18, 0,
   10, 0, 59, 0, 10, -46, -50, 232, 0, 244, 0, -13, 0, 25, 0, -305, 18, 82, 55, -59, 0, -10, 0, 18, 0, 55, 0, 38,
   253, 0, 303, 0, -23, 0, 13, 0, -246, -71, -757, 0, 50, 0, -38, 0, -71, 0, 0, 1123, 0, 260, 0, 234, 0, 136, -136,
   253, -234, 232, -260, 1793, -1123, -246, 510, -303, 507, -1123, 2372, -13, -46, 23, 232, -303, 23, -71, -260,
   507, 13, 253, -246, -234, 510, 136]),
 ([160500176, -45934716, 20681826, -5058396, 950261, -300772, 684716, 50607799, -5521185, 99687986, 3285696,
   -6366361, 8255867, -337942, 50269047, 9670625, 209634094, 99687986, 26255230, 24310761, 543815, 1620401,
   -16847173, 64489862, -137231986, -28065896, 30947455, -552806, 3806217, -18272155, -69874177, 160500176,
   50607799, 50269047, -300772, 8255867, -5058396, 3285696, -45934716, -5521185, 9670625, 684716, -337942, 950261,
   -6366361, 20706181, 19008036, -768643, 2692797, -4379958, 857636, -16847173, 3677758, 0, -797079, 0, -2392477, 0,
   19437483, -340614, 3260559, -2392477, -1974354, -18272155, 0, 2475810, 0, -646464, 0, 2255587, 450072, 201079,
   -768643, -929100, 543815, -929100, 0, 201079, 0, -340614, 0, 1146277, -797079, -2376511, -552806, 0, -193468, 0,
   -331759, 0, 1907639, 20706181, 3677758, 26255230, 857636, 0, 2692797, 0, 19008036, 0, 40025164, -28065896, 0,
   4176380, 0, 3087970, 0, -37256308, 209634094, 64489862, -69874177, 1620401, 3806217, 24310761, 30947455,
   40025164, -37256308, -2376511, 3087970, -1974354, 4176380, 37872291, 1907639, -3315569, 2255587, -5679340,
   1146277, -331759, 3260559, -193468, 1105270, -646464, -3315569, 19437483, 2475810, 37872291],
  [10159977, -19229708, -2932752, -5672185, -4624850, -1640239, 15779110, 23339557, -30099503, -1105879, 10677048,
   -6291567, 1606227, 4651355, -12675930, -30099503, -11348833, -4307619, 3670040, 3972546, 865062, 14272804,
   -9914583, -10961001, 10689709, 5425794, -3982425, 10601839, -16394803, -15779110, -4651355, 4624850, 6291567,
   2932752, 1105879, -10159977, -23339557, 12675930, 1640239, -1606227, 5672185, -10677048, 3521001, 1982043,
   3122413, -2701245, -5227816, 865062, -4702530, 0, 271134, 0, -584666, 0, 1745317, 2466033, -584666, -3733807,
   10601839, 0, -4444260, 0, 362933, 0, -186233, -374856, 1982043, 228669, 3670040, -228669, 0, 374856, 0, 1745317,
   0, 271134, -1292455, 5425794, 0, -1413541, 0, 218162, 0, 406240, 4702530, -11348833, 5227816, 0, -3122413, 0,
   -3521001, 0, -10961001, 0, 4918084, 0, -1945711, 0, 1709039, -14272804, 16394803, -3972546, 3982425, 4307619,
   -10689709, -1709039, -1292455, 1945711, -3733807, -4918084, 406240, -2242417, -186233, 8846478, -218162, 2466033,
   1413541, 362933, -2242417, 4444260]),
 ([237529447, -844435, 137829734, 16505516, 38161704, 6698307, 7118319, 21091685, -3569114, 118703466, 14928932,
   9170457, 9956115, -13193990, 13849775, -7569708, 160159493, 4556196, 82297665, 9170457, -3723688, -11636095,
   5295327, 12872012, -13880942, -63596321, -11650431, 1021872, -10825646, 8409707, -14684546, 258372572, 132563034,
   137829734, -18230457, -14440427, -18230457, 2181225, 132563034, 0, 4556196, 2181225, 0, -14440427, 0, 202819663,
   118703466, -12765591, -29048101, -5269659, -13940982, 0, -63968243, -13880942, 0, -4860006, 0, 16563105,
   237529447, 21091685, 13849775, 6698307, 9956115, 16505516, 14928932, -844435, -3569114, -7569708, 7118319,
   -13193990, 23830860, 23083103, 2964668, -1727941, -5269659, 0, 5295327, -3112114, 0, 682207, 0, 28388401, 682207,
   -1885638, 0, 11491356, 8409707, 0, -2066225, 0, 1435672, 23830860, -3112114, -12765591, 0, -3723688, -1727941, 0,
   23083103, 0, 26324110, 0, 17866240, 1021872, 0, 1122185, 0, -27492185, 202819663, -63968243, 82297665, -13940982,
   16563105, -29048101, -4860006, 127661102, -63596321, 17866240, -15261213, 11491356, -15261213, 160159493,
   12872012, -14684546, -11636095, -10825646, 26324110, -27492185, -1885638, 1122185, 32028789, 1435672, -995477,
   28388401, -2066225, 32028789],
  [-7861714, -74431654, -4818739, 20710582, 30421755, 15386163, 22008221, 1351908, -76996778, 15655020, 9443222,
   1817358, -4884238, 24141951, -15057335, 20147743, -50773620, 9443222, 3861924, 14773606, -852083, 38243622,
   -10137930, 71374044, -27534447, 1153412, 3612991, 16833856, -32398053, -16751724, -74431654, 19725731, 16277908,
   -19725731, -7449601, 16751724, 0, 20147743, 7449601, 0, -16277908, 0, -76996778, 744624, 13265907, -19640750,
   -711348, 0, -3924527, -10137930, 0, 7678244, 0, 6548216, -22008221, -24141951, -30421755, -1817358, 4818739,
   -15655020, 7861714, -1351908, 15057335, -15386163, 4884238, -1148434, 4415530, 69324, -19640750, 0, -852083,
   -714955, 0, 3938373, 0, 3938373, 2721757, 0, -728396, 16833856, 0, -1163200, 0, -5458930, 714955, 744624, 0,
   3861924, -69324, 0, 1148434, 0, 0, 6829922, 1153412, 0, 4483244, 0, 3330618, 3924527, -50773620, 711348,
   -6548216, -13265907, -7678244, 71374044, 6829922, -1714214, -728396, 1714214, -38243622, 32398053, -14773606,
   -3612991, -3330618, 2721757, -4483244, -5458930, 9344177, 1163200])]

# fmt: on

if __name__ == "__main__":
    all_orders()
    odd()
    check3()
    geometry3()
    classical3()
    qutrit()
    check5()
    pentagon()
    print("All exact checks passed.")
