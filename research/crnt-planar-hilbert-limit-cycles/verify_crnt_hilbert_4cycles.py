"""Finite certificates for planar reaction systems. Python standard library only."""

import sys
from fractions import Fraction as Q
from hashlib import sha256
from math import comb


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def precision(bits):
    global BITS, UNIT
    BITS = bits
    UNIT = 1 << bits


precision(512)


class I:
    """Closed interval with integer endpoints in units of 2**(-BITS)."""

    __slots__ = ("h", "l")

    def __init__(self, lo, hi):
        self.l = lo
        self.h = hi

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, other):
        if type(other) is int:
            b = other << BITS
            return I(self.l + b, self.h + b)
        if type(other) is not I:
            return NotImplemented
        return I(self.l + other.l, self.h + other.h)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        a, b = self.l, self.h
        if type(other) is int:
            if other >= 0:
                return I(a * other, b * other)
            return I(b * other, a * other)
        if type(other) is not I:
            return NotImplemented
        c, d = other.l, other.h
        if a >= 0:
            lo, hi = (a if c >= 0 else b) * c, (b if d >= 0 else a) * d
        elif b <= 0:
            lo, hi = (a if d >= 0 else b) * d, (b if c >= 0 else a) * c
        elif c >= 0:
            lo, hi = a * d, b * d
        elif d <= 0:
            lo, hi = b * c, a * c
        else:
            lo, hi = min(a * d, b * c), max(a * c, b * d)
        return I(lo >> BITS, -((-hi) >> BITS))

    __rmul__ = __mul__

    def inv(self):
        require(self.l * self.h > 0, "division interval includes zero")
        return I((UNIT * UNIT) // self.h, -((-UNIT * UNIT) // self.l))

    def mid(self):
        return Q(self.l + self.h, 2 * UNIT)

    def mag(self):
        return max(-self.l, self.h)


def iv(r):
    if type(r) is int:
        return I(r << BITS, r << BITS)
    a = r.numerator << BITS
    b = r.denominator
    return I(a // b, -((-a) // b))


def div(x, n):
    if type(x) is I and type(n) is int and n > 0:
        return I(x.l // n, -((-x.h) // n))
    if type(n) is int:
        return x * iv(Q(1, n))
    return x * n.inv()


class Jet:
    """An interval value and an interval gradient in independent parameters."""

    __slots__ = ("g", "v")

    def __init__(self, v, g):
        self.v, self.g = v, g

    def __neg__(self):
        return Jet(-self.v, [-x for x in self.g])

    def __add__(self, y):
        if type(y) is Jet:
            return Jet(self.v + y.v, [a + b for a, b in zip(self.g, y.g)])
        return Jet(self.v + y, self.g)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if type(y) is Jet:
            return Jet(self.v * y.v, [a * y.v + self.v * b for a, b in zip(self.g, y.g)])
        return Jet(self.v * y, [a * y for a in self.g])

    __rmul__ = __mul__

    def inv(self):
        u = self.v.inv()
        w = -u * u
        return Jet(u, [w * a for a in self.g])


def val(a):
    if type(a) is Jet:
        return a.v
    return iv(a) if type(a) is int else a


def bounded(a, n):
    return val(a).mag() <= n * UNIT


def inside(a, l, h):
    v = val(a)
    return v.l > l * UNIT and v.h < h * UNIT


def focal(m, A, B, C, terms, check=False):
    """Use u = delta x, v = A u + B delta y. A is trace adjusted."""
    D = -A * A - B * C
    require(inside(D, Q(1, 4), 4), "frequency")
    require(bounded(A, 2) and bounded(B, 4) and val(B).mag() > 0, "linear bounds")
    require(val(B).h <= -UNIT or val(B).l >= UNIT, "shear bound")
    n = 2 * m + 2

    def grid():
        return [[0] * (n + 2) for _ in range(n + 1)]

    p, q, h, z = grid(), grid(), grid(), grid()
    top = max(terms)
    # Homogeneous terms of degree r ordered by increasing exponent of y.
    invb = B.inv()
    poly = [iv(1)]
    for j in range(top + 1):
        for r in range(max(j, 2), top + 1):
            a, b = terms[r][j]
            c = A * a + B * b
            for k, coef in enumerate(poly):
                p[r][k] += coef * a
                q[r][k] += coef * c
        poly = [(a - A * b) * invb for a, b in zip([0] + poly, poly + [0])]
    # Spare zero slots cover both the j = -1 and upper boundary indices.
    h[2][0], h[2][2] = D, iv(1)
    bs = []
    invd = D.inv()
    dp = [iv(1)]
    for _ in range(m + 1):
        dp.append(dp[-1] * D)
    for r in range(2, n + 1):
        H, Z = h[r], z[r]
        if r > 2:
            if r % 2 == 0:
                k = r // 2
                # Average of Z on D*u*u + v*v = 1.
                total = sum(
                    comb(2 * j, j)
                    * comb(2 * k - 2 * j, k - j)
                    * dp[j]
                    * Z[2 * j]
                    * div(iv(1), comb(k, j))
                    for j in range(k + 1)
                )
                b = div(total, 4**k) * dp[k].inv()
                bs.append(b)
                for j in range(k + 1):
                    Z[2 * j] -= b * comb(k, j) * dp[k - j]
            for j in range(0, r, 2):
                H[j + 1] = div((Z[j] + (r - j + 1) * H[j - 1]) * invd, j + 1)
            if r % 2 == 0:
                for j in range(1, r, 2):
                    H[j + 1] = div((Z[j] + (r - j + 1) * H[j - 1]) * invd, j + 1)
                require(
                    val(Z[r] + H[r - 1]).l <= 0 <= val(Z[r] + H[r - 1]).h, "resonance consistency"
                )
            else:
                for j in range(r, 0, -2):
                    H[j - 1] = div(D * (j + 1) * H[j + 1] - Z[j], r - j + 1)
        if check:
            require(sum(val(a).mag() for a in H) <= UNIT << 64, "energy norm")
            if r <= top:
                require(
                    sum(val(a).mag() for a in p[r] + q[r]) <= UNIT << (10 + 4 * r), "field norm"
                )
        for l in range(2, min(top, n + 1 - r) + 1):
            target = z[r + l - 1]
            for j in range(r):
                a, b = (r - j) * H[j], (j + 1) * H[j + 1]
                for k in range(l + 1):
                    target[j + k] += a * p[l][k] + b * q[l][k]
    return bs


def binomials(x, n):
    b = [iv(1)]
    for j in range(n):
        b.append(div(b[-1] * (x - j), j + 1))
    return b


def general(x, m, t, check):
    a, b, d, c, p = list(x) + [iv(0), iv(-1)][len(x) - 3 :]
    require(
        inside(a, 0, 2)
        and inside(b, 0, 1)
        and inside(d, 2, 4)
        and inside(c, -1, 1)
        and inside(p, -2, 0),
        "exponent domain",
    )
    K = div(a - c + t, d * b - p)
    require(inside(K, 0, 1) and inside(K * d, 0, 4), "three reaction scaling")
    A, B, C = c - a - div(t, 2), p - b, K * (d * a - c)
    n = 2 * m + 1
    aa, bb, cc, pp = [binomials(e, n) for e in (a, b, c, p)]
    terms = {}
    for i in range(2, n + 1):
        row = []
        for j in range(i + 1):
            f, g = aa[i - j] * bb[j], cc[i - j] * pp[j]
            row.append((g - f, K * (d * f - g)))
        terms[i] = row
    return [focal(m, A, B, C, terms, check)]


def cubic_parts(x, t, u, convert):
    a, b, c, e, f, g, j, k = x
    d, h, i = (convert(Q(n, 10**6)) for n in (-382000, 3953162, -921601))
    return [
        [(0, 0)],
        [(t, 1), (-1, 0)],
        [(a, g), (b, h), (c, i)],
        [(-a - t, -1 - g), (d, u + a + 2 * t - h), (e, j), (f, k)],
    ]


def cubic(x, ts, check):
    t, u = ts
    parts = cubic_parts(x, t, u, iv)
    result = []
    for s, m, tr in [(0, 6, t), (1, 4, u)]:

        def shifted(r, j, s=s):
            return tuple(
                sum(comb(l - j, r - j) * s ** (l - r) * parts[l][j][k] for l in range(r, 4))
                for k in range(2)
            )

        A, C = shifted(1, 0)
        B, E = shifted(1, 1)
        require(val(A + E - tr).l <= 0 <= val(A + E - tr).h, "cubic trace")
        terms = {r: [shifted(r, j) for j in range(r + 1)] for r in (2, 3)}
        result.append(focal(m, A - div(tr, 2), B, C, terms, check))
    return result


N = 1 << 6000


def quad_data(x, t, one, quot, p):
    a, b, u = x[:3]
    q = x[3] if len(x) == 4 else one
    scale = quot(7 * one, 4) if p == 3 else one
    c, r, l = a * u, 1 + b * u, quot(one, u)
    det = (5 - p) * (1 - c) - p * (r - 1)
    rhs = 5 - q + q * l
    g = quot((5 - p) * (r - c * l) - rhs * (r - 1), det)
    h = quot((1 - c) * rhs - p * (r - c * l), det)
    alpha = [0, c, one, r]
    beta = [q, 0, p, 5]
    z = [l * c, g * (1 - c), h * (r - 1), -r]
    w = [-q * l, p * g, (5 - p) * h, q - 5]
    K = quot(quot(t, scale) - dot(alpha, z), dot(beta, w))
    return alpha, beta, [l, g, h, one], [scale * d for d in z], [scale * K * d for d in w], K


def quadrangle(x, t, check, p, m):
    alpha, beta, rates, z, w, K = quad_data(x, t, iv(1), div, p)
    require(
        inside(beta[0], 0, 2) and all(bounded(a, 2) for a in alpha + z + w), "quadrangle bounds"
    )
    require(val(K).l > 0 and all(val(a).l > 0 for a in rates), "positive flux")
    A = dot(alpha, z) - div(t, 2)
    B, C = dot(beta, z), dot(alpha, w)
    terms = {}
    power = [[iv(1)] for _ in alpha]
    for i, a in enumerate(alpha):
        for j in range(2 * m + 1):
            power[i].append(div(power[i][-1] * (a - iv(Q(j, N))), j + 1))
    yp = [binomials(b, 2 * m + 1) for b in beta]
    for n in range(2, 2 * m + 2):
        terms[n] = []
        for j in range(n + 1):
            factors = [a[n - j] * b[j] for a, b in zip(power, yp)]
            terms[n].append((dot(factors, z), dot(factors, w)))
    return [focal(m, A, B, C, terms, check)]


def check_cycle(x, t, p):
    scale = Q(7, 4) if p == 3 else Q(1)
    al, be, flux, z, w, K = quad_data(x, t, Q(1), Q, p)
    points = [(N * (1 + a), b) for a, b in zip(al, be)]
    require(all(a >= 0 and a.denominator == 1 for a, b in points), "integer complexes")
    require(len(set(points)) == 4 and K > 0 and min(flux) > 0, "four vertices")
    require((5 - p) * (1 - al[1]) - p * (al[3] - 1) != 0, "rank two")
    require(flux[0] > 1 and al[1] < 0 and al[3] > 1, "tail signs")
    integral = len(x) == 3
    if integral:
        require(all(Q(b).denominator == 1 for b in be), "integer y coordinates")
    for j in range(4):
        dx = points[(j + 1) % 4][0] - points[j][0]
        dy = be[(j + 1) % 4] - be[j]
        require(
            scale * flux[j] * dx == N * z[j] and scale * K * flux[j] * dy == w[j], "quadrangle edge"
        )
        if integral:
            rate = flux[j] * (K * N * N) ** int(be[j])
            require(rate > 0, "quadrangle rate")
            if "--rates" in sys.argv:
                print(
                    "vertex",
                    j,
                    points[j],
                    "rate in hex",
                    hex(rate.numerator),
                    hex(rate.denominator),
                )
        elif "--rates" in sys.argv:
            print(
                "vertex",
                j,
                points[j],
                "flux",
                flux[j],
                "K in hex",
                hex(K.numerator),
                hex(K.denominator),
            )
    require(sum(z) == 0 and sum(w) == 0 and dot(al, z) + dot(be, w) == t, "balanced cycle")
    print("  integer" if integral else "  generalized", "quadrangle with four positive rates")


def evaluate(name, ms, x, ts, check=False):
    if len(ms) == 2:
        return cubic(x, ts, check)
    if name.startswith("Q"):
        return quadrangle(x, ts[0], check, int(name[1]), ms[0])
    return general(x, ms[0], ts[0], check)


def flat(rows):
    return [b for row in rows for b in row[:-1]]


def inverse(matrix):
    n = len(matrix)
    a = [list(row) + [Q(int(i == j)) for j in range(n)] for i, row in enumerate(matrix)]
    for i in range(n):
        p = max(range(i, n), key=lambda j: abs(a[j][i]))
        a[p], a[i] = a[i], a[p]
        require(a[i][i] != 0, "preconditioner pivot")
        a[i] = [v * Q(1, a[i][i]) for v in a[i]]
        for j in range(n):
            if j != i:
                a[j] = [v - a[j][i] * u for u, v in zip(a[i], a[j])]
    return [row[n:] for row in a]


def dot(row, x):
    return sum(a * b for a, b in zip(row, x))


def contraction(name, ms, center):
    precision(512)
    n = len(center)
    radius = UNIT >> 156
    plus = I(-radius, radius)
    mid = [iv(q) for q in center]
    box = [Jet(x + plus, [iv(int(i == j)) for j in range(n)]) for i, x in enumerate(mid)]
    ts = [iv(0)] * len(ms)
    rows = evaluate(name, ms, box, ts)
    G = flat(rows)
    require(len(G) == n, "square system")
    J = [g.g for g in G]
    R = inverse([[a.mid() for a in row] for row in J])
    R = [[Q(round(q * (1 << 256)), 1 << 256) for q in row] for row in R]
    r = [[iv(q) for q in row] for row in R]
    rho = max(
        sum((int(i == j) - dot(row, col)).mag() for j, col in enumerate(zip(*J)))
        for i, row in enumerate(r)
    )
    vals = evaluate(name, ms, mid, ts)
    residual = max(dot(row, flat(vals)).mag() for row in r)
    print("  norm bits", rho.bit_length() - BITS, "correction bits", residual.bit_length() - BITS)
    require(2 * rho < UNIT and 2 * residual < radius, "contraction failed")
    leads = []
    for row, values in zip(rows, vals):
        lead = val(row[-1])
        q = Q(round(values[-1].mid() * (1 << 96)), 1 << 96)
        print("  leading multiple of 2^(-96)", q * (1 << 96))
        require(Q(1, 1 << 30) < abs(q) < 1, "leading size")
        require((lead - iv(q)).mag() < UNIT >> 32, "leading sign")
        leads.append(q)
    return R, leads


CASES = [
    (
        "B4",
        (4,),
        """
      1.01282199868031460006820826889905182097435200661308142280729503
      0.65462562110423821072725903343591570969214056566749319120807794
      3.28861043930993578772416135623261176831914178873737322986139013
    """,
    ),
    (
        "B5",
        (5,),
        """
      0.98468649124784709270468217838372056391293134694986045930944230
      0.61711903687784365211714795694234133405725141068341157334797783
      3.41491148606406498684914656572475679104691013502592426903972466
     -0.02762816899644721137060303864880945944592739888292340366488530
    """,
    ),
    (
        "B6",
        (6,),
        """
      0.97028425356720390091259029286651657944147023068271976048596232
      0.69460029103040319356700010247298296465832377847883361301317688
      2.80772616563368753999234661074160760766151146110754149392026149
     -0.02401037116495054383942590654348084766193568373811068157508039
     -0.68852084272755938911295534277742597547273873639032734267199794
    """,
    ),
    (
        "Q2",
        (4,),
        """
     -0.29948220121972760623413957976890679604773670572614158172147271
      3.44124403833144125391755338976033025909698058298018319298237905
      0.05819924686722508206769046209384560531562815747317713393981142
    """,
    ),
    (
        "Q3",
        (4,),
        """
     -0.05381390718649394280378955742055047085909746506055747842508636
      1.86454973561074707152273095912856670297170102817261799809583317
      0.02657977873616093328502185786341162465324647618537244784200714
    """,
    ),
    (
        "Q2R",
        (5,),
        """
     -0.33533106396424184070265920280737792612711650889271173861177457
      3.76928283840648281057517612175636968701452403005631001611282516
      0.04211299515947741961294506188736796243584438902310040153292703
      0.82339513286812005170795503804575106201549413139280577046715296
    """,
    ),
    (
        "C",
        (6, 4),
        """
      1.22027510641966404253700910178609404256018798435328087472927528
      2.76458477333263962788029355685102995548190923580146567454180980
     -1.02616031392303516563140297381156190004514630528505072957819602
      1.04577549738553360991195552313548119641613653252411229808695919
     -0.31474412105706495425764511384145676692862300514704474474071108
     -0.30763365593797964281646109164259355597937661038065120210766898
      3.18731080903330623002146878420716789137141934544435971108982811
     -0.89676331417254974389776293737708633711413946469363441476716014
    """,
    ),
]

EXP = 256


def targets(m, q):
    coeff = [1]
    for j in range(1, m + 1):
        coeff = [a - j * b for a, b in zip([0] + coeff, coeff + [0])]
    return [q * c * Q(1, 1 << (2 * EXP * (m - i))) for i, c in enumerate(coeff)]


def witness(name, ms, center, R, leads):
    # Generate finite rational numbers by rounded fixed point iteration.
    # Only the final substitution and inequalities are used as evidence.
    goals = [targets(m, q) for m, q in zip(ms, leads)]
    ts = [a[0] for a in goals]
    x = center
    end = 2 * EXP * max(ms) + 320
    for bits in range(512, end + 192, 192):
        precision(min(bits, end))
        rows = evaluate(name, ms, [iv(q) for q in x], list(map(iv, ts)))
        diff = [a - iv(b) for a, b in zip(flat(rows), flat([g[1:] for g in goals]))]
        x = [
            Q(round((v - dot(list(map(iv, row)), diff).mid()) * UNIT), UNIT) for v, row in zip(x, R)
        ]
    precision(end)
    require(max(abs(a - b) for a, b in zip(x, center)) < Q(1, 1 << 156), "witness location")
    rows = evaluate(name, ms, list(map(iv, x)), list(map(iv, ts)), True)
    require(len(rows) == len(ms), "focus count")
    for m, tsrow, row in zip(ms, goals, rows):
        require(len(row) == m and len(tsrow) == m + 1, "target dimensions")
        require(abs(tsrow[0]) <= Q(1024, 1 << (2 * EXP * m)), "trace size")
        for j, (b, g) in enumerate(zip(row, tsrow[1:]), 1):
            require((b - iv(g)).mag() < UNIT >> (80 + 2 * EXP * (m - j)), "target miss")
    print("  rational parameters SHA256", sha256(str(tuple(x + ts)).encode()).hexdigest())
    return x, ts


# Exact bivariate polynomials for the chemical realizations.
class Poly(dict):
    def __init__(self, x=0):
        super().__init__(x if isinstance(x, dict) else {(0, 0): Q(x)})

    def __add__(self, y):
        out = Poly(self)
        for k, b in Poly(y).items():
            out[k] = out.get(k, 0) + b
        return out

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        out = Poly()
        for (i, j), a in self.items():
            for (p, q), b in Poly(y).items():
                key = (i + p, j + q)
                out[key] = out.get(key, 0) + a * b
        return out

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Poly(1)
        for _ in range(n):
            out = out * self
        return out

    def diff(self, k):
        return Poly({(i - 1 + k, j - k): a * (i, j)[k] for (i, j), a in self.items() if (i, j)[k]})


X, Y = Poly({(1, 0): Q(1)}), Poly({(0, 1): Q(1)})
TRI = [(i, n - i) for n in range(4) for i in range(n + 1)]


def network(P, F):
    require(all(i >= 0 and j >= 0 and i + j <= 3 for i, j in set(P) | set(F)), "degree")
    rates = {}
    delta = Q(1, 10000)
    for i, j in TRI:
        a, b = P.get((i, j), 0), F.get((i, j), 0)
        source = (i, j, 3 - i - j)
        drift = (a, b, -a - b)
        require(all(v > 30 * delta for u, v in zip(source, drift) if not u), "strict cone")
        w = [v - delta * (10 - 10 * u) for v, u in zip(drift, source)]
        lam = 1 + sum(abs(x) for x in w)
        extra = {
            corner: Q(v + lam * u, 3) for corner, v, u in zip([(3, 0), (0, 3), (0, 0)], w, source)
        }
        edges = {z: delta + extra.get(z, 0) for z in TRI if z != (i, j)}
        require(len(edges) == 9 and min(edges.values()) > 0, "complete reversible graph")
        for k in range(2):
            require(sum(r * (z[k] - source[k]) for z, r in edges.items()) == drift[k], "rate sum")
        for z, r in edges.items():
            rates[((i, j), z)] = r
    return rates


def ellipse():
    H = (X - Y) ** 2 + (Y - 1) ** 2 - Q(1, 10000)
    q = -3 + X + 3 * Y + 2 * X**2 - 3 * X * Y + Y**2
    a, b = 5 - 9 * X + 2 * Y, 1 + 4 * X - Y
    P, F = H * a + (1 + X - 2 * Y) * q, H * b + (X - Y) * q
    require(
        not any((H.diff(0) * P + H.diff(1) * F - H * (a * H.diff(0) + b * H.diff(1))).values()),
        "ellipse cofactor",
    )
    precision(256)
    x, y = I(iv(Q(98, 100)).l, iv(Q(102, 100)).h), I(iv(Q(99, 100)).l, iv(Q(101, 100)).h)
    sp = -3 + x + 3 * y + 2 * x * x - 3 * x * y + y * y
    num = (
        -10 * sp - (5 - 9 * x + 2 * y) * (1 + 4 * x - 3 * y) - (1 + 4 * x - y) * (3 - 3 * x + 2 * y)
    )
    require(sp.l > 0 and num.h < 0, "ellipse hyperbolicity")
    return network(P, F)


def make_cubic(x, ts):
    t, u = ts
    a, b, c, d = Q(5078125, 10**7), Q(-379943, 10**6), Q(-6953125, 10**7), Q(237897, 10**6)
    det = a * d - b * c
    require(det != 0, "affine determinant")
    dx, dy = X - Q(103, 64), Y - Q(245, 128)
    z, w = (d * dx - b * dy) * Q(1, det), (a * dy - c * dx) * Q(1, det)
    P, F = Poly(), Poly()
    for r, row in enumerate(cubic_parts(x, t, u, Q)):
        for j, (p, f) in enumerate(row):
            mon = z ** (r - j) * w**j
            P += mon * p
            F += mon * f
    return network(a * P + b * F, c * P + d * F)


def three_reactions(x, t, m):
    # The generalized field and its five-reaction integer realization.
    a, b, d, c, p = list(x) + [Q(0), Q(-1)][len(x) - 3 :]
    K = Q(a - c + t, d * b - p)
    require(a * p - b * c < 0 and K > 0 and d > 1, "three reaction determinant")
    require(-a + K * d * b + c - K * p == t, "three reaction trace")
    mult = 1 << (2 * EXP * m + 320)
    data = [(0, 0, 0, -K * (d - 1)), (c, p, 1, -K), (a, b, -1, K * d)]
    edges = []
    for i, j, f, g in data:
        if f:
            edges.append(((3 + i) * mult + 1 - mult, (3 + j) * mult, 1 if f > 0 else -1, 0, abs(f)))
        if g:
            edges.append(((3 + i) * mult, (3 + j) * mult + 1 - mult, 0, 1 if g > 0 else -1, abs(g)))
    require(
        len(edges) == 5
        and all(
            i.denominator == j.denominator == 1 and min(i, j) >= 1 and r > 0
            for i, j, v, w, r in edges
        ),
        "integer lift",
    )
    if "--rates" in sys.argv:
        print("K in hex", hex(K.numerator), hex(K.denominator))
        for i, j, v, w, r in edges:
            print(
                "integer lift",
                i,
                j,
                "change",
                v,
                w,
                "rate in hex",
                hex(r.numerator),
                hex(r.denominator),
            )


def analytic_bounds():
    """Verify the uniform numerical majorants in the local annulus argument."""

    def small(k):
        return Q(1, 1 << k)

    eps = small(EXP)
    radius = 8 * eps
    err_w = sum((1 << 64) * radius**r * 2 * r for r in range(3, 15)) * Q(1, eps**2)
    require(err_w < small(160), "energy graph bound")
    ratio = 256 * eps
    angular = 8 * (1 << 10) * 16**2 * radius**3 * 4 * Q(1, eps**2)
    require(angular * Q(1, 1 - ratio) < small(180), "angular series")
    trace = sum(r * r * radius**r for r in range(3, 15)) * (1 << 74) * Q(1, eps**2)
    require(trace < small(150), "trace remainder")
    for m in (4, 5, 6):
        d = 2 * m + 3
        first = 2 * d * (1 << (82 + 7 * d)) * eps
        tail = first * Q(1, 1 - 256 * eps)
        require(tail < small(62), "high degree remainder")
        drift = small(80) * sum(8 ** (j + 1) for j in range(1, m + 1))
        require(drift < small(55) and drift + trace + tail < small(52), "radial error")
        lower = small(30 + m)
        require(lower * small(8) > small(52), "annulus signs")
        slope = (1 - 2 * m * small(6)) * lower - small(52)
        require(slope * Q(1, 4) > (1 << 22) * small(180), "angular quotient derivative")
    print("uniform annulus estimates verified")


def quadratic_residuals(a, b, c, d):
    # Here the linear field is (-y,x). Keep the last even residual at y**n.
    h = [Q(1), Q(0), Q(1)]
    out = []
    for n in range(3, 7):
        z = [Q(0)] * (n + 1)
        for j in range(n - 1):
            u, v = (n - 1 - j) * h[j], (j + 1) * h[j + 1]
            z[j] += a * u + c * v
            z[j + 1] += b * u + d * v
            z[j + 2] += u
        h = [Q(0)] * (n + 2)
        for j in range(0, n, 2):
            h[j + 1] = Q((n + 1 - j) * h[j - 1] - z[j], j + 1)
        if n % 2:
            for j in range(n, 0, -2):
                h[j - 1] = Q((j + 1) * h[j + 1] + z[j], n + 1 - j)
        else:
            for j in range(1, n, 2):
                h[j + 1] = Q((n + 1 - j) * h[j - 1] - z[j], j + 1)
            out.append(z[n] - h[n - 1])
    return out


def quadratic_test():
    from itertools import product

    for a, b, c, d in product(range(3), repeat=4):
        r, _ = quadratic_residuals(a, b, c, d)
        require(3 * r == 2 * ((a + 1) * b - (2 * a + d) * c), "quadratic degree four")
    for a, c, d in product(range(9), range(5), range(5)):
        b = Q(c * (2 * a + d), a + 1)
        r, s = quadratic_residuals(a, b, c, d)
        expected = (
            2
            * c
            * (2 * a + d)
            * (3 * a - d + 5)
            * ((a + 1) ** 2 * (d + 1) - c * c * (2 * a + d + 1))
        )
        require(r == 0 and 15 * (a + 1) ** 2 * s == expected, "quadratic degree six")
    print("quadratic residual identities verified by interpolation")


def show_rates(rates):
    print("  reversible network", len(rates), "positive rates")
    if "--rates" in sys.argv:
        for (s, z), r in sorted(rates.items()):
            print(s, "to", z, r)


if __name__ == "__main__":
    analytic_bounds()
    quadratic_test()
    print("invariant ellipse")
    show_rates(ellipse())
    for name, ms, s in CASES:
        print(name, "orders", ms)
        center = list(map(Q, s.split()))
        R, leads = contraction(name, ms, center)
        x, ts = witness(name, ms, center, R, leads)
        if len(ms) == 2:
            show_rates(make_cubic(x, ts))
        else:
            if name.startswith("Q"):
                check_cycle(x, ts[0], int(name[1]))
            else:
                three_reactions(x, ts[0], ms[0])
            require((leads[0] > 0) == (name == "Q3"), "leading coefficient sign")
        if "--rates" in sys.argv:
            print("parameters and traces", *x, *ts)
    print("PASS")
