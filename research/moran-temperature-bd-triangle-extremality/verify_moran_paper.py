#!/usr/bin/env python3
"""Exact verifier for the manuscript paper.tex.

Temperature-initialized Moran Birth-death process on graphs:
  Theorem 1  universal unweighted bound B4(r) and the weighted family G_{m,k}(eps),
  Theorem 2  high-fitness expansion coefficients a_1, a_2, a_3,
  Theorem 3  graph-uniform comparison with K_3.

Python 3.10 or later, standard library only.  All checks use exact arithmetic
(integers and fractions.Fraction); no floating-point value enters any check.
Floats appear only in printed, human-readable summaries.

Usage:  python3 -B verify_moran_paper.py > verify_log.txt
The script caps its own address space at 240 MiB and prints its peak RSS.
"""
import resource

_CAP = 240 * 1024 * 1024
_soft, _hard = resource.getrlimit(resource.RLIMIT_AS)
if _soft == resource.RLIM_INFINITY or _soft > _CAP:
    resource.setrlimit(resource.RLIMIT_AS, (_CAP, _hard))

import sys
import time
from fractions import Fraction as F
from itertools import chain, combinations, permutations, product
from math import lcm

if not __debug__:
    raise RuntimeError("Run without -O so that all exact checks are enabled.")

T0 = time.time()
CHECKS = 0
FAILS = []


def check(cond, label):
    """Record one exact check; failures are collected and reported."""
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(label)
        print("  FAIL:", label, flush=True)


def section(title):
    print("\n== %s  [t=%.1fs]" % (title, time.time() - T0), flush=True)


# ===========================================================================
# Part 0. Exact multivariate polynomial arithmetic over Q (for identities).
# Variables: r, t, a, b, x, y.
# ===========================================================================
NV = 6


class Poly:
    __slots__ = ("c",)

    def __init__(self, c=None):
        self.c = {k: v for k, v in (c or {}).items() if v}

    @staticmethod
    def lift(o):
        if isinstance(o, Poly):
            return o
        return Poly({(0,) * NV: F(o)})

    @staticmethod
    def var(i):
        e = [0] * NV
        e[i] = 1
        return Poly({tuple(e): F(1)})

    def __add__(self, o):
        o = Poly.lift(o)
        c = dict(self.c)
        for k, v in o.c.items():
            c[k] = c.get(k, 0) + v
        return Poly(c)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        return self + (-Poly.lift(o))

    def __rsub__(self, o):
        return Poly.lift(o) - self

    def __mul__(self, o):
        o = Poly.lift(o)
        c = {}
        for k1, v1 in self.c.items():
            for k2, v2 in o.c.items():
                k = tuple(i + j for i, j in zip(k1, k2))
                c[k] = c.get(k, 0) + v1 * v2
        return Poly(c)

    __rmul__ = __mul__

    def __pow__(self, e):
        out = Poly.lift(1)
        for _ in range(e):
            out = out * self
        return out

    def iszero(self):
        return not self.c


def same(p, q):
    return (Poly.lift(p) - Poly.lift(q)).iszero()


def rat_same(n1, d1, n2, d2):
    """n1/d1 == n2/d2 as rational functions (cross multiplication)."""
    return same(Poly.lift(n1) * d2, Poly.lift(n2) * d1)


R, Tv, Av, Bv, X, Y = (Poly.var(i) for i in range(NV))


def series_div(num, den, order):
    """Power series num/den in x, truncated at x^order (lists of Fractions)."""
    num = list(num) + [F(0)] * (order + 1)
    den = list(den) + [F(0)] * (order + 1)
    out = []
    for k in range(order + 1):
        v = num[k] - sum(out[j] * den[k - j] for j in range(k))
        out.append(F(v) / den[0])
    return out


def poly_mul_list(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def part0_identities():
    section("Part 0: exact algebraic identities used in the proofs")
    r, t, a, b, x, y = R, Tv, Av, Bv, X, Y
    half = F(1, 2)
    # Jensen-defect identity: rt/(r+t) = r/(r+1) + r^2(t-1)/(r+1)^2 - h(t)
    check(same(r * t * (r + 1) ** 2,
               r * (r + 1) * (r + t) + r ** 2 * (t - 1) * (r + t) - r ** 2 * (t - 1) ** 2),
          "Jensen defect identity")
    # Case 1.
    check(same(5 * (r + 1) * (r + 4) - 16 * (2 * r + 1), 5 * r ** 2 - 7 * r + 4),
          "Case 1 numerator")
    check(same(5 * r ** 2 - 7 * r + 4, 5 * (r - F(7, 10)) ** 2 + F(31, 20)),
          "Case 1 completed square")
    check(rat_same(r ** 2 * F(1, 4), (r + 1) ** 2 * (r + half), r ** 2, 2 * (r + 1) ** 2 * (2 * r + 1)),
          "h(1/2) closed form")
    lhs_n = 5 * r ** 2 * (r + 1) * (r + 4) - 16 * r ** 2 * (2 * r + 1)
    lhs_d = 16 * (r + 1) ** 3 * (r + 4) * (2 * r + 1)
    check(rat_same(lhs_n, lhs_d, r ** 2 * (5 * r ** 2 - 7 * r + 4), lhs_d),
          "(5/8)h(1/2) - c4 closed form")
    # Case 2: E2(1,1,x,y) = 1/(r+1)^2.
    check(same(((1 - x) + (1 - y)) * (r + 1), r * (2 - x - y) + (1 - x) + (1 - y)),
          "E2(1,1,x,y) = 1/(r+1)^2")
    # Monotonicity lemma rewrite (free symbols: f1=t, f2=a, A=b, B=x, R=y).
    f1, f2, AA, BB, RR = t, a, b, x, y
    check(same(AA * f1 + BB * f2, f2 * (RR + AA + BB) - (RR * f2 + AA * (f2 - f1))),
          "E2 monotonicity rewrite")
    # Case 3.
    Q0 = 1 - F(3, 2) * (a + b) + 2 * a * b
    dx, dy = half - x, half - y
    check(same(((1 - b - x) * (1 - a) + (1 - a - y) * (1 - b)) - (2 - x - y) * Q0,
               half * dx * (a * (1 - 2 * b) + b * (3 - 2 * a))
               + half * dy * (a * (3 - 2 * b) + b * (1 - 2 * a))),
          "Case 3 delta identity")
    check(same(Q0, half * (1 - 2 * a) * (1 - 2 * b) + half * (1 - a - b)), "Q0 factorization")
    check(same(2 - x - y, 1 + dx + dy), "2-x-y = 1+dx+dy")
    check(same(r * (2 - x - y) + (1 - b - x) + (1 - a - y), (r + 1) * (2 - x - y) - (a + b)),
          "Case 3 denominator")
    Aab = F(5, 8) * a ** 2 + F(3, 8) * b ** 2
    M0 = (1 - a) * Q0
    Fab = r * Aab + M0
    check(same((r + 4) * Fab - r, Aab * r ** 2 + (4 * Aab + M0 - 1) * r + 4 * M0),
          "(r+4)F - r expansion")
    check(rat_same(r ** 2 * ((1 - a) - 1) ** 2, (r + 1) ** 2 * (r + (1 - a)),
                   r ** 2 * a ** 2, (r + 1) ** 2 * (r + 1 - a)), "h(1-a) form")
    # Sum-of-squares certificate P(a,b) = 16 A M0 - (1-4A-M0)^2.
    P = 16 * Aab * M0 - (1 - 4 * Aab - M0) ** 2
    ab_, bb_ = half - a, half - b
    d2 = (a - b) ** 2
    sos = ((60 * ab_ ** 2 * bb_ ** 2 + 60 * a * ab_ * bb_ ** 2 + 78 * b * ab_ ** 2 * bb_
            + 25 * a * b * ab_ * bb_) * d2
           + 80 * a ** 3 * ab_ * bb_ ** 4 + 152 * a ** 2 * b * ab_ ** 2 * bb_ ** 3
           + 24 * b ** 3 * ab_ ** 4 * bb_ + 64 * a ** 4 * bb_ ** 4 + 60 * b ** 4 * ab_ ** 4
           + 620 * a ** 3 * b * ab_ * bb_ ** 3 + 100 * a ** 2 * b ** 2 * ab_ ** 2 * bb_ ** 2
           + 164 * a * b ** 3 * ab_ ** 3 * bb_
           + 160 * a ** 4 * b * bb_ ** 3 + 920 * a ** 3 * b ** 2 * ab_ * bb_ ** 2
           + 400 * a ** 2 * b ** 3 * ab_ ** 2 * bb_ + 24 * a * b ** 4 * ab_ ** 3
           + 188 * a ** 4 * b ** 2 * bb_ ** 2 + 792 * a ** 3 * b ** 3 * ab_ * bb_
           + 28 * a ** 2 * b ** 4 * ab_ ** 2
           + 128 * a ** 4 * b ** 3 * bb_ + 128 * a ** 3 * b ** 4 * ab_)
    check(same(P, sos), "sum-of-squares certificate P(a,b)")
    # Closed forms of B4 and comparisons with K3 and P3.
    check(rat_same(r * (r + 1) ** 2 * (r + 4) - r ** 2, (r + 1) ** 3 * (r + 4),
                   r * (r ** 3 + 6 * r ** 2 + 8 * r + 4), (r + 1) ** 3 * (r + 4)), "B4 closed form")
    k3n, k3d = r ** 2, r ** 2 + r + 1
    b4n, b4d = r * (r ** 3 + 6 * r ** 2 + 8 * r + 4), (r + 1) ** 3 * (r + 4)
    check(rat_same(b4n * k3d - k3n * b4d, b4d * k3d,
                   r * (5 * r ** 2 + 8 * r + 4), (r + 1) ** 3 * (r + 4) * (r ** 2 + r + 1)),
          "B4 - rho(K3) closed form")
    p3n, p3d = 2 * (r + 1) * r ** 2, (r + 2) * (2 * r ** 2 + r + 2)
    check(rat_same(k3n * p3d - p3n * k3d, k3d * p3d, r ** 2 * (r ** 2 + 2), k3d * p3d),
          "rho(K3) - rho(P3) closed form")
    check(same((r + 2) * (2 * r ** 2 + r + 2) - 2 * (r + 1) * (r ** 2 + r + 1), r ** 2 + 2),
          "P3 versus K3 denominators")
    check(rat_same(r * k3d - k3n * (r + 1), (r + 1) * k3d, r, (r + 1) * k3d), "r/(r+1) - rho(K3)")
    # Large-r series in x = 1/r.
    b4s = series_div([F(1), F(6), F(8), F(4)],
                     poly_mul_list(poly_mul_list(poly_mul_list([1, 1], [1, 1]), [1, 1]), [1, 4]), 5)
    check(b4s[:5] == [1, -1, 0, 6, -33], "B4 = 1 - 1/r + 6/r^3 - 33/r^4 + ...")
    k3s = series_div([F(1)], [F(1), F(1), F(1)], 5)
    check(k3s[:5] == [1, -1, 0, 1, -1], "rho(K3) = 1 - 1/r + 1/r^3 - 1/r^4 + ...")
    pts = series_div([F(1)], [F(1), F(1)], 4)
    check(pts[:4] == [1, -1, 1, -1], "r/(r+1) = 1 - 1/r + 1/r^2 - ...")
    for n in range(3, 9):
        s = series_div([F(1), F(-1)], [F(1)] + [F(0)] * (n - 1) + [F(-1)], 4)
        check(s[:4] == [1, -1, 0, 1 if n == 3 else 0], "regular expansion n=%d" % n)
    # Degree-ratio threshold algebra (Section 7).
    check(same(r ** 2 * (r ** 2 + r + 1) - (r ** 4 - 1), r ** 3 + r ** 2 + 1), "1 - c numerator")
    check(same((r + 1) * (r ** 2 + 1), r ** 3 + r ** 2 + 1 + r), "threshold 1 + r/(r^3+r^2+1)")
    check(same(r ** 4 - 1, (r - 1) * (r + 1) * (r ** 2 + 1)), "r^4-1 factorization")
    check(same((r ** 3 + r ** 2 + 1) - r * (3 * r ** 2 + 2 * r), -2 * r ** 3 - r ** 2 + 1),
          "threshold derivative numerator")
    check(F(15, 15 ** 3 + 15 ** 2 + 1) == F(15, 3601), "threshold at r=15")
    check(same(3 * r ** 2 + 3 * r * (1 - r) + (1 - r) ** 2, r ** 2 + r + 1), "3+3b+b^2")
    # Leaf case of (9): h/2 + 3h^2 - 2t = (2t-1)(3t-7)/2 with h = 1-t.
    check(same((1 - t) * half + 3 * (1 - t) ** 2 - 2 * t, half * (2 * t - 1) * (3 * t - 7)),
          "leaf scalar factorization")
    # Pair identity for ell: ell = g_i g_j (1 + lam/D (p_j d_i/t_i + p_i d_j/t_j)) is checked
    # numerically on graphs in theorem3_identities below.
    print("  identities checked so far:", CHECKS)


def part0_constants():
    section("Part 0b: rational constants of the r >= 15 argument and Section 7")
    s = F(1, 16)
    a = F(8, 15)
    kap = s * (1 - s)
    check(kap == F(15, 256), "kappa(1/16) = 15/256")
    check((F(1, 2) + a) / 2 == F(31, 60), "31/60")
    check(2 * kap + max(3 + s / 2 + a / 2, 2 + a) <= F(7, 2), "V0 coefficient in (8) <= 7/2")
    check((32 + 4 * s) / 2 == F(129, 8), "129/8")
    check(F(7) / (2 - s) + 2 * s <= 4, "V0 coefficient in (10) <= 4")
    check(4 * kap < F(1, 2), "4 kappa < 1/2")
    check(F(31, 60) + F(129, 8) * kap <= F(3, 2), "z coefficient <= 3/2")
    check((1 - 2 * kap) / (1 - kap) == F(226, 241), "(1-2k)/(1-k) at k = 15/256")
    check(F(225, 256) * F(226, 241) >= F(210, 256), "kappa(1-2kappa)/(1-kappa) >= 210/(256 r)")
    check(4 * F(11, 15) * F(210, 256) > F(9, 4), "discriminant condition")
    t = F(1, 2)
    D = 1 - s * (1 - t)
    check(t / D <= a, "leaf case: g <= 8/15")
    check(t ** 3 <= a * (1 - t) ** 2 * D, "leaf case: t beta^2 <= a h^2 / D")

    def esym(u):
        e = [F(1), F(0), F(0), F(0)]
        for ui in u:
            for j in (3, 2, 1):
                e[j] += e[j - 1] * ui
        return e
    e = esym([F(1), F(1, 2), F(1, 2), F(1, 3)])
    check((4 * e[2] / e[1], 4 * e[3] / e[1]) == (F(23, 7), F(8, 7)), "n=4 ratios 23/7, 8/7")
    e = esym([F(1), F(2, 3), F(2, 3), F(2, 3)])
    check(4 * e[2] / e[1] >= F(23, 7) and 4 * e[3] / e[1] >= F(8, 7), "n=4 leafless vector")
    for n in range(5, 60):
        e = esym([F(1)] + [F(1, n - 1)] * (n - 1))
        check(e[1] == 2 and n * e[2] / e[1] >= 3 and n * e[3] / e[1] >= 1, "n=%d ratios" % n)
        if n == 5:
            check((n * e[2] / e[1], n * e[3] / e[1]) == (F(55, 16), F(35, 32)), "n=5 ratios")
    check(F(242, 241) <= 1 + F(15, 3601) < F(241, 240), "degree-ratio clause needs min degree >= 241")
    worst = None
    rs = [F(1, 100), F(1, 10), F(1, 2), F(1), F(2), F(4), F(10), F(100), F(1000)]
    for i in range(11):
        for j in range(11):
            aa, bb = F(i, 20), F(j, 20)
            Q0 = 1 - F(3, 2) * (aa + bb) + 2 * aa * bb
            A_ = F(5, 8) * aa ** 2 + F(3, 8) * bb ** 2
            M0 = (1 - aa) * Q0
            for r in rs:
                gap = r * A_ + M0 - r / (r + 4)
                check(gap >= 0, "F grid")
                worst = gap if worst is None else min(worst, gap)
    print("  min over the rational grid of F(a,b,r) - r/(r+4):", worst)


# ===========================================================================
# Graph machinery (adapted from the audited extremal verifier).
# ===========================================================================
def graph(n, edges):
    g = [set() for _ in range(n)]
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        g[i].add(j)
        g[j].add(i)
    reached = {0}
    stack = [0]
    while stack:
        for j in g[stack.pop()]:
            if j not in reached:
                stack.append(j)
                reached.add(j)
    assert len(reached) == n >= 3
    return tuple(tuple(sorted(a)) for a in g)


def invariants(g, only_second=False):
    """Closed sums (a_1, a_2, a_3) of Theorem 2."""
    n = len(g)
    v = range(n)
    p = [F(1, len(a)) for a in g]
    t = [sum(p[j] for j in a) for a in g]
    edges = [(i, j) for i in v for j in g[i] if i < j]
    pair = {}
    for i, j in edges:
        pair[i, j] = pair[j, i] = (
            2 * t[i] * t[j] - p[i] * t[i] - p[j] * t[j]) / (2 - p[i] - p[j])
    c = [p[i] * sum(pair[i, j] for j in g[i]) - t[i] ** 2 for i in v]
    a2 = -sum(t[i] * c[i] for i in v) / n
    if only_second:
        return a2
    a1 = sum(xx * xx for xx in t) / n
    a3 = sum(t[i] ** 2 * c[i] for i in v)
    triples = {}

    def leading_triple(key):
        if n == 3:
            return F(0)
        if key not in triples:
            num = den = 0
            i, j, k = key
            for xx, yy, zz in ((i, j, k), (j, k, i), (k, i, j)):
                incoming = t[xx] - sum(p[h] for h in (yy, zz) if h in g[xx])
                num += incoming * pair.get((yy, zz), t[yy] * t[zz])
                den += p[xx] * (len(g[xx]) - (yy in g[xx]) - (zz in g[xx]))
            triples[key] = num / den
        return triples[key]

    for i, j in edges:
        u, w = t[i] - p[j], t[j] - p[i]
        growth = sum(p[xx] * leading_triple(tuple(sorted((i, j, k))))
                     for xx, yy in ((i, j), (j, i)) for k in g[xx] if k != yy)
        a3 += (p[i] * t[i] + p[j] * t[j]) * (
            (u + w) * pair[i, j] - u * c[j] - w * c[i] - growth) / (2 - p[i] - p[j])
    return a1, a2, a3 / n


def event_matrix(g, full):
    """Oriented birth events with integer rates, in bitmask states."""
    n = len(g)
    unit = lcm(*(len(a) for a in g))
    arrows = [(1 << i, 1 << j, unit // len(a)) for i, a in enumerate(g) for j in a]
    init = [0] * n
    for _, dest, weight in arrows:
        init[dest.bit_length() - 1] += weight
    assert sum(init) == unit * n
    rows = {}
    max_size = n - 1 if full else min(3, n - 1)
    for k in range(max_size, 0, -1):
        for sites in combinations(range(n), k):
            mask = sum(1 << i for i in sites)
            up, down = {}, {}
            for src, dst, weight in arrows:
                if bool(mask & src) == bool(mask & dst):
                    continue
                moves = up if mask & src else down
                new = mask ^ dst
                moves[new] = moves.get(new, 0) + weight
            assert up and down
            rows[mask] = (up, down)
    return rows, init, unit * n


def chain_series(matrix):
    """Solve the first-step system over Q[x]/(x^4), x = 1/r."""
    rows, init, total = matrix
    prev = {0: F(1)}
    result = []
    for order in range(1, 4):
        cur = {}
        for mask, (up, down) in rows.items():
            rhs = sum(w * prev.get(m, 0) for m, w in down.items())
            rhs -= sum(down.values()) * prev.get(mask, 0)
            rhs += sum(w * cur.get(m, 0) for m, w in up.items())
            cur[mask] = F(rhs, sum(up.values()))
            if mask.bit_count() > order:
                assert not cur[mask]
        result.append(sum(w * cur[1 << i] for i, w in enumerate(init)) / total)
        prev = cur
    return result[0], -result[1], -result[2]


def solve_integer_matrix(a):
    """Fraction-free (Bareiss) elimination, then exact back substitution."""
    n = len(a)
    last = 1
    for k in range(n - 1):
        base = a[k]
        pivot = base[k]
        assert pivot > 0
        for i in range(k + 1, n):
            row = a[i]
            factor = row[k]
            for j in range(k + 1, n + 1):
                top = pivot * row[j] - factor * base[j]
                if top or row[j]:
                    row[j], rem = divmod(top, last)
                    assert rem == 0
            row[k] = 0
        last = pivot
    answer = [F(0)] * n
    for i in reversed(range(n)):
        rhs = a[i][n] - sum(a[i][j] * answer[j] for j in range(i + 1, n))
        answer[i] = F(rhs, a[i][i])
    return answer


def solve_rows(rows, absorb, r):
    """All transient fixation probabilities at fitness r (exact, residuals checked)."""
    ix = {mask: i for i, mask in enumerate(rows)}
    a = [[0] * (len(rows) + 1) for _ in rows]
    for mask, moves in rows.items():
        i = ix[mask]
        for mult, group in zip((r.numerator, r.denominator), moves):
            for dest, w in group.items():
                a[i][i] += mult * w
                if dest in ix:
                    a[i][ix[dest]] -= mult * w
                elif dest == absorb:
                    a[i][-1] += mult * w
                else:
                    assert dest == 0 or dest == (0, 0)
    ans = solve_integer_matrix(a)
    sol = {}
    for mask, moves in rows.items():
        xx = ans[ix[mask]]
        assert 0 < xx < 1
        assert sum(mult * w * (xx - (ans[ix[d]] if d in ix else int(d == absorb)))
                   for mult, group in zip((r, 1), moves)
                   for d, w in group.items()) == 0
        sol[mask] = xx
    return sol


def fixation(rows, start, absorb, r):
    sol = solve_rows(rows, absorb, r)
    return sum(w * sol[m] for m, w in start.items()) / sum(start.values())


def canonical(g):
    blocks = [[i for i in range(len(g)) if len(g[i]) == d] for d in sorted(set(map(len, g)))]
    return min(tuple(j in g[i] for i, j in combinations(chain.from_iterable(b), 2))
               for b in product(*(permutations(a) for a in blocks)))


def small_graphs():
    gs = [((),)]
    for n in range(2, 7):
        reps = {}
        for g in gs:
            for mask in range(1, 1 << (n - 1)):
                h = tuple(a + ((n - 1,) if mask & (1 << i) else ()) for i, a in enumerate(g))
                h += (tuple(i for i in range(n - 1) if mask & (1 << i)),)
                reps[canonical(h)] = h
        gs = list(reps.values())
        if n >= 3:
            assert len(gs) == (2, 6, 21, 112)[n - 3]
            yield n, gs


def cross(a, b):
    return [(i, j) for i in a for j in b]


def corona(m, k, tail=0):
    n = m * (k + 1)
    edges = list(combinations(range(m), 2)) + [(i % m, i) for i in range(m, n)]
    if tail:
        edges += [(0, n)] + [(i, i + 1) for i in range(n, n + tail - 1)]
    return graph(n + tail, edges)


def matched(d):
    m = d + 1 if d % 2 else d + 2

    def circulant(k, shift):
        return [(i + shift, j + shift) for i, j in combinations(range(m), 2)
                if min(j - i, m + i - j) <= k // 2 or (k % 2 and j - i == m // 2)]
    return graph(2 * m, circulant(d - 1, 0) + circulant(d, m) + [(i, i + m) for i in range(m)])


def zero_second():
    m = 714
    edges = [(i, i + m) for i in range(m)]
    edges += [(i + m, (i + 1) % m + m) for i in range(m)]
    edges += [(i + m, i + m + m // 2) for i in range(m // 2)]
    edges += [(i, (i + 1) % m) for i in range(4, m)]
    for i in range(4):
        edges.extend([(i, 2 * m + i), (2 * m + i, i + 1)])
    edges += [(2 * m, 2 * m + 1), (2 * m + 2, 2 * m + 3)]
    return graph(2 * m + 4, edges)


def structured():
    for n in range(3, 21):
        v = range(n)
        all_edges = list(combinations(v, 2))
        path = [(i, i + 1) for i in range(n - 1)]
        yield 'clique', graph(n, all_edges)
        yield 'cycle', graph(n, path + [(0, n - 1)])
        yield 'path', graph(n, path)
        yield 'fan', graph(n, path + [(0, i) for i in range(2, n)])
        yield 'clique minus edge', graph(n, all_edges[1:])
        yield 'split', graph(n, [(i, j) for i, j in all_edges if i < n // 2])
        yield 'star', graph(n, cross([0], range(1, n)))
        yield 'extra chords', graph(n, path + [(i, j) for i, j in all_edges
                                             if (i * i + 3 * j + i * j) % 7 < 2])
        for k in range(2, n // 2 + 1):
            yield 'complete bipartite', graph(n, cross(range(k), range(k, n)))
        if n >= 5:
            parts = [range(i, n, 5) for i in range(5)]
            yield 'cycle blowup', graph(n, chain.from_iterable(
                cross(parts[i], parts[(i + 1) % 5]) for i in range(5)))
        if n % 2 and n >= 5:
            yield 'windmill', graph(n, cross([0], range(1, n)) + [(i, i + 1) for i in range(1, n, 2)])
        if n >= 9:
            arms = (n - 1) // 4
            edges = []
            for j in range(arms):
                a = 1 + 3 * j
                edges += [(a, a + 1), (a + 1, a + 2), (a + 1, 0), (a + 2, 0)]
                for b in range(1 + 3 * arms + j, n, arms):
                    edges.extend([(0, b), (a, b)])
            yield 'megastar variant', graph(n, edges)
    for d in range(2, 10):
        yield 'matched', matched(d)
    for m in range(2, 11):
        for k in range(1, 20 // m):
            yield 'corona', corona(m, k)
    yield 'padded corona', corona(4, 2, 8)


def two_class(a, b, left_clique, right_clique):
    """Complete join of two independent sets or cliques; exact orbit chain."""
    d = (b + (a - 1) * left_clique, a + (b - 1) * right_clique)
    u = lcm(*d)
    sizes = (a, b)
    adj = ((left_clique, 1), (1, right_clique))
    start = {((1, 0), (0, 1))[j]: sizes[j] * sum(
        (sizes[i] - (i == j)) * adj[i][j] * (u // d[i]) for i in range(2)) for j in range(2)}
    assert sum(start.values()) == (a + b) * u
    rows = {}
    for state in product(range(a + 1), range(b + 1)):
        if state in ((0, 0), sizes):
            continue
        up, down = {}, {}
        for j in range(2):
            for i in range(2):
                coeff = adj[i][j] * (u // d[i])
                for direction, moves, w in ((1, up, state[i] * (sizes[j] - state[j])),
                                            (-1, down, (sizes[i] - state[i]) * state[j])):
                    if coeff * w:
                        dest = list(state)
                        dest[j] += direction
                        dest = tuple(dest)
                        moves[dest] = moves.get(dest, 0) + coeff * w
        rows[state] = up, down
    return rows, start, sizes


def lump(matrix, n):
    """Coarsest equitable refinement of the size partition (exact lumping)."""
    rows, init, total = matrix
    end = (1 << n) - 1
    blocks = {0: -1, end: -2}
    blocks.update({m: m.bit_count() for m in rows})
    while True:
        ids = {}
        new = {0: -1, end: -2}
        reduced = {}
        for m, moves in rows.items():
            maps = []
            for group in moves:
                dest = {}
                for state, w in group.items():
                    key = blocks[state]
                    dest[key] = dest.get(key, 0) + w
                maps.append(dest)
            sig = (blocks[m], *(tuple(sorted(a.items())) for a in maps))
            new[m] = ids.setdefault(sig, len(ids))
            reduced[new[m]] = maps
        if new == blocks:
            break
        blocks = new
    start = [0] * len(ids)
    for i, w in enumerate(init):
        start[blocks[1 << i]] += w
    return reduced, start, total


def gap_at(rows, start, total, r):
    """Integer bordered determinant = total * det M(r) * (r^2 - (r^2+r+1) rho_T)."""
    size = len(rows)
    mat = [[0] * (size + 1) for _ in rows]
    for i, moves in rows.items():
        row = mat[i]
        for mult, group in zip((r, 1), moves):
            for dest, w in group.items():
                row[i] += mult * w
                if dest >= 0:
                    row[dest] -= mult * w
                elif dest == -2:
                    row[size] += mult * w
    mat.append([(r * r + r + 1) * w for w in start] + [total * r * r])
    last = 1
    for k in range(size):
        pivot = mat[k][k]
        assert pivot > 0
        base = mat[k][k + 1:]
        for i in range(k + 1, size + 1):
            row = mat[i]
            w = row[k]
            if w:
                row[k + 1:] = [(pivot * a - w * b) // last for a, b in zip(row[k + 1:], base)]
            else:
                row[k + 1:] = [(pivot * a) // last if a else 0 for a in row[k + 1:]]
        last = pivot
    return mat[-1][-1]


def all_positive_fitness(matrix, n, triangle):
    """Certificate: the gap polynomial has nonnegative integer coefficients,
    identically zero only for K3.  Returns (ok, degree bound, number of blocks)."""
    reduced = lump(matrix, n)
    deg = len(reduced[0]) + 2
    values = [gap_at(*reduced, r) for r in range(deg + 1)]
    poly, basis, factorial = [0] * (deg + 1), [1], 1
    for j in range(deg + 1):
        factor, rem = divmod(values[0], factorial)
        assert not rem
        for i, xx in enumerate(basis):
            poly[i] += factor * xx
        basis = [xx - j * yy for xx, yy in zip([0] + basis, basis + [0])]
        factorial *= j + 1
        values = [yy - xx for xx, yy in zip(values, values[1:])]
    return all(c >= 0 for c in poly) and (any(poly) != triangle), deg, len(reduced[0])


def verify_bounds(matrix, r, value):
    """Inequalities (7), (8), (10) of the r >= 15 argument, from event weights."""
    rows, init, total = matrix
    n = len(init)
    assert n >= 4 and r >= 15
    unit = total // n
    s = F(1) / (1 + r)
    lam = 1 - s
    kappa = s * lam
    t = {1 << i: F(w, unit) for i, w in enumerate(init)}
    den = {m: (lam * sum(up.values()) + s * sum(down.values())) / unit
           for m, (up, down) in rows.items() if m.bit_count() <= 3}
    g = {m: t[m] / den[m] for m in t}
    v = sum((xx - 1) ** 2 / den[m] for m, xx in t.items()) / n

    def aggregate(m, direction, vector):
        return sum(w * vector[j] for j, w in rows[m][direction].items()) / unit

    ell = {m: aggregate(m, 1, g) / den[m] for m in den if m.bit_count() == 2}
    h = {m: aggregate(m, 0, ell) / den[m] for m in t}
    z3 = {m: aggregate(m, 1, ell) / den[m] for m in den if m.bit_count() == 3}
    corr = {m: (aggregate(m, 1, h) + aggregate(m, 0, z3)) / den[m] for m in ell}
    leading = sum(g[m] * aggregate(m, 0, ell) for m in t) / n
    extra = sum(g[m] * aggregate(m, 0, corr) for m in t) / n
    bracket = r * v + leading + kappa * extra
    ok7 = 1 - value >= s + lam * s * s * bracket > s / (1 - kappa)
    ok8 = max(0, 1 - F(7, 2) * v - leading) ** 2 <= F(31, 60) ** 2 * v
    ok10 = max(0, 2 - 4 * v - extra) ** 2 <= F(129, 8) ** 2 * v
    return ok7, ok8, ok10


def pair_identity_check(g, r):
    """ell_ij = g_i g_j (1 + lam/D_ij (p_j delta_i/t_i + p_i delta_j/t_j)) on edges."""
    n = len(g)
    p = [F(1, len(a)) for a in g]
    t = [sum((p[j] for j in a), F(0)) for a in g]
    s = 1 / (1 + r)
    lam = 1 - s
    D = [1 + s * (ti - 1) for ti in t]
    gg = [t[i] / D[i] for i in range(n)]
    ok = True
    for i in range(n):
        for j in g[i]:
            if i < j:
                A = 2 - p[i] - p[j]
                bi, bj = t[i] - p[j], t[j] - p[i]
                Dij = lam * A + s * (bi + bj)
                ell = (bi * gg[j] + bj * gg[i]) / Dij
                ok &= ell == gg[i] * gg[j] * (1 + lam / Dij * (p[j] * (t[i] - 1) / t[i]
                                                                + p[i] * (t[j] - 1) / t[j]))
    # <t g> = 1 + lam^2 V0 and <g> = 1 - kappa V0
    V0 = sum((t[i] - 1) ** 2 / D[i] for i in range(n)) / n
    ok &= sum(t[i] * gg[i] for i in range(n)) / n == 1 + lam * lam * V0
    ok &= sum(gg) / n == 1 - s * lam * V0
    ok &= sum(D) == n
    return ok


# ===========================================================================
# Theorem 1 checks on a solved graph.
# ===========================================================================
def hfun(r, t):
    return r * r * (t - 1) ** 2 / ((r + 1) ** 2 * (r + t))


def e2fun(r, t1, t2, x, y):
    """Edge extinction functional; endpoint v has (t1, x = p_v), u has (t2, y = p_u)."""
    return (((t2 - x) * t1 / (r + t1) + (t1 - y) * t2 / (r + t2))
            / (r * (2 - x - y) + (t2 - x) + (t1 - y)))


def psifun(r, t1, t2, x, y):
    lam = x / (x + y)
    return (lam * (F(5, 8) * hfun(r, t1) + F(3, 8) * hfun(r, t2) / t2)
            + (1 - lam) * (F(5, 8) * hfun(r, t2) + F(3, 8) * hfun(r, t1) / t1)
            + (lam * r * t1 / (r + t1) + (1 - lam) * r * t2 / (r + t2)) * e2fun(r, t1, t2, x, y))


def Ffun(a, b, r):
    Q0 = 1 - F(3, 2) * (a + b) + 2 * a * b
    return r * (F(5, 8) * a * a + F(3, 8) * b * b) + (1 - a) * Q0


def psi_case(r, t1, t2, x, y):
    """Return (case, lower bound) following the case analysis in the proof."""
    if t1 > t2:
        t1, t2, x, y = t2, t1, y, x
    lam = x / (x + y)
    if t1 <= F(1, 2):
        return 1, F(5, 8) * hfun(r, F(1, 2))
    if t1 >= 1:
        return 2, r / (r + 1) ** 3
    if not (x <= F(1, 2) and y <= F(1, 2)):
        return 3, None
    a, b = 1 - t1, 1 - min(t2, F(1))
    e_cap = e2fun(r, t1, min(t2, F(1)), x, y)
    Q0 = 1 - F(3, 2) * (a + b) + 2 * a * b
    ok = (e2fun(r, t1, t2, x, y) >= e_cap >= Q0 / (r + 1) ** 2 and Q0 >= 0
          and Ffun(a, b, r) >= r / (r + 4) and Ffun(b, a, r) >= r / (r + 4))
    if not ok:
        return 3, None
    return 3, r / (r + 1) ** 3 * (lam * Ffun(a, b, r) + (1 - lam) * Ffun(b, a, r))


def theorem1_graph(g, sol, r, stats):
    n = len(g)
    p = [F(1, len(a)) for a in g]
    t = [sum((p[j] for j in a), F(0)) for a in g]
    c4 = r * r / ((r + 1) ** 3 * (r + 4))
    b4 = r / (r + 1) - c4
    rho = [sol[1 << v] for v in range(n)]
    rhoT = sum(t[v] * rho[v] for v in range(n)) / n
    ok = sum(t) == n
    for v in range(n):
        ok &= rho[v] < r / (r + t[v])
    edges = [(i, j) for i in range(n) for j in g[i] if i < j]
    E2 = {}
    for i, j in edges:
        bi, bj = t[j] - p[i], t[i] - p[j]
        ok &= bi >= 0 and bj >= 0 and bi + bj > 0
        e = e2fun(r, t[i], t[j], p[i], p[j])
        ok &= e == e2fun(r, t[j], t[i], p[j], p[i])
        E2[i, j] = E2[j, i] = e
        ok &= sol[(1 << i) | (1 << j)] < 1 - e
    directed = sum(p[v] * (F(5, 8) * hfun(r, t[v]) + F(3, 8) * hfun(r, t[u]) / t[u]
                           + r * t[v] / (r + t[v]) * E2[v, u]) for v in range(n) for u in g[v])
    wsum = esum = F(0)
    for i, j in edges:
        w = p[i] + p[j]
        wsum += w
        ps = psifun(r, t[i], t[j], p[i], p[j])
        esum += w * ps
        case, bound = psi_case(r, t[i], t[j], p[i], p[j])
        ok &= bound is not None and ps >= bound >= c4
        stats[case] = stats.get(case, 0) + 1
    ok &= wsum == n and directed == esum
    jensen = sum(r * t[v] / (r + t[v]) for v in range(n)) / n
    ok &= jensen == r / (r + 1) - sum(hfun(r, t[v]) for v in range(n)) / n
    rhs6 = jensen - sum(r * t[v] / (r + t[v]) * p[v] * sum(E2[v, u] for u in g[v])
                        for v in range(n)) / n
    upper = r / (r + 1) - esum / n
    ok &= rhs6 == upper and rhoT < upper <= b4 < r / (r + 1)
    return ok, rhoT


def theorem1_edges_only(g, r, stats):
    """Per-edge inequality Psi >= c4 (no Markov chain needed)."""
    n = len(g)
    p = [F(1, len(a)) for a in g]
    t = [sum((p[j] for j in a), F(0)) for a in g]
    c4 = r * r / ((r + 1) ** 3 * (r + 4))
    ok = True
    wsum = F(0)
    for i in range(n):
        for j in g[i]:
            if i < j:
                wsum += p[i] + p[j]
                case, bound = psi_case(r, t[i], t[j], p[i], p[j])
                ok &= bound is not None and psifun(r, t[i], t[j], p[i], p[j]) >= bound >= c4
                stats[case] = stats.get(case, 0) + 1
    return ok and wsum == n


def section7_graph(g, sol, r):
    """Martingale bounds of Section 7 (Theorem 3: r <= 1 and the degree-ratio clause)."""
    n = len(g)
    p = [F(1, len(a)) for a in g]
    t = [sum((p[j] for j in a), F(0)) for a in g]
    rho = [sol[1 << v] for v in range(n)]
    rhoT = sum(t[v] * rho[v] for v in range(n)) / n
    tri = r * r / (r * r + r + 1)
    ok = True
    if r < 1:
        P = max(p)
        u = [pi / P for pi in p]
        b = (1 - r) / r
        prod = F(1)
        for ui in u:
            prod *= 1 + b * ui
        for i in range(n):
            ok &= rho[i] <= b * u[i] / (prod - 1)
        e = [F(1), F(0), F(0), F(0)]
        for ui in u:
            for j in (3, 2, 1):
                e[j] += e[j - 1] * ui
        mid = b * sum(t[i] * u[i] for i in range(n)) / n / (prod - 1)
        ok &= rhoT <= mid <= e[1] / (n * (e[1] + b * e[2] + b * b * e[3]))
        if n >= 4:
            ok &= n * e[2] >= 3 * e[1] and n * e[3] >= e[1] and rhoT < tri
    elif r == 1:
        sp = sum(p)
        ok &= all(rho[i] == p[i] / sp for i in range(n)) and rhoT <= F(1, n)
        ok &= rhoT == sum(t[i] * p[i] for i in range(n)) / (n * sp)
    else:
        D = max(len(a) for a in g)
        d = min(len(a) for a in g)
        y = [1 / (1 + (r - 1) * D * pi) for pi in p]
        prod = F(1)
        for yi in y:
            prod *= yi
        for i in range(n):
            ok &= y[i] <= 1 / r and rho[i] <= (1 - y[i]) / (1 - prod)
        Rr = F(D, d)
        ok &= rhoT <= (r - 1) * Rr / (1 + (r - 1) * Rr) / (1 - r ** (-n))
    return ok


# ===========================================================================
# Weighted family G_{m,k}(eps).
# ===========================================================================
def weighted_rhoT(W, r):
    """Exact rho_T for a weighted self-loop-free undirected graph (full 2^N chain)."""
    N = len(W)
    for i in range(N):
        assert W[i][i] == 0
        for j in range(N):
            assert W[i][j] == W[j][i] >= 0
    wdeg = [sum(W[i], F(0)) for i in range(N)]
    T = [sum((W[u][v] / wdeg[u] for u in range(N) if W[u][v]), F(0)) for v in range(N)]
    assert sum(T) == N
    full = (1 << N) - 1
    states = list(range(1, full))
    ix = {s: i for i, s in enumerate(states)}
    mat = []
    for s in states:
        rates = {}
        for u in range(N):
            um = (s >> u) & 1
            fu = r if um else F(1)
            for v in range(N):
                if W[u][v] and um != ((s >> v) & 1):
                    ns = s ^ (1 << v)
                    rates[ns] = rates.get(ns, F(0)) + fu * W[u][v] / wdeg[u]
        L = lcm(*(q.denominator for q in rates.values()))
        row = [0] * (len(states) + 1)
        for ns, q in rates.items():
            w = q.numerator * (L // q.denominator)
            row[ix[s]] += w
            if ns == full:
                row[-1] += w
            elif ns:
                row[ix[ns]] -= w
        mat.append(row)
    ans = solve_integer_matrix(mat)
    rho = [ans[ix[1 << v]] for v in range(N)]
    return sum(T[v] * rho[v] for v in range(N)) / N


def gmk_weights(m, k, eps):
    N = m + 2 * k
    W = [[F(0)] * N for _ in range(N)]
    for i, j in combinations(range(m), 2):
        W[i][j] = W[j][i] = F(1)
    for c in range(k):
        u = m + 2 * c
        W[u][u + 1] = W[u + 1][u] = F(1)
        h = c % m
        W[h][u] = W[u][h] = eps
    return W


def gmk_constants(m, r):
    S = sum((r ** j for j in range(m)), F(0))
    rho_m = r ** (m - 1) / S
    A = (m - 1) * r ** m * (r + 1) / S
    B = (m - 1) * (r + 1) / (r * r * S)
    return S, rho_m, A, B


def F3(m, k, r):
    S, rho_m, A, B = gmk_constants(m, r)
    q = (1 + B) / (1 + A)
    G = F(k) if q == 1 else (1 - q ** k) / (1 - q)
    b0 = 1 / (1 + B * G)
    a1 = A * (1 + B) / (1 + A) * b0
    return (m * rho_m * b0 + 2 * k * r / (r + 1) * a1) / (m + 2 * k)


def limit_chain_subsets(m, k, r):
    """Limiting chain on all metastable states (z, J), built directly from the
    first-order bridge rates and solved without Lemma 2.2."""
    S, rho_m, A, B = gmk_constants(m, r)
    states = [(z, J) for z in (0, 1) for J in range(1 << k)]
    absorbing = {(0, 0): F(0), (1, (1 << k) - 1): F(1)}
    trans = [s for s in states if s not in absorbing]
    ix = {s: i for i, s in enumerate(trans)}
    mat = [[F(0)] * (len(trans) + 1) for _ in trans]
    for (z, J) in trans:
        rates = {}
        for c in range(k):
            inJ = (J >> c) & 1
            if z == 0 and inJ:
                # mutant u_c invades the hub (rate r) and the hub fixes: rho_m(r)
                rates[(1, J)] = rates.get((1, J), F(0)) + r * rho_m
                # resident h(c) invades the dyad (rate 1/(m-1)); the dyad is lost: 1/(r+1)
                rates[(0, J & ~(1 << c))] = F(1, m - 1) / (r + 1)
            if z == 1 and not inJ:
                # mutant h(c) invades dyad c (rate r/(m-1)); the dyad fixes: r/(r+1)
                rates[(1, J | (1 << c))] = r / (m - 1) * r / (r + 1)
                # resident u_c invades the hub (rate 1); residents fix in the hub: 1/S_m(r)
                rates[(0, J)] = rates.get((0, J), F(0)) + 1 / S
        i = ix[(z, J)]
        for dst, q in rates.items():
            mat[i][i] += q
            if dst in ix:
                mat[i][ix[dst]] -= q
            else:
                mat[i][-1] += q * absorbing[dst]
    nn = len(trans)
    for col in range(nn):
        piv = next(rw for rw in range(col, nn) if mat[rw][col] != 0)
        mat[col], mat[piv] = mat[piv], mat[col]
        pv = mat[col][col]
        mat[col] = [v / pv for v in mat[col]]
        for rw in range(nn):
            if rw != col and mat[rw][col] != 0:
                f = mat[rw][col]
                mat[rw] = [a - f * b for a, b in zip(mat[rw], mat[col])]
    h = {s: mat[ix[s]][-1] for s in trans}
    h.update(absorbing)
    return (m * rho_m * h[(1, 0)] + 2 * k * r / (r + 1) * h[(0, 1)]) / (m + 2 * k)


def lemma22_check(k, alpha, beta):
    """Lemma 2.2 closed form satisfies every harmonic equation of the two-layer chain."""
    q = (1 - alpha) / beta
    b0 = 1 / (1 + (1 - beta) / beta * sum(q ** j for j in range(k)))
    bm = [b0 * (1 + (1 - beta) / beta * sum(q ** j for j in range(mm))) for mm in range(k + 1)]
    am = [bm[mm] - q ** mm * b0 for mm in range(k + 1)]
    ok = am[0] == 0 and bm[k] == 1 and am[1] == alpha / beta * b0
    ok &= bm[0] == beta * bm[1]
    for j in range(1, k):
        ok &= bm[j] == beta * bm[j + 1] + (1 - beta) * am[j]
    for j in range(1, k + 1):
        ok &= am[j] == alpha * bm[j] + (1 - alpha) * am[j - 1]
    return ok


def part_weighted():
    section("Part B: weighted self-loop-free family G_{m,k}(eps) (Theorem 1(b))")
    for k in range(1, 7):
        for alpha, beta in ((F(1, 3), F(2, 5)), (F(7, 9), F(1, 11)), (F(1, 2), F(1, 2))):
            check(lemma22_check(k, alpha, beta), "Lemma 2.2 k=%d" % k)
    for m in range(3, 8):
        for r in (F(1, 2), F(3, 2), F(2), F(7, 3)):
            S, rho_m, A, B = gmk_constants(m, r)
            check(A / B == r ** (m + 2), "A_m/B_m = r^(m+2)")
            check(sum(((1 / r) ** j for j in range(m)), F(0)) * r ** (m - 1) == S,
                  "rho_m(1/r) = 1/S_m(r)")
    for m, k in ((3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 3)):
        for r in (F(1, 3), F(1), F(3, 2), F(2), F(5)):
            check(limit_chain_subsets(m, k, r) == F3(m, k, r),
                  "limit chain == (F3) at (%d,%d,%s)" % (m, k, r))
        check(F3(m, k, F(1)) == F(1, m + 2 * k), "(F3) at r=1")
    r = R
    S3 = 1 + r + r ** 2
    n1, d1 = 3 * r ** 4, r ** 2 * S3 + 2 * (r + 1)
    n2, d2 = 4 * r ** 4, S3 + 2 * r ** 3 * (r + 1)
    f4n = r ** 4 * (10 * r ** 4 + 10 * r ** 3 + 7 * r ** 2 + 11 * r + 11)
    f4d = 5 * (r ** 4 + r ** 3 + r ** 2 + 2 * r + 2) * (2 * r ** 4 + 2 * r ** 3 + r ** 2 + r + 1)
    check(rat_same(n1 * d2 + n2 * d1, 5 * d1 * d2, f4n, f4d), "(F4) closed form for G_{3,1}")
    for rv in (F(1, 2), F(2), F(30)):
        f4 = rv ** 4 * (10 * rv ** 4 + 10 * rv ** 3 + 7 * rv ** 2 + 11 * rv + 11) / (
            5 * (rv ** 4 + rv ** 3 + rv ** 2 + 2 * rv + 2) * (2 * rv ** 4 + 2 * rv ** 3 + rv ** 2 + rv + 1))
        check(F3(3, 1, rv) == f4, "(F4) numeric r=%s" % rv)
    check(F3(3, 1, F(2)) == F(2408, 4675), "F3(3,1,2)")
    check(F3(3, 2, F(2)) == F(6992, 13447), "F3(3,2,2)")
    check(F3(3, 2, F(3, 2)) == F(1110267, 3016769), "F3(3,2,3/2)")
    check(F3(3, 2, F(5)) == F(170140625, 210923083), "F3(3,2,5)")
    check(F3(3, 1, F(30)) == F(678507921000, 701764265311), "F3(3,1,30)")
    print("  exact finite-eps chains versus the eps -> 0 limit (F3):")
    for (m, k, rs, epss) in ((3, 1, (F(1, 2), F(3, 2), F(2), F(5), F(30)),
                              (F(1, 10), F(1, 100), F(1, 1000), F(1, 10000))),
                             (3, 2, (F(3, 2), F(2), F(5)), (F(1, 100), F(1, 1000), F(1, 10000))),
                             (4, 1, (F(2),), (F(1, 100), F(1, 1000), F(1, 10000)))):
        for r in rs:
            lim = F3(m, k, r)
            errs = [abs(weighted_rhoT(gmk_weights(m, k, e), r) - lim) for e in epss]
            scaled = [err / e for err, e in zip(errs, epss)]
            check(errs[-1] < errs[-2] < errs[0] and scaled[-1] <= 2 * scaled[-2] + 1,
                  "O(eps) convergence (%d,%d,%s)" % (m, k, r))
            print("    G_{%d,%d} r=%-4s F3=%.10f   |error|/eps at eps=%s: %s" % (
                m, k, r, float(lim), ",".join(str(e) for e in epss),
                " ".join("%.4f" % float(sv) for sv in scaled)))
    r30 = F(30)
    rw = weighted_rhoT(gmk_weights(3, 1, F(1, 1000)), r30)
    b4 = r30 / (r30 + 1) - r30 ** 2 / ((r30 + 1) ** 3 * (r30 + 4))
    check(b4 < rw < r30 / (r30 + 1), "G_{3,1}(1/1000) at r=30 exceeds B4(30)")
    print("  witness: rho_T(G_{3,1}(1/1000), 30) = %.10f > B4(30) = %.10f" % (float(rw), float(b4)))
    for (m, k, r) in ((5, 20, F(5)), (15, 225, F(2)), (40, 1600, F(3, 2))):
        val = F3(m, k, r)
        b4 = r / (r + 1) - r * r / ((r + 1) ** 3 * (r + 4))
        check(b4 < val < r / (r + 1), "F3 > B4 at (%d,%d,%s)" % (m, k, r))
        print("  F3(%d,%d,%s) = %.6f > B4 = %.6f" % (m, k, r, float(val), float(b4)))
    print("  F3(m, m^2, r) versus r/(r+1):")
    for r in (F(11, 10), F(2), F(5)):
        vals = [F3(m, m * m, r) for m in (5, 10, 20, 40)]
        check(all(v < r / (r + 1) for v in vals) and vals == sorted(vals), "monotone table r=%s" % r)
        print("    r=%-5s r/(r+1)=%.6f   m=5,10,20,40: %s" % (
            r, float(r / (r + 1)), " ".join("%.6f" % float(v) for v in vals)))
    for r in (F(11, 10), F(2)):
        for m in (5, 10, 20):
            S, rho_m, A, B = gmk_constants(m, r)
            for k in (1, 7, 50):
                q = (1 + B) / (1 + A)
                G = (1 - q ** k) / (1 - q)
                b0 = 1 / (1 + B * G)
                check(0 < q < 1 and b0 >= 1 / (1 + B * (1 + A) / (A - B)), "b0 uniform bound")


# ===========================================================================
# Main driver.
# ===========================================================================
def main():
    part0_identities()
    part0_constants()

    section("Parts A, C, D on all 141 connected graphs with 3 <= n <= 6")
    values = tuple(map(F, ('1/100', '1/2', '1', '2', '5', '15', '30', '100', '1000')))
    count = finite = 0
    case_stats = {}
    best = {}
    max_blocks = 0
    for n, gs in small_graphs():
        coeff = []
        for g in gs:
            matrix = event_matrix(g, True)
            check(len(matrix[0]) == (1 << n) - 2, "state count")
            a = invariants(g)
            check(a == chain_series(matrix), "Theorem 2: closed sums == series solve")
            regular = len(set(map(len, g))) == 1
            tt = [sum(F(1, len(g[j])) for j in nb) for nb in g]
            check(a[0] >= 1 and (a[0] == 1) == regular, "a_1 >= 1 with equality iff regular")
            check(a[0] == 1 + sum((xx - 1) ** 2 for xx in tt) / n, "a_1 = 1 + <(t-1)^2>")
            if regular:
                check(a == (1, 0, int(n == 3)), "regular coefficients")
            coeff.append(a)
            okc, _, nb = all_positive_fitness(matrix, n, n == 3 and regular)
            check(okc, "Theorem 3 all-r determinant certificate")
            max_blocks = max(max_blocks, nb)
            rows, init, _ = matrix
            start = {1 << i: w for i, w in enumerate(init)}
            for r in values:
                sol = solve_rows(rows, (1 << n) - 1, r)
                value = sum(w * sol[mm] for mm, w in start.items()) / sum(start.values())
                tri = r * r / (r * r + r + 1)
                check(value == tri if (n == 3 and regular) else value < tri,
                      "Theorem 3 comparison at sampled r")
                if regular:
                    check(value == 1 / sum(r ** (-j) for j in range(n)), "regular closed form")
                if n == 3 and not regular:
                    check(value == 2 * (r + 1) * r * r / ((r + 2) * (2 * r * r + r + 2)), "P3 formula")
                ok1, _ = theorem1_graph(g, sol, r, case_stats)
                check(ok1, "Theorem 1 inequality chain n=%d r=%s" % (n, r))
                check(section7_graph(g, sol, r), "Section 7 martingale bounds n=%d r=%s" % (n, r))
                if n >= 4:
                    check(pair_identity_check(g, r), "pair identity and averages n=%d" % n)
                if n >= 4 and r >= 15:
                    ok7, ok8, ok10 = verify_bounds(matrix, r, value)
                    check(ok7 and ok8 and ok10, "(7),(8),(10) n=%d r=%s" % (n, r))
                if not (n == 3 and regular):
                    best[r] = max(best.get(r, F(-1)), value)
                finite += 1
        check(all(a2 > 0 for a1, a2, _ in coeff if a1 > 1), "a_2 > 0 for irregular small graphs")
        count += len(gs)
        print("  order", n, "classes", len(gs), "max a3", max(xx[2] for xx in coeff), flush=True)
    check(count == 141, "141 classes")
    check(finite == 1269, "1269 full finite-fitness solves")
    print("  all-positive-fitness determinant certificates:", count,
          " (largest lumped system: %d blocks)" % max_blocks)
    print("  full finite-fitness solves:", finite)
    print("  Theorem 1 per-edge cases encountered (case: count):", dict(sorted(case_stats.items())))
    print("  largest rho_T over non-K3 graphs with n <= 6, compared with K3 and B4:")
    for r in values:
        p3v = 2 * (r + 1) * r * r / ((r + 2) * (2 * r * r + r + 2))
        reg4 = 1 / sum(r ** (-j) for j in range(4))
        check(best[r] == max(p3v, reg4) and best[r] == (p3v if r <= 1 else reg4),
              "largest non-K3 value equals rho(P3) (r<=1) or regular n=4 value (r>=2)")
        print("    r=%-6s best=%.10f  K3=%.10f  B4=%.10f" % (
            r, float(best[r]), float(r * r / (r * r + r + 1)),
            float(r / (r + 1) - r * r / ((r + 1) ** 3 * (r + 4)))))

    section("Part C: Theorem 2 coefficients on 297 structured graphs (n <= 20)")
    counts = {}
    edge_stats = {}
    for label, g in structured():
        n = len(g)
        a = invariants(g)
        check(a == chain_series(event_matrix(g, False)), "structured closed sums == series")
        regular = len(set(map(len, g))) == 1
        check(a[0] >= 1 and (a[0] == 1) == regular, "structured a_1")
        if regular:
            check(a == (1, 0, int(n == 3)), "structured regular coefficients")
        counts[label] = counts.get(label, 0) + 1
        if label == 'path' and n == 3:
            check(a == (F(3, 2), F(7, 4), F(-27, 8)), "P3 coefficients")
        if label == 'path' and n == 4:
            check(a == (F(5, 4), F(5, 16), F(5, 4)), "P4 coefficients")
        if label == 'path' and n >= 6:
            check(a == (1 + F(1, n), F(19, 8 * n), F(-2, n)), "P_n coefficients")
        if label == 'clique minus edge' and n == 4:
            check(a == (F(10, 9), F(2, 9), F(-59, 567)), "K4 minus an edge coefficients")
        if label == 'matched' and n == 8 and len(g[0]) == 3:
            check(a == (F(145, 144), F(-1, 29376), F(-6760903, 681053184)), "matched C4, K4")
        if label == 'corona' and n == 15 and sum(len(nb) == 6 for nb in g) == 5:
            check(a == (F(43, 18), F(469, 324), F(26653, 9720)), "corona K5, two leaves per vertex")
        for r in (F(1, 100), F(1), F(3), F(15), F(1000)):
            check(theorem1_edges_only(g, r, edge_stats),
                  "Theorem 1 per-edge inequality %s n=%d r=%s" % (label, n, r))
    check(sum(counts.values()) == 297, "297 structured cases")
    print("  structured series solves:", sum(counts.values()))
    print("  per-edge Theorem 1 cases on structured graphs:", dict(sorted(edge_stats.items())))
    check(invariants(zero_second(), only_second=True) == 0, "irregular a_2 = 0 on 1432 vertices")
    print("  irregular graph on 1432 vertices with a_2 = 0: verified")
    print("  a_3 along coronas K_{2k+1} with k private leaves per hub (closed sums):")
    for k in range(2, 7):
        a = invariants(corona(2 * k + 1, k))
        print("    k=%d n=%3d a1=%.4f a2=%.4f a3=%.4f a3/k^3=%.4f" % (
            k, (2 * k + 1) * (k + 1), float(a[0]), float(a[1]), float(a[2]), float(a[2]) / k ** 3))

    section("Part D: exact orbit chains for 7 <= n <= 20")
    extra = 0
    for n in range(7, 21):
        for k, left, right in ((1, 1, 1), (1, 0, 0), (n // 2, 1, 0), (n // 2, 0, 0)):
            model = two_class(k, n - k, left, right)
            regular = n - k + (k - 1) * left == k + (n - k - 1) * right
            for r in (F(1, 2), F(2), F(100)):
                value = fixation(*model, r)
                tri = r * r / (r * r + r + 1)
                b4 = r / (r + 1) - r * r / ((r + 1) ** 3 * (r + 4))
                check(value < tri < b4, "orbit comparison n=%d r=%s" % (n, r))
                if regular:
                    check(value == 1 / sum(r ** (-j) for j in range(n)), "orbit regular")
                extra += 1
    check(extra == 168, "168 orbit solves")
    print("  additional exact orbit solves:", extra)

    part_weighted()

    section("Summary")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print("exact checks performed:", CHECKS)
    print("failures:", len(FAILS))
    print("peak RSS (KiB):", rss, "  (%.1f MB)" % (rss / 1024))
    print("wall time (s): %.1f" % (time.time() - T0))
    if FAILS:
        print("RESULT: FAIL")
        sys.exit(1)
    print("RESULT: PASS (0 failures)")


if __name__ == '__main__':
    main()
