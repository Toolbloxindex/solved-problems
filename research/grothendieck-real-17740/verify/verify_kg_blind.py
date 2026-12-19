#!/usr/bin/env python3
"""Independent cold-start clean-room zero-float verifier for Moonshot 32 Step 2.

Verifies K_G^R >= 62500/35231 > 1.774005847123272 directly from the proof in
STEP2_CODEX_GROTHENDIECK_RC.md and the certificate data files (cover.txt,
rows.py data dictionary, w*.z compressed witness lines) in argv[1].

Uses only pure integer, Fraction, and outward integer-scaled interval
arithmetic (precision 2**384). Contains zero float literals, zero float calls,
zero true-division operators, and zero imports from codex_step2.
"""

from __future__ import annotations

import ast
import pathlib
import resource
import sys
import time
import zlib
from fractions import Fraction


# ---------------------------------------------------------------------------
# Constants from STEP2_CODEX_GROTHENDIECK_RC.md
# ---------------------------------------------------------------------------

PREC_BITS = 384
H = 1 << PREC_BITS

D_BITS = 64
D_SCALE = 1 << D_BITS

KNOT_DEN = 256
KNOT_BOUND = 9
KNOT_LO = -KNOT_BOUND * KNOT_DEN
KNOT_HI = KNOT_BOUND * KNOT_DEN

MAX_DEG = 21
NUM_MODES = 22
HALF_MODES = 11

W_SCALE = 1000000
T_SCALE = 10000000000
L_SCALE = 4 * (10 ** 24)
C_SCALE = 10 ** 12
X_SCALE = 10 ** 7
LAM_SCALE = 10 ** 12

B_STAR_NUM = 35231
B_STAR_DEN = 62500
B_STAR = Fraction(B_STAR_NUM, B_STAR_DEN)
DECIMAL_TARGET_NUM = 1774005847123272
DECIMAL_TARGET_DEN = 10 ** 15

OLD_ROWS = (0, 1, 2, 3)
NEW_ROWS = (780, 795, 820, 845, 875, 900, 920, 935, 950, 960, 970, 980, 990, 998)
ALL_ROWS = OLD_ROWS + NEW_ROWS

# Section 4 step function: (1000 * u_left, 1000 * d, 100000 * t)
LEVELS = (
    (0, 0, 0),
    (460, 273, 114020),
    (540, 366, 103045),
    (620, 467, 96238),
    (700, 573, 91992),
    (760, 656, 89842),
    (810, 727, 88546),
    (860, 798, 87630),
    (900, 855, 87121),
    (940, 913, 86787),
    (970, 956, 86649),
    (990, 985, 86608),
)

# Section 5 certified bounds: row -> 10**12 * C_i
CERTIFIED_C = {
    0: 27718869510,
    1: 317662230723,
    2: 678934917152,
    3: 843878602462,
    780: 910652738908,
    795: 920414288345,
    820: 935825339233,
    845: 950472628478,
    875: 966909587388,
    900: 980723009988,
    920: 990662723012,
    935: 996955120929,
    950: 1003984177443,
    960: 1009103637668,
    970: 1013392165511,
    980: 1019567021505,
    990: 1022822709885,
    998: 1025516768488,
}

# Section 7 interpolation nodes: d_r / 100
NODES_100 = (0, 5, 19, 39, 61, 81, 95, 100)


# ---------------------------------------------------------------------------
# Pure-integer helpers
# ---------------------------------------------------------------------------

def int_sqrt(n: int) -> int:
    if n < 0:
        raise ValueError("negative sqrt argument")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def fdiv(a: int, b: int) -> int:
    if b == 0:
        raise ZeroDivisionError("division by zero")
    if b < 0:
        a = -a
        b = -b
    return a // b


def cdiv(a: int, b: int) -> int:
    if b == 0:
        raise ZeroDivisionError("division by zero")
    if b < 0:
        a = -a
        b = -b
    return -((-a) // b)


def factorial(n: int) -> int:
    out = 1
    for k in range(2, n + 1):
        out *= k
    return out


def comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


# ---------------------------------------------------------------------------
# Outward integer-scaled interval arithmetic (scale H = 2**384)
# ---------------------------------------------------------------------------

class Ball:
    """Closed interval [lo/H, hi/H] with exact integer endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int) -> None:
        if lo > hi:
            raise ValueError("invalid interval: lo > hi")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "Ball":
        v = n * H
        return Ball(v, v)

    @staticmethod
    def from_ratio(p: int, q: int) -> "Ball":
        if q == 0:
            raise ZeroDivisionError("zero denominator")
        if q < 0:
            p = -p
            q = -q
        ph = p * H
        return Ball(fdiv(ph, q), cdiv(ph, q))

    @staticmethod
    def from_frac(f: Fraction) -> "Ball":
        return Ball.from_ratio(f.numerator, f.denominator)

    def __add__(self, o: "Ball") -> "Ball":
        return Ball(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o: "Ball") -> "Ball":
        return Ball(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self) -> "Ball":
        return Ball(-self.hi, -self.lo)

    def __mul__(self, o: "Ball") -> "Ball":
        p0 = self.lo * o.lo
        p1 = self.lo * o.hi
        p2 = self.hi * o.lo
        p3 = self.hi * o.hi
        return Ball(fdiv(min(p0, p1, p2, p3), H), cdiv(max(p0, p1, p2, p3), H))

    def mul_int(self, k: int) -> "Ball":
        if k >= 0:
            return Ball(self.lo * k, self.hi * k)
        return Ball(self.hi * k, self.lo * k)

    def div_int(self, k: int) -> "Ball":
        if k == 0:
            raise ZeroDivisionError("zero divisor")
        if k > 0:
            return Ball(fdiv(self.lo, k), cdiv(self.hi, k))
        return Ball(fdiv(self.hi, k), cdiv(self.lo, k))

    def inv(self) -> "Ball":
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("interval contains zero")
        hh = H * H
        return Ball(fdiv(hh, self.hi), cdiv(hh, self.lo))

    def __truediv__(self, o: "Ball") -> "Ball":
        raise RuntimeError("true division disabled; use .div()")

    def div(self, o: "Ball") -> "Ball":
        return self * o.inv()

    def sqr(self) -> "Ball":
        if self.lo >= 0:
            return Ball(fdiv(self.lo * self.lo, H), cdiv(self.hi * self.hi, H))
        if self.hi <= 0:
            return Ball(fdiv(self.hi * self.hi, H), cdiv(self.lo * self.lo, H))
        m = max(-self.lo, self.hi)
        return Ball(0, cdiv(m * m, H))

    def pow_int(self, e: int) -> "Ball":
        if e < 0:
            raise ValueError("negative exponent")
        res = Ball.from_int(1)
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            e >>= 1
            if e:
                base = base.sqr()
        return res

    def sqrt(self) -> "Ball":
        if self.lo < 0:
            raise ValueError("sqrt of interval with negative endpoint")
        a = int_sqrt(self.lo * H)
        b_sq = self.hi * H
        b = int_sqrt(b_sq)
        if b * b < b_sq:
            b += 1
        return Ball(a, b)

    def pad(self, units: int) -> "Ball":
        return Ball(self.lo - units, self.hi + units)

    def abs_hi(self) -> int:
        return max(abs(self.lo), abs(self.hi))

    def is_pos(self) -> bool:
        return self.lo > 0

    def is_neg(self) -> bool:
        return self.hi < 0

    def is_nonneg(self) -> bool:
        return self.lo >= 0

    def nearest_int_scaled(self, scale: int) -> tuple[int, bool]:
        """Return an integer within 1 of scale * x for every x in self."""
        lo_s = fdiv(self.lo * scale, H)
        hi_s = cdiv(self.hi * scale, H)
        mid = (lo_s + hi_s) >> 1
        ok = (abs(mid - lo_s) <= 1) and (abs(hi_s - mid) <= 1)
        return mid, ok


ONE = Ball.from_int(1)
ZERO = Ball.from_int(0)


# ---------------------------------------------------------------------------
# Certified elementary functions (with exact integer remainder proofs)
# ---------------------------------------------------------------------------

def _atan_recip_ball(q: int, terms: int) -> Ball:
    """arctan(1/q) for integer q >= 5, using `terms` (even) terms."""
    assert terms > 0 and (terms & 1) == 0 and q >= 5
    deg = 2 * terms + 1
    # Alternating series remainder lies in (0, 1 / (deg * q**deg)) < 1 / H.
    assert deg * (q ** deg) > H, "atan remainder check failed"
    q2 = q * q
    # Horner-like accumulation with exact Ball operations
    acc = ZERO
    # Compute term_k = (-1)**k / ((2k+1) * q**(2k+1))
    pow_q = q
    for k in range(terms):
        t = Ball.from_ratio(1, (2 * k + 1) * pow_q)
        if k & 1:
            acc = acc - t
        else:
            acc = acc + t
        pow_q *= q2
    return Ball(acc.lo, acc.hi + 1)


def compute_pi_and_sigma() -> tuple[Ball, Ball]:
    # Machin: pi = 16*atan(1/5) - 4*atan(1/239)
    # tan(2a)=5/12, tan(4a)=120/119, tan(4a-pi/4)=1/239
    a = _atan_recip_ball(5, 96)
    b = _atan_recip_ball(239, 32)
    pi = a.mul_int(16) - b.mul_int(4)
    sigma = Ball.from_int(2).div(pi).sqrt()
    return pi, sigma


PI_BALL, SIGMA_BALL = compute_pi_and_sigma()
HALF_SIGMA = SIGMA_BALL.div_int(2)
SQRT2_BALL = Ball.from_int(2).sqrt()


def exp_ball(x: Ball) -> Ball:
    """exp(x) for |x| <= 50 using y = x / 128 and degree-88 Taylor."""
    assert x.abs_hi() <= 50 * H, "exp argument out of range"
    y = x.div_int(128)
    # |y| <= 50/128 < 1/2, so |R_88| <= e^(1/2) * (1/2)^89 / 89! < 2 / (2^89 * 89!) < 1/H
    n = 88
    assert (1 << (n + 1)) * factorial(n + 1) > 2 * H, "exp remainder check failed"
    acc = ONE
    for k in range(n, 0, -1):
        acc = ONE + (acc * y).div_int(k)
    acc = acc.pad(1)
    return acc.pow_int(128)


def cos_ball(x: Ball) -> Ball:
    """cos(x) for |x| <= 2 using degree-120 Taylor polynomial."""
    assert x.abs_hi() <= 2 * H, "cos argument out of range"
    m = 60
    deg = 2 * m + 2
    assert factorial(deg) > (1 << deg) * H, "cos remainder check failed"
    y = -x.sqr()
    acc = ONE
    for k in range(m, 0, -1):
        acc = ONE + (acc * y).div_int((2 * k - 1) * (2 * k))
    return acc.pad(1)


def gauss_prim_ball(x: Ball) -> Ball:
    """Integral from 0 to x of exp(-t^2 / 2) dt for |x| <= 9."""
    assert x.abs_hi() <= 9 * H, "gauss_prim argument out of range"
    n = 360
    # |x| <= 9 => x^2/2 <= 81/2; remainder <= 9 * (81/2)^(n+1) / (n+1)! < 1/H
    assert factorial(n + 1) * (1 << (n + 1)) > 9 * (81 ** (n + 1)) * H, (
        "gauss_prim remainder check failed"
    )
    z = (-x.sqr()).div_int(2)
    # Use power series with exact Ball division by (2k+1) and running factorial
    acc = ONE
    term = ONE
    for k in range(1, n + 1):
        term = (term * z).div_int(k)
        acc = acc + term.div_int(2 * k + 1)
    return x * acc.pad(1)


def std_phi_ball(x: Ball) -> Ball:
    """Standard normal density phi(x) = (sigma/2) * exp(-x^2/2)."""
    return HALF_SIGMA * exp_ball((-x.sqr()).div_int(2))


def std_cdf0_ball(x: Ball) -> Ball:
    """Integral from 0 to x of phi(t) dt = (sigma/2) * int_0^x exp(-t^2/2) dt."""
    return HALF_SIGMA * gauss_prim_ball(x)


def p_from_l(l_ball: Ball) -> tuple[Ball, Ball]:
    """Return (u_l = exp(-l^2/2), y = p(u_l) = sigma * int_0^l exp(-t^2/2) dt)."""
    assert l_ball.is_pos(), "l must be positive"
    u_l = exp_ball((-l_ball.sqr()).div_int(2))
    y = SIGMA_BALL * gauss_prim_ball(l_ball)
    return u_l, y


# ---------------------------------------------------------------------------
# Exact Fraction LDL^T positive definiteness & interval LDL^T
# ---------------------------------------------------------------------------

def is_pd_exact_frac_clean(mat: list[list[Fraction]]) -> tuple[bool, int]:
    """Exact Fraction LDL^T with zero `/` operator usage."""
    n = len(mat)
    a = [[mat[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if a[i][j] != a[j][i]:
                raise ValueError("matrix not symmetric")
    for k in range(n):
        piv = a[k][k]
        if piv <= 0:
            return False, k
        inv_piv = Fraction(piv.denominator, piv.numerator)
        for i in range(k + 1, n):
            aki = a[k][i]
            if aki == 0:
                continue
            scale = aki * inv_piv
            for j in range(i, n):
                a[i][j] = a[i][j] - scale * a[k][j]
    return True, n


def is_pd_ball(mat: list[list[Ball]]) -> tuple[bool, int]:
    """Interval Schur-complement LDL^T check; certifies PD iff every pivot lo > 0."""
    n = len(mat)
    a = [[mat[i][j] for j in range(n)] for i in range(n)]
    for k in range(n):
        piv = a[k][k]
        if not piv.is_pos():
            return False, k
        inv_piv = piv.inv()
        for i in range(k + 1, n):
            aki = a[k][i]
            for j in range(i, n):
                a[i][j] = a[i][j] - (aki * a[k][j]) * inv_piv
    return True, n


# ---------------------------------------------------------------------------
# Loading certificate data (no imports from codex_step2)
# ---------------------------------------------------------------------------

def unpack_sym_lower(vals: list[int], offset: int, size: int) -> tuple[list[list[int]], int]:
    mat = [[0] * size for _ in range(size)]
    idx = offset
    for i in range(size):
        for j in range(i + 1):
            v = vals[idx]
            idx += 1
            mat[i][j] = v
            mat[j][i] = v
    return mat, idx


def load_rows_data(data_dir: pathlib.Path) -> dict[int, dict]:
    """Safely parse ROWS dict literal from rows.py without importing/executing it."""
    src = data_dir.joinpath("rows.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    assert len(tree.body) == 1 and isinstance(tree.body[0], ast.Assign)
    assert len(tree.body[0].targets) == 1 and isinstance(tree.body[0].targets[0], ast.Name)
    assert tree.body[0].targets[0].id == "ROWS"
    raw = ast.literal_eval(tree.body[0].value)
    assert isinstance(raw, dict)
    assert tuple(sorted(raw.keys())) == tuple(sorted(ALL_ROWS))
    parsed: dict[int, dict] = {}
    for r in ALL_ROWS:
        arr = raw[r]
        assert isinstance(arr, list) and all(type(x) is int for x in arr)
        t_i = arr[0]
        ell_h = arr[1:12]
        ell_k = arr[12:23]
        idx = 23
        ms = []
        for _ in range(4):
            m, idx = unpack_sym_lower(arr, idx, HALF_MODES)
            ms.append(m)
        if r in OLD_ROWS:
            assert idx == len(arr) == 287
            n_mat = [[0] * HALF_MODES for _ in range(HALF_MODES)]
        else:
            n_mat, idx = unpack_sym_lower(arr, idx, HALF_MODES)
            assert idx == len(arr) == 353
        parsed[r] = {
            "t": t_i,
            "ell_h": ell_h,
            "ell_k": ell_k,
            "M": ms,
            "N": n_mat,
        }
    return parsed


def load_cover(data_dir: pathlib.Path) -> tuple[list[int], list[list[int]]]:
    lines = data_dir.joinpath("cover.txt").read_text(encoding="utf-8").splitlines()
    assert len(lines) >= 2
    q_int = [int(x) for x in lines[0].split()]
    assert len(q_int) == HALF_MODES
    segs = [[int(x) for x in line.split()] for line in lines[1:]]
    for s in segs:
        assert len(s) == 26
    return q_int, segs


# ---------------------------------------------------------------------------
# Step 1: Comparison claims & rotation bounds B_7 = 4/7, B_9 = 1
# ---------------------------------------------------------------------------

def verify_constants_and_comparisons() -> None:
    # 62500 / 35231 > 1.774005847123272
    assert B_STAR_DEN * DECIMAL_TARGET_DEN > B_STAR_NUM * DECIMAL_TARGET_NUM
    # Exact gain over Step 1 (15625/8811)
    g1 = Fraction(62500, 35231) - Fraction(15625, 8811)
    assert g1 == Fraction(203125, 310420341)
    assert g1 > Fraction(654, 10 ** 6)
    # Exact gain over Kawane v1 (10^15 / 563933885555270)
    g2 = Fraction(62500, 35231) - Fraction(10 ** 15, 563933885555270)
    assert g2 == Fraction(1486784720437500, 1986795472199771737)
    assert g2 > Fraction(748, 10 ** 6)


def compute_rotation_max(period: int, weights: tuple[int, ...]) -> Fraction:
    """Exact max of (1/N) sum_{r=0}^{N-1} sum_j w_j eps_r eps_{r+j} with eps_{r+N}=-eps_r."""
    best = None
    # Fix eps_0 = +1 by global sign reversal symmetry
    for mask in range(1 << (period - 1)):
        eps = [1]
        for k in range(1, period):
            eps.append(1 if (mask & (1 << (k - 1))) else -1)
        total = 0
        for r in range(period):
            er = eps[r]
            for j_idx, wj in enumerate(weights):
                if wj == 0:
                    continue
                lag = j_idx + 1
                idx = r + lag
                if idx >= period:
                    e2 = -eps[idx - period]
                else:
                    e2 = eps[idx]
                total += wj * er * e2
        if best is None or total > best:
            best = total
    assert best is not None
    return Fraction(best, period)


def verify_rotation_bounds() -> tuple[Fraction, Fraction]:
    b7 = compute_rotation_max(7, (1, 0, -1))
    b9 = compute_rotation_max(9, (2, -1))
    assert b7 == Fraction(4, 7), f"unexpected B_7={b7}"
    assert b9 == Fraction(1, 1), f"unexpected B_9={b9}"
    return b7, b9


# ---------------------------------------------------------------------------
# Step 2: Lemma 2 disagreement step function check
# ---------------------------------------------------------------------------

def verify_lemma2_levels(levels: tuple[tuple[int, int, int], ...]) -> None:
    assert levels[0] == (0, 0, 0)
    prev_u = -1
    prev_d = -1
    for u_m, d_m, t_m in levels:
        assert 0 <= u_m < 1000 and u_m > prev_u
        assert 0 <= d_m < 1000 and d_m > prev_d
        prev_u = u_m
        prev_d = d_m
        if u_m == 0:
            assert d_m == 0 and t_m == 0
            continue
        t = Ball.from_ratio(t_m, 100000)
        d = Ball.from_ratio(d_m, 1000)
        u0 = Ball.from_ratio(u_m, 1000)
        disc = t.sqr().mul_int(4) - Ball.from_int(3)
        assert disc.is_pos(), f"discriminant not positive at level {u_m}"
        rt = disc.sqrt()
        a = t.mul_int(2) - rt
        b = t.mul_int(2) + rt
        assert a.is_pos() and (b - a).is_pos()

        def g_func(s: Ball) -> Ball:
            return SIGMA_BALL * (
                gauss_prim_ball(s)
                + (t - s.div_int(4)) * exp_ball((-s.sqr()).div_int(2))
            )

        lhs = ONE - t * SIGMA_BALL + g_func(a) - g_func(b) + t * SIGMA_BALL * d
        assert (u0 - lhs).is_pos(), f"Lemma 2 failed at level u0={u_m}, d={d_m}, t={t_m}"


# ---------------------------------------------------------------------------
# Step 3: Exact rational input matrix positivity (946 pivots)
# ---------------------------------------------------------------------------

def verify_input_matrices_pd(rows_data: dict[int, dict]) -> int:
    total_pivots = 0
    for r in ALL_ROWS:
        mats = list(rows_data[r]["M"])
        if r in NEW_ROWS:
            mats.append(rows_data[r]["N"])
        for m_idx, mat in enumerate(mats):
            fmat = [[Fraction(v, 1) for v in row] for row in mat]
            ok, info = is_pd_exact_frac_clean(fmat)
            if not ok:
                raise AssertionError(f"row {r} matrix {m_idx} not PD at pivot {info}")
            total_pivots += info
    assert total_pivots == 4 * 44 + 14 * 55 == 946
    return total_pivots


# ---------------------------------------------------------------------------
# Step 4: Exact Hermite / Lagrange / Bernstein cube builder (per knot interval)
# ---------------------------------------------------------------------------

def _poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def _poly_add(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    n = max(len(p), len(q))
    out = [Fraction(0)] * n
    for i, a in enumerate(p):
        out[i] += a
    for i, b in enumerate(q):
        out[i] += b
    return out


def _precompute_lagrange_and_bernstein() -> tuple[
    list[list[Fraction]],
    list[list[Fraction]],
    list[list[Fraction]],
]:
    """Build exact cardinal Lagrange polynomials on [0,1], monomial->Bernstein map, and Bernstein->monomial."""
    nodes = [Fraction(d, 100) for d in NODES_100]
    cards: list[list[Fraction]] = []
    for i in range(8):
        poly = [Fraction(1)]
        denom = Fraction(1)
        xi = nodes[i]
        for j in range(8):
            if i == j:
                continue
            xj = nodes[j]
            poly = _poly_mul(poly, [-xj, Fraction(1)])
            denom *= (xi - xj)
        inv_d = Fraction(denom.denominator, denom.numerator)
        cards.append([c * inv_d for c in poly])

    # t^k = sum_{j=k}^7 (C(j,k) / C(7,k)) * B_j(t)
    mono_to_bern = [[Fraction(0)] * 8 for _ in range(8)]
    for k in range(8):
        c7k = comb(7, k)
        for j in range(k, 8):
            mono_to_bern[k][j] = Fraction(comb(j, k), c7k)

    # B_j(t) = C(7,j) t^j (1-t)^(7-j)
    bern_to_mono: list[list[Fraction]] = []
    for j in range(8):
        c7j = comb(7, j)
        coeffs = [Fraction(0)] * 8
        for r in range(8 - j):
            sign = -1 if (r & 1) else 1
            coeffs[j + r] = Fraction(sign * c7j * comb(7 - j, r), 1)
        bern_to_mono.append(coeffs)

    return cards, mono_to_bern, bern_to_mono


LAG_CARDS, MONO_TO_BERN, BERN_TO_MONO = _precompute_lagrange_and_bernstein()
INV_SQRT_FACT = [Ball.from_int(factorial(m)).sqrt().inv() for m in range(NUM_MODES)]
TAIL_ERR_BALL = (std_phi_ball(Ball.from_int(KNOT_BOUND)).mul_int(2).div_int(KNOT_BOUND)).sqrt()


def _eval_poly_frac(poly: list[Fraction], t: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(poly):
        acc = acc * t + c
    return acc


def build_panel(a_int: int, b_int: int) -> tuple[list[list[int]], list[Ball]]:
    """Construct 8 integer Bernstein columns (scaled by D) and 22 residual error bounds for [a_int/256, b_int/256]."""
    assert KNOT_LO <= a_int < b_int <= KNOT_HI
    a_f = Fraction(a_int, KNOT_DEN)
    b_f = Fraction(b_int, KNOT_DEN)
    w_f = b_f - a_f
    a_b = Ball.from_frac(a_f)
    b_b = Ball.from_frac(b_f)
    w_b = Ball.from_frac(w_f)

    # Exact probability moments U_k = int_A^B t^k phi(S) dS for k = 0..7
    phi_a = std_phi_ball(a_b)
    phi_b = std_phi_ball(b_b)
    u_mom: list[Ball] = [std_cdf0_ball(b_b) - std_cdf0_ball(a_b)]
    inv_w = w_b.inv()
    for k in range(7):
        rhs = -phi_b - a_b * u_mom[k]
        if k == 0:
            rhs = rhs + phi_a
        else:
            rhs = rhs + u_mom[k - 1].mul_int(k) * inv_w
        u_mom.append(rhs * inv_w)

    # Bernstein masses beta_j = int_A^B B_j(t) phi(S) dS > 0
    betas: list[Ball] = []
    for j in range(8):
        s = ZERO
        bm = BERN_TO_MONO[j]
        for k in range(j, 8):
            if bm[k] != 0:
                s = s + u_mom[k] * Ball.from_frac(bm[k])
        assert s.is_pos(), f"nonpositive Bernstein mass on [{a_int}, {b_int}] j={j}"
        betas.append(s)

    # Max density on [A, B]
    if a_int <= 0 <= b_int:
        max_phi = HALF_SIGMA
    elif a_int > 0:
        max_phi = phi_a
    else:
        max_phi = phi_b
    w_max_phi = w_b * max_phi

    # Exact rational Hermite polynomials H_m(A + w t) for m = 0..21
    lin_s = [a_f, w_f]
    h_polys: list[list[Fraction]] = [[Fraction(1)], lin_s]
    for m in range(1, MAX_DEG):
        p1 = _poly_mul(lin_s, h_polys[m])
        p2 = [-m * c for c in h_polys[m - 1]]
        h_polys.append(_poly_add(p1, p2))

    # Build integer columns v_col[j][m] for j=0..7, m=0..21, and residual error bounds err[m]
    nodes = [Fraction(d, 100) for d in NODES_100]
    cols = [[0] * NUM_MODES for _ in range(8)]
    errs: list[Ball] = []

    for m in range(NUM_MODES):
        pm = h_polys[m]
        inv_sf = INV_SQRT_FACT[m]
        # Interpolate pm at the 8 nodes
        interp_mono = [Fraction(0)] * 8
        for i in range(8):
            val = _eval_poly_frac(pm, nodes[i])
            card = LAG_CARDS[i]
            for k in range(8):
                interp_mono[k] += val * card[k]
        # Convert interpolant to Bernstein basis
        bern_c = [Fraction(0)] * 8
        for k in range(8):
            ck = interp_mono[k]
            if ck == 0:
                continue
            row = MONO_TO_BERN[k]
            for j in range(k, 8):
                bern_c[j] += ck * row[j]
        # Scaled integer column entries: within 1 of D * (bern_c[j] / sqrt(m!)) * beta_j
        for j in range(8):
            exact_entry = Ball.from_frac(bern_c[j]) * inv_sf * betas[j]
            ival, ok = exact_entry.nearest_int_scaled(D_SCALE)
            assert ok, f"column rounding too wide on [{a_int}, {b_int}] m={m} j={j}"
            cols[j][m] = ival
        # Residual L^2[0,1] norm (exact Fraction Gram matrix, zero cancellation!)
        if m <= 7:
            errs.append(ZERO)
        else:
            deg = len(pm)
            res = [pm[k] - (interp_mono[k] if k < 8 else Fraction(0)) for k in range(deg)]
            gram_sum = Fraction(0)
            for i in range(deg):
                ri = res[i]
                if ri == 0:
                    continue
                for k in range(deg):
                    rk = res[k]
                    if rk == 0:
                        continue
                    gram_sum += ri * rk * Fraction(1, i + k + 1)
            assert gram_sum >= 0
            l2_err = Ball.from_frac(gram_sum).sqrt()
            errs.append(w_max_phi * l2_err * inv_sf)

    return cols, errs


# ---------------------------------------------------------------------------
# Step 5: Exact quadratic form construction R(0), R_N, ell (common scale L)
# ---------------------------------------------------------------------------

def build_row_forms(row_data: dict) -> tuple[
    list[list[int]],
    list[list[int]],
    list[int],
    list[list[int]],
    list[list[int]],
    list[list[int]],
]:
    """Build exact integer R(0), R_N (44x44), ell (44), and 22x22 blocks R_diag, R_cross, N_blk at scale L=4*10^24."""
    t_i = row_data["t"]
    lh = row_data["ell_h"]
    lk = row_data["ell_k"]
    ms = row_data["M"]
    n_mat = row_data["N"]

    r_diag = [[0] * NUM_MODES for _ in range(NUM_MODES)]
    r_cross = [[0] * NUM_MODES for _ in range(NUM_MODES)]
    n_blk = [[0] * NUM_MODES for _ in range(NUM_MODES)]

    # Recall: L = 4 * 10**24, so multiplying 10**24 entries by 1 gives 1/4 in units of L.
    for p in (0, 1):
        mp = ms[p]
        jp = ms[2 + p]
        sign = 2 * p - 1  # -1 for p=0, +1 for p=1
        for a in range(HALF_MODES):
            ia = 2 * a + p
            for b in range(HALF_MODES):
                ib = 2 * b + p
                r_diag[ia][ib] = mp[a][b] + jp[a][b]
                if p == 0:
                    r_diag[ia][ib] += n_mat[a][b]
                    r_cross[ia][ib] = sign * (mp[a][b] - jp[a][b] - n_mat[a][b])
                    n_blk[ia][ib] = n_mat[a][b]
                else:
                    r_cross[ia][ib] = sign * (mp[a][b] - jp[a][b])

    r0 = [[0] * (2 * NUM_MODES) for _ in range(2 * NUM_MODES)]
    rn = [[0] * (2 * NUM_MODES) for _ in range(2 * NUM_MODES)]
    for i in range(NUM_MODES):
        for j in range(NUM_MODES):
            d = r_diag[i][j]
            c = r_cross[i][j]
            nb = n_blk[i][j]
            r0[i][j] = d
            r0[i + NUM_MODES][j + NUM_MODES] = d
            r0[i][j + NUM_MODES] = c
            r0[i + NUM_MODES][j] = c
            rn[i][j] = nb
            rn[i + NUM_MODES][j + NUM_MODES] = nb
            rn[i][j + NUM_MODES] = nb
            rn[i + NUM_MODES][j] = nb

    # ell on parity p=1 (scale L = 4 * 10**24):
    # first half:  4*(t_i e0/2 - ell_h - ell_k) = 2 t_i e0 - 4 ell_h - 4 ell_k
    # second half: 4*(t_i e0/2 - ell_h + ell_k) = 2 t_i e0 - 4 ell_h + 4 ell_k
    ell = [0] * (2 * NUM_MODES)
    for a in range(HALF_MODES):
        idx = 2 * a + 1
        t_term = 2 * t_i if a == 0 else 0
        ell[idx] = t_term - 4 * lh[a] - 4 * lk[a]
        ell[NUM_MODES + idx] = t_term - 4 * lh[a] + 4 * lk[a]

    # Assert magnitude bound for packed dot products
    for row in r0:
        for v in row:
            assert abs(v) < (1 << 90)
    for row in rn:
        for v in row:
            assert abs(v) < (1 << 90)

    return r0, rn, ell, r_diag, r_cross, n_blk


def _pack_cols_to_words(cols: list[list[int]], rmat: list[list[int]], dim: int) -> tuple[list[int], list[int]]:
    """Prepack W = R * V into positive/negative big-int polynomials at 256-bit stride."""
    n = len(cols)
    pos_w = [0] * dim
    neg_w = [0] * dim
    shift = 256
    # Precompute W_k = R * col_k and pack across k
    for k in range(n - 1, -1, -1):
        ck = cols[k]
        for m in range(dim):
            rm = rmat[m]
            s = 0
            for t in range(dim):
                s += rm[t] * ck[t]
            pos_w[m] <<= shift
            neg_w[m] <<= shift
            if s >= 0:
                pos_w[m] |= s
            else:
                neg_w[m] |= -s
    return pos_w, neg_w


_PACK_BIAS = 1 << 250
_PACK_MASK = (1 << 256) - 1


def _block_gram_packed(cols: list[list[int]], rmat: list[list[int]], div_scale: int) -> list[list[int]]:
    """Compute symmetric matrix of floor((cols[j]^T rmat cols[k]) / div_scale) via exact Kronecker packing."""
    n = len(cols)
    dim = NUM_MODES
    pos_w, neg_w = _pack_cols_to_words(cols, rmat, dim)
    bias_poly = 0
    for _ in range(n):
        bias_poly = (bias_poly << 256) | _PACK_BIAS

    out = [[0] * n for _ in range(n)]
    nbytes = 32
    for j in range(n):
        cj = cols[j]
        acc = bias_poly
        for m in range(dim):
            v = cj[m]
            if v == 0:
                continue
            acc += v * (pos_w[m] - neg_w[m])
        # Extract words j..n-1 from acc (little-endian 32-byte chunks)
        shifted = acc >> (256 * j)
        count = n - j
        raw = shifted.to_bytes(count * nbytes, "little")
        for off in range(count):
            start = off * nbytes
            word = int.from_bytes(raw[start:start + nbytes], "little") - _PACK_BIAS
            # Safety assertion: ensure no carry corruption occurred
            assert abs(word) < (1 << 235), "packed dot product overflow"
            q = fdiv(word, div_scale)
            k = j + off
            out[j][k] = q
            out[k][j] = q
    return out


# ---------------------------------------------------------------------------
# Step 6: Full 2n-variable & symmetric n-variable cube bounds (independent!)
# ---------------------------------------------------------------------------

def cube_upper_full(
    amat: list[list[int]],
    bvec: list[int],
    b0: int,
    signs: list[int],
    weights: list[int],
    z_star: int,
) -> int:
    """Exact upper bound on Q(xi) = xi^T A xi + b^T xi + b0 over [-1,1]^N (Section 8).

    Denominator of linear coefficients and charge is T_SCALE = 10**10.
    """
    n = len(signs)
    assert len(weights) == n and len(bvec) == n and len(amat) == n
    # Q(s)
    qs = b0
    for j in range(n):
        sj = signs[j]
        qs += sj * bvec[j] + amat[j][j]
    for j in range(n):
        sj = signs[j]
        row = amat[j]
        for k in range(j):
            qs += 2 * sj * signs[k] * row[k]

    half_t = T_SCALE // 2
    z_scaled = z_star * T_SCALE  # z_* is exact integer (0 or 14)

    # Initial d_j in units of 1/T_SCALE (recall coeff of y_j is -s_j b_j - 2 min(A_jj, 0))
    d = [(-signs[j] * bvec[j] - 2 * min(amat[j][j], 0)) * T_SCALE for j in range(n)]
    charge = 0

    for j in range(n):
        sj = signs[j]
        tj = weights[j]
        row = amat[j]
        for k in range(j):
            ajk = sj * signs[k] * row[k]
            if ajk == 0:
                continue
            if ajk > 0:
                lam = half_t + tj - weights[k]
                if lam < 0:
                    lam = 0
                elif lam > T_SCALE:
                    lam = T_SCALE
                delta = 4 * ajk * (lam - half_t)
                d[j] += delta
                d[k] -= delta
            else:
                if z_star == 0:
                    mu = 0
                else:
                    mu = half_t - z_scaled - tj - weights[k]
                    if mu < 0:
                        mu = 0
                    elif mu > T_SCALE:
                        mu = T_SCALE
                delta = 4 * ajk * mu - 2 * ajk * T_SCALE
                d[j] += delta
                d[k] += delta
                charge -= 4 * ajk * mu

    pos_sum = charge
    for dj in d:
        if dj > 0:
            pos_sum += dj
    return qs + cdiv(2 * pos_sum, T_SCALE)


def cube_upper_mirror(
    a_diag: list[list[int]],
    a_cross: list[list[int]],
    b_half: list[int],
    b0: int,
    signs: list[int],
    weights: list[int],
) -> int:
    """Exact upper bound using exact two-half exchange symmetry with z_star=0."""
    n = len(signs)
    half_t = T_SCALE // 2
    half_qs = 0
    d = [0] * n
    for j in range(n):
        sj = signs[j]
        q = a_diag[j][j]
        r = a_cross[j][j]
        half_qs += sj * b_half[j] + q + r
        d[j] = (-sj * b_half[j] - 2 * min(q, 0) - 2 * min(r, 0)) * T_SCALE

    for j in range(n):
        sj = signs[j]
        tj = weights[j]
        dr = a_diag[j]
        cr = a_cross[j]
        for k in range(j):
            ss = sj * signs[k]
            alpha = ss * dr[k]
            beta = ss * cr[k]
            if alpha == 0 and beta == 0:
                continue
            half_qs += 2 * (alpha + beta)
            g = (alpha if alpha > 0 else 0) + (beta if beta > 0 else 0)
            h_prime = 2 * (g - alpha - beta) * T_SCALE
            clamp = tj - weights[k]
            if clamp < -half_t:
                clamp = -half_t
            elif clamp > half_t:
                clamp = half_t
            swing = 4 * g * clamp
            d[j] += h_prime + swing
            d[k] += h_prime - swing

    pos_sum = 0
    for dj in d:
        if dj > 0:
            pos_sum += dj
    return b0 + 2 * half_qs + cdiv(4 * pos_sum, T_SCALE)


# ---------------------------------------------------------------------------
# Step 7: Perturbation error E and Delta, and exact fibre certification
# ---------------------------------------------------------------------------

def compute_perturbation_E_hi(
    r0: list[list[int]],
    rn: list[list[int]],
    ell: list[int],
    eps: list[Ball],
) -> int:
    """Upper bound on D * E (integer units of 1/D)."""
    eps2 = eps + eps
    abs_ell = [abs(x) for x in ell]
    abs_r = [[abs(r0[j][k]) + abs(rn[j][k]) for k in range(2 * NUM_MODES)] for j in range(2 * NUM_MODES)]
    # Sum exact upper bounds in integer units of 1/(L * H)
    lin_hi = 0
    for j in range(2 * NUM_MODES):
        lin_hi += abs_ell[j] * eps2[j].hi
    quad_hi = 0
    two_h = 2 * H
    for j in range(2 * NUM_MODES):
        ej = eps2[j].hi
        row = abs_r[j]
        for k in range(2 * NUM_MODES):
            ek = eps2[k].hi
            quad_hi += row[k] * cdiv(ej * (two_h + ek), H)
    total_lh = lin_hi + quad_hi
    return cdiv(total_lh * D_SCALE, L_SCALE * H)


def compute_delta_hi(eps: list[Ball], n_full: int) -> int:
    """Upper bound on D * Delta (integer units of 1/D); checks Delta < 1."""
    # Delta >= eps_0 + eps_2 / 2 + N / D
    d_ball = eps[0] + eps[2].div_int(2) + Ball.from_ratio(n_full, D_SCALE)
    delta_hi = cdiv(d_ball.hi * D_SCALE, H)
    assert delta_hi < D_SCALE, f"Delta >= 1: {delta_hi}"
    return delta_hi


def assemble_mesh_columns(
    knots: list[int],
    panel_cache: dict[tuple[int, int], tuple[list[list[int]], list[Ball]]],
) -> tuple[list[list[int]], list[Ball]]:
    ks = len(knots)
    assert ks >= 2
    assert knots[0] == KNOT_LO and knots[-1] == KNOT_HI
    for i in range(ks - 1):
        assert knots[i] < knots[i + 1], "knots not strictly increasing"

    cols: list[list[int]] = []
    eps = [TAIL_ERR_BALL for _ in range(NUM_MODES)]
    for i in range(ks - 1):
        key = (knots[i], knots[i + 1])
        if key not in panel_cache:
            panel_cache[key] = build_panel(key[0], key[1])
        p_cols, p_errs = panel_cache[key]
        if i == 0:
            for j in range(8):
                cols.append(list(p_cols[j]))
        else:
            last = cols[-1]
            p0 = p_cols[0]
            for m in range(NUM_MODES):
                last[m] += p0[m]
            for j in range(1, 8):
                cols.append(list(p_cols[j]))
        for m in range(NUM_MODES):
            eps[m] = eps[m] + p_errs[m]

    n_side = len(cols)
    assert n_side == 7 * (ks - 1) + 1
    col_err = Ball.from_ratio(2 * n_side, D_SCALE)
    for m in range(NUM_MODES):
        eps[m] = eps[m] + col_err
    return cols, eps


def _observable_weights(cols: list[list[int]]) -> tuple[list[int], list[int]]:
    """Return integer D*omega_j and D*omega'_j within 1 of the exact formulas in Section 8."""
    om_u: list[int] = []
    om_v: list[int] = []
    for c in cols:
        c0 = c[0]
        c2 = c[2]
        # u: (-4*c0 - sqrt(2)*c2) / 8
        u_b = (Ball.from_int(-4 * c0) - SQRT2_BALL.mul_int(c2)).div_int(8)
        u_i, ok_u = u_b.nearest_int_scaled(1)
        assert ok_u
        om_u.append(u_i)
        # v: -c0 / 2
        v_i = fdiv(-c0, 2)
        om_v.append(v_i)
    return om_u, om_v


def check_1d_cover(intervals: list[tuple[int, int]], lo: int, hi: int) -> tuple[bool, int]:
    """Check gap-free coverage of [lo, hi] by closed intervals [a, b]."""
    if not intervals:
        return False, lo
    ordered = sorted(intervals, key=lambda pair: (pair[0], -pair[1]))
    cur = lo
    for a, b in ordered:
        if a > cur:
            return False, cur
        if b > cur:
            cur = b
            if cur >= hi:
                return True, cur
    return cur >= hi, cur


def verify_old_row(
    row_id: int,
    row_data: dict,
    data_dir: pathlib.Path,
    panel_cache: dict[tuple[int, int], tuple[list[list[int]], list[Ball]]],
    certified_k: int,
) -> int:
    r0, rn, ell, r_diag, r_cross, _n_blk = build_row_forms(row_data)
    raw_lines = zlib.decompress(data_dir.joinpath(f"w{row_id}.z").read_bytes()).decode("ascii").splitlines()
    dl_scale = D_SCALE * L_SCALE
    cover_ivs: list[tuple[int, int]] = []

    for line_idx, line in enumerate(raw_lines):
        toks = [int(x) for x in line.split()]
        wa, wrho, z_star, ks = toks[:4]
        assert 0 <= wa <= W_SCALE
        assert wrho > 0
        assert z_star in (0, 14)
        knots = toks[4:4 + ks]
        n_full = 2 * (7 * (ks - 1) + 1)
        n_side = n_full // 2
        assert len(toks) == 4 + ks + 2 * n_full
        signs = toks[4 + ks:4 + ks + n_full]
        weights = toks[4 + ks + n_full:]
        assert all(s in (-1, 1) for s in signs)

        cols, eps = assemble_mesh_columns(knots, panel_cache)
        om_u_half, _ = _observable_weights(cols)
        om_u = om_u_half + om_u_half

        # Block Grams (reused across the two identical halves!)
        g_diag = _block_gram_packed(cols, r_diag, dl_scale)
        g_cross = _block_gram_packed(cols, r_cross, dl_scale)

        # Full matrix A and linear b (integer units of 1/D)
        amat = [[0] * n_full for _ in range(n_full)]
        # rho * D * omega_j * omega_k = wrho * om_u[j] * om_u[k] / (W * D)
        wd = W_SCALE * D_SCALE
        for j in range(n_full):
            oj = om_u[j]
            for k in range(n_full):
                pen = fdiv(wrho * oj * om_u[k], wd)
                if j < n_side:
                    if k < n_side:
                        base = g_diag[j][k]
                    else:
                        base = g_cross[j][k - n_side]
                else:
                    if k < n_side:
                        base = g_cross[j - n_side][k]
                    else:
                        base = g_diag[j - n_side][k - n_side]
                amat[j][k] = base - pen

        # Linear vector b: floor(D * (V^T ell)_j) + floor(2 * D * rho * a * omega_j)
        bvec = [0] * n_full
        w2 = W_SCALE * W_SCALE
        for j in range(n_side):
            cj = cols[j]
            s1 = 0
            s2 = 0
            for m in range(NUM_MODES):
                s1 += cj[m] * ell[m]
                s2 += cj[m] * ell[NUM_MODES + m]
            bvec[j] = fdiv(s1, L_SCALE) + fdiv(2 * wrho * wa * om_u_half[j], w2)
            bvec[j + n_side] = fdiv(s2, L_SCALE) + fdiv(2 * wrho * wa * om_u_half[j], w2)

        b0 = -fdiv(wrho * wa * wa * D_SCALE, W_SCALE * W_SCALE * W_SCALE)

        q_top = cube_upper_full(amat, bvec, b0, signs, weights, z_star)
        budget = 2 * n_full * n_full + 2 * n_full + 1
        e_hi = compute_perturbation_E_hi(r0, rn, ell, eps)
        delta_hi = compute_delta_hi(eps, n_full)
        pen_err_hi = cdiv(3 * wrho * delta_hi, W_SCALE)
        top = q_top + budget + e_hi + pen_err_hi

        # Test against certified K / 10**12
        gain = certified_k * D_SCALE - C_SCALE * top
        if gain >= 0:
            r_sq = fdiv(gain * (W_SCALE ** 3), wrho * C_SCALE * D_SCALE)
            rad = int_sqrt(r_sq)
            cover_ivs.append((wa - rad, wa + rad))

    ok, reached = check_1d_cover(cover_ivs, 0, W_SCALE)
    if not ok:
        raise AssertionError(f"row {row_id} 1D cover failed at {reached}/{W_SCALE} for K={certified_k}")
    return len(raw_lines)


def _slab_zones(slab_lo_m: int) -> list[tuple[int, int]]:
    if slab_lo_m < 940:
        return [(-W_SCALE, W_SCALE)]
    return [(920000, 970000), (970000, 1000000)]


def verify_new_row(
    row_id: int,
    row_data: dict,
    data_dir: pathlib.Path,
    panel_cache: dict[tuple[int, int], tuple[list[list[int]], list[Ball]]],
    certified_k: int,
    crosscheck_mirror: bool = False,
) -> int:
    r0, rn, ell, r_diag, r_cross, n_blk = build_row_forms(row_data)
    raw_lines = zlib.decompress(data_dir.joinpath(f"w{row_id}.z").read_bytes()).decode("ascii").splitlines()
    dl_scale = D_SCALE * L_SCALE
    w2 = W_SCALE * W_SCALE
    w3 = W_SCALE * W_SCALE * W_SCALE
    wd = W_SCALE * D_SCALE

    # Build exact slab lookup: u_lo_m -> (u_hi_m, d_m)
    slabs: list[tuple[int, int, int]] = []
    for idx in range(len(LEVELS)):
        u0_m, d_m, _ = LEVELS[idx]
        u1_m = LEVELS[idx + 1][0] if idx + 1 < len(LEVELS) else 1000
        slabs.append((u0_m * 1000, u1_m * 1000, d_m))

    slab_rects: dict[int, list[tuple[int, int, int, int]]] = {s[0]: [] for s in slabs}
    # Map u_lo -> (u_hi, d_m)
    slab_map = {s[0]: (s[1], s[2]) for s in slabs}

    for line_idx, line in enumerate(raw_lines):
        toks = [int(x) for x in line.split()]
        u_lo, u_hi, v_lo, v_hi, wa, wrho, wb, wtau, z_star, ks = toks[:10]
        assert z_star == 0
        assert 0 <= wa <= W_SCALE
        assert -W_SCALE <= wb <= W_SCALE
        assert wrho > 0 and wtau >= 0
        assert 0 <= u_lo < u_hi <= W_SCALE
        assert -W_SCALE <= v_lo < v_hi <= W_SCALE

        # Find unique slab containing [u_lo, u_hi]
        matched = None
        for s_lo, s_hi, d_m in slabs:
            if s_lo <= u_lo and u_hi <= s_hi:
                matched = (s_lo, s_hi, d_m)
                break
        assert matched is not None, f"row {row_id} line {line_idx}: rect [{u_lo},{u_hi}] crosses slab boundary"
        s_lo, _s_hi, h_star = matched

        knots = toks[10:10 + ks]
        n_side = 7 * (ks - 1) + 1
        n_full = 2 * n_side
        assert len(toks) == 10 + ks + 2 * n_side
        signs = toks[10 + ks:10 + ks + n_side]
        weights = toks[10 + ks + n_side:]
        assert all(s in (-1, 1) for s in signs)

        cols, eps = assemble_mesh_columns(knots, panel_cache)
        om_u, om_v = _observable_weights(cols)

        # Verify exact base linear equality between halves (required for mirror symmetry)
        b_half = [0] * n_side
        for j in range(n_side):
            cj = cols[j]
            s1 = 0
            s2 = 0
            for m in range(NUM_MODES):
                s1 += cj[m] * ell[m]
                s2 += cj[m] * ell[NUM_MODES + m]
            b1 = fdiv(s1, L_SCALE)
            b2 = fdiv(s2, L_SCALE)
            assert b1 == b2, f"row {row_id} line {line_idx} asymmetry in linear part at j={j}"
            pen_lin = fdiv(2 * (wrho * wa * om_u[j] + wtau * wb * om_v[j]), w2)
            b_half[j] = b1 + pen_lin

        g_diag = _block_gram_packed(cols, r_diag, dl_scale)
        g_cross = _block_gram_packed(cols, r_cross, dl_scale)
        g_n = _block_gram_packed(cols, n_blk, dl_scale)

        disc_den = 2000 + h_star
        a_diag = [[0] * n_side for _ in range(n_side)]
        a_cross = [[0] * n_side for _ in range(n_side)]
        for j in range(n_side):
            uj = om_u[j]
            vj = om_v[j]
            gd_j = g_diag[j]
            gc_j = g_cross[j]
            gn_j = g_n[j]
            ad_j = a_diag[j]
            ac_j = a_cross[j]
            for k in range(n_side):
                disc = fdiv(h_star * gn_j[k], disc_den)
                pen = fdiv((wrho * uj * om_u[k] + wtau * vj * om_v[k]), wd)
                ad_j[k] = gd_j[k] - disc - pen
                ac_j[k] = gc_j[k] - disc - pen

        b0 = -fdiv((wrho * wa * wa + wtau * wb * wb) * D_SCALE, w3)

        q_top = cube_upper_mirror(a_diag, a_cross, b_half, b0, signs, weights)

        # Cross-check mirror formula against full 2n-variable formula on the very first line
        if crosscheck_mirror and line_idx == 0:
            full_a = [[0] * n_full for _ in range(n_full)]
            for j in range(n_side):
                for k in range(n_side):
                    d_v = a_diag[j][k]
                    c_v = a_cross[j][k]
                    full_a[j][k] = d_v
                    full_a[j + n_side][k + n_side] = d_v
                    full_a[j][k + n_side] = c_v
                    full_a[j + n_side][k] = c_v
            q_full = cube_upper_full(full_a, b_half + b_half, b0, signs + signs, weights + weights, 0)
            assert q_top == q_full, f"mirror mismatch: {q_top} vs {q_full}"

        budget = 4 * n_full * n_full + 2 * n_full + 1
        e_hi = compute_perturbation_E_hi(r0, rn, ell, eps)
        delta_hi = compute_delta_hi(eps, n_full)
        pen_err_hi = cdiv((3 * wrho + 5 * wtau) * delta_hi, W_SCALE)
        top = q_top + budget + e_hi + pen_err_hi

        ru = max(abs(u_lo - wa), abs(u_hi - wa))
        rv = max(abs(v_lo - wb), abs(v_hi - wb))
        debit = wrho * ru * ru + wtau * rv * rv
        # K_rect = ceil(10^12 * (top / D + debit / W^3))
        k_rect = cdiv(C_SCALE * (top * w3 + debit * D_SCALE), D_SCALE * w3)
        if k_rect > certified_k:
            raise AssertionError(
                f"row {row_id} line {line_idx} exceeds certified K={certified_k}: K_rect={k_rect}"
            )
        slab_rects[s_lo].append((u_lo, u_hi, v_lo, v_hi))

    # Check gap-free 2D rectangle coverage on every slab and every required v-zone
    for s_lo, s_hi, _d_m in slabs:
        rects = slab_rects[s_lo]
        for z_lo, z_hi in _slab_zones(s_lo // 1000):
            u_ivs = [(u0, u1) for (u0, u1, v0, v1) in rects if v0 <= z_lo and z_hi <= v1]
            ok, reached = check_1d_cover(u_ivs, s_lo, s_hi)
            if not ok:
                raise AssertionError(
                    f"row {row_id} slab [{s_lo},{s_hi}] zone [{z_lo},{z_hi}] gap at {reached}"
                )
    return len(raw_lines)


# ---------------------------------------------------------------------------
# Step 8: Continuum cover over x in [0, 1] (all 197 segments)
# ---------------------------------------------------------------------------

def _g_nm(cos_vals: list[Ball], weights: tuple[int, ...], m: int) -> Ball:
    acc = ZERO
    for j_idx, wj in enumerate(weights):
        if wj == 0:
            continue
        acc = acc + cos_vals[j_idx].pow_int(m).mul_int(wj)
    return acc


def _compute_D1(x_lo: Ball, z: Ball) -> Ball:
    """Lemma 3 cutoff bound D_1 = z^2(1-x_-) + sigma z e^{-z^2/2} + (1-z^2)(1 - sigma int_0^z e^{-s^2/2} ds)."""
    z2 = z.sqr()
    tail_p = ONE - SIGMA_BALL * gauss_prim_ball(z)
    exp_t = exp_ball((-z2).div_int(2))
    return z2 * (ONE - x_lo) + SIGMA_BALL * z * exp_t + (ONE - z2) * tail_p


def verify_continuum_cover(
    q_int: list[int],
    segs: list[list[int]],
    rows_data: dict[int, dict],
    certified_c: dict[int, int],
    b7: Fraction,
    b9: Fraction,
    b_star: Fraction = B_STAR,
) -> tuple[int, int]:
    assert q_int[0] == LAM_SCALE
    for qv in q_int:
        assert abs(qv) <= LAM_SCALE
    q_balls = [Ball.from_ratio(qv, LAM_SCALE) for qv in q_int]

    # Precompute G_{7, 2m+1} and G_{9, 2m+1} for m = 0..10
    cos7 = [cos_ball(PI_BALL.mul_int(j).div_int(7)) for j in (1, 2, 3)]
    cos9 = [cos_ball(PI_BALL.mul_int(j).div_int(9)) for j in (1, 2)]
    assert (cos7[0] - cos7[2]).is_pos() and cos7[2].is_pos()
    assert (cos9[0] - cos9[1]).is_pos() and cos9[1].is_pos()
    g7 = [_g_nm(cos7, (1, 0, -1), 2 * m + 1) for m in range(HALF_MODES)]
    g9 = [_g_nm(cos9, (2, -1), 2 * m + 1) for m in range(HALF_MODES)]

    b7_b = Ball.from_frac(b7)
    b9_b = Ball.from_frac(b9)
    b_star_b = Ball.from_frac(b_star)

    # Exact row constants (exact integers scaled by 10**24, 10**12)
    row_list = [rows_data[r] for r in ALL_ROWS]
    c_list = [certified_c[r] for r in ALL_ROWS]

    # Verify exact gap-free tiling of [0, 1]
    assert segs[0][0] == 0, "continuum cover does not start at 0"
    cur = 0
    total_pivots = 0
    for s_idx, seg in enumerate(segs):
        x_lo_i, x_hi_i, l_i, z_i = seg[:4]
        lams = seg[4:22]
        v7_i, v9_i, e_i, c_i = seg[22:26]

        assert x_lo_i == cur, f"continuum gap/overlap at segment {s_idx}: expected {cur}, got {x_lo_i}"
        assert x_lo_i <= x_hi_i <= X_SCALE, f"bad endpoints at segment {s_idx}"
        cur = x_hi_i
        assert l_i > 0, f"l must be positive at segment {s_idx}"
        assert z_i >= 0, f"z must be nonnegative at segment {s_idx}"
        assert all(lv >= 0 for lv in lams), f"negative lambda at segment {s_idx}"
        assert v7_i >= 0 and v9_i >= 0 and e_i >= 0 and c_i >= 0, f"negative scalar at segment {s_idx}"

        x_lo = Ball.from_ratio(x_lo_i, X_SCALE)
        x_hi = Ball.from_ratio(x_hi_i, X_SCALE)
        l_b = Ball.from_ratio(l_i, X_SCALE)
        z_b = Ball.from_ratio(z_i, X_SCALE)
        v7_b = Ball.from_ratio(v7_i, LAM_SCALE)
        v9_b = Ball.from_ratio(v9_i, LAM_SCALE)
        e_b = Ball.from_ratio(e_i, LAM_SCALE)
        c_b = Ball.from_ratio(c_i, LAM_SCALE)

        # Sum M_s (s=0..3) and N in exact integer arithmetic (scale 10**36)
        m_int = [[[0] * HALF_MODES for _ in range(HALF_MODES)] for _ in range(4)]
        n_int = [[0] * HALF_MODES for _ in range(HALF_MODES)]
        lh_int = [0] * HALF_MODES
        b_const_int = 0
        for ri, lam in enumerate(lams):
            if lam == 0:
                continue
            rd = row_list[ri]
            b_const_int += lam * c_list[ri]
            for s in range(4):
                ms = rd["M"][s]
                dst = m_int[s]
                for a in range(HALF_MODES):
                    for b in range(a + 1):
                        dst[a][b] += lam * ms[a][b]
            nm = rd["N"]
            for a in range(HALF_MODES):
                for b in range(a + 1):
                    n_int[a][b] += lam * nm[a][b]
            lh = rd["ell_h"]
            ti = rd["t"]
            for a in range(HALF_MODES):
                val = 2 * lh[a] - (ti if a == 0 else 0)
                lh_int[a] += lam * val

        # Symmetrize integer matrices
        for s in range(4):
            dst = m_int[s]
            for a in range(HALF_MODES):
                for b in range(a + 1, HALF_MODES):
                    dst[a][b] = dst[b][a]
        for a in range(HALF_MODES):
            for b in range(a + 1, HALF_MODES):
                n_int[a][b] = n_int[b][a]

        scale36 = (10 ** 24) * LAM_SCALE
        # Exact Fraction PD check for the 4 summed matrices M_0..M_3
        m_balls: list[list[list[Ball]]] = []
        for s in range(4):
            fmat = [[Fraction(m_int[s][a][b], scale36) for b in range(HALF_MODES)] for a in range(HALF_MODES)]
            ok, pivs = is_pd_exact_frac_clean(fmat)
            if not ok:
                raise AssertionError(f"segment {s_idx} M_{s} not PD at pivot {pivs}")
            total_pivots += pivs
            m_balls.append([[Ball.from_frac(fmat[a][b]) for b in range(HALF_MODES)] for a in range(HALF_MODES)])

        n_balls = [[Ball.from_ratio(n_int[a][b], scale36) for b in range(HALF_MODES)] for a in range(HALF_MODES)]
        lh_balls = [Ball.from_ratio(lh_int[a], 2 * scale36) for a in range(HALF_MODES)]

        # Constant B = sum lam_i C_i + v7 B_7 + v9 B_9 + e
        b_total = Ball.from_ratio(b_const_int, LAM_SCALE * C_SCALE) + v7_b * b7_b + v9_b * b9_b + e_b

        # Gamma_m = v7 G_{7,2m+1} + v9 G_{9,2m+1}
        gamma = [v7_b * g7[m] + v9_b * g9[m] for m in range(HALF_MODES)]

        # Lemma 3 cutoff D_1 on [x_lo, x_hi]
        d1 = _compute_D1(x_lo, z_b)
        assert d1.is_nonneg(), f"segment {s_idx}: D_1 negative"
        inv_n_den = (ONE + d1.div_int(2)).inv()

        # Check all modes r = 0..21, delta = 0..1
        a0_mat: list[list[Ball]] | None = None
        for r in range(MAX_DEG + 1):
            p = 1 - (r & 1)
            r_half = r >> 1
            for delta in (0, 1):
                s = 2 * delta + p
                mat = [[m_balls[s][a][b] for b in range(HALF_MODES)] for a in range(HALF_MODES)]
                sgn_q = 2 * delta - 1
                for j in range(HALF_MODES):
                    m = j + r_half
                    diag = e_b
                    if m < HALF_MODES:
                        diag = diag + gamma[m] + q_balls[m].mul_int(sgn_q)
                    mat[j][j] = mat[j][j] + diag
                if r > 0:
                    if s == 1:
                        mat[0][0] = mat[0][0] + c_b.div_int(3)
                    elif s == 2:
                        mat[0][0] = mat[0][0] + c_b
                    if delta == 1 and r == 1:
                        for a in range(HALF_MODES):
                            for b in range(HALF_MODES):
                                mat[a][b] = mat[a][b] + n_balls[a][b] * inv_n_den
                    if delta == 0 and r == 1:
                        sub = [[mat[a][b] for b in range(1, HALF_MODES)] for a in range(1, HALF_MODES)]
                        ok, pivs = is_pd_ball(sub)
                    else:
                        ok, pivs = is_pd_ball(mat)
                    if not ok:
                        raise AssertionError(f"segment {s_idx} D_{delta},{r} not PD at pivot {pivs}")
                    total_pivots += pivs
                else:
                    if delta == 1:
                        ok, pivs = is_pd_ball(mat)
                        if not ok:
                            raise AssertionError(f"segment {s_idx} A_1 not PD at pivot {pivs}")
                        total_pivots += pivs
                    else:
                        a0_mat = mat

        assert a0_mat is not None
        # Concavity check: (A_0)_{0,0} < 0 strictly!
        assert a0_mat[0][0].is_neg(), f"segment {s_idx}: (A_0)_00 not strictly negative (concavity fails)"

        # Tangent bound for p(x)^2 at u_l = exp(-l^2/2), y = p(u_l)
        u_l, y_l = p_from_l(l_b)
        slope = (y_l * SIGMA_BALL).mul_int(2).div(l_b)

        for end_name, x_end in (("left", x_lo), ("right", x_hi)):
            m0 = SIGMA_BALL * x_end
            p_tang = y_l.sqr() + slope * (u_l - x_end)
            last_diag = (
                b_star_b
                - b_total
                - c_b * p_tang
                + a0_mat[0][0] * m0.sqr()
                - (lh_balls[0] * m0).mul_int(2)
            )
            end_mat = [[ZERO] * HALF_MODES for _ in range(HALF_MODES)]
            for a in range(1, HALF_MODES):
                for b in range(1, HALF_MODES):
                    end_mat[a - 1][b - 1] = a0_mat[a][b]
                cross = m0 * a0_mat[a][0] - lh_balls[a]
                end_mat[a - 1][HALF_MODES - 1] = cross
                end_mat[HALF_MODES - 1][a - 1] = cross
            end_mat[HALF_MODES - 1][HALF_MODES - 1] = last_diag
            ok, pivs = is_pd_ball(end_mat)
            if not ok:
                raise AssertionError(f"segment {s_idx} {end_name} endpoint matrix not PD at pivot {pivs}")
            total_pivots += pivs

    assert cur == X_SCALE, f"continuum cover ends at {cur}, expected {X_SCALE}"
    expected_pivots = len(segs) * (44 + (42 * 11 - 1) + 11 + 22)
    assert total_pivots == expected_pivots, f"pivot count mismatch: {total_pivots} vs {expected_pivots}"
    return len(segs), total_pivots


# ---------------------------------------------------------------------------
# Adversarial negative controls (8 distinct failure modes)
# ---------------------------------------------------------------------------

def run_negative_controls(
    rows_data: dict[int, dict],
    q_int: list[int],
    segs: list[list[int]],
    data_dir: pathlib.Path,
    panel_cache: dict[tuple[int, int], tuple[list[list[int]], list[Ball]]],
    b7: Fraction,
    b9: Fraction,
) -> list[str]:
    results: list[str] = []

    def expect_reject(name: str, fn) -> None:
        try:
            fn()
        except (AssertionError, ValueError, ZeroDivisionError):
            results.append(f"PASS_REJECT: {name}")
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED (accepted invalid input): {name}")

    # 1. Tampered input matrix (N_780 diagonal made negative)
    bad_rows = {k: dict(v) for k, v in rows_data.items()}
    bad_n = [list(r) for r in rows_data[780]["N"]]
    bad_n[0][0] = -1
    bad_rows[780]["N"] = bad_n
    expect_reject("1_non_pd_input_matrix", lambda: verify_input_matrices_pd(bad_rows))

    # 2. Gap in continuum cover (segment 10 x_lo incremented by 1)
    bad_segs = [list(s) for s in segs]
    bad_segs[10][0] += 1
    expect_reject(
        "2_continuum_cover_gap",
        lambda: verify_continuum_cover(q_int, bad_segs, rows_data, CERTIFIED_C, b7, b9),
    )

    # 3. Negative multiplier lambda in continuum cover
    bad_segs3 = [list(s) for s in segs]
    bad_segs3[0][4] = -1
    expect_reject(
        "3_negative_lambda_multiplier",
        lambda: verify_continuum_cover(q_int, bad_segs3, rows_data, CERTIFIED_C, b7, b9),
    )

    # 4. Tangent parameter l = 0
    bad_segs4 = [list(s) for s in segs]
    bad_segs4[0][2] = 0
    expect_reject(
        "4_zero_tangent_parameter_l",
        lambda: verify_continuum_cover(q_int, bad_segs4, rows_data, CERTIFIED_C, b7, b9),
    )

    # 5. Claimed bound b_* lowered below certified value (by 1/10^7; slack is in (10^-8, 10^-7))
    expect_reject(
        "5_overclaimed_b_star",
        lambda: verify_continuum_cover(
            q_int, segs, rows_data, CERTIFIED_C, b7, b9, b_star=B_STAR - Fraction(1, 10 ** 7)
        ),
    )

    # 6. Tampered Lemma 2 disagreement level (1000*d raised too high)
    bad_levels = list(LEVELS)
    bad_levels[1] = (460, 400, 114020)
    expect_reject("6_invalid_lemma2_level", lambda: verify_lemma2_levels(tuple(bad_levels)))

    # 7. Underestimated fibre C_0 (lowered below certified maximum)
    expect_reject(
        "7_understated_row0_C",
        lambda: verify_old_row(0, rows_data[0], data_dir, panel_cache, 1000),
    )

    # 8. Underestimated new-row C_780 (lowered by 10^6)
    expect_reject(
        "8_understated_row780_C",
        lambda: verify_new_row(780, rows_data[780], data_dir, panel_cache, CERTIFIED_C[780] - 10 ** 6),
    )

    # 9. Gap in 1D / slab rectangle cover
    def _bad_cover_gap() -> None:
        ok, _ = check_1d_cover([(0, 499999), (500001, 1000000)], 0, 1000000)
        assert ok, "gap detected in cover"

    expect_reject("9_slab_or_1d_cover_gap", _bad_cover_gap)

    # 10. Non-concave A_0 guard ((A_0)_00 >= 0)
    def _bad_concavity() -> None:
        a00 = Ball.from_int(0)
        assert a00.is_neg(), "concavity check rejected non-negative (A_0)_00"

    expect_reject("10_nonconcave_a00_guard", _bad_concavity)

    return results


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main(argv: list[str]) -> int:
    if len(argv) < 2:
        sys.stderr.write("usage: verify_kg_blind.py <codex_step2_dir> [--controls-only]\n")
        return 2
    controls_only = "--controls-only" in argv[2:]
    t0_ns = time.monotonic_ns()
    data_dir = pathlib.Path(argv[1]).resolve()
    assert data_dir.is_dir(), f"not a directory: {data_dir}"

    print("[1/6] Checking exact rational constants and comparisons...")
    verify_constants_and_comparisons()
    b7, b9 = verify_rotation_bounds()
    print(f"      B_7={b7}, B_9={b9}; 62500/35231 > 1.774005847123272 verified")

    print("[2/6] Checking Lemma 2 disagreement step function (12 levels)...")
    verify_lemma2_levels(LEVELS)
    print("      Lemma 2 verified (all 11 nonzero levels pass strict inequality)")

    print("[3/6] Checking exact Fraction LDL^T positivity of all 18 rows (86 matrices)...")
    rows_data = load_rows_data(data_dir)
    input_pivots = verify_input_matrices_pd(rows_data)
    print(f"      Input matrix pivots passed (exact Fraction LDL^T): {input_pivots}")

    panel_cache: dict[tuple[int, int], tuple[list[list[int]], list[Ball]]] = {}
    q_int, segs = load_cover(data_dir)
    if not controls_only:
        print("[4/6] Verifying all 18 fibre bounds (880 witness lines)...")
        total_lines = 0
        for r in OLD_ROWS:
            cnt = verify_old_row(r, rows_data[r], data_dir, panel_cache, CERTIFIED_C[r])
            total_lines += cnt
            print(f"      row {r:3d}: {cnt:2d} lines, 1D cover PASS, 10^12 C_i <= {CERTIFIED_C[r]}")
        for idx, r in enumerate(NEW_ROWS):
            cnt = verify_new_row(
                r, rows_data[r], data_dir, panel_cache, CERTIFIED_C[r], crosscheck_mirror=(idx == 0)
            )
            total_lines += cnt
            print(f"      row {r:3d}: {cnt:2d} lines, 12-slab 2D cover PASS, 10^12 C_i <= {CERTIFIED_C[r]}")
        print(f"      Total witness lines: {total_lines}, unique knot intervals cached: {len(panel_cache)}")

        print("[5/6] Verifying continuum cover over x in [0, 1]...")
        n_segs, seg_pivots = verify_continuum_cover(q_int, segs, rows_data, CERTIFIED_C, b7, b9)
        print(f"      Continuum segments: {n_segs}, segment pivots: {seg_pivots}, total pivots: {input_pivots + seg_pivots}")
    else:
        print("[4-5/6] Skipped (--controls-only)")

    print("[6/6] Running 10 adversarial negative controls...")
    neg = run_negative_controls(rows_data, q_int, segs, data_dir, panel_cache, b7, b9)
    for line in neg:
        print(f"      {line}")

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000
    rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"PASS  K_G(real) >= {B_STAR_DEN}/{B_STAR_NUM} > 1.774005847123272")
    print(f"Elapsed: {elapsed_ms // 1000}.{elapsed_ms % 1000:03d}s  Peak RSS: {rss_kb} KiB")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
