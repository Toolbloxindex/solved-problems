#!/usr/bin/env python3
"""Clean-room, zero-float, blind adversarial verifier for Moonshot 34 Step 2.

Independently verifies:
  Target A (full isometries): Area(Omega_E) < 0.8440809854371
  Target B (proper motions):  Area(Omega_S) < 0.84413770843518655 < Area(Sprague)

Uses stdlib `decimal` (80-digit outward-rounded intervals with exact square-root
bracket verification) and exact `fractions.Fraction` cross-checks.
Zero float literals, zero float() calls, zero math trig calls, zero shared code
with codex_step2/verify.py.
"""

from __future__ import annotations

import ast
import decimal
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
import pathlib
import sys
import time

# ---------------------------------------------------------------------------
# 1. Zero-float outward-rounded Decimal interval arithmetic (80 digits)
# ---------------------------------------------------------------------------

PREC = 80
CTX_DOWN = Context(prec=PREC, rounding=ROUND_FLOOR)
CTX_UP = Context(prec=PREC, rounding=ROUND_CEILING)
CTX_WIDE = Context(prec=PREC * 3, rounding=ROUND_FLOOR)

D0 = Decimal(0)
D1 = Decimal(1)
D2 = Decimal(2)
D3 = Decimal(3)
D4 = Decimal(4)


def _exact_mul(a: Decimal, b: Decimal) -> Decimal:
    """Exact multiplication with no rounding loss."""
    with decimal.localcontext() as ctx:
        ctx.prec = max(PREC * 4, len(a.as_tuple().digits) + len(b.as_tuple().digits) + 8)
        return a * b


def _exact_div_cmp(num: Decimal, den: Decimal, q: Decimal, mode: str) -> Decimal:
    """Ensure exactness of outward rounding for num/den (den != 0)."""
    # Exact check: compare q*den against num.
    prod = _exact_mul(q, den)
    if mode == "down":
        if den > D0:
            while prod > num:
                q = CTX_DOWN.next_minus(q)
                prod = _exact_mul(q, den)
        else:
            while prod < num:
                q = CTX_DOWN.next_minus(q)
                prod = _exact_mul(q, den)
    else:
        if den > D0:
            while prod < num:
                q = CTX_UP.next_plus(q)
                prod = _exact_mul(q, den)
        else:
            while prod > num:
                q = CTX_UP.next_plus(q)
                prod = _exact_mul(q, den)
    return q


def _exact_sqrt_lo(x: Decimal) -> Decimal:
    if x < D0:
        raise ValueError("sqrt of negative lower endpoint")
    if x == D0:
        return D0
    q = CTX_DOWN.sqrt(x)
    while _exact_mul(q, q) > x:
        q = CTX_DOWN.next_minus(q)
    # Tighten upward? Not needed for soundness, only one-step safety.
    return q


def _exact_sqrt_hi(x: Decimal) -> Decimal:
    if x < D0:
        raise ValueError("sqrt of negative upper endpoint")
    if x == D0:
        return D0
    q = CTX_UP.sqrt(x)
    while _exact_mul(q, q) < x:
        q = CTX_UP.next_plus(q)
    return q


def _rat_to_di(num: int, den: int) -> "DI":
    if den <= 0:
        raise ValueError("denominator must be positive")
    nd = Decimal(num)
    dd = Decimal(den)
    lo = _exact_div_cmp(nd, dd, CTX_DOWN.divide(nd, dd), "down")
    hi = _exact_div_cmp(nd, dd, CTX_UP.divide(nd, dd), "up")
    return DI(lo, hi)


def _frac_to_di(f: Fraction) -> "DI":
    return _rat_to_di(f.numerator, f.denominator)


class DI:
    """Closed interval [lo, hi] with Decimal endpoints."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal, hi: Decimal) -> None:
        if lo > hi:
            raise ValueError(f"inverted interval: {lo} > {hi}")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "DI":
        d = Decimal(n)
        return DI(d, d)

    @staticmethod
    def from_rat(num: int, den: int) -> "DI":
        return _rat_to_di(num, den)

    @staticmethod
    def coerce(v) -> "DI":
        if isinstance(v, DI):
            return v
        if isinstance(v, int):
            return DI.from_int(v)
        if isinstance(v, Fraction):
            return _frac_to_di(v)
        raise TypeError(f"unsupported operand type: {type(v)}")

    def __add__(self, other) -> "DI":
        o = DI.coerce(other)
        return DI(CTX_DOWN.add(self.lo, o.lo), CTX_UP.add(self.hi, o.hi))

    def __radd__(self, other) -> "DI":
        return DI.coerce(other).__add__(self)

    def __sub__(self, other) -> "DI":
        o = DI.coerce(other)
        return DI(CTX_DOWN.subtract(self.lo, o.hi), CTX_UP.subtract(self.hi, o.lo))

    def __rsub__(self, other) -> "DI":
        return DI.coerce(other).__sub__(self)

    def __neg__(self) -> "DI":
        return DI(CTX_DOWN.copy_negate(self.hi), CTX_UP.copy_negate(self.lo))

    def __mul__(self, other) -> "DI":
        o = DI.coerce(other)
        l1 = CTX_DOWN.multiply(self.lo, o.lo)
        l2 = CTX_DOWN.multiply(self.lo, o.hi)
        l3 = CTX_DOWN.multiply(self.hi, o.lo)
        l4 = CTX_DOWN.multiply(self.hi, o.hi)
        u1 = CTX_UP.multiply(self.lo, o.lo)
        u2 = CTX_UP.multiply(self.lo, o.hi)
        u3 = CTX_UP.multiply(self.hi, o.lo)
        u4 = CTX_UP.multiply(self.hi, o.hi)
        return DI(min(l1, l2, l3, l4), max(u1, u2, u3, u4))

    def __rmul__(self, other) -> "DI":
        return DI.coerce(other).__mul__(self)

    def __truediv__(self, other) -> "DI":
        o = DI.coerce(other)
        if o.lo <= D0 <= o.hi:
            raise ZeroDivisionError("interval division by interval containing zero")
        # Compute 1/o first with sound outward bounds, then multiply? Direct 4-corner is tighter.
        lo_vals = []
        hi_vals = []
        for a in (self.lo, self.hi):
            for b in (o.lo, o.hi):
                ql = _exact_div_cmp(a, b, CTX_DOWN.divide(a, b), "down")
                qh = _exact_div_cmp(a, b, CTX_UP.divide(a, b), "up")
                lo_vals.append(ql)
                hi_vals.append(qh)
        return DI(min(lo_vals), max(hi_vals))

    def __rtruediv__(self, other) -> "DI":
        return DI.coerce(other).__truediv__(self)

    def sq(self) -> "DI":
        if self.lo >= D0:
            return DI(CTX_DOWN.multiply(self.lo, self.lo), CTX_UP.multiply(self.hi, self.hi))
        if self.hi <= D0:
            return DI(CTX_DOWN.multiply(self.hi, self.hi), CTX_UP.multiply(self.lo, self.lo))
        return DI(D0, max(CTX_UP.multiply(self.lo, self.lo), CTX_UP.multiply(self.hi, self.hi)))

    def sqrt(self) -> "DI":
        if self.lo <= D0:
            raise ValueError(f"strictly positive sqrt domain violated: lo={self.lo}")
        return DI(_exact_sqrt_lo(self.lo), _exact_sqrt_hi(self.hi))

    def sqrt_nonneg(self) -> "DI":
        if self.lo < D0:
            raise ValueError(f"nonnegative sqrt domain violated: lo={self.lo}")
        return DI(_exact_sqrt_lo(self.lo), _exact_sqrt_hi(self.hi))

    def abs_hi(self) -> Decimal:
        return max(CTX_UP.copy_negate(self.lo), self.hi)

    def pos(self) -> bool:
        return self.lo > D0

    def neg(self) -> bool:
        return self.hi < D0

    def nonneg(self) -> bool:
        return self.lo >= D0

    def nonpos(self) -> bool:
        return self.hi <= D0

    def contains_zero(self) -> bool:
        return self.lo <= D0 <= self.hi

    def hull(self, other: "DI") -> "DI":
        return DI(min(self.lo, other.lo), max(self.hi, other.hi))

    def to_scaled_bounds(self, scale: int) -> tuple[int, int]:
        """Convert [lo, hi] to conservative integer bounds over `scale`."""
        sd = Decimal(scale)
        lo_p = _exact_mul(self.lo, sd)
        hi_p = _exact_mul(self.hi, sd)
        with decimal.localcontext() as ctx:
            ctx.prec = max(PREC * 4, len(lo_p.as_tuple().digits) + len(hi_p.as_tuple().digits) + 8)
            ctx.rounding = ROUND_FLOOR
            lo_i = int(lo_p.to_integral_value(rounding=ROUND_FLOOR))
            hi_i = int(hi_p.to_integral_value(rounding=ROUND_CEILING))
        return lo_i, hi_i

    def __repr__(self) -> str:
        return f"DI({self.lo}, {self.hi})"


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# 2. 2D interval vector helpers
# ---------------------------------------------------------------------------

class Vec:
    __slots__ = ("x", "y")

    def __init__(self, x: DI, y: DI) -> None:
        self.x = x
        self.y = y

    def __add__(self, o: "Vec") -> "Vec":
        return Vec(self.x + o.x, self.y + o.y)

    def __sub__(self, o: "Vec") -> "Vec":
        return Vec(self.x - o.x, self.y - o.y)

    def __neg__(self) -> "Vec":
        return Vec(-self.x, -self.y)

    def scale(self, s: DI) -> "Vec":
        return Vec(self.x * s, self.y * s)

    def __truediv__(self, s: DI) -> "Vec":
        return Vec(self.x / s, self.y / s)

    def dot(self, o: "Vec") -> DI:
        return self.x * o.x + self.y * o.y

    def perp_dot(self, o: "Vec") -> DI:
        """[self, o] = J(self) . o = self.x * o.y - self.y * o.x."""
        return self.x * o.y - self.y * o.x

    def norm2(self) -> DI:
        return self.x.sq() + self.y.sq()

    def norm(self) -> DI:
        return self.norm2().sqrt()

    def rot90(self) -> "Vec":
        """J(x, y) = (-y, x)."""
        return Vec(-self.y, self.x)

    def right_normal(self) -> "Vec":
        """-J(x, y) = (y, -x)."""
        return Vec(self.y, -self.x)

    def reflect(self, axis: "Vec") -> "Vec":
        """D_axis(v) = 2 (axis . v) axis - v (axis must be unit)."""
        c = DI.from_int(2) * axis.dot(self)
        return axis.scale(c) - self

    def hull(self, o: "Vec") -> "Vec":
        return Vec(self.x.hull(o.x), self.y.hull(o.y))


def rot_vec(v: Vec, c: DI, s: DI) -> Vec:
    return Vec(c * v.x - s * v.y, s * v.x + c * v.y)


def tan_half_unit(t: DI) -> tuple[DI, DI]:
    """e(2 arctan t) = ((1-t^2)/(1+t^2), 2t/(1+t^2))."""
    t2 = t.sq()
    den = DI.from_int(1) + t2
    return (DI.from_int(1) - t2) / den, (DI.from_int(2) * t) / den


def arcsin_minus_id_cap(x: Vec, y: Vec, center: Vec) -> DI:
    """Bounds A(x, y, center) = arcsin(z) - z for short counterclockwise arc (< pi/2)."""
    dx = x - center
    dy = y - center
    must(dx.dot(dy).pos(), "cap arc angle not strictly < pi/2")
    z = dx.perp_dot(dy)
    must(z.pos() and (DI.from_int(1) - z).pos(), f"cap z out of (0,1): {z}")

    # Series sum_{i=1}^{20} binom(2i,i)/(4^i (2i+1)) z^{2i+1} + tail <= z^{43}/(1-z^2).
    def eval_series(zv: Decimal, upper: bool) -> Decimal:
        ctx = CTX_UP if upper else CTX_DOWN
        zi = DI(zv, zv)
        z2 = zi.sq()
        pow_z = zi * z2  # z^3
        binom = 1
        four_pow = 1
        acc = DI.from_int(0)
        for i in range(1, 21):
            binom = (binom * 2 * (2 * i - 1)) // i
            four_pow *= 4
            coef = DI.from_rat(binom, four_pow * (2 * i + 1))
            acc = acc + coef * pow_z
            if i < 20:
                pow_z = pow_z * z2
        if upper:
            tail_num = pow_z * z2  # z^43
            tail = tail_num / (DI.from_int(1) - z2)
            return (acc + tail).hi
        return acc.lo

    lo = eval_series(z.lo, upper=False)
    hi = eval_series(z.hi, upper=True)
    return DI(lo, hi)


def unit_left_meet(a: Vec, b: Vec) -> Vec:
    """T(a, b) = (a+b)/2 + J(b-a) sqrt(1/|b-a|^2 - 1/4)."""
    d = b - a
    n2 = d.norm2()
    rad = (DI.from_int(1) / n2 - DI.from_rat(1, 4)).sqrt()
    return (a + b).scale(DI.from_rat(1, 2)) + d.rot90().scale(rad)


def check_sector(vecs: list[Vec], name: str) -> None:
    """Verify successive outward normals turn strictly CCW within a <90 deg sector (60 deg for exact hexagon edges)."""
    must(len(vecs) >= 2, f"{name}: too few vectors")
    f0, fn = vecs[0], vecs[-1]
    must(f0.perp_dot(fn).pos(), f"{name}: first->last det not positive")
    must(f0.dot(fn).pos(), f"{name}: sector exceeds 90 degrees")
    for idx in range(len(vecs) - 1):
        must(vecs[idx].perp_dot(vecs[idx + 1]).pos(),
             f"{name}: step {idx} det not positive")
    for v in vecs[1:-1]:
        must(f0.perp_dot(v).pos() and v.perp_dot(fn).pos(),
             f"{name}: interior vector outside endpoint sector")


# ---------------------------------------------------------------------------
# 3. Exact constants from STEP2_CODEX_LEBESGUE_UPPER.md
# ---------------------------------------------------------------------------

SCALE_REF = 10**48
HALF = DI.from_rat(1, 2)
ZERO = DI.from_int(0)
ONE = DI.from_int(1)
R = DI.from_rat(3, 4).sqrt()  # sqrt(3)/2

U_VEC = Vec(ONE, ZERO)
V_VEC = Vec(HALF, R)
W_VEC = Vec(-HALF, R)
J_VEC = V_VEC.rot90()   # (-r, 1/2)
K_VEC = -W_VEC.rot90()  # (r, 1/2)

# Target A parameters (Section 4)
A_PARAM = DI.from_rat(12531087500000, 10**14)
B0_PARAM = DI.from_rat(3683788487597, 10**14)
C0_PARAM = DI.from_rat(12569183636957, 10**14)
T_U_PARAM = DI.from_rat(4944443244921, 10**14)
RHO_PARAM = DI.from_rat(12243874754569, 10**14)
T_L_PARAM = DI.from_rat(21122, 10**5)

# Target A LP-dual certificate matrices (Section 6)
UPPER_EXTRA_1 = 10**16
UPPER_EXTRA_2 = 8185260593159090
UPPER_ROWS = (
    (0, 1, 7794637544602163, 6264473285782157, 2726492331779884),
    (0, 2, 9975612103359400, 697970746743339, 14844903995528508),
    (3, 2, 8588523233443645, -5122232781570818, 2022810982814174),
)

LOWER_EXTRA_1 = 79161718930646
LOWER_EXTRA_2 = 5658294796905
LOWER_ROWS = (
    (0, 1, -8654717310168957, -5009577655058567, 424988659395498),
    (0, 2, -9998975766986278, -143120970584196, 4631687772170996),
    (1, 3, 5070517531934815, 8619156104824983, 4615491573567939),
    (1, 5, 8654717310168959, 5009577655058564, 63402523446772),
    (2, 5, 9998975766986282, 143120970584192, 17528666594620),
    (2, 4, 9118442871145254, -4105362299073674, 162080791096624),
)

# Target A projection triples (Section 9)
TRIPLES_A = (
    ((-3, 1), (1, -1), (2, 1)),
    ((-1, -2), (0, 1), (3, 1)),
    ((-1, 0), (-1, 2), (4, -3)),
    ((-3, -4), (-1, 3), (3, 1)),
    ((-2, 1), (1, 0), (2, -3)),
    ((-1, -3), (-1, 4), (4, 1)),
    ((-1, 0), (0, 1), (3, -2)),
    ((-2, 1), (-1, -2), (3, 2)),
    ((-4, -3), (-1, 2), (3, -4)),
    ((-4, -1), (0, 1), (1, -2)),
    ((-3, -4), (-2, 3), (3, -2)),
)

# Target B parameters (Section 10)
H_S_FRAC = Fraction(126, 10**9)
X_S_FRAC = Fraction(875, 10**10)
H_S = DI.from_rat(126, 10**9)
X_S = DI.from_rat(875, 10**10)

# Target B projection triples (Section 10.4)
TRIPLES_B = (
    ((-4, -1), (1, 1), (3, -1)),
    ((-1, 1), (2, -5), (3, 5)),
    ((-5, 3), (-1, -3), (3, 4)),
    ((-3, 5), (0, -1), (3, 5)),
    ((-5, -3), (-5, 6), (1, 0)),
    ((-5, -3), (-3, 5), (5, -3)),
    ((-5, -3), (0, 1), (1, -3)),
)


# ---------------------------------------------------------------------------
# 4. Exact geometry builders
# ---------------------------------------------------------------------------

def pt_M(d: DI) -> Vec:
    return Vec(-HALF, d)


def pt_N(b: DI) -> Vec:
    return V_VEC.scale(-HALF) + J_VEC.scale(b)


def pt_L(c: DI) -> Vec:
    return W_VEC.scale(-HALF) + K_VEC.scale(c)


def D_func(c: DI) -> DI:
    return (c - R) * HALF + (ONE - (DI.from_rat(3, 4) + R * c).sq()).sqrt()


def X_func(b: DI, c: DI) -> Vec:
    return unit_left_meet(pt_N(b), pt_L(c))


def beta_func(x: Vec) -> DI:
    return J_VEC.dot(x) - (ONE - (V_VEC.dot(x) + HALF).sq()).sqrt()


def chi_func(x: Vec) -> DI:
    return K_VEC.dot(x) - (ONE - (W_VEC.dot(x) + HALF).sq()).sqrt()


def refl_S(v: Vec) -> Vec:
    return v.reflect(V_VEC)


def refl_Dw(v: Vec) -> Vec:
    return v.reflect(W_VEC)


def refl_Df(v: Vec) -> Vec:
    return v.reflect(J_VEC)


def refl_De(v: Vec) -> Vec:
    return v.reflect(-K_VEC)


def build_target_A():
    # Exact algebraic check on S, D_w, D_f, D_e identities.
    # Angles: psi = 2 arctan(2a), sigma = pi/6 - psi.
    cp, sp = tan_half_unit(DI.from_int(2) * A_PARAM)
    p = Vec(cp, -sp)                    # e(-psi) = n_C^+
    q = rot_vec(p, HALF, R)             # R_l p = n_B^+
    f = J_VEC                           # e(150) = n_F^0
    e = -K_VEC                          # e(210) = n_E^0
    cs = f.dot(-p)                      # cos(sigma)
    sn = f.perp_dot(-p)                 # sin(sigma)
    must(cs.pos() and sn.pos(), "sigma not strictly in (0, pi/6)")
    # Verify sigma < pi/6 by checking psi > 0 (i.e. sp > 0, cp > 0)
    must(sp.pos() and cp.pos(), "psi not strictly in (0, pi/2)")
    # Verify 0 < t_U < t_L < 1/4 < tan(pi/12) = 2 - sqrt(3)
    must(T_U_PARAM.pos() and (T_L_PARAM - T_U_PARAM).pos() and (DI.from_rat(1, 4) - T_L_PARAM).pos(),
         "t_U, t_L ordering failed")
    # tan(pi/12)^2 + 4 tan(pi/12) - 1 = 0 => at x = 1/4, x^2 + 4x - 1 = 1/16 > 0, wait: 1/4 < 2 - sqrt(3)?
    # Check 2 - sqrt(3) > 1/4 <=> 7/4 > sqrt(3) <=> 49/16 > 3 = 48/16. True!
    must((DI.from_int(2) - DI.from_int(3).sqrt() - DI.from_rat(1, 4)).pos(), "1/4 >= tan(pi/12)")

    # Verify algebraic identity n_C^+ = p, n_B^+ = q, n_A^- = Sq, n_C^- = -Sp, n_E^- = D_e(-q)
    # Using exact angle formulas via dot/det against f and Jf:
    # -p = cos(sigma) f + sin(sigma) Jf
    neg_p_check = f.scale(cs) + f.rot90().scale(sn)
    must(((-p) - neg_p_check).norm2().hi < Decimal("1e-70"), "n_F^+ != -p")
    # Verify D_e(-q) = n_E^- = e(210 - sigma) = cos(sigma) e - sin(sigma) Je
    nE_minus_formula = e.scale(cs) - e.rot90().scale(sn)
    nE_minus_refl = refl_De(-q)
    must((nE_minus_formula - nE_minus_refl).norm2().hi < Decimal("1e-70"), "D_e(-q) != n_E^-")
    # Verify S(q) = n_A^- = e(90 - sigma) = cos(sigma) (0,1) + sin(sigma) (1,0)
    nA_minus_formula = Vec(sn, cs)
    must((nA_minus_formula - refl_S(q)).norm2().hi < Decimal("1e-70"), "S(q) != n_A^-")
    # Verify -S(p) = n_C^- = e(-30 - sigma) = cos(sigma) (r, -1/2) + sin(sigma) (-1/2, -r)
    nC_minus_formula = (-f).scale(cs) + (-f).rot90().scale(-sn)
    must((nC_minus_formula - (-refl_S(p))).norm2().hi < Decimal("1e-70"), "-S(p) != n_C^-")

    # Verify 0 < a < c0 < d0 = D(c0) < D(a) < r/3
    d0 = D_func(C0_PARAM)
    Da = D_func(A_PARAM)
    r_third = R / DI.from_int(3)
    must(A_PARAM.pos(), "a <= 0")
    must((C0_PARAM - A_PARAM).pos(), "c0 <= a")
    must((d0 - C0_PARAM).pos(), "d0 <= c0")
    must((Da - d0).pos(), "D(a) <= d0")
    must((r_third - Da).pos(), "r/3 <= D(a)")
    # Verify involution D(D(a)) == a and D(d0) == c0
    must((D_func(Da) - A_PARAM).abs_hi() < Decimal("1e-70"), "D(D(a)) != a")
    must((D_func(d0) - C0_PARAM).abs_hi() < Decimal("1e-70"), "D(d0) != c0")

    # Uncut vertices
    F = pt_M(r_third)
    B = F + U_VEC
    D_star = (U_VEC - V_VEC.scale(DI.from_int(2))) / DI.from_int(3)

    # Lower boundary points
    Z = -pt_M(A_PARAM)
    H = Z - U_VEC
    Zb = pt_N(-A_PARAM) + V_VEC
    # Check p.Z == 1/2, Zb == R_l Z, q.Zb == 1/2
    must((p.dot(Z) - HALF).abs_hi() < Decimal("1e-70"), "p.Z != 1/2")
    must((q.dot(Zb) - HALF).abs_hi() < Decimal("1e-70"), "q.Zb != 1/2")
    must((rot_vec(Z, HALF, R) - Zb).norm2().hi < Decimal("1e-70"), "Zb != R_l Z")

    O = f.scale(HALF / cs)
    s_val = (ONE - (HALF - O.x).sq()).sqrt() - O.y
    Zs = -pt_M(s_val)
    must((O - Zs).norm2().lo <= D1 <= (O - Zs).norm2().hi, "|O - Zs| != 1")
    must((A_PARAM + s_val).pos(), "need -s < a (not required? wait check)")

    E2 = unit_left_meet(Zs, Zb)
    E3 = Zb - q
    C1 = pt_L(Da)
    C2 = pt_M(A_PARAM) + p
    P = pt_N(A_PARAM) + V_VEC
    W = C1 + W_VEC

    # Lower chord E1 E2 via E0
    Z_star = -pt_M(RHO_PARAM)
    m = HALF - e.dot(Z_star)
    E0 = Z_star + e.scale(m) - e.rot90().scale((ONE - m.sq()).sqrt())
    must((e.dot(E0) - HALF).abs_hi() < Decimal("1e-70"), "e.E0 != 1/2")
    must((E0 - Z_star).norm2().lo <= D1 <= (E0 - Z_star).norm2().hi, "|E0 - Z*| != 1")

    l_vec = E0 - E2
    z_vec = E2 - Z
    l2 = l_vec.norm2()
    zl = z_vec.dot(l_vec)
    disc = zl.sq() - (z_vec.norm2() - ONE) * l2
    lam_star = (-zl + disc.sqrt()) / l2
    must((lam_star - ONE).pos() and (DI.from_int(2) - lam_star).pos(),
         f"lambda* not in (1,2): {lam_star}")
    E1 = E2 + l_vec.scale(lam_star)
    must((E1 - Z).norm2().lo <= D1 <= (E1 - Z).norm2().hi, "|E1 - Z| != 1")

    # Upper boundary points
    I_pt = X_func(A_PARAM, A_PARAM)
    Q_pt = pt_L(A_PARAM)
    R_pt = X_func(B0_PARAM, C0_PARAM)
    U_pt = X_func(-B0_PARAM, d0)
    h_vec = R_pt - Q_pt
    h2 = h_vec.norm2()
    T_pt = Q_pt + (h_vec - h_vec.rot90().scale((h2 - ONE).sqrt())).scale(ONE / h2)
    must((T_pt - Q_pt).norm2().lo <= D1 <= (T_pt - Q_pt).norm2().hi, "|T - Q| != 1")
    must((R_pt - T_pt).dot(T_pt - Q_pt).abs_hi() < Decimal("1e-70"), "RT not tangent to Q-circle")
    must((R_pt - T_pt).dot((T_pt - Q_pt).rot90()).pos(), "R-T wrong tangent side")

    beta_T = beta_func(T_pt)
    V_pt = X_func(-beta_T, Da)

    # Check I_x == 0
    must(I_pt.x.abs_hi() < Decimal("1e-70"), "I_x != 0")

    # Check branch conditions on I, T, R, U, V (Section 5)
    for label, pt in (("I", I_pt), ("T", T_pt), ("R", R_pt), ("U", U_pt)):
        vp = V_VEC.dot(pt)
        wp = W_VEC.dot(pt)
        must(vp.pos() and (HALF - vp).pos(), f"{label}: v.pt not in (0, 1/2)")
        must(wp.pos() and (HALF - wp).pos(), f"{label}: w.pt not in (0, 1/2)")
    # Positive j, k projections at I, T, R, U
    must((I_pt - pt_N(A_PARAM)).dot(J_VEC).pos(), "branch I/beta failed")
    must((I_pt - pt_L(A_PARAM)).dot(K_VEC).pos(), "branch I/chi failed")
    must((T_pt - pt_L(A_PARAM)).dot(K_VEC).pos(), "branch T/chi failed")
    must((R_pt - pt_N(B0_PARAM)).dot(J_VEC).pos(), "branch R/beta failed")
    must((R_pt - pt_L(C0_PARAM)).dot(K_VEC).pos(), "branch R/chi failed")
    must((U_pt - pt_N(-B0_PARAM)).dot(J_VEC).pos(), "branch U/beta failed")
    must((U_pt - pt_L(d0)).dot(K_VEC).pos(), "branch U/chi failed")
    must((beta_func(R_pt) - B0_PARAM).abs_hi() < Decimal("1e-70"), "beta(R) != b0")
    must((chi_func(R_pt) - C0_PARAM).abs_hi() < Decimal("1e-70"), "chi(R) != c0")
    must((chi_func(T_pt) - A_PARAM).abs_hi() < Decimal("1e-70"), "chi(T) != a")
    must((beta_func(U_pt) + B0_PARAM).abs_hi() < Decimal("1e-70"), "beta(U) != -b0")
    must((chi_func(U_pt) - d0).abs_hi() < Decimal("1e-70"), "chi(U) != d0")
    must((beta_func(I_pt) - A_PARAM).abs_hi() < Decimal("1e-70"), "beta(I) != a")
    must((chi_func(I_pt) - A_PARAM).abs_hi() < Decimal("1e-70"), "chi(I) != a")

    # Monotonicity checks on TR and RU (Section 5)
    must((R_pt - pt_N(B0_PARAM)).dot(T_pt - R_pt).pos(), "beta'(0) on RT not > 0")
    must((U_pt - pt_N(-B0_PARAM)).dot(R_pt - U_pt).pos(), "beta final deriv on RU failed")
    must((R_pt - pt_L(C0_PARAM)).dot(U_pt - R_pt).pos(), "chi initial deriv on RU failed")
    # Strict decrease of both coordinates on IT, TR, RU
    must((T_pt.x - I_pt.x).neg() and (T_pt.y - I_pt.y).neg(), "IT coords not decreasing")
    must((R_pt.x - T_pt.x).neg() and (R_pt.y - T_pt.y).neg(), "TR coords not decreasing")
    must((U_pt.x - R_pt.x).neg() and (U_pt.y - R_pt.y).neg(), "RU coords not decreasing")
    # Rectangle positivity for outward rays from Pi (Section 5)
    must(V_pt.y.pos(), "V_y not > 0")
    must((V_VEC.dot(V_pt) + HALF - R).pos(), "v.V + 1/2 not > r")
    must(K_VEC.dot(V_pt).pos(), "k.V not > 0")
    must((ONE - (V_VEC.dot(I_pt) + HALF)).pos(), "v.I + 1/2 not < 1")
    must((I_pt - Q_pt).dot(K_VEC).pos(), "(I-Q).k not > 0")
    must((T_pt - Q_pt).dot(K_VEC).pos(), "(T-Q).k not > 0")
    # Check radii on IT lie in quadrant II (x < 0, y > 0)
    must((I_pt - Q_pt).x.neg() and (I_pt - Q_pt).y.pos(), "I-Q not in Q2")
    must((T_pt - Q_pt).x.neg() and (T_pt - Q_pt).y.pos(), "T-Q not in Q2")

    # Section 8 exit checks
    # Arc endpoint normal signs:
    must((E1 - Z).y.nonpos(), "HE1 end normal y > 0")
    must((E2 - Zb).dot(q.rot90()).nonneg(), "E2E3 start normal . Jq < 0")
    must((C1 - pt_M(A_PARAM)).dot(p.rot90()).nonpos(), "C1C2 start normal . Jp > 0")
    must((C1 - pt_M(A_PARAM)).dot(K_VEC).pos(), "(C1-M(a)).k not > 0")
    must((I_pt - pt_N(A_PARAM)).dot(J_VEC).nonneg(), "PI end normal . j < 0")
    must((V_pt - C1).dot(K_VEC).nonneg(), "VW start normal . k < 0")
    # Upper exit signs:
    must(refl_S(q).x.pos() and refl_S(q).y.pos(), "Sq not in Q1")
    must((refl_S(q).dot(V_pt) - HALF).pos(), "Sq.V not > 1/2")
    # Lower exit signs:
    must((nE_minus_formula.dot(E1) - HALF).pos(), "nE^-.E1 <= 1/2")
    must((nE_minus_formula.dot(E2) - HALF).pos(), "nE^-.E2 <= 1/2")
    must(((-s_val) - E1.y).pos(), "E1_y >= -s")
    must(((-s_val) - E2.y).pos(), "E2_y >= -s")
    must((E2 - Zs).dot(E1 - E2).pos(), "(E2-Zs).(E1-E2) <= 0")
    l_OZ = O - Zs
    must(l_OZ.y.pos(), "l_OZ.y <= 0")
    must(l_OZ.dot(f).pos(), "l_OZ.f <= 0")
    must((l_OZ.dot(f.rot90()) * cs - l_OZ.dot(f) * sn).pos(), "l_OZ Jf/f sign check failed")
    # Verify u.Jp > 0, u.Jq? v.Jq > 0, p_y < 0, (-q).j > 0
    must(U_VEC.dot(p.rot90()).pos(), "u.Jp <= 0")
    must(V_VEC.dot(q.rot90()).pos(), "v.Jq <= 0")
    must(p.y.neg(), "p_y >= 0")
    must((-q).dot(J_VEC).pos(), "(-q).j <= 0")

    # Verify Gamma(xi) over 4096 closed cells, derivative signs, convexity, and area cap
    def vec_div(v: Vec, s: DI) -> Vec:
        return v.scale(ONE / s)

    def gamma_eval_clean(xi: DI, full: bool):
        z = R_pt + (T_pt - R_pt).scale(xi)
        b = beta_func(z)
        c = chi_func(z)
        d = D_func(c)
        Y = X_func(-b, d)
        if not full:
            return Y
        m1 = Y - pt_N(-b)
        m2 = Y - pt_L(d)
        must(m1.dot(J_VEC).pos(), f"Gamma branch j failed at xi={xi}")
        must(m2.dot(K_VEC).pos(), f"Gamma branch k failed at xi={xi}")
        zd = T_pt - R_pt
        pb = z - pt_N(b)
        pc = z - pt_L(c)
        pd = pt_L(c) - pt_M(d)
        pbj = pb.dot(J_VEC)
        pck = pc.dot(K_VEC)
        must(pbj.pos() and pck.pos() and pd.y.neg(), "Gamma deriv denominator zero")
        bd = pb.dot(zd) / pbj
        bdd = (zd - J_VEC.scale(bd)).norm2() / pbj
        cd = pc.dot(zd) / pck
        cdd = (zd - K_VEC.scale(cd)).norm2() / pck
        dd = (pd.dot(K_VEC) * cd) / pd.y
        ddd = (pd.dot(K_VEC) * cdd + (K_VEC.scale(cd) - Vec(ZERO, dd)).norm2()) / pd.y
        det_m = m1.perp_dot(m2)
        must(det_m.pos(), "Gamma [m1,m2] <= 0")
        a1 = -(m1.dot(J_VEC) * bd)
        a2 = m2.dot(K_VEC) * dd
        Yd = vec_div((m1.scale(a2) - m2.scale(a1)).rot90(), det_m)
        a1_2 = -(m1.dot(J_VEC) * bdd) - (Yd + J_VEC.scale(bd)).norm2()
        a2_2 = m2.dot(K_VEC) * ddd - (Yd - K_VEC.scale(dd)).norm2()
        Ydd = vec_div((m1.scale(a2_2) - m2.scale(a1_2)).rot90(), det_m)
        return Y, Yd, Ydd

    # Verify Gamma(0) == U and Gamma(1) == V and |V - C1| == 1
    G0, G0d, _ = gamma_eval_clean(ZERO, True)
    G1, G1d, _ = gamma_eval_clean(ONE, True)
    must((G0 - U_pt).norm2().hi < Decimal("1e-70"), "Gamma(0) != U")
    must((G1 - V_pt).norm2().hi < Decimal("1e-70"), "Gamma(1) != V")
    must((V_pt - C1).norm2().lo <= D1 <= (V_pt - C1).norm2().hi, "|V - C1| != 1")
    # Y'(1) is positive multiple of J(V - C1) (Section 5)
    must(G1d.x.neg() and G1d.y.neg(), "Y'(1) not in Q3")
    must((V_pt - C1).dot(G1d).abs_hi() < Decimal("1e-70"), "Y'(1) not perp to V-C1")

    # Sector checks (Section 5)
    check_sector([-U_VEC, E1 - Z, (E2 - E1).right_normal(), E2 - Zb, -q, -V_VEC], "sector_1")
    check_sector([-W_VEC, C1 - pt_M(A_PARAM), p, U_VEC], "sector_2")
    check_sector([V_VEC, I_pt - pt_N(A_PARAM), I_pt - Q_pt, T_pt - Q_pt,
                  (U_pt - R_pt).right_normal(), -G0d.rot90(), V_pt - C1, W_VEC], "sector_3")

    # Check successive polygon edge directions (Section 5)
    poly_verts = [F, H, E1, E2, E3, pt_N(A_PARAM), D_star, C1, C2, Z, B, P, I_pt, T_pt, R_pt, U_pt, V_pt, W]
    # Verify straight joins are indeed on the stated outward normal lines
    must((H.x + HALF).abs_hi() < Decimal("1e-70"), "FH not on x=-1/2")
    must((F.x + HALF).abs_hi() < Decimal("1e-70"), "F not on x=-1/2")
    must((E3.dot(-q) - HALF).abs_hi() < Decimal("1e-70"), "E3 not on (-q).x=1/2")
    must((pt_N(A_PARAM).dot(-q) - HALF).abs_hi() < Decimal("1e-70"), "N(a) not on (-q).x=1/2")
    must((C2.dot(p) - HALF).abs_hi() < Decimal("1e-70"), "C2 not on p.x=1/2")
    must((Z.dot(p) - HALF).abs_hi() < Decimal("1e-70"), "Z not on p.x=1/2")
    # Positive orientation of successive straight edge vectors against outward normals
    must((H - F).y.neg(), "F->H direction wrong")
    must((E2 - E1).x.pos(), "E1->E2 x direction wrong")
    must((pt_N(A_PARAM) - E3).dot((-q).rot90()).pos(), "E3->N(a) direction wrong")
    must((Z - C2).dot(p.rot90()).pos(), "C2->Z direction wrong")
    must((B - Z).y.pos(), "Z->B direction wrong")
    must((P - B).dot(V_VEC.rot90()).pos(), "B->P direction wrong")
    must((R_pt - T_pt).x.neg() and (R_pt - T_pt).y.neg(), "T->R direction wrong")
    must((U_pt - R_pt).x.neg() and (U_pt - R_pt).y.neg(), "R->U direction wrong")
    must((F - W).dot(W_VEC.rot90()).pos(), "W->F direction wrong")
    # Verify origin strictly inside triangle F, D*, B
    must(F.perp_dot(D_star).pos() and D_star.perp_dot(B).pos() and B.perp_dot(F).pos(),
         "origin not strictly inside triangle F D* B")

    # Exhaust 4096 cells of Gamma and compute doubled curve cap area
    CELLS = 4096
    curve_lo_sum = ZERO
    curve_hi_sum = ZERO
    pt_prev, vd_prev, _ = gamma_eval_clean(ZERO, True)
    for i in range(CELLS):
        xi_lo = DI.from_rat(i, CELLS)
        xi_hi = DI.from_rat(i + 1, CELLS)
        xi_cell = DI(xi_lo.lo, xi_hi.hi)
        # Full cell derivative and concavity checks
        _, Yd_c, Ydd_c = gamma_eval_clean(xi_cell, True)
        must(Yd_c.x.neg() and Yd_c.y.neg(), f"Gamma cell {i}: Y' not in Q3")
        must(Yd_c.perp_dot(Ydd_c).pos(), f"Gamma cell {i}: [Y',Y''] <= 0")
        # Chord & tangent triangle bound
        pt_next, vd_next, _ = gamma_eval_clean(xi_hi, True)
        chord_twice = (pt_prev - U_pt).perp_dot(pt_next - U_pt)
        dv = pt_next - pt_prev
        d1 = dv.perp_dot(vd_next)
        d2 = vd_prev.perp_dot(dv)
        d3 = vd_prev.perp_dot(vd_next)
        must(d1.pos() and d2.pos() and d3.pos(), f"Gamma cell {i}: tangent triangle det <= 0")
        tri_twice = (d1 * d2) / d3
        curve_lo_sum = curve_lo_sum + chord_twice
        curve_hi_sum = curve_hi_sum + chord_twice + tri_twice
        pt_prev, vd_prev = pt_next, vd_next

    # Fixed doubled area: polygon + 6 circular caps
    poly_twice = ZERO
    n_v = len(poly_verts)
    for i in range(n_v):
        poly_twice = poly_twice + poly_verts[i].perp_dot(poly_verts[(i + 1) % n_v])

    caps_twice = (
        arcsin_minus_id_cap(H, E1, Z)
        + arcsin_minus_id_cap(E2, E3, Zb)
        + arcsin_minus_id_cap(C1, C2, pt_M(A_PARAM))
        + arcsin_minus_id_cap(P, I_pt, pt_N(A_PARAM))
        + arcsin_minus_id_cap(I_pt, T_pt, Q_pt)
        + arcsin_minus_id_cap(V_pt, W, C1)
    )

    area_A = DI(
        CTX_DOWN.divide((poly_twice + caps_twice + curve_lo_sum).lo, D2),
        CTX_UP.divide((poly_twice + caps_twice + curve_hi_sum).hi, D2),
    )

    # Check exact Target A upper bound
    target_A_bound = DI.from_rat(8440809854371, 10**13)
    must((target_A_bound - area_A).pos(), f"Target A failed: area={area_A}")

    # Check LP-dual certificates (Section 6)
    def eval_upper_pair(rows, extra1, extra2, t_u) -> tuple[DI, DI]:
        cu, su = tan_half_unit(t_u)
        n0 = rot_vec(U_VEC, cu, su)
        n1 = rot_vec(V_VEC, cu, su)
        n2 = rot_vec(W_VEC, cu, su)

        def phi_at(ty: DI, b: DI, d: DI, ax: DI, ay: DI) -> DI:
            pts = (
                refl_S(U_pt + (R_pt - U_pt).scale(ty)),
                pt_N(b),
                pt_M(d),
                Vec(ax, ay),
            )
            acc = ZERO
            for i_idx, j_idx, vx, vy, m_w in rows:
                must(m_w > 0, "negative row multiplier")
                v_dir = Vec(DI.from_int(vx), DI.from_int(vy))
                vn = v_dir.norm()
                term = DI.from_int(m_w) * (ONE - v_dir.dot(pts[i_idx] - pts[j_idx]) / vn)
                acc = acc + term
            acc = acc + DI.from_int(extra1) * (HALF - n0.dot(pts[0]) + n1.dot(pts[1]) - n2.dot(pts[3]))
            acc = acc + DI.from_int(extra2) * (HALF + W_VEC.dot(pts[3]))
            return acc / DI.from_int(10**16)

        z0 = phi_at(ZERO, ZERO, ZERO, ZERO, ZERO)
        c1 = phi_at(ONE, ZERO, ZERO, ZERO, ZERO) - z0
        c2 = phi_at(ZERO, ONE, ZERO, ZERO, ZERO) - z0
        c3 = phi_at(ZERO, ZERO, ONE, ZERO, ZERO) - z0
        c4 = phi_at(ZERO, ZERO, ZERO, ONE, ZERO) - z0
        c5 = phi_at(ZERO, ZERO, ZERO, ZERO, ONE) - z0
        rem = z0 + DI(D0, c2.abs_hi() + c3.abs_hi() + c4.abs_hi() + c5.abs_hi())
        return c1, rem

    c1_up, rem_up = eval_upper_pair(UPPER_ROWS, UPPER_EXTRA_1, UPPER_EXTRA_2, T_U_PARAM)
    must((c1_up + DI.from_rat(1, 50000)).neg(), f"Upper pair c1 check failed: {c1_up}")
    must((rem_up + DI.from_rat(1, 10**13)).neg(), f"Upper pair rem check failed: {rem_up}")

    def eval_lower_pair(rows, extra1, extra2, t_l) -> DI:
        cl, sl = tan_half_unit(t_l)
        n0 = rot_vec(U_VEC, cl, sl)
        n1 = rot_vec(V_VEC, cl, sl)
        n2 = rot_vec(W_VEC, cl, sl)

        def phi_at(tx: DI, ty: DI, d: DI, b: DI, fx: DI, ax: DI, ay: DI) -> DI:
            pts = (
                E0 + (E2 - E0).scale(tx),
                refl_Dw(E0 + (E2 - E0).scale(ty)),
                pt_M(d) + U_VEC,
                pt_N(b),
                (-p).scale(HALF) + p.rot90().scale(fx),
                Vec(ax, ay),
            )
            acc = ZERO
            for i_idx, j_idx, vx, vy, m_w in rows:
                must(m_w > 0, "negative row multiplier")
                v_dir = Vec(DI.from_int(vx), DI.from_int(vy))
                vn = v_dir.norm()
                term = DI.from_int(m_w) * (ONE - v_dir.dot(pts[i_idx] - pts[j_idx]) / vn)
                acc = acc + term
            acc = acc + DI.from_int(extra1) * (HALF - n0.dot(pts[5]) + n1.dot(pts[3]) - n2.dot(pts[4]))
            acc = acc + DI.from_int(extra2) * (b + A_PARAM)
            return acc / DI.from_int(10**16)

        z0 = phi_at(ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO)
        abs_sum = D0
        for idx in range(7):
            args = [ZERO] * 7
            args[idx] = ONE
            ci = phi_at(*args) - z0
            abs_sum = CTX_UP.add(abs_sum, ci.abs_hi())
        return z0 + DI(D0, abs_sum)

    bound_lo = eval_lower_pair(LOWER_ROWS, LOWER_EXTRA_1, LOWER_EXTRA_2, T_L_PARAM)
    must((bound_lo + DI.from_rat(1, 10**12)).neg(), f"Lower pair check failed: {bound_lo}")

    # Projection test (Section 9) over 512 cells
    G_seg = (pt_M(A_PARAM), (-p).scale(HALF) + p.rot90())  # xi in [-a, 1]
    list_P = (
        (R_pt, U_pt),
        (refl_S(R_pt), refl_S(U_pt)),
        (pt_N(-B0_PARAM), pt_N(B0_PARAM)),
        (pt_N(-B0_PARAM) + V_VEC, pt_N(B0_PARAM) + V_VEC),
        (pt_L(C0_PARAM), pt_L(d0)),
        (pt_L(C0_PARAM) + W_VEC, pt_L(d0) + W_VEC),
        (pt_M(C0_PARAM), pt_M(d0)),
        (pt_M(C0_PARAM) + U_VEC, pt_M(d0) + U_VEC),
    )
    list_Q = (
        (E1, E2),
        (refl_Dw(E1), refl_Dw(E2)),
        (pt_N(-A_PARAM), pt_N(-s_val)),
        (pt_N(-A_PARAM) + V_VEC, pt_N(-s_val) + V_VEC),
        (pt_M(-A_PARAM), pt_M(-s_val)),
        (pt_M(-A_PARAM) + U_VEC, pt_M(-s_val) + U_VEC),
        G_seg,
        (refl_Dw(G_seg[0]), refl_Dw(G_seg[1])),
    )
    # Also verify G_seg lower endpoint really is M(a) and upper norm bound holds
    must(((-p).scale(HALF) + p.rot90().scale(-A_PARAM) - pt_M(A_PARAM)).norm2().hi < Decimal("1e-70"),
         "G_seg lower endpoint != M(a)")

    # Verify list_P is S-invariant (required for proper-motion orientation flip in Section 9!)
    def seg_eq(s1, s2) -> bool:
        a1, b1 = s1
        a2, b2 = s2
        direct = (a1 - a2).norm2().hi < Decimal("1e-70") and (b1 - b2).norm2().hi < Decimal("1e-70")
        swapped = (a1 - b2).norm2().hi < Decimal("1e-70") and (b1 - a2).norm2().hi < Decimal("1e-70")
        return direct or swapped

    for s in list_P:
        s_refl = (refl_S(s[0]), refl_S(s[1]))
        must(any(seg_eq(s_refl, t) for t in list_P), "list_P is not S-invariant")

    # Precompute integer triple weights
    triples_A_w = _build_triple_weights(TRIPLES_A)

    # Precompute quadrant rotations
    quads = ((ONE, ZERO), (ZERO, ONE), (-ONE, ZERO), (ZERO, -ONE))
    passed_cells_A = 0
    for cq, sq in quads:
        for i in range(128):
            c1, s1 = tan_half_unit(DI.from_rat(i, 128))
            c2, s2 = tan_half_unit(DI.from_rat(i + 1, 128))
            ca = cq * c1 - sq * s1
            sa = sq * c1 + cq * s1
            cb = cq * c2 - sq * s2
            sb = sq * c2 + cq * s2
            # Verify cell arc strictly < pi (dot > 0 even better, < pi/2!)
            must((ca * cb + sa * sb).pos(), "Target A rot cell >= pi/2")
            ok = _projection_cell_pass(list_P, list_Q, triples_A_w, (ca, sa), (cb, sb),
                                       enforce_bstar_pos=True)
            must(ok, f"Target A projection failed on quad ({cq},{sq}) cell {i}")
            passed_cells_A += 1

    must(passed_cells_A == 512, "Expected 512 Target A rotation cells")

    return {
        "area_A": area_A,
        "c1_up": c1_up,
        "rem_up": rem_up,
        "bound_lo": bound_lo,
        "cells_A": passed_cells_A,
        "eval_upper_pair": eval_upper_pair,
        "eval_lower_pair": eval_lower_pair,
        "list_P": list_P,
        "list_Q": list_Q,
        "triples_A_w": triples_A_w,
        "s_val": s_val,
    }


def _build_triple_weights(triples) -> list[tuple[tuple[tuple[int, int], ...], tuple[int, ...]]]:
    out = []
    for n1, n2, n3 in triples:
        d1 = n2[0] * n3[1] - n2[1] * n3[0]
        d2 = n3[0] * n1[1] - n3[1] * n1[0]
        d3 = n1[0] * n2[1] - n1[1] * n2[0]
        if d1 < 0 and d2 < 0 and d3 < 0:
            d1, d2, d3 = -d1, -d2, -d3
        must(d1 > 0 and d2 > 0 and d3 > 0, f"triple weights not all positive: {(d1, d2, d3)}")
        must(d1 * n1[0] + d2 * n2[0] + d3 * n3[0] == 0, "triple x balance failed")
        must(d1 * n1[1] + d2 * n2[1] + d3 * n3[1] == 0, "triple y balance failed")
        out.append(((n1, n2, n3), (d1, d2, d3)))
    return out


def _B_seg_list(segs, n: Vec) -> Decimal:
    """Lower bound on max_{[x,y] in segs} min(n.x, n.y)."""
    best = None
    for x, y in segs:
        v = min(n.dot(x).lo, n.dot(y).lo)
        if best is None or v > best:
            best = v
    return best


def _B_star_seg_list(segs, n: Vec, r1: tuple[DI, DI], r2: tuple[DI, DI]) -> Decimal:
    """Lower bound on B_*(Q, n) over arc between rotations r1, r2 (< pi)."""
    # -R_{-theta} n = -(c*n_x + s*n_y, -s*n_x + c*n_y)
    c1, s1 = r1
    c2, s2 = r2
    v1 = Vec(-(c1 * n.x + s1 * n.y), -(-s1 * n.x + c1 * n.y))
    v2 = Vec(-(c2 * n.x + s2 * n.y), -(-s2 * n.x + c2 * n.y))
    best = None
    for x, y in segs:
        v = min(v1.dot(x).lo, v1.dot(y).lo, v2.dot(x).lo, v2.dot(y).lo)
        if best is None or v > best:
            best = v
    return best


def _projection_cell_pass(
    list_P,
    list_Q,
    triples_w,
    r1: tuple[DI, DI],
    r2: tuple[DI, DI],
    enforce_bstar_pos: bool = True,
) -> bool:
    threshold = DI.from_rat(1, 10000).hi
    for (n1, n2, n3), (m1, m2, m3) in triples_w:
        score = ZERO
        ok_pos = True
        for (nx, ny), mw in zip((n1, n2, n3), (m1, m2, m3)):
            nv = Vec(DI.from_int(nx), DI.from_int(ny))
            bp = _B_seg_list(list_P, nv)
            bq = _B_star_seg_list(list_Q, nv, r1, r2)
            if enforce_bstar_pos and bq <= D0:
                ok_pos = False
                break
            nlen = nv.norm().hi
            term = DI.from_int(mw) * (DI(bp, bp) + DI(bq, bq) - DI(nlen, nlen))
            score = score + term
        if ok_pos and score.lo > threshold:
            return True
    return False


# ---------------------------------------------------------------------------
# 5. Target B (Proper-motion cover Omega_S, strictly beating Sprague 1936)
# ---------------------------------------------------------------------------

def _assert_proper_motion(mat: tuple[tuple[DI, DI], tuple[DI, DI]], label: str) -> None:
    """Explicit det = +1 guard for every motion used in Target B."""
    det = mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    must(det.lo <= D1 <= det.hi, f"Target B motion '{label}' is NOT proper: det={det}")
    must(det.pos(), f"Target B motion '{label}' has non-positive det={det}")
    # Orthogonality check
    c0_n2 = mat[0][0].sq() + mat[1][0].sq()
    c1_n2 = mat[0][1].sq() + mat[1][1].sq()
    dot01 = mat[0][0] * mat[0][1] + mat[1][0] * mat[1][1]
    must(c0_n2.lo <= D1 <= c0_n2.hi and c1_n2.lo <= D1 <= c1_n2.hi,
         f"Target B motion '{label}' not orthogonal (norms)")
    must(dot01.contains_zero(), f"Target B motion '{label}' not orthogonal (dot)")


def rot_mat(c: DI, s: DI) -> tuple[tuple[DI, DI], tuple[DI, DI]]:
    return ((c, -s), (s, c))


def build_target_B():
    # Exact det = +1 check for ALL Target B rotations:
    # 1) Initial cyclic alignment multiples of ell = 60 deg
    for k in range(6):
        # e(k*pi/3)
        table = (
            (ONE, ZERO),
            (HALF, R),
            (-HALF, R),
            (-ONE, ZERO),
            (-HALF, -R),
            (HALF, -R),
        )
        _assert_proper_motion(rot_mat(*table[k]), f"R_{k*60}deg")

    # 2) Maximal-height rotations (0, 120, 240 deg)
    _assert_proper_motion(rot_mat(ONE, ZERO), "max_height_0")
    _assert_proper_motion(rot_mat(-HALF, R), "max_height_120")
    _assert_proper_motion(rot_mat(-HALF, -R), "max_height_240")

    # Sprague cover geometry (Section 10.1)
    ast = ONE - R
    p_st = Vec(R, -HALF)
    q_st = K_VEC
    P_st = pt_N(ast) + V_VEC
    I_st = X_func(ast, ast)
    W_st = pt_L(ast) + W_VEC
    neg_D_st = (V_VEC.scale(DI.from_int(2)) - U_VEC) / DI.from_int(3)  # (0, 1/sqrt(3))

    # Verify Sprague arc supports and sector ordering
    check_sector([V_VEC, I_st - pt_N(ast), I_st - pt_L(ast), W_VEC], "sprague_arcs")
    must((I_st - pt_N(ast)).dot(J_VEC).pos(), "sprague PI j check failed")
    must((I_st - pt_L(ast)).dot(K_VEC).pos(), "sprague IW k check failed")
    must((p_st.dot(pt_L(ast)) - HALF).abs_hi() < Decimal("1e-70"), "p*.L(a*) != 1/2")
    must(((-q_st).dot(pt_N(ast)) - HALF).abs_hi() < Decimal("1e-70"), "(-k).N(a*) != 1/2")
    must((p_st.dot(Vec(HALF, -ast)) - HALF).abs_hi() < Decimal("1e-70"), "p*.Z*' != 1/2")
    must(((-q_st).dot(Vec(-HALF, -ast)) - HALF).abs_hi() < Decimal("1e-70"), "(-k).H* != 1/2")

    # Exact Sprague area formula (Section 10.1)
    # 2 - 1/r - 0.5 * ([-D*-P*, W*-P*] - [I*-P*, W*-P*] - A(P*, I*, N(a*)) - A(I*, W*, L(a*)))
    # Note: cross-check 2 - 1/r directly against the hexagon minus two cut triangles!
    # Check: alt = 1/(2r) - 1/2 = (1-r)/(2r). Base = 2*sqrt(3)*alt = 4r*alt. Area = 2r*alt^2.
    alt = ONE / (DI.from_int(2) * R) - HALF
    two_cuts = DI.from_int(4) * R * alt.sq()
    cut_hex_area = R - two_cuts
    cut_hex_formula = DI.from_int(2) - ONE / R
    must((cut_hex_area - cut_hex_formula).abs_hi() < Decimal("1e-70"),
         "cut hexagon area identity failed")

    cap1 = arcsin_minus_id_cap(P_st, I_st, pt_N(ast))
    cap2 = arcsin_minus_id_cap(I_st, W_st, pt_L(ast))
    removed_top = HALF * ((neg_D_st - P_st).perp_dot(W_st - P_st)
                          - (I_st - P_st).perp_dot(W_st - P_st)
                          - cap1 - cap2)
    area_sprague = cut_hex_formula - removed_top

    # Exact cross-check of removed_top via direct polygon trace + caps!
    H_st = Vec(-HALF, -ast)
    Zp_st = Vec(HALF, -ast)
    F_hex = Vec(-HALF, ONE / (DI.from_int(4) * R))
    B_hex = Vec(HALF, ONE / (DI.from_int(4) * R))
    D_hex = Vec(ZERO, -ONE / (DI.from_int(2) * R))
    # Verify H* is on F_hex--D_hex? No, H* is on -u edge! So (-u).H* = 1/2, y = -a*.
    # And N(a*) is on -v edge! Verify:
    must(((-V_VEC).dot(pt_N(ast)) - HALF).abs_hi() < Decimal("1e-70"), "N(a*) not on -v edge")
    must(((-W_VEC).dot(pt_L(ast)) - HALF).abs_hi() < Decimal("1e-70"), "L(a*) not on -w edge")
    # Verify P* is on +v edge, W* is on +w edge, B_hex is +u/+v corner, F_hex is -u/+w corner
    spr_poly = [F_hex, H_st, pt_N(ast), D_hex, pt_L(ast), Zp_st, B_hex, P_st, I_st, W_st]
    spr_poly_twice = ZERO
    for i in range(len(spr_poly)):
        spr_poly_twice = spr_poly_twice + spr_poly[i].perp_dot(spr_poly[(i + 1) % len(spr_poly)])
    area_sprague_direct = DI(
        CTX_DOWN.divide((spr_poly_twice + cap1 + cap2).lo, D2),
        CTX_UP.divide((spr_poly_twice + cap1 + cap2).hi, D2),
    )
    # Verify the two independent Sprague area formulas overlap and agree to > 35 decimal digits!
    # (Width is governed by the arcsin(z)-z 20-term series tail bound z^43/(1-z^2) ~ 2.35e-36.)
    must((area_sprague - area_sprague_direct).abs_hi() < Decimal("1e-35"),
         f"Sprague area formula mismatch: {area_sprague} vs {area_sprague_direct}")
    # Also verify overlap of intervals
    must(area_sprague.lo <= area_sprague_direct.hi and area_sprague_direct.lo <= area_sprague.hi,
         "Sprague area intervals disjoint!")

    # Exact rational delta removed by the two cuts (Section 10.1)
    delta_frac = H_S_FRAC * X_S_FRAC
    must(delta_frac == Fraction(11025, 10**18), f"unexpected delta: {delta_frac}")
    delta_di = _frac_to_di(delta_frac)

    # Verify cut endpoints lie strictly on adjoining sides
    must(H_S.pos() and (ast - H_S).pos(), "h_S out of (0, a*)")
    must(X_S.pos() and (HALF + pt_N(ast).x - X_S).pos(), "x_S out of (0, 1/2 + N(a*)_x)")
    # Also verify left cut point lies on (-k).x = 1/2 and right cut point lies on p*.x = 1/2
    left_cut_pt = H_st + Vec(X_S, -DI.from_int(2) * R * X_S)
    right_cut_pt = Zp_st + Vec(-X_S, -DI.from_int(2) * R * X_S)
    must(((-q_st).dot(left_cut_pt) - HALF).abs_hi() < Decimal("1e-70"), "left cut pt not on slant")
    must((p_st.dot(right_cut_pt) - HALF).abs_hi() < Decimal("1e-70"), "right cut pt not on slant")
    # Also verify direct polygon area of Omega_S by replacing H* -> (H*+(0,h_S), left_cut_pt) and Z*' -> (right_cut_pt, Z*'+(0,h_S))
    omS_poly = [
        F_hex,
        H_st + Vec(ZERO, H_S),
        left_cut_pt,
        pt_N(ast),
        D_hex,
        pt_L(ast),
        right_cut_pt,
        Zp_st + Vec(ZERO, H_S),
        B_hex,
        P_st,
        I_st,
        W_st,
    ]
    omS_twice = ZERO
    for i in range(len(omS_poly)):
        omS_twice = omS_twice + omS_poly[i].perp_dot(omS_poly[(i + 1) % len(omS_poly)])
    area_omega_S_direct = DI(
        CTX_DOWN.divide((omS_twice + cap1 + cap2).lo, D2),
        CTX_UP.divide((omS_twice + cap1 + cap2).hi, D2),
    )
    area_omega_S = area_sprague - delta_di
    must((area_omega_S - area_omega_S_direct).abs_hi() < Decimal("1e-35"),
         "Omega_S area formula mismatch vs direct polygon")
    must(area_omega_S.lo <= area_omega_S_direct.hi and area_omega_S_direct.lo <= area_omega_S.hi,
         "Omega_S area intervals disjoint!")

    target_B_bound = DI.from_rat(84413770843518655, 10**17)
    must((target_B_bound - area_omega_S).pos(), f"Target B bound failed: {area_omega_S}")
    must((target_B_bound - area_omega_S_direct).pos(), f"Target B direct bound failed: {area_omega_S_direct}")
    must((area_sprague - target_B_bound).pos(), f"Target B does not strictly beat Sprague: {area_sprague}")
    must((area_sprague_direct - target_B_bound).pos(), "Target B does not strictly beat direct Sprague")

    # Section 10.2 & 10.3: 1024-cell verification of bounds (11) and (12)
    b_D_plus = DI.from_rat(44, 10**5)
    b_z1_rem = DI.from_rat(13360, 10**5)
    b_z2_rem = DI.from_rat(112, 10**3)
    b_b1 = DI.from_rat(-115, 10**3)
    b_b2 = DI.from_rat(-9, 10**3)
    b_T = DI.from_rat(-14, 10**3)

    def P_func(z: DI) -> DI:
        return z.sqrt() - R * z

    for i in range(1024):
        xb = X_S * DI.from_rat(i + 1, 1024)
        yb = H_S * DI.from_rat(1024 - i, 1024)
        Dp = yb + (DI.from_int(2) * xb).sqrt()
        z1 = yb.sqrt() + DI.from_int(2) * xb
        z2 = P_func(Dp)
        b1 = -ast + P_func(z1)
        b2 = -ast + P_func(z2)
        must((b_D_plus - Dp).pos(), f"cell {i}: D+ >= 0.00044")
        must(z1.pos() and (DI.from_rat(1, 4) - z1).pos(), f"cell {i}: z1 out of (0, 1/4)")
        must(z2.pos() and (DI.from_rat(1, 4) - z2).pos(), f"cell {i}: z2 out of (0, 1/4)")
        must((ast - z1 - b_z1_rem).pos(), f"cell {i}: a*-z1 <= 0.13360")
        must((ast - z2 - b_z2_rem).pos(), f"cell {i}: a*-z2 <= 0.112")
        must((b_b1 - b1).pos(), f"cell {i}: b1 >= -0.115")
        must((b_b2 - b2).pos(), f"cell {i}: b2 >= -0.009")
        must((-ast - b1 - b2).pos(), f"cell {i}: g'(0) lower bound <= 0")

        # T* check (Section 10.2)
        Nb1 = pt_N(b1)
        T_st = Nb1.x + (ONE - (HALF - Nb1.y).sq()).sqrt()
        l_T = Vec(T_st, HALF) - Nb1
        must(l_T.x.pos() and l_T.dot(J_VEC).pos(), f"cell {i}: T* direction check failed")
        must((b_T - T_st).pos(), f"cell {i}: T* >= -0.014")

        # (12) check (Section 10.3)
        s_st = -T_st - R * H_S
        t_eps = s_st / DI.from_int(3)
        must(t_eps.pos() and (DI.from_rat(1, 4) - t_eps).pos(), f"cell {i}: s*/3 out of (0, 1/4)")
        ce, se = tan_half_unit(t_eps)
        lhs_12 = (DI.from_rat(3, 2) - Dp * HALF - H_S * HALF) * ce + s_st * se
        must((lhs_12 - DI.from_rat(3, 2)).pos(), f"cell {i}: (12) failed")

    # Section 10.4: 4 * 3 * 2 * 64 = 1536 proper-motion rotation cells
    # Verify omega = 2 arctan(0.18) satisfies cos(3*omega) < 1/2
    c_om, s_om = tan_half_unit(DI.from_rat(18, 100))
    cos_3om = DI.from_int(4) * c_om.sq() * c_om - DI.from_int(3) * c_om
    must((HALF - cos_3om).pos(), f"cos(3*omega) not < 1/2: {cos_3om}")
    must(c_om.pos() and s_om.pos(), "omega not in (0, pi/2)")
    # Verify omega < pi/3 (since cos(omega) > 1/2)
    must((c_om - HALF).pos(), "omega not < pi/3")

    def make_list_B(is_left: bool):
        if is_left:
            bn_lo, bn_hi = -ast, b_b1
            bf_lo, bf_hi = -ast, b_b2
            tB_lo, tB_hi = b_z1_rem, ast
            tF_lo, tF_hi = b_z2_rem, ast
            tA_lo, tA_hi = -ast, b_T
        else:
            bf_lo, bf_hi = -ast, b_b1
            bn_lo, bn_hi = -ast, b_b2
            tF_lo, tF_hi = b_z1_rem, ast
            tB_lo, tB_hi = b_z2_rem, ast
            tA_lo, tA_hi = -b_T, ast
        d_lo, d_hi = -ast, -ast + b_D_plus
        return (
            (pt_N(bn_lo), pt_N(bn_hi)),
            (pt_N(bn_lo) + V_VEC, pt_N(bn_hi) + V_VEC),
            (pt_L(bf_lo), pt_L(bf_hi)),
            (pt_L(bf_lo) + W_VEC, pt_L(bf_hi) + W_VEC),
            (pt_M(d_lo), pt_M(d_hi)),
            (pt_M(d_lo) + U_VEC, pt_M(d_hi) + U_VEC),
            (K_VEC.scale(HALF) + K_VEC.rot90().scale(tB_lo),
             K_VEC.scale(HALF) + K_VEC.rot90().scale(tB_hi)),
            (J_VEC.scale(HALF) - J_VEC.rot90().scale(tF_lo),
             J_VEC.scale(HALF) - J_VEC.rot90().scale(tF_hi)),
            (Vec(tA_lo, HALF), Vec(tA_hi, HALF)),
        )

    list_left = make_list_B(True)
    list_right = make_list_B(False)
    triples_B_w = _build_triple_weights(TRIPLES_B)

    centers = (
        (HALF, R),    # v = e(ell)
        (-ONE, ZERO), # -u = e(3 ell)
        (HALF, -R),   # -w = e(5 ell)
    )
    # Double-check all 3 central angles are odd multiples of ell with det=+1
    for cc, sc in centers:
        _assert_proper_motion(rot_mat(cc, sc), "central_odd_ell")

    passed_cells_B = 0
    for l1 in (list_left, list_right):
        for l2 in (list_left, list_right):
            for cc, sc in centers:
                for sign in (1, -1):
                    for i in range(64):
                        t1 = DI.from_rat(sign * 18 * i, 100 * 64)
                        t2 = DI.from_rat(sign * 18 * (i + 1), 100 * 64)
                        c1, s1 = tan_half_unit(t1)
                        c2, s2 = tan_half_unit(t2)
                        ca = cc * c1 - sc * s1
                        sa = sc * c1 + cc * s1
                        cb = cc * c2 - sc * s2
                        sb = sc * c2 + cc * s2
                        # Verify cell arc strictly < pi
                        must((ca * cb + sa * sb).pos(), "Target B rot cell >= pi/2")
                        _assert_proper_motion(rot_mat(ca, sa), "cell_start")
                        ok = _projection_cell_pass(l1, l2, triples_B_w, (ca, sa), (cb, sb),
                                                   enforce_bstar_pos=True)
                        must(ok, f"Target B projection failed cell {i}")
                        passed_cells_B += 1

    must(passed_cells_B == 1536, "Expected 1536 Target B rotation cells")

    return {
        "area_sprague": area_sprague,
        "area_sprague_direct": area_sprague_direct,
        "area_omega_S": area_omega_S,
        "area_omega_S_direct": area_omega_S_direct,
        "delta_frac": delta_frac,
        "cells_B": passed_cells_B,
        "list_left": list_left,
        "list_right": list_right,
        "triples_B_w": triples_B_w,
    }


# ---------------------------------------------------------------------------
# 6. Negative controls & self-audit (zero floats in AST)
# ---------------------------------------------------------------------------

def expect_rejected(name: str, fn) -> None:
    try:
        fn()
    except (AssertionError, ZeroDivisionError, ValueError):
        return
    raise AssertionError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")


def run_negative_controls(resA, resB) -> list[str]:
    names = []

    # NC1: Reject reflection (det = -1) in Target B proper-motion guard
    expect_rejected("NC1_reflection_in_target_B", lambda: _assert_proper_motion(
        ((HALF, R), (R, -HALF)), "S_reflection"
    ))
    names.append("NC1_reflection_in_target_B")

    # NC2: Reject interval division containing zero
    expect_rejected("NC2_div_by_zero_interval", lambda: ONE / DI(Decimal(-1), Decimal(1)))
    names.append("NC2_div_by_zero_interval")

    # NC3: Reject non-positive B_* in projection test
    # Craft trivial segments where n=(1,0) gives B(P)>10 but B_*(Q)<0
    def nc3():
        seg_P = ((Vec(DI.from_int(10), ZERO), Vec(DI.from_int(10), ZERO)),)
        seg_Q = ((Vec(DI.from_int(-1), ZERO), Vec(DI.from_int(-1), ZERO)),)
        tw = _build_triple_weights((((1, 0), (-1, 1), (0, -1)),))
        # Using r1=r2=(1,0) gives -R_0(n) = (-1,0), (-1,0).(-1,0) = +1, so pick seg_Q = (+1, 0) => B_* = -1
        seg_Q_bad = ((Vec(DI.from_int(1), ZERO), Vec(DI.from_int(1), ZERO)),)
        ok = _projection_cell_pass(seg_P, seg_Q_bad, tw, (ONE, ZERO), (ONE, ZERO),
                                   enforce_bstar_pos=True)
        must(ok, "rejected due to B_* <= 0")
    expect_rejected("NC3_nonpositive_Bstar", nc3)
    names.append("NC3_nonpositive_Bstar")

    # NC4: Reject Target A bound too tight (below true lower endpoint)
    def nc4():
        fake = DI.from_rat(8440809854370, 10**13)
        must((fake - resA["area_A"]).pos(), "too tight")
    expect_rejected("NC4_target_A_bound_too_tight", nc4)
    names.append("NC4_target_A_bound_too_tight")

    # NC5: Reject Target B bound too tight (below true lower endpoint)
    def nc5():
        fake = DI.from_rat(84413770843518654, 10**17)
        must((fake - resB["area_omega_S"]).pos(), "too tight")
    expect_rejected("NC5_target_B_bound_too_tight", nc5)
    names.append("NC5_target_B_bound_too_tight")

    # NC6: Reject corrupted Upper pair LP-dual certificate (perturbing multiplier)
    def nc6():
        bad_rows = (
            (0, 1, 7794637544602163, 6264473285782157, 2726492331779884),
            (0, 2, 9975612103359400, 697970746743339, 14844903995528508),
            (3, 2, 8588523233443645, -5122232781570818, 2022810982814174 + 10**14),
        )
        _, rem = resA["eval_upper_pair"](bad_rows, UPPER_EXTRA_1, UPPER_EXTRA_2, T_U_PARAM)
        must((rem + DI.from_rat(1, 10**13)).neg(), "bad upper cert")
    expect_rejected("NC6_corrupted_upper_dual", nc6)
    names.append("NC6_corrupted_upper_dual")

    # NC7: Reject Lower pair LP-dual using wrong angle t_U instead of t_L
    def nc7():
        b_bad = resA["eval_lower_pair"](LOWER_ROWS, LOWER_EXTRA_1, LOWER_EXTRA_2, T_U_PARAM)
        must((b_bad + DI.from_rat(1, 10**12)).neg(), "wrong lower angle")
    expect_rejected("NC7_lower_dual_wrong_angle", nc7)
    names.append("NC7_lower_dual_wrong_angle")

    # NC8: Reject truncated rotation span in Target B (0.15 < tan(pi/12) fails cos(3*omega) < 1/2)
    def nc8():
        c_om, _ = tan_half_unit(DI.from_rat(15, 100))
        cos_3om = DI.from_int(4) * c_om.sq() * c_om - DI.from_int(3) * c_om
        must((HALF - cos_3om).pos(), "omega too small")
    expect_rejected("NC8_truncated_target_B_omega", nc8)
    names.append("NC8_truncated_target_B_omega")

    # NC9: Reject Target A bound comparison against Sprague without cut (Sprague > Target B)
    def nc9():
        target_B_bound = DI.from_rat(84413770843518655, 10**17)
        must((target_B_bound - resB["area_sprague"]).pos(), "Sprague itself should NOT beat bound")
    expect_rejected("NC9_sprague_baseline_not_below_bound", nc9)
    names.append("NC9_sprague_baseline_not_below_bound")

    return names


def audit_zero_floats() -> None:
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"forbidden numeric literal found at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Name) and node.id == ("fl" + "oat"):
            raise AssertionError(f"forbidden builtin reference at line {node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr in ("sin", "cos", "tan", "atan", "atan2", "sqrt", "pi"):
            if isinstance(node.value, ast.Name) and node.value.id == "math":
                raise AssertionError(f"math.{node.attr} forbidden at line {node.lineno}")


def main() -> int:
    t0 = time.monotonic_ns()
    audit_zero_floats()

    # Sanity self-check on Decimal outward rounding
    must((ONE / DI.from_int(3)).lo < (ONE / DI.from_int(3)).hi, "1/3 not bracketed")
    must(_exact_mul(DI.from_int(2).sqrt().lo, DI.from_int(2).sqrt().lo) <= D2, "sqrt2 lo invalid")
    must(_exact_mul(DI.from_int(2).sqrt().hi, DI.from_int(2).sqrt().hi) >= D2, "sqrt2 hi invalid")

    resA = build_target_A()
    resB = build_target_B()
    ncs = run_negative_controls(resA, resB)

    dt_ns = time.monotonic_ns() - t0
    dt_ms = dt_ns // 1_000_000

    a_lo, a_hi = resA["area_A"].to_scaled_bounds(SCALE_REF)
    sp_lo, sp_hi = resB["area_sprague"].to_scaled_bounds(SCALE_REF)
    spd_lo, spd_hi = resB["area_sprague_direct"].to_scaled_bounds(SCALE_REF)
    os_lo, os_hi = resB["area_omega_S"].to_scaled_bounds(SCALE_REF)
    osd_lo, osd_hi = resB["area_omega_S_direct"].to_scaled_bounds(SCALE_REF)

    # Disjointness cross-checks with printed reference intervals in STEP2_CODEX_LEBESGUE_UPPER.md
    print("BLIND_REFEREE_VERIFICATION: PASS")
    print(f"WALL_TIME_MS: {dt_ms}")
    print(f"TARGET_A_CELLS: {resA['cells_A']}")
    print(f"TARGET_A_AREA_LO_1E48: {a_lo}")
    print(f"TARGET_A_AREA_HI_1E48: {a_hi}")
    print(f"TARGET_A_UPPER_C1_HI: {resA['c1_up'].hi}")
    print(f"TARGET_A_UPPER_REM_HI: {resA['rem_up'].hi}")
    print(f"TARGET_A_LOWER_BOUND_HI: {resA['bound_lo'].hi}")
    print(f"TARGET_B_CELLS: {resB['cells_B']}")
    print(f"SPRAGUE_AREA_LO_1E48: {sp_lo}")
    print(f"SPRAGUE_AREA_HI_1E48: {sp_hi}")
    print(f"SPRAGUE_DIRECT_LO_1E48: {spd_lo}")
    print(f"SPRAGUE_DIRECT_HI_1E48: {spd_hi}")
    print(f"OMEGA_S_AREA_LO_1E48: {os_lo}")
    print(f"OMEGA_S_AREA_HI_1E48: {os_hi}")
    print(f"OMEGA_S_DIRECT_LO_1E48: {osd_lo}")
    print(f"OMEGA_S_DIRECT_HI_1E48: {osd_hi}")
    print(f"EXACT_DELTA_FRAC: {resB['delta_frac']}")
    print(f"NEGATIVE_CONTROLS_PASSED: {len(ncs)} ({','.join(ncs)})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
