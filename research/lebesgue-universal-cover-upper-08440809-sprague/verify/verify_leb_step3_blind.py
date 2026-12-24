#!/usr/bin/env python3
"""
Clean-room, zero-float, zero-shared-code blind referee verifier for
Moonshot 34 Step 3 (Lebesgue Universal Covering Problem upper bounds):
  - Proper motions SE(2) (zero reflections): a_S < 844137708434651418369097 / 10^24
  - Full isometries E(2):                    a_E < 844080985437035556235718 / 10^24

Standard library only (ast, hashlib, lzma, os, sys, tempfile, time).
Zero floats, zero math/numpy/scipy/decimal/fractions, zero ast.Div ('/') nodes.
Dyadic interval arithmetic at precision P = 320 bits (S = 2^320, ~96.3 decimal digits).
Independent Machin + Stormer pi, Taylor sin/cos with Lagrange tail bounds,
monotonicity-certified asin/atan, and pure-integer Newton isqrt with exact postcheck.
"""

import ast
import hashlib
import lzma
import os
import sys
import tempfile
import time


class RefutationError(Exception):
    """Raised when any certificate check or invariant fails."""


# ---------------------------------------------------------------------------
# 0. Self-audit: guarantee zero floats, zero '/', zero banned imports
# ---------------------------------------------------------------------------

BANNED_MODULES = frozenset({
    "math", "cmath", "numpy", "scipy", "decimal", "fractions",
    "mpmath", "sympy", "verify", "codex_step3",
})


def self_audit_source(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=filepath)
    div_nodes = 0
    float_nodes = 0
    banned_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Div):
            div_nodes += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_nodes += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_nodes += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_MODULES:
                    banned_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in BANNED_MODULES:
                    banned_imports.append(node.module)
    if div_nodes != 0 or float_nodes != 0 or banned_imports:
        raise RefutationError(
            f"Self-audit failed: div={div_nodes}, float={float_nodes}, banned={banned_imports}"
        )
    digest = hashlib.sha256(src.encode("utf-8")).hexdigest()
    return digest


# ---------------------------------------------------------------------------
# 1. Pure-integer Newton square root & dyadic interval arithmetic (S = 2^320)
# ---------------------------------------------------------------------------

P_BITS = 320
SCALE = 1 << P_BITS
SCALE_SQ = 1 << (2 * P_BITS)


def must(cond, msg=""):
    if not cond:
        raise RefutationError(msg)


def int_gcd(a, b):
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def int_sqrt(n):
    """Exact floor(sqrt(n)) using pure-integer Newton iteration + postcondition."""
    must(isinstance(n, int) and n >= 0, f"int_sqrt invalid input: {n}")
    if n == 0:
        return 0
    r = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        nr = (r + n // r) >> 1
        if nr >= r:
            break
        r = nr
    must(r * r <= n < (r + 1) * (r + 1), "int_sqrt postcondition failed")
    return r


def ceil_div(num, den):
    must(den > 0, "ceil_div requires positive denominator")
    return -((-num) // den)


def ceil_shift(val, bits):
    return -((-val) >> bits)


class Iv:
    """Closed dyadic interval [lo / 2^P_BITS, hi / 2^P_BITS] with exact outward rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        must(isinstance(lo, int) and isinstance(hi, int) and lo <= hi,
             f"Invalid Iv({lo}, {hi})")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n):
        must(isinstance(n, int), "from_int expects int")
        v = n << P_BITS
        return Iv(v, v)

    @staticmethod
    def from_rat(n, d):
        must(isinstance(n, int) and isinstance(d, int) and d != 0, "from_rat invalid")
        if d < 0:
            n, d = -n, -d
        num = n << P_BITS
        return Iv(num // d, ceil_div(num, d))

    @staticmethod
    def ensure(x):
        if isinstance(x, Iv):
            return x
        must(isinstance(x, int), f"Expected Iv or int, got {type(x)}")
        return Iv.from_int(x)

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __add__(self, other):
        o = Iv.ensure(other)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        o = Iv.ensure(other)
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other):
        o = Iv.ensure(other)
        return Iv(o.lo - self.hi, o.hi - self.lo)

    def __mul__(self, other):
        if isinstance(other, int):
            if other >= 0:
                return Iv(self.lo * other, self.hi * other)
            return Iv(self.hi * other, self.lo * other)
        must(isinstance(other, Iv), f"Iv mul unsupported type {type(other)}")
        p1 = self.lo * other.lo
        p2 = self.lo * other.hi
        p3 = self.hi * other.lo
        p4 = self.hi * other.hi
        lo_p = p1
        if p2 < lo_p:
            lo_p = p2
        if p3 < lo_p:
            lo_p = p3
        if p4 < lo_p:
            lo_p = p4
        hi_p = p1
        if p2 > hi_p:
            hi_p = p2
        if p3 > hi_p:
            hi_p = p3
        if p4 > hi_p:
            hi_p = p4
        return Iv(lo_p >> P_BITS, ceil_shift(hi_p, P_BITS))

    def __rmul__(self, other):
        return self.__mul__(other)

    def sq(self):
        a, b = self.lo, self.hi
        if a <= 0 <= b:
            m = -a if -a > b else b
            return Iv(0, ceil_shift(m * m, P_BITS))
        if a > 0:
            return Iv((a * a) >> P_BITS, ceil_shift(b * b, P_BITS))
        # b < 0
        return Iv((b * b) >> P_BITS, ceil_shift(a * a, P_BITS))

    def div_int(self, d):
        must(isinstance(d, int) and d != 0, "div_int requires nonzero int")
        if d < 0:
            return (-self).div_int(-d)
        return Iv(self.lo // d, ceil_div(self.hi, d))

    def inv(self):
        if self.lo > 0:
            return Iv(SCALE_SQ // self.hi, ceil_div(SCALE_SQ, self.lo))
        if self.hi < 0:
            return -((-self).inv())
        raise RefutationError(f"Division by interval containing zero: [{self.lo}, {self.hi}]")

    def div(self, other):
        if isinstance(other, int):
            return self.div_int(other)
        return self * Iv.ensure(other).inv()

    def sqrt(self):
        must(self.lo > 0, f"sqrt requires strictly positive interval, got lo={self.lo}")
        lo_r = int_sqrt(self.lo << P_BITS)
        hi_scaled = self.hi << P_BITS
        hi_r = int_sqrt(hi_scaled)
        if hi_r * hi_r < hi_scaled:
            hi_r += 1
        return Iv(lo_r, hi_r)

    def abs_hi(self):
        return -self.lo if -self.lo > self.hi else self.hi

    def hull(self, other):
        o = Iv.ensure(other)
        return Iv(self.lo if self.lo < o.lo else o.lo,
                  self.hi if self.hi > o.hi else o.hi)

    def intersect(self, other):
        o = Iv.ensure(other)
        lo = self.lo if self.lo > o.lo else o.lo
        hi = self.hi if self.hi < o.hi else o.hi
        must(lo <= hi, "Intervals are disjoint")
        return Iv(lo, hi)

    def contains_zero(self):
        return self.lo <= 0 <= self.hi


def fmt_dec_scaled(val, digits=30):
    """Format val / 2^P_BITS as exact decimal string truncated toward 0 (pure int)."""
    neg = val < 0
    aval = -val if neg else val
    ten = 10 ** digits
    scaled = (aval * ten) >> P_BITS
    whole, frac = divmod(scaled, ten)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def fmt_sci_iv_val(val, sig=6):
    """Format positive dyadic integer val / 2^P_BITS in pure-integer scientific notation."""
    if val == 0:
        return "0"
    neg = val < 0
    aval = -val if neg else val
    # Find exponent e such that 10^e <= aval / 2^P_BITS < 10^(e+1)
    # Approximate e from bit_length
    diff_bits = aval.bit_length() - P_BITS
    # log10(2) ~ 30103 / 100000
    exp = (diff_bits * 30103) // 100000 - 2
    while True:
        if exp >= 0:
            lhs = aval
            rhs = (10 ** (exp + 1)) << P_BITS
        else:
            lhs = aval * (10 ** (-exp - 1))
            rhs = SCALE
        if lhs < rhs:
            break
        exp += 1
    while True:
        if exp >= 0:
            lhs = aval
            rhs = (10 ** exp) << P_BITS
        else:
            lhs = aval * (10 ** (-exp))
            rhs = SCALE
        if lhs >= rhs:
            break
        exp -= 1
    # Now 10^exp <= aval/2^P < 10^(exp+1)
    shift_exp = sig - 1 - exp
    if shift_exp >= 0:
        mant = (aval * (10 ** shift_exp)) >> P_BITS
    else:
        mant = aval // ((10 ** (-shift_exp)) << P_BITS)
    s = str(mant)
    if len(s) > sig:
        s = s[:sig]
        exp += 1
    sign = "-" if neg else ""
    if len(s) == 1:
        return f"{sign}{s}e{exp:+d}"
    return f"{sign}{s[0]}.{s[1:]}e{exp:+d}"


def fmt_iv_bounds_dec(iv, digits=30):
    """Format rigorous decimal enclosure [lo_dec, hi_dec] at `digits` fractional digits."""
    ten = 10 ** digits
    lo_d = (iv.lo * ten) >> P_BITS
    hi_d = ceil_shift(iv.hi * ten, P_BITS)

    def _f(v):
        neg = v < 0
        av = -v if neg else v
        w, f = divmod(av, ten)
        return f"{'-' if neg else ''}{w}.{f:0{digits}d}"

    return f"[{_f(lo_d)}, {_f(hi_d)}]"


# ---------------------------------------------------------------------------
# 2. Margin tracker
# ---------------------------------------------------------------------------

class MarginTracker:
    def __init__(self):
        self.categories = {}
        self.counts = {}

    def require_pos(self, val, category, label=""):
        v = Iv.ensure(val)
        if v.lo <= 0:
            raise RefutationError(
                f"Strict positivity failed [{category}:{label}]: lo={v.lo}, hi={v.hi}"
            )
        self.counts[category] = self.counts.get(category, 0) + 1
        prev = self.categories.get(category)
        if prev is None or v.lo < prev[0]:
            self.categories[category] = (v.lo, label)

    def record_margin(self, margin_lo, category, label=""):
        must(margin_lo > 0, f"Margin not strictly positive [{category}:{label}]: {margin_lo}")
        self.counts[category] = self.counts.get(category, 0) + 1
        prev = self.categories.get(category)
        if prev is None or margin_lo < prev[0]:
            self.categories[category] = (margin_lo, label)

    def global_min(self):
        best = None
        for cat, (m, lbl) in self.categories.items():
            if best is None or m < best[0]:
                best = (m, cat, lbl)
        return best


# ---------------------------------------------------------------------------
# 3. Independent pi (Machin + Stormer), Taylor sin/cos, certified asin/atan
# ---------------------------------------------------------------------------

def atan_inv_int(q):
    """Rigorous enclosure of arctan(1/q) for integer q >= 2 via alternating series."""
    must(isinstance(q, int) and q >= 2, "atan_inv_int expects int q >= 2")
    q2 = q * q
    # Choose even number of terms 2m so first omitted term (k = 2m) is positive and < 2^-(P+20)
    limit = 1 << (P_BITS + 20)
    pow_q = q
    total = Iv.from_int(0)
    k = 0
    while True:
        term_even = Iv.from_rat(1, (2 * k + 1) * pow_q)
        pow_q *= q2
        term_odd = Iv.from_rat(1, (2 * k + 3) * pow_q)
        pow_q *= q2
        total = total + term_even - term_odd
        k += 2
        next_den = (2 * k + 1) * pow_q
        if next_den > limit:
            tail_hi = Iv.from_rat(1, next_den).hi
            return Iv(total.lo, total.hi + tail_hi)


def compute_independent_pi():
    # Machin: pi/4 = 4*atan(1/5) - atan(1/239)
    pi_machin = (atan_inv_int(5) * 4 - atan_inv_int(239)) * 4
    # Stormer (1896): pi/4 = 44*atan(1/57) + 7*atan(1/239) - 12*atan(1/682) + 24*atan(1/12943)
    pi_stormer = (
        atan_inv_int(57) * 44
        + atan_inv_int(239) * 7
        - atan_inv_int(682) * 12
        + atan_inv_int(12943) * 24
    ) * 4
    pi_both = pi_machin.intersect(pi_stormer)
    # Cross-check against 50 known decimal digits of pi
    known_lo = Iv.from_rat(314159265358979323846264338327950288419716939937510, 10 ** 50)
    known_hi = Iv.from_rat(314159265358979323846264338327950288419716939937511, 10 ** 50)
    must(pi_both.lo >= known_lo.lo and pi_both.hi <= known_hi.hi, "pi cross-check failed")
    must(pi_both.hi - pi_both.lo < (1 << 16), "pi interval too wide")
    return pi_both


PI = compute_independent_pi()
PI_HALF = PI.div_int(2)
PI_THIRD = PI.div_int(3)
PI_SIXTH = PI.div_int(6)
PI_FOURTH = PI.div_int(4)
TWO_PI = PI * 2


def _build_factorials(n):
    f = [1] * (n + 1)
    for i in range(1, n + 1):
        f[i] = f[i - 1] * i
    return f


TAYLOR_M = 46  # 2*46 = 92; 2^92 / 92! < 2^(-379) << 2^(-320)
FACT = _build_factorials(2 * TAYLOR_M + 2)


def sin_cos_point(v_int):
    """Rigorous enclosure of (sin(x), cos(x)) for exact dyadic x = v_int / 2^P_BITS, |x| <= 2."""
    x = Iv(v_int, v_int)
    must(x.abs_hi() <= (2 << P_BITS), "sin_cos_point expects |x| <= 2")
    x2 = x.sq()
    # Evaluate Taylor sums for sin and cos
    s_sum = Iv.from_int(0)
    c_sum = Iv.from_int(0)
    x_pow_even = Iv.from_int(1)
    for k in range(TAYLOR_M):
        term_c = x_pow_even.div_int(FACT[2 * k])
        term_s = (x_pow_even * x).div_int(FACT[2 * k + 1])
        if k & 1:
            c_sum = c_sum - term_c
            s_sum = s_sum - term_s
        else:
            c_sum = c_sum + term_c
            s_sum = s_sum + term_s
        x_pow_even = x_pow_even * x2
    # Rigorous Lagrange remainders: |R_cos| <= |x|^(2M)/(2M)!, |R_sin| <= |x|^(2M+1)/(2M+1)!
    rem_c = x_pow_even.div_int(FACT[2 * TAYLOR_M]).abs_hi()
    rem_s = (x_pow_even * x).div_int(FACT[2 * TAYLOR_M + 1]).abs_hi()
    s_iv = Iv(s_sum.lo - rem_s, s_sum.hi + rem_s)
    c_iv = Iv(c_sum.lo - rem_c, c_sum.hi + rem_c)
    # Sanity invariant: sin^2 + cos^2 must contain 1
    one_chk = s_iv.sq() + c_iv.sq()
    must(one_chk.lo <= SCALE <= one_chk.hi, "sin^2+cos^2 failed to enclose 1")
    return s_iv, c_iv


def sin_iv(x):
    """Rigorous sin(x) for x subset [-pi/2, pi/2] using monotonicity."""
    must(x.lo >= -PI_HALF.lo and x.hi <= PI_HALF.hi, "sin_iv range check")
    s_lo, _ = sin_cos_point(x.lo)
    s_hi, _ = sin_cos_point(x.hi)
    return Iv(s_lo.lo, s_hi.hi)


def cos_iv(x):
    """Rigorous cos(x) for x subset [0, pi/2] using monotonicity (decreasing)."""
    must(x.lo >= 0 and x.hi <= PI_HALF.hi, "cos_iv range check")
    _, c_lo = sin_cos_point(x.lo)
    _, c_hi = sin_cos_point(x.hi)
    return Iv(c_hi.lo, c_lo.hi)


def _newton_asin_target(target_int):
    """Untrusted Newton oracle for arcsin(target_int / 2^P_BITS), target in (0, 1)."""
    # Initial guess: target
    g = target_int
    if g > PI_HALF.lo - (1 << (P_BITS - 4)):
        g = PI_HALF.lo - (1 << (P_BITS - 4))
    for _ in range(14):
        s_iv, c_iv = sin_cos_point(g)
        s_mid = (s_iv.lo + s_iv.hi) >> 1
        c_mid = (c_iv.lo + c_iv.hi) >> 1
        if c_mid <= 0:
            break
        diff = s_mid - target_int
        step = (diff << P_BITS) // c_mid
        g -= step
        if -4 <= step <= 4:
            break
    return g


def asin_iv(z):
    """
    Rigorous enclosure of arcsin(z) for z subset (0, 1), certified strictly via
    Taylor sin monotonicity on [0, pi/2]. Zero reliance on binomial arcsin series.
    """
    must(z.lo > 0 and z.hi < SCALE, f"asin_iv domain error: [{z.lo}, {z.hi}]")
    g_lo = _newton_asin_target(z.lo)
    g_hi = _newton_asin_target(z.hi)
    # Push outward until certified by sin_cos_point
    pad = 1 << 10
    t_lo = g_lo - pad
    for _ in range(30):
        if t_lo <= 0:
            raise RefutationError("asin_iv failed to certify lower bound > 0")
        s_l, _ = sin_cos_point(t_lo)
        if s_l.hi <= z.lo:
            break
        pad <<= 2
        t_lo = g_lo - pad
    else:
        raise RefutationError("asin_iv lower certification did not converge")

    pad = 1 << 10
    t_hi = g_hi + pad
    for _ in range(30):
        if t_hi >= PI_HALF.lo:
            raise RefutationError("asin_iv failed to certify upper bound < pi/2")
        s_h, _ = sin_cos_point(t_hi)
        if s_h.lo >= z.hi:
            break
        pad <<= 2
        t_hi = g_hi + pad
    else:
        raise RefutationError("asin_iv upper certification did not converge")

    must(0 < t_lo <= t_hi < PI_HALF.lo, "asin_iv ordering failed")
    return Iv(t_lo, t_hi)


def _newton_atan_target(target_int):
    """Untrusted Newton oracle for arctan(target_int / 2^P_BITS), target in [0, 1]."""
    g = (target_int * 4) // 5 if target_int > (SCALE >> 1) else target_int
    for _ in range(14):
        s_iv, c_iv = sin_cos_point(g)
        s_mid = (s_iv.lo + s_iv.hi) >> 1
        c_mid = (c_iv.lo + c_iv.hi) >> 1
        # f(g) = sin(g) - target * cos(g), f'(g) = cos(g) + target * sin(g)
        f_val = s_mid - ((target_int * c_mid) >> P_BITS)
        fp_val = c_mid + ((target_int * s_mid) >> P_BITS)
        step = (f_val << P_BITS) // fp_val
        g -= step
        if -4 <= step <= 4:
            break
    return g


def atan_iv_pos(t):
    """
    Rigorous enclosure of arctan(t) for t subset (0, 1], certified strictly via
    monotonicity of tan(x) = sin(x)/cos(x) on (0, pi/4].
    """
    must(t.lo > 0 and t.hi <= SCALE, f"atan_iv_pos domain error: [{t.lo}, {t.hi}]")
    g_lo = _newton_atan_target(t.lo)
    g_hi = _newton_atan_target(t.hi)

    pad = 1 << 10
    t_lo = g_lo - pad
    for _ in range(30):
        must(t_lo > 0, "atan_iv_pos lower bound <= 0")
        s_l, c_l = sin_cos_point(t_lo)
        tan_l = s_l.div(c_l)
        if tan_l.hi <= t.lo:
            break
        pad <<= 2
        t_lo = g_lo - pad
    else:
        raise RefutationError("atan_iv_pos lower certification failed")

    pad = 1 << 10
    t_hi = g_hi + pad
    for _ in range(30):
        must(t_hi < PI_HALF.lo, "atan_iv_pos upper bound >= pi/2")
        s_h, c_h = sin_cos_point(t_hi)
        tan_h = s_h.div(c_h)
        if tan_h.lo >= t.hi:
            break
        pad <<= 2
        t_hi = g_hi + pad
    else:
        raise RefutationError("atan_iv_pos upper certification failed")

    must(0 < t_lo <= t_hi < PI_HALF.lo, "atan_iv_pos ordering failed")
    return Iv(t_lo, t_hi)


# ---------------------------------------------------------------------------
# 4. 2D Vector arithmetic and explicit SE(2) (det = +1) enforcement
# ---------------------------------------------------------------------------

class Vec2:
    __slots__ = ("x", "y")

    def __init__(self, x, y):
        self.x = Iv.ensure(x)
        self.y = Iv.ensure(y)

    def __neg__(self):
        return Vec2(-self.x, -self.y)

    def __add__(self, o):
        return Vec2(self.x + o.x, self.y + o.y)

    def __sub__(self, o):
        return Vec2(self.x - o.x, self.y - o.y)

    def scale(self, s):
        return Vec2(self.x * s, self.y * s)

    def div_int(self, d):
        return Vec2(self.x.div_int(d), self.y.div_int(d))

    def dot(self, o):
        return self.x * o.x + self.y * o.y

    def cross(self, o):
        return self.x * o.y - self.y * o.x

    def perp(self):
        return Vec2(-self.y, self.x)

    def norm2(self):
        return self.x.sq() + self.y.sq()

    def norm(self):
        return self.norm2().sqrt()


class Linear2:
    """Explicit 2x2 matrix [[m00, m01], [m10, m11]] with rigorous determinant check."""
    __slots__ = ("m00", "m01", "m10", "m11")

    def __init__(self, m00, m01, m10, m11):
        self.m00 = Iv.ensure(m00)
        self.m01 = Iv.ensure(m01)
        self.m10 = Iv.ensure(m10)
        self.m11 = Iv.ensure(m11)

    def det(self):
        return self.m00 * self.m11 - self.m01 * self.m10

    def apply(self, v):
        return Vec2(self.m00 * v.x + self.m01 * v.y,
                    self.m10 * v.x + self.m11 * v.y)

    def compose(self, other):
        return Linear2(
            self.m00 * other.m00 + self.m01 * other.m10,
            self.m00 * other.m01 + self.m01 * other.m11,
            self.m10 * other.m00 + self.m11 * other.m10,
            self.m10 * other.m01 + self.m11 * other.m11,
        )

    def transpose(self):
        return Linear2(self.m00, self.m10, self.m01, self.m11)

    def assert_se2(self, tol_bits=250):
        """
        Strictly certify that this 2x2 matrix is a proper rotation in SO(2) (det = +1):
        1) M^T M = I within 2^-tol_bits
        2) det(M) encloses +1 and det(M).lo > 1 - 2^-tol_bits (strictly rejects det = -1!).
        """
        tol = 1 << (P_BITS - tol_bits)
        d = self.det()
        must(d.lo <= SCALE <= d.hi, f"SO(2) det does not enclose +1: [{d.lo}, {d.hi}]")
        must(d.lo > SCALE - tol and d.hi < SCALE + tol, f"SO(2) det tolerance failed")
        # Check orthogonality M^T M = I
        prod = self.transpose().compose(self)
        must(prod.m00.lo <= SCALE <= prod.m00.hi and prod.m00.hi - prod.m00.lo < tol, "SO(2) col0 norm")
        must(prod.m11.lo <= SCALE <= prod.m11.hi and prod.m11.hi - prod.m11.lo < tol, "SO(2) col1 norm")
        must(prod.m01.contains_zero() and prod.m01.abs_hi() < tol, "SO(2) orthogonality")
        must(prod.m10.contains_zero() and prod.m10.abs_hi() < tol, "SO(2) orthogonality")
        return self

    def assert_reflection(self, tol_bits=250):
        """Certify det = -1 (used in full E(2) proof and negative control)."""
        tol = 1 << (P_BITS - tol_bits)
        d = self.det()
        must(d.lo <= -SCALE <= d.hi and d.hi < -SCALE + tol, "Expected det = -1 reflection")
        return self


def rot_from_unit(c, s):
    """Build explicit SO(2) matrix [[c, -s], [s, c]] and assert det = +1."""
    m = Linear2(c, -s, s, c)
    return m.assert_se2()


def rot_from_half_tan(t):
    """Build explicit SO(2) rotation by 2*arctan(t) and assert det = +1."""
    t_iv = Iv.ensure(t)
    t2 = t_iv.sq()
    inv_d = (Iv.from_int(1) + t2).inv()
    c = (Iv.from_int(1) - t2) * inv_d
    s = (t_iv * 2) * inv_d
    return rot_from_unit(c, s)


def rot_from_angle_iv(theta):
    """Build explicit SO(2) rotation using independent Taylor sin/cos (|theta| <= 2)."""
    must(theta.abs_hi() <= (2 << P_BITS), "rot_from_angle_iv domain")
    s_l, c_l = sin_cos_point(theta.lo)
    s_h, c_h = sin_cos_point(theta.hi)
    # Note: for narrow intervals, hull encloses all intermediate values when monotonic;
    # we widen by |theta.hi - theta.lo| (Lipschitz 1 for sin and cos) for unconditional soundness!
    w = theta.hi - theta.lo
    s_iv = Iv(min(s_l.lo, s_h.lo) - w, max(s_l.hi, s_h.hi) + w)
    c_iv = Iv(min(c_l.lo, c_h.lo) - w, max(c_l.hi, c_h.hi) + w)
    return rot_from_unit(c_iv, s_iv)


def reflect_axis(axis_unit):
    """Build reflection D_l(x) = 2(l.x)l - x (det = -1)."""
    lx, ly = axis_unit.x, axis_unit.y
    m = Linear2(
        lx.sq() * 2 - Iv.from_int(1),
        (lx * ly) * 2,
        (lx * ly) * 2,
        ly.sq() * 2 - Iv.from_int(1),
    )
    return m.assert_reflection()


# ---------------------------------------------------------------------------
# 5. Core Hexagonal Frame & Geometric Primitives
# ---------------------------------------------------------------------------

HALF = Iv.from_rat(1, 2)
ONE = Iv.from_int(1)
ZERO = Iv.from_int(0)
SQRT3 = Iv.from_int(3).sqrt()
R_HEX = SQRT3.div_int(2)  # sqrt(3)/2
AST = ONE - R_HEX         # 1 - sqrt(3)/2

U_VEC = Vec2(ONE, ZERO)
V_VEC = Vec2(HALF, R_HEX)
W_VEC = Vec2(-HALF, R_HEX)
J_VEC = V_VEC.perp()       # (-r, 1/2) = f = corner F
K_VEC = -W_VEC.perp()      # (r, 1/2) = corner B
F_DIR = J_VEC
E_DIR = -K_VEC             # (-r, -1/2) = corner E
P_STAR = Vec2(R_HEX, -HALF)  # (r, -1/2) = corner C
D_STAR = (U_VEC - V_VEC.scale(2)).div_int(3)  # (0, -1/sqrt(3)) = corner D

S_REFL = reflect_axis(V_VEC)
DW_REFL = reflect_axis(W_VEC)


def contact_N(b):
    return (-V_VEC).scale(HALF) + J_VEC.scale(b)


def contact_L(c):
    return (-W_VEC).scale(HALF) + K_VEC.scale(c)


def contact_M(d):
    return Vec2(-HALF, d)


def D_func(c):
    c_iv = Iv.ensure(c)
    arg = Iv.from_rat(3, 4) + R_HEX * c_iv
    return (c_iv - R_HEX) * HALF + (ONE - arg.sq()).sqrt()


def left_circle_meet(x, y):
    h = y - x
    rad = h.norm2().inv() - Iv.from_rat(1, 4)
    return (x + y).scale(HALF) + h.perp().scale(rad.sqrt())


def X_meet(b, c):
    return left_circle_meet(contact_N(b), contact_L(c))


def beta_fn(z):
    return J_VEC.dot(z) - (ONE - (V_VEC.dot(z) + HALF).sq()).sqrt()


def chi_fn(z):
    return K_VEC.dot(z) - (ONE - (W_VEC.dot(z) + HALF).sq()).sqrt()


def cap_twice_area(pt1, pt2, center, tracker, cat, label):
    """
    Twice the area of the circular segment between chord pt1->pt2 and short CCW unit arc
    centered at `center`: A = theta - sin(theta), certified independently via asin_iv.
    Also verifies |pt1 - center| = 1 and |pt2 - center| = 1.
    """
    d1 = pt1 - center
    d2 = pt2 - center
    tol = 1 << (P_BITS - 250)
    n1 = d1.norm2()
    n2 = d2.norm2()
    must(n1.lo <= SCALE <= n1.hi and n1.hi - n1.lo < tol, f"Radius 1 check failed: {label}")
    must(n2.lo <= SCALE <= n2.hi and n2.hi - n2.lo < tol, f"Radius 2 check failed: {label}")
    cos_t = d1.dot(d2)
    sin_t = d1.cross(d2)
    tracker.require_pos(cos_t, cat, f"{label}_cos")
    tracker.require_pos(sin_t, cat, f"{label}_sin")
    tracker.require_pos(ONE - sin_t, cat, f"{label}_1msin")
    theta = asin_iv(sin_t)
    # Independent cross-check: cos(theta) must intersect cos_t!
    c_chk = cos_iv(theta)
    c_chk.intersect(cos_t)
    return theta - sin_t


def check_sector(normals, tracker, cat, label):
    """Verify normals lie in a <180 deg CCW sector with strictly increasing angles."""
    first, last = normals[0], normals[-1]
    for idx in range(1, len(normals) - 1):
        tracker.require_pos(first.cross(normals[idx]), cat, f"{label}_from_first_{idx}")
        tracker.require_pos(normals[idx].cross(last), cat, f"{label}_to_last_{idx}")
    for idx in range(len(normals) - 1):
        tracker.require_pos(normals[idx].cross(normals[idx + 1]), cat, f"{label}_step_{idx}")


# ---------------------------------------------------------------------------
# 6. Translation-Independent Projection Test (Section 7)
# ---------------------------------------------------------------------------

def build_projector(list_P, list_Q, raw_triples, tracker, cat_prefix):
    """
    Build a cell verifier for Section 7.
    Verifies integer positive weights m_i > 0 and exact integer sum(m_i n_i) = 0.
    Each cell accepts explicit SE(2) matrices (rot_left, rot_right), verifying det = +1
    and angular width < pi/2 (cos(dtheta) > 0).
    """
    compiled = []
    fixed_scores = {}
    for t_idx, triple in enumerate(raw_triples):
        must(len(triple) == 3, f"Triple {t_idx} must have 3 vectors")
        (x0, y0), (x1, y1), (x2, y2) = triple
        w0 = x1 * y2 - x2 * y1
        w1 = x2 * y0 - x0 * y2
        w2 = x0 * y1 - x1 * y0
        if w0 < 0 and w1 < 0 and w2 < 0:
            w0, w1, w2 = -w0, -w1, -w2
        must(w0 > 0 and w1 > 0 and w2 > 0, f"Triple {t_idx} weights not all positive: {(w0, w1, w2)}")
        must(w0 * x0 + w1 * x1 + w2 * x2 == 0, f"Triple {t_idx} x-balance failed")
        must(w0 * y0 + w1 * y1 + w2 * y2 == 0, f"Triple {t_idx} y-balance failed")
        weights = (w0, w1, w2)
        compiled.append(tuple(zip(weights, triple)))
        for key in triple:
            if key not in fixed_scores:
                n_vec = Vec2(key[0], key[1])
                must(key[0] != 0 or key[1] != 0, "Zero direction vector in triple")
                # B(P, n) = max_{V in P} min_{x in V} (n . x).lo
                b_p = None
                for vset in list_P:
                    v_min = None
                    for pt in vset:
                        val = n_vec.dot(pt).lo
                        if v_min is None or val < v_min:
                            v_min = val
                    if b_p is None or v_min > b_p:
                        b_p = v_min
                # Subtract upper bound on |n|
                fixed_scores[key] = b_p - n_vec.norm().hi

    def verify_cell(rot_left, rot_right, cell_label):
        # Strictly verify BOTH rotation endpoints are in SE(2) (det = +1)
        rot_left.assert_se2()
        rot_right.assert_se2()
        # Verify angular separation < pi/2 < pi: trace(R_L^T R_R)/2 = cos(dtheta) > 0
        cos_gap = rot_left.m00 * rot_right.m00 + rot_left.m10 * rot_right.m10
        tracker.require_pos(cos_gap, f"{cat_prefix}_cell_width", cell_label)
        # Inverse rotations R_{-theta} = R_theta^T
        inv_l = rot_left.transpose()
        inv_r = rot_right.transpose()
        cache_q = {}
        for triple in compiled:
            total = 0
            ok = True
            for weight, key in triple:
                if key not in cache_q:
                    neg_n = Vec2(-key[0], -key[1])
                    d_l = inv_l.apply(neg_n)
                    d_r = inv_r.apply(neg_n)
                    # B_*(Q, n) = max_{V in Q} min_{z in {d_l, d_r}, x in V} (z . x).lo
                    b_q = None
                    for vset in list_Q:
                        v_min = None
                        for z in (d_l, d_r):
                            for pt in vset:
                                val = z.dot(pt).lo
                                if v_min is None or val < v_min:
                                    v_min = val
                        if b_q is None or v_min > b_q:
                            b_q = v_min
                    cache_q[key] = b_q
                if cache_q[key] <= 0:
                    ok = False
                    break
                total += weight * (fixed_scores[key] + cache_q[key])
            if ok and total > 0:
                tracker.record_margin(total, f"{cat_prefix}_cell_score", cell_label)
                return total
        raise RefutationError(f"Unresolved rotation cell {cell_label} in {cat_prefix}")

    return verify_cell


# ---------------------------------------------------------------------------
# 7. PART A: Proper-Motion SE(2) Verification (Section 10)
# ---------------------------------------------------------------------------

PROPER_TRIPLES = (
    ((-5, -1), (-5, 4), (4, -1)),
    ((-5, 3), (0, 1), (4, -7)),
    ((-1, 0), (5, 3), (9, -5)),
    ((-4, 7), (-2, -7), (4, 5)),
    ((-5, 3), (1, -4), (4, 7)),
    ((-9, -5), (-7, 4), (1, 0)),
    ((-4, -7), (0, 1), (8, 5)),
)

CLAIM_US_NUM = 844137708434651418369097
CLAIM_UE_NUM = 844080985437035556235718
CLAIM_DEN = 10 ** 24
STEP2_PROPER_REMOVAL_NUM = 11025
STEP2_PROPER_REMOVAL_DEN = 10 ** 18


def verify_sprague_area(tracker):
    """
    Independently compute unrounded Sprague 1936 cover area via THREE distinct methods:
      1) Corner-removal formula from Section 10.1: 2 - 1/r - corner_removed
      2) Direct 10-vertex CCW boundary polygon + 2 unit-arc caps
      3) Analytic closed form using pi/6 - arcsin((sqrt(3)-1)/2)
    Certify all three intervals overlap and verify Sprague convexity & arc supports.
    """
    # Check Sprague geometry & arc normal order
    P_s = contact_N(AST) + V_VEC
    I_s = X_meet(AST, AST)
    W_s = contact_L(AST) + W_VEC
    N_s = contact_N(AST)
    L_s = contact_L(AST)
    H_s = Vec2(-HALF, -AST)
    Zp_s = Vec2(HALF, -AST)
    F_s = contact_M(R_HEX.div_int(3))
    B_s = F_s + U_VEC

    # Sector & arc support checks
    check_sector((V_VEC, I_s - N_s, I_s - L_s, W_VEC), tracker, "sprague_geom", "top_sector")
    tracker.require_pos((I_s - N_s).dot(J_VEC), "sprague_geom", "I_N_dot_j")
    tracker.require_pos((I_s - L_s).dot(K_VEC), "sprague_geom", "I_L_dot_k")
    tracker.require_pos(I_s.y, "sprague_geom", "I_y_pos")
    tracker.require_pos(AST, "sprague_geom", "ast_pos")
    tracker.require_pos(R_HEX.div_int(3) - AST, "sprague_geom", "r3_minus_ast")

    # Method 1: Corner subtraction from truncated hexagon (2 - 1/r)
    cap1 = cap_twice_area(P_s, I_s, N_s, tracker, "sprague_cap", "P_I")
    cap2 = cap_twice_area(I_s, W_s, L_s, tracker, "sprague_cap", "I_W")
    top_corner = -D_STAR
    saved_top_2x = (top_corner - P_s).cross(W_s - P_s) - (I_s - P_s).cross(W_s - P_s) - cap1 - cap2
    area_m1 = Iv.from_int(2) - R_HEX.inv() - saved_top_2x.div_int(2)

    # Method 2: Direct full 10-vertex CCW boundary polygon + 2 unit-arc caps
    poly_pts = (F_s, H_s, N_s, D_STAR, L_s, Zp_s, B_s, P_s, I_s, W_s, F_s)
    poly_2x = ZERO
    for idx in range(len(poly_pts) - 1):
        cr = poly_pts[idx].cross(poly_pts[idx + 1])
        tracker.require_pos(cr, "sprague_poly", f"edge_{idx}")
        poly_2x = poly_2x + cr
    area_m2 = (poly_2x + cap1 + cap2).div_int(2)

    # Method 3: Analytic closed form using independent PI and asin_iv((sqrt(3)-1)/2)
    # alpha = arcsin(r - 1/2), theta_S = pi/6 - alpha
    # A_Sprague = 2 - 1/r - (1 - r)*(5*r/3 - 1/2 - cos(alpha)) + (theta_S - sin(theta_S))
    alpha = asin_iv(R_HEX - HALF)
    theta_s = PI_SIXTH - alpha
    cos_a = cos_iv(alpha)
    sin_ts = sin_iv(theta_s)
    area_m3 = (
        Iv.from_int(2)
        - R_HEX.inv()
        - AST * (R_HEX * Iv.from_rat(5, 3) - HALF - cos_a)
        + (theta_s - sin_ts)
    )

    # Certify all 3 independent formulas agree (nonempty intersection!)
    area_12 = area_m1.intersect(area_m2)
    area_all = area_12.intersect(area_m3)
    tracker.require_pos(Iv.from_rat(844137708435198, 10 ** 15) - area_all, "sprague_bound", "below_rounded_up")
    tracker.require_pos(area_all - Iv.from_rat(844137708435197, 10 ** 15), "sprague_bound", "above_rounded_down")
    return area_all


def load_proper_table(path):
    with lzma.open(path, "rb") as stream:
        raw_lines = stream.read().splitlines()
    rows = []
    for idx, line in enumerate(raw_lines):
        tokens = line.split()
        must(len(tokens) == 41, f"proper.xz line {idx + 1}: expected 41 ints, got {len(tokens)}")
        try:
            vals = tuple(int(tok) for tok in tokens)
        except ValueError as exc:
            raise RefutationError(f"proper.xz line {idx + 1}: non-integer token") from exc
        rows.append(vals)
    must(len(rows) == 121, f"proper.xz: expected 121 rows, got {len(rows)}")
    return rows


def verify_proper_se2_generators(tracker, extra_test_matrix=None):
    """
    Verify EVERY rotation used in the proper-motion SE(2) proof has det = +1,
    strictly zero reflections. If extra_test_matrix is supplied (for negative control),
    enforce assert_se2() on it too.
    """
    if extra_test_matrix is not None:
        extra_test_matrix.assert_se2()

    # 1. Six cyclic rotations R_{j*pi/3} for j = 0..5: exact algebraic det = (a/2)^2 + (b*sqrt(3)/2)^2 = 1
    cyclic_rots = []
    for a_num, b_num in ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)):
        must(a_num * a_num + 3 * b_num * b_num == 4, "Cyclic exact algebraic det != 1")
        c = Iv.from_rat(a_num, 2)
        s = R_HEX * b_num
        cyclic_rots.append(rot_from_unit(c, s))

    # 2. Height-selection rotations 0, 120, 240 deg (even cyclic multiples, det = +1)
    # Verify preimages of u = (1, 0) are u, w, -v and their J-tangents give heights (d, -c, -b)
    r0 = cyclic_rots[0]
    r240 = cyclic_rots[4]
    r120 = cyclic_rots[2]
    tol = 1 << (P_BITS - 250)
    # R_{-240}(u) = R_{120}(u) = w; R_{-120}(u) = R_{240}(u) = -v
    for rot_m, expected_pre in ((r0, U_VEC), (r240, W_VEC), (r120, -V_VEC)):
        rot_m.assert_se2()
        pre = rot_m.transpose().apply(U_VEC)
        must((pre - expected_pre).norm2().hi < tol, "Height-choice preimage mismatch")

    # 3. Verify cyclic selection covers any two nonpositive corners in an alternating triple
    for c_idx in range(6):
        for d_idx in range(6):
            if (c_idx - d_idx) % 6 in (2, 4):
                found = any({(c_idx + shift) % 6, (d_idx + shift) % 6} == {5, 3} for shift in range(6))
                must(found, "Cyclic selection failed for alternating pair")

    # 4. Verify algebraic half-angle identity (1-t^2)^2 + (2t)^2 = (1+t^2)^2 for both signs
    for sgn in (-1, 1):
        # Coefficients of (1 - t^2)^2 + (2*sgn*t)^2
        p_c = (1, 0, -1)
        p_s = (0, 2 * sgn, 0)
        sq_poly = [0, 0, 0, 0, 0]
        for poly in (p_c, p_s):
            for i_p, ci in enumerate(poly):
                for j_p, cj in enumerate(poly):
                    sq_poly[i_p + j_p] += ci * cj
        must(sq_poly == [1, 0, 2, 0, 1], "Half-angle det polynomial identity failed")
    # Exceptional half-turn (-1, 0): det = (-1)^2 + 0^2 = +1
    rot_from_unit(Iv.from_int(-1), ZERO)

    # 5. Half-step factors e(+-pi/6) = (r, +-1/2)
    rot_from_unit(R_HEX, HALF)
    rot_from_unit(R_HEX, -HALF)

    return cyclic_rots


_ATAN_CACHE = {}


def cached_atan_rat(num, den):
    key = (num, den)
    res = _ATAN_CACHE.get(key)
    if res is None:
        res = atan_iv_pos(Iv.from_rat(num, den))
        _ATAN_CACHE[key] = res
    return res


def verify_cut_sign_transfer(m, case, angle_rat_n, angle_rat_d, n0, n1, n2):
    """
    Independently verify Section 10.4 sign-transfer identity using our Taylor sin/cos/atan & pi:
    1) n0 + n1 + n2 = 0, |n_j| = 1, n_j . n_k = -1/2
    2) {n0, n1, n2} equals the exact signed alternating triple for:
       (m=1, case=0): -R_{-delta_i}{u, -v, w}  (giving -g_K(-delta_i))
       (m=1, case=1): -R_{+delta_*}{u, -v, w}  (giving -g_K(+delta_*))
       (m=-1, case=0): +R_{+delta_i}{u, -v, w} (giving +g_K(+delta_i))
       (m=-1, case=1): +R_{-delta_*}{u, -v, w} (giving +g_K(-delta_*))
    """
    tol = 1 << (P_BITS - 230)
    # 1) Alternating triple axioms
    s_vec = n0 + n1 + n2
    must(s_vec.x.abs_hi() < tol and s_vec.y.abs_hi() < tol, "n0+n1+n2 != 0")
    for nv in (n0, n1, n2):
        d1 = nv.norm2() - ONE
        must(d1.abs_hi() < tol, "|n_j|^2 != 1")
    for a_v, b_v in ((n0, n1), (n1, n2), (n2, n0)):
        d2 = a_v.dot(b_v) + HALF
        must(d2.abs_hi() < tol, "n_j.n_k != -1/2")

    # 2) Compute exact delta = pi/6 - 2*atan(t) using independent pi & atan_iv_pos
    eps = cached_atan_rat(angle_rat_n, angle_rat_d) * 2
    delta = PI_SIXTH - eps
    must(delta.lo > 0 and delta.hi < PI_SIXTH.lo, "delta out of (0, pi/6)")

    # Determine expected target angle & sign on {u, -v, w} from Section 10.4 table
    if m == 1 and case == 0:
        sign_g, target_ang = -1, -delta
    elif m == 1 and case == 1:
        sign_g, target_ang = -1, delta
    elif m == -1 and case == 0:
        sign_g, target_ang = 1, delta
    else:
        sign_g, target_ang = 1, -delta

    R_targ = rot_from_angle_iv(target_ang)
    base_triple = [R_targ.apply(vec).scale(sign_g) for vec in (U_VEC, -V_VEC, W_VEC)]
    # Check bijection between {n0, n1, n2} and base_triple within tol
    matched = set()
    for nv in (n0, n1, n2):
        found_idx = None
        for idx, bv in enumerate(base_triple):
            if idx not in matched and (nv - bv).norm2().hi < tol:
                found_idx = idx
                break
        must(found_idx is not None, f"Cut sign-transfer triple mismatch (m={m}, case={case})")
        matched.add(found_idx)


def verify_proper_cut_dual(m, case, q_iv, h_iv, angle_n, angle_d, block, tracker, row_idx, check_trig=False):
    """
    Independently verify one of the 484 proper-motion LP-dual cut certificates (Section 10.4).
    Computes exact symbolic affine coefficients AND cross-checks against finite differences!
    """
    den = 10 ** 18
    must(len(block) == 19, "Cut dual block must have 19 integers")
    w_raw = block[:7]
    for w_i in w_raw:
        must(w_i > 0, f"Non-positive dual weight {w_i} at row {row_idx}, m={m}, case={case}")
    weights = [Iv.from_rat(w_i, den) for w_i in w_raw]

    # Unit projection directions a_j = (m*l_j, r_j) / sqrt(l_j^2 + r_j^2)
    a_dirs = []
    for j_idx in range(6):
        lj = block[7 + 2 * j_idx]
        rj = block[8 + 2 * j_idx]
        must(lj != 0 or rj != 0, f"Zero direction in cut dual row {row_idx}")
        raw_v = Vec2(Iv.from_rat(m * lj, den), Iv.from_rat(rj, den))
        a_dirs.append(raw_v.scale(raw_v.norm().inv()))

    # Support-sum normals (n0, n1, n2) = lam * R_{lam*m*eta}((m*r, 1/2), (-m*r, 1/2), (0, -1))
    lam = 1 - 2 * case
    rot_m = rot_from_half_tan(Iv.from_rat(lam * m * angle_n, angle_d))
    base_ns = (Vec2(R_HEX * m, HALF), Vec2(R_HEX * (-m), HALF), Vec2(ZERO, -ONE))
    n0, n1, n2 = (rot_m.apply(bn).scale(lam) for bn in base_ns)

    if check_trig:
        verify_cut_sign_transfer(m, case, angle_n, angle_d, n0, n1, n2)

    if case == 0:
        pair_ids = ((2, 5), (2, 0), (1, 5), (4, 0), (6, 5), (6, 0))
    else:
        pair_ids = ((2, 5), (2, 0), (1, 5), (3, 1), (6, 2), (6, 1))

    # Build symbolic affine map P_k = p_const[k] + sum_v p_lin[k][v] * var_v
    # Variables: 0:d, 1:b_n, 2:t_n, 3:t', 4:a_x, 5:a_y, 6:x, 7:y
    vzero = Vec2(ZERO, ZERO)
    if m == 1:
        p_const = [
            (-V_VEC).scale(HALF),             # P0 = N(b_n)
            Vec2(HALF, ZERO),                 # P1 = (1/2, d)
            K_VEC.scale(HALF),                # P2 = k/2 + t_n*Jk
            F_DIR.scale(HALF),                # P3 = f/2 - t'*Jf
            Vec2(ZERO, HALF),                 # P4 = (t', 1/2)
            Vec2(-HALF, -AST),                # P5 = (x - 1/2, -a_* + y - 2rx)
            vzero,                            # P6 = (a_x, a_y)
        ]
        p_lin = [
            (1, J_VEC),
            (0, Vec2(ZERO, ONE)),
            (2, K_VEC.perp()),
            (3, -F_DIR.perp()),
            (3, Vec2(ONE, ZERO)),
            None,  # P5 has two vars (6:x, 7:y)
            None,  # P6 has two vars (4:a_x, 5:a_y)
        ]
    else:
        p_const = [
            (-W_VEC).scale(HALF),             # P0 = L(b_n)
            Vec2(-HALF, ZERO),                # P1 = (-1/2, d)
            F_DIR.scale(HALF),                # P2 = f/2 - t_n*Jf
            K_VEC.scale(HALF),                # P3 = k/2 + t'*Jk
            Vec2(ZERO, HALF),                 # P4 = (-t', 1/2)
            Vec2(HALF, -AST),                 # P5 = (-(x - 1/2), -a_* + y - 2rx)
            vzero,                            # P6 = (a_x, a_y)
        ]
        p_lin = [
            (1, K_VEC),
            (0, Vec2(ZERO, ONE)),
            (2, -F_DIR.perp()),
            (3, K_VEC.perp()),
            (3, Vec2(-ONE, ZERO)),
            None,
            None,
        ]

    # Collect per-point linear vector coefficients C_k[var] -> Vec2
    # Wait: even simpler, accumulate total linear multiplier vector mu[k] multiplying P_k in Phi!
    # Phi = const_part + sum_{k=0}^6 mu[k] . P_k
    mu = [vzero] * 7
    const_part = weights[6] * HALF
    mu[6] = mu[6] + n0.scale(weights[6])
    if case == 0:
        mu[1] = mu[1] + n1.scale(weights[6])
        mu[4] = mu[4] + n2.scale(weights[6])
    else:
        mu[3] = mu[3] + n1.scale(weights[6])
        mu[0] = mu[0] + n2.scale(weights[6])

    for j_idx in range(6):
        u_id, v_id = pair_ids[j_idx]
        wj = weights[j_idx]
        const_part = const_part + wj
        scaled_a = a_dirs[j_idx].scale(wj)
        mu[u_id] = mu[u_id] - scaled_a
        mu[v_id] = mu[v_id] + scaled_a

    # Evaluate exact affine constant phi0 and exact linear coeffs c[0..7]
    phi0 = const_part
    for k in range(7):
        phi0 = phi0 + mu[k].dot(p_const[k])

    coeffs = [ZERO] * 8
    for k in range(5):
        v_idx, dir_vec = p_lin[k]
        coeffs[v_idx] = coeffs[v_idx] + mu[k].dot(dir_vec)
    # P5: x -> (m, -2r), y -> (0, 1)
    coeffs[6] = mu[5].dot(Vec2(Iv.from_int(m), -R_HEX * 2))
    coeffs[7] = mu[5].dot(Vec2(ZERO, ONE))
    # P6: a_x -> (1, 0), a_y -> (0, 1)
    coeffs[4] = mu[6].x
    coeffs[5] = mu[6].y

    # Independent cross-check: direct evaluation of Phi at 0 and e_0..e_7 must intersect symbolic coeffs!
    def eval_direct(args):
        dv, bv, tnv, tpv, axv, ayv, xv, yv = args
        if m == 1:
            pts = (
                contact_N(bv),
                Vec2(HALF, dv),
                K_VEC.scale(HALF) + K_VEC.perp().scale(tnv),
                F_DIR.scale(HALF) - F_DIR.perp().scale(tpv),
                Vec2(tpv, HALF),
                Vec2(xv - HALF, yv - AST - R_HEX * xv * 2),
                Vec2(axv, ayv),
            )
        else:
            pts = (
                contact_L(bv),
                Vec2(-HALF, dv),
                F_DIR.scale(HALF) - F_DIR.perp().scale(tnv),
                K_VEC.scale(HALF) + K_VEC.perp().scale(tpv),
                Vec2(-tpv, HALF),
                Vec2(-(xv - HALF), yv - AST - R_HEX * xv * 2),
                Vec2(axv, ayv),
            )
        g_val = HALF + n0.dot(pts[6])
        if case == 0:
            g_val = g_val + n1.dot(pts[1]) + n2.dot(pts[4])
        else:
            g_val = g_val + n1.dot(pts[3]) + n2.dot(pts[0])
        tot = weights[6] * g_val
        for j_i in range(6):
            u_i, v_i = pair_ids[j_i]
            tot = tot + weights[j_i] * (ONE - a_dirs[j_i].dot(pts[u_i] - pts[v_i]))
        return tot

    z8 = [ZERO] * 8
    d0 = eval_direct(z8)
    phi0.intersect(d0)
    for var_i in range(8):
        e8 = list(z8)
        e8[var_i] = ONE
        ci_dir = eval_direct(e8) - d0
        coeffs[var_i].intersect(ci_dir)

    # Rigorous upper bound over [-1,1]^6 x T_i (vertices (0,0), (h/q, 0), (0, h))
    ub = phi0.hi
    for j in range(6):
        ub += coeffs[j].abs_hi()
    v_x_hi = (coeffs[6] * h_iv.div(q_iv)).hi
    v_y_hi = (coeffs[7] * h_iv).hi
    tri_hi = 0
    if v_x_hi > tri_hi:
        tri_hi = v_x_hi
    if v_y_hi > tri_hi:
        tri_hi = v_y_hi
    ub += tri_hi

    # Must be strictly negative!
    must(ub < 0, f"Proper cut dual failed at row={row_idx}, m={m}, case={case}: ub={ub}")
    tracker.record_margin(-ub, "proper_cut_dual", f"row{row_idx}_m{m}_c{case}")
    return -ub


def build_proper_lists(m):
    near = (-AST, -Iv.from_rat(101, 1000))
    far = (-AST, AST)
    close = (Iv.from_rat(1333, 10000), AST)
    wide = (Iv.from_rat(44, 1000), AST)
    if m == 1:
        bs, cs, ts, fs = near, far, close, wide
    else:
        bs, cs, ts, fs = far, near, wide, close
    d_rng = (-AST, -AST + Iv.from_rat(85, 10000))
    x_max = Iv.from_rat(3, 100000)
    y_max = Iv.from_rat(4, 10 ** 7)
    para = tuple(
        Vec2((x - HALF) * m, y - AST - R_HEX * x * 2)
        for x in (ZERO, x_max)
        for y in (ZERO, y_max)
    )
    return (
        para,
        tuple(contact_N(b) for b in bs),
        tuple(contact_N(b) + V_VEC for b in bs),
        tuple(contact_L(c) for c in cs),
        tuple(contact_L(c) + W_VEC for c in cs),
        tuple(contact_M(d) for d in d_rng),
        tuple(contact_M(d) + U_VEC for d in d_rng),
        tuple(K_VEC.scale(HALF) + K_VEC.perp().scale(tv) for tv in ts),
        tuple(F_DIR.scale(HALF) - F_DIR.perp().scale(fv) for fv in fs),
        (Vec2(-AST, HALF), Vec2(AST, HALF)),
    )


def verify_proper_section(
    rows,
    tracker,
    us_num=CLAIM_US_NUM,
    proper_triples=PROPER_TRIPLES,
    rot_grid_override=None,
    extra_se2_matrix=None,
):
    """Full clean-room verification of the proper-motion SE(2) theorem."""
    # 1. Sprague unrounded area (3 independent methods)
    area_sprague = verify_sprague_area(tracker)

    # 2. SE(2) generator & determinant = +1 verification
    cyclic_rots = verify_proper_se2_generators(tracker, extra_test_matrix=extra_se2_matrix)

    # 3. Validate all 121 cut lines, exact rational envelope, non-overlap, exact Delta_S
    den = 10 ** 18
    turn_star_n, turn_star_d = 61, 1000
    t_min_n, t_min_d = 8, 1000
    tracker.require_pos(Iv.from_rat(turn_star_n, turn_star_d), "proper_cut", "t_star_pos")
    tracker.require_pos(ONE - Iv.from_rat(4 * turn_star_n, turn_star_d), "proper_cut", "1m4tstar")

    # Exact rational intersections (x_i, y_i) as (num, den) pairs (pure int!)
    prev_Q, prev_H = 0, 0
    x_rats = []  # (num, den) for x_1 .. x_121
    y_rats = []  # (num, den) for y_1 .. y_121

    # Also check strict intercepts inside Sprague boundary edges:
    # Vertical edge height available from H_* is a_* + r/3 > a_* (we require h_i < a_*),
    # Slant edge x-length from H_* to N(a_*) is N(a_*)_x + 1/2 = a_* (require h_i/q_i < a_*).
    slant_x_limit = HALF + contact_N(AST).x  # equals a_*

    for idx, row in enumerate(rows):
        Q_i, H_i, T_i = row[0], row[1], row[2]
        must(Q_i > prev_Q, f"Q not strictly increasing at row {idx + 1}")
        must(H_i > prev_H, f"H not strictly increasing at row {idx + 1}")
        must(8000 <= T_i <= 61000, f"T_i out of [8000, 61000] at row {idx + 1}: {T_i}")

        q_iv = Iv.from_rat(Q_i, den)
        h_iv = Iv.from_rat(H_i, den)
        tracker.require_pos(AST - h_iv, "proper_cut_geom", f"h_lt_ast_{idx + 1}")
        tracker.require_pos(slant_x_limit - h_iv.div(q_iv), "proper_cut_geom", f"xint_lt_slant_{idx + 1}")

        # Exact rational x_i = (H_i - H_{i-1}) / (Q_i - Q_{i-1})
        xn = H_i - prev_H
        xd = Q_i - prev_Q
        g = int_gcd(xn, xd)
        xn //= g
        xd //= g

        # Exact rational y_i = (H_i * xd - Q_i * xn) / (den * xd)
        yn = H_i * xd - Q_i * xn
        yd = den * xd
        if idx == 0:
            must(yn == 0, "y_1 must be exactly 0")
            yn, yd = 0, 1
        else:
            must(yn > 0, f"y_{idx + 1} must be positive")
            gy = int_gcd(yn, yd)
            yn //= gy
            yd //= gy
            # Strictly decreasing x_i: xn/xd < prev_xn/prev_xd
            pxn, pxd = x_rats[-1]
            must(xn * pxd < pxn * xd, f"x_i not strictly decreasing at row {idx + 1}")
            # Strictly increasing y_i: yn/yd > prev_yn/prev_yd
            pyn, pyd = y_rats[-1]
            must(yn * pyd > pyn * yd, f"y_i not strictly increasing at row {idx + 1}")

        x_rats.append((xn, xd))
        y_rats.append((yn, yd))

        # Run all 4 LP-dual cut tests for this row (m in {1,-1}, case in {0,1})
        # Check trig sign-transfer identity on every row (all 484!)
        for m in (1, -1):
            for case in (0, 1):
                if case == 0:
                    ang_n, ang_d = T_i, 10 ** 6
                else:
                    ang_n, ang_d = turn_star_n, turn_star_d
                start = 3 + 19 * case
                verify_proper_cut_dual(
                    m, case, q_iv, h_iv, ang_n, ang_d,
                    row[start:start + 19], tracker, idx + 1,
                    check_trig=True,
                )

        prev_Q, prev_H = Q_i, H_i

    # Verify x_121 > 0 and y_121 < h_121
    must(x_rats[-1][0] > 0, "x_121 must be > 0")
    x_rats.append((0, 1))
    y_rats.append((prev_H, den))
    must(y_rats[-1][0] * y_rats[-2][1] > y_rats[-2][0] * y_rats[-1][1], "h_121 <= y_121")

    # Explicit global dominance check: for EVERY i in 1..121, at both endpoints x_{i+1}, x_i
    # of interval i, line i dominates every other line j (h_i - q_i x >= h_j - q_j x),
    # and strictly dominates at the midpoint!
    # Check using exact integer cross-multiplication!
    for i_idx in range(121):
        Qi, Hi = rows[i_idx][0], rows[i_idx][1]
        # Midpoint of [x_{i+1}, x_i]
        xan, xad = x_rats[i_idx + 1]
        xbn, xbd = x_rats[i_idx]
        xmn = xan * xbd + xbn * xad
        xmd = 2 * xad * xbd
        val_i_mid = Hi * xmd - Qi * xmn
        for j_idx in range(121):
            if j_idx == i_idx:
                continue
            Qj, Hj = rows[j_idx][0], rows[j_idx][1]
            val_j_mid = Hj * xmd - Qj * xmn
            must(val_i_mid > val_j_mid, f"Cut dominance failed: line {i_idx+1} vs {j_idx+1}")

    # Exact rational Delta_S by TWO independent exact integer formulas:
    # Formula 1 (Trapezoid sum of exact envelope vertices on both corners):
    #   Delta_S = sum_{i=0}^{120} (x_i - x_{i+1}) * (y_i + y_{i+1})
    trap_num, trap_den = 0, 1
    for i_idx in range(121):
        x0n, x0d = x_rats[i_idx]
        x1n, x1d = x_rats[i_idx + 1]
        y0n, y0d = y_rats[i_idx]
        y1n, y1d = y_rats[i_idx + 1]
        dx_n = x0n * x1d - x1n * x0d
        dx_d = x0d * x1d
        sy_n = y0n * y1d + y1n * y0d
        sy_d = y0d * y1d
        term_n = dx_n * sy_n
        term_d = dx_d * sy_d
        trap_num = trap_num * term_d + term_n * trap_den
        trap_den = trap_den * term_d
        g = int_gcd(trap_num, trap_den)
        trap_num //= g
        trap_den //= g

    # Formula 2 (Slope-jump integration sum):
    #   Delta_S = (1 / 10^18) * sum_{i=1}^{121} (H_i - H_{i-1})^2 / (Q_i - Q_{i-1})
    jump_num, jump_den = 0, 1
    oq, oh = 0, 0
    for row in rows:
        nq, nh = row[0], row[1]
        dq = nq - oq
        dh = nh - oh
        jump_num = jump_num * dq + (dh * dh) * jump_den
        jump_den = jump_den * dq
        g = int_gcd(jump_num, jump_den)
        jump_num //= g
        jump_den //= g
        oq, oh = nq, nh
    jump_den *= den
    g = int_gcd(jump_num, jump_den)
    jump_num //= g
    jump_den //= g

    # Certify exact rational identity between Formula 1 and Formula 2!
    must(trap_num * jump_den == jump_num * trap_den,
         "Exact rational mismatch between trapezoid and slope-jump Delta_S!")

    # Non-overlap of left (m=1) and right (m=-1) corner cuts:
    # Left corner has X_x <= x_1 - 1/2 < 0; Right corner has X_x >= 1/2 - x_1 > 0
    x1_iv = Iv.from_rat(x_rats[0][0], x_rats[0][1])
    h121_iv = Iv.from_rat(prev_H, den)
    tracker.require_pos(HALF - x1_iv, "proper_disjoint", "half_minus_x1")

    # Section 10.3 bounds (12) needed for proper_list(m)
    D_plus = h121_iv + (x1_iv * 2).sqrt()
    z_plus = h121_iv.sqrt() + x1_iv * 2
    tracker.require_pos(Iv.from_rat(3, 100000) - x1_iv, "proper_box_bounds", "x1_lt_3e-5")
    tracker.require_pos(Iv.from_rat(4, 10 ** 7) - h121_iv, "proper_box_bounds", "h121_lt_4e-7")
    tracker.require_pos(Iv.from_rat(85, 10000) - D_plus, "proper_box_bounds", "Dplus_lt_0.0085")
    tracker.require_pos(AST - z_plus - Iv.from_rat(1333, 10000), "proper_box_bounds", "tn_gt_0.1333")
    tracker.require_pos(AST - D_plus.sqrt() - Iv.from_rat(44, 1000), "proper_box_bounds", "tf_gt_0.044")
    tracker.require_pos(AST - z_plus.sqrt() - Iv.from_rat(101, 1000), "proper_box_bounds", "bn_lt_-0.101")

    # Exact ratio check: Delta_S / (11025 / 10^18) in (49.537, 49.538)
    # Ratio = (trap_num / trap_den) / (11025 / 10^18) = (trap_num * 10^18) / (trap_den * 11025)
    rat_num = trap_num * STEP2_PROPER_REMOVAL_DEN
    rat_den = trap_den * STEP2_PROPER_REMOVAL_NUM
    must(49537 * rat_den < rat_num * 1000 < 49538 * rat_den,
         "Exact ratio Delta_S / (11025/10^18) not in (49.537, 49.538)")
    ratio_iv = Iv.from_rat(rat_num, rat_den)

    # 4. Restricted relative-rotation test across ALL 4 side pairs x 6 cyclic shifts x 48 cells = 1152 cells
    if rot_grid_override is None:
        # 48 contiguous intervals from 8/1000 to 61/1000: t'_k = (384 + 53*k) / 48000
        rot_cells = [((8 * 48 + 53 * k, 48000), (8 * 48 + 53 * (k + 1), 48000)) for k in range(48)]
    else:
        rot_cells = rot_grid_override

    # Strictly verify NO GAPS in rot_cells and full coverage of [8/1000, 61/1000]!
    must(len(rot_cells) >= 1, "Empty proper rotation cell grid")
    # First left endpoint <= 8/1000; last right endpoint >= 61/1000
    f_ln, f_ld = rot_cells[0][0]
    l_rn, l_rd = rot_cells[-1][1]
    must(f_ln * t_min_d <= t_min_n * f_ld, "Proper rotation grid does not cover lower endpoint 0.008")
    must(l_rn * turn_star_d >= turn_star_n * l_rd, "Proper rotation grid does not cover upper endpoint 0.061")
    for c_idx in range(len(rot_cells)):
        (an, ad), (bn, bd) = rot_cells[c_idx]
        must(ad > 0 and bd > 0 and an * bd < bn * ad, f"Degenerate proper rotation cell {c_idx}")
        if c_idx > 0:
            prev_rn, prev_rd = rot_cells[c_idx - 1][1]
            # Contiguity (no gap!): current left <= previous right
            must(an * prev_rd <= prev_rn * ad, f"GAP detected in proper rotation grid before cell {c_idx}!")

    # Verify exact integer half-angle determinant at every grid endpoint
    for (an, ad), (bn, bd) in rot_cells:
        for tn, td in ((an, ad), (bn, bd)):
            for m_s in (-1, 1):
                tt = m_s * tn
                must((td * td - tt * tt) ** 2 + (2 * tt * td) ** 2 == (td * td + tt * tt) ** 2,
                     "Grid endpoint exact det != 1")

    proper_cell_count = 0
    lists_by_side = {1: build_proper_lists(1), -1: build_proper_lists(-1)}
    for m in (1, -1):
        half_step = rot_from_unit(R_HEX, HALF * m)  # R_{m * pi/6}
        for m_other in (1, -1):
            cell_checker = build_projector(
                lists_by_side[m], lists_by_side[m_other],
                proper_triples, tracker, "proper_rot"
            )
            for cyc_idx, cyc_rot in enumerate(cyclic_rots):
                center_rot = cyc_rot.compose(half_step).assert_se2()
                for c_idx, ((an, ad), (bn, bd)) in enumerate(rot_cells):
                    r_left = center_rot.compose(rot_from_half_tan(Iv.from_rat(m * an, ad))).assert_se2()
                    r_right = center_rot.compose(rot_from_half_tan(Iv.from_rat(m * bn, bd))).assert_se2()
                    cell_checker(r_left, r_right, f"m{m}_mo{m_other}_c{cyc_idx}_k{c_idx}")
                    proper_cell_count += 1

    # 5. Final proper-motion area bound
    delta_s_iv = Iv.from_rat(trap_num, trap_den)
    area_proper = area_sprague - delta_s_iv
    us_iv = Iv.from_rat(us_num, CLAIM_DEN)
    tracker.require_pos(us_iv - area_proper, "proper_final_bound", "US_minus_area")
    tracker.require_pos(area_proper - (us_iv - Iv.from_rat(1, CLAIM_DEN)), "proper_final_bound", "tight_1e-24")
    step2_diff = delta_s_iv - Iv.from_rat(STEP2_PROPER_REMOVAL_NUM, STEP2_PROPER_REMOVAL_DEN)
    tracker.require_pos(step2_diff, "proper_final_bound", "beat_step2_proper")

    return {
        "area_sprague": area_sprague,
        "delta_s_iv": delta_s_iv,
        "delta_s_rat": (trap_num, trap_den),
        "ratio_iv": ratio_iv,
        "area_proper": area_proper,
        "step2_diff": step2_diff,
        "proper_cells": proper_cell_count,
        "cut_duals": 121 * 4,
    }


# ---------------------------------------------------------------------------
# 8. PART B: Full-Isometry E(2) Verification (Sections 4-9, 11)
# ---------------------------------------------------------------------------

FULL_STEP3_PARAMS = (
    12531088533420234220032540934,
    3683787156715118127916030640,
    12569184596728596550718198195,
    4944444554707972488956797805,
    12243875295225903283989506812,
    21122010065429244122551369437,
)
FULL_STEP3_DEN = 10 ** 29

FULL_STEP2_PARAMS = (
    12531087500000,
    3683788487597,
    12569183636957,
    4944443244921,
    12243874754569,
    21122000000000,
)
FULL_STEP2_DEN = 10 ** 14

FULL_UPPER_ROWS = (
    (0, 1, 7794637416450198398287361445498707, 6264473445236604750977076247147731, 2726493194219836823385164813953210),
    (0, 2, 9975612090465184463777333779012280, 697970931031395015867746747090726, 14844903154080213988370447154348215),
    (3, 2, 8588523316562302946544135135297693, -5122232642204535813969221122307005, 2022811457283771295817269070627405),
)
FULL_UPPER_EXTRA = (10 ** 34, 8185260169164617670844700656006276)

FULL_LOWER_ROWS = (
    (0, 1, -8654717309915454162856785153173131, -5009577655396690678234344435467858, 424988906892511882295984172798257),
    (0, 2, -9998975767475170463000259859455335, -143120932935492777644605456012069, 4631687150477648869623729165838526),
    (1, 3, 5070517441738902955817297779449890, 8619156157827839869673484439439712, 4615491816657195759730022035346415),
    (1, 5, 8654717309915454162856785153173131, 5009577655396690678234344435467858, 63402678208042023208692528751920),
    (2, 5, 9998975767475170463000259859455335, 143120932935492777644605456012069, 17528670242806438321485531960246),
    (2, 4, 9118442911152488645474806097483753, -4105362210092177489290619103018042, 162080730427200016131906651052712),
)
FULL_LOWER_EXTRA = (79161876115036350281239455528029, 5658170979558660406940458723896)

FULL_TRIPLES = (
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


class FullCoverModel:
    """Clean-room geometric construction and jet/area verifier for Section 4-9 & 11."""

    def __init__(self, raw_params, den, tracker, tag):
        self.tracker = tracker
        self.tag = tag
        self.a, self.b0, self.c0, self.t, self.rho, self.tL = (
            Iv.from_rat(v, den) for v in raw_params
        )
        self.d0 = D_func(self.c0)
        self.rot_U = rot_from_half_tan(self.t)
        self.rot_L = rot_from_half_tan(self.tL)
        rot_p = rot_from_half_tan(self.a * (-2))
        self.p = rot_p.apply(U_VEC)
        self.q = rot_from_unit(HALF, R_HEX).apply(self.p)
        self.cs = F_DIR.dot(-self.p)
        self.sn = F_DIR.cross(-self.p)

        tracker.require_pos(self.t, f"{tag}_param", "t_pos")
        tracker.require_pos(self.sn, f"{tag}_param", "sn_pos")
        tracker.require_pos(self.cs, f"{tag}_param", "cs_pos")
        tracker.require_pos(ONE - self.t * 4, f"{tag}_param", "t_lt_quarter")
        tracker.require_pos(self.tL - self.t, f"{tag}_param", "tL_gt_t")
        tracker.require_pos(ONE - self.tL * 4, f"{tag}_param", "tL_lt_quarter")

        self.F = contact_M(R_HEX.div_int(3))
        self.B = self.F + U_VEC
        self.Z = -contact_M(self.a)
        self.H = self.Z - U_VEC
        self.Zb = contact_N(-self.a) + V_VEC
        self.O = F_DIR.scale(HALF.div(self.cs))
        self.s = (ONE - (HALF - self.O.x).sq()).sqrt() - self.O.y
        self.Zs = -contact_M(self.s)
        self.E2 = left_circle_meet(self.Zs, self.Zb)
        Zcut = -contact_M(self.rho)
        m_val = HALF - E_DIR.dot(Zcut)
        self.E0 = Zcut + E_DIR.scale(m_val) - E_DIR.perp().scale((ONE - m_val.sq()).sqrt())
        l_vec = self.E0 - self.E2
        z_vec = self.E2 - self.Z
        zl = z_vec.dot(l_vec)
        ll = l_vec.norm2()
        self.lam_star = (-zl + (zl.sq() - (z_vec.norm2() - ONE) * ll).sqrt()).div(ll)
        self.E1 = self.E2 + l_vec.scale(self.lam_star)
        self.E3 = self.Zb - self.q
        self.C1 = contact_L(D_func(self.a))
        self.C2 = contact_M(self.a) + self.p
        self.P = contact_N(self.a) + V_VEC
        self.W = self.C1 + W_VEC
        self.I = X_meet(self.a, self.a)
        self.Q = contact_L(self.a)
        self.R = X_meet(self.b0, self.c0)
        self.U = X_meet(-self.b0, self.d0)
        h_vec = self.R - self.Q
        h2 = h_vec.norm2()
        self.T = self.Q + (h_vec - h_vec.perp().scale((h2 - ONE).sqrt())).scale(h2.inv())
        self.V = X_meet(-beta_fn(self.T), D_func(self.a))

        # Extra incidence & radius invariants
        tol = 1 << (P_BITS - 240)
        must((self.p.dot(self.Z) - HALF).abs_hi() < tol, "p.Z != 1/2")
        must((self.p.dot(self.C2) - HALF).abs_hi() < tol, "p.C2 != 1/2")
        must(((-self.q).dot(self.E3) - HALF).abs_hi() < tol, "(-q).E3 != 1/2")
        must(((-self.q).dot(contact_N(self.a)) - HALF).abs_hi() < tol, "(-q).N(a) != 1/2")
        must((E_DIR.dot(self.E0) - HALF).abs_hi() < tol, "e.E0 != 1/2")
        must(((self.E1 - self.Z).norm2() - ONE).abs_hi() < tol, "|E1-Z| != 1")
        must(((self.T - self.Q).norm2() - ONE).abs_hi() < tol, "|T-Q| != 1")
        must(((self.T - self.Q).dot(self.R - self.T)).abs_hi() < tol, "T-Q not perp R-T")

    def eval_jet(self, xi_iv, order):
        """
        Compute normalized Taylor coefficients [Y - U, Y[1], ..., Y[order]] on interval xi_iv
        using the exact unit-circle derivative recurrences of Section 11.1.
        """
        dz = self.T - self.R
        z = self.R + dz.scale(xi_iv)
        b = beta_fn(z)
        c = chi_fn(z)
        d = D_func(c)
        Y = X_meet(-b, d)

        pb = [z - contact_N(b)]
        pc = [z - contact_L(c)]
        pd = [contact_L(c) - contact_M(d)]
        m1 = [Y - contact_N(-b)]
        m2 = [Y - contact_L(d)]

        cat = f"{self.tag}_jet"
        self.tracker.require_pos(pb[0].dot(J_VEC), cat, "pb_j")
        self.tracker.require_pos(pc[0].dot(K_VEC), cat, "pc_k")
        self.tracker.require_pos(-pd[0].y, cat, "neg_pd_y")
        self.tracker.require_pos(m1[0].dot(J_VEC), cat, "m1_j")
        self.tracker.require_pos(m2[0].dot(K_VEC), cat, "m2_k")

        # Verify unit-vector property on every cell!
        tol = 1 << (P_BITS - 200)
        for q0 in (pb[0], pc[0], pd[0], m1[0], m2[0]):
            must(q0.norm2().lo <= SCALE <= q0.norm2().hi or (q0.norm2() - ONE).abs_hi() < tol,
                 "Jet unit vector invariant failed")

        inv_pb_j = pb[0].dot(J_VEC).inv()
        inv_pc_k = pc[0].dot(K_VEC).inv()
        inv_pd_y = pd[0].y.inv()
        pd0_k = pd[0].dot(K_VEC)
        m1_j = m1[0].dot(J_VEC)
        m2_k = m2[0].dot(K_VEC)
        det_m12 = m1[0].cross(m2[0])
        inv_det_m12 = det_m12.inv()

        def conv(seq, deg):
            acc = ZERO
            for l in range(1, deg):
                acc = acc + seq[l].dot(seq[deg - l])
            return acc * HALF

        ys = [Y - self.U]
        vzero = Vec2(ZERO, ZERO)
        for deg in range(1, order + 1):
            zi = dz if deg == 1 else vzero
            bi = (pb[0].dot(zi) + conv(pb, deg)) * inv_pb_j
            ci = (pc[0].dot(zi) + conv(pc, deg)) * inv_pc_k
            di = (pd0_k * ci + conv(pd, deg)) * inv_pd_y
            a1 = -(m1_j * bi) - conv(m1, deg)
            a2 = (m2_k * di) - conv(m2, deg)
            yi = (m1[0].scale(a2) - m2[0].scale(a1)).perp().scale(inv_det_m12)
            pb.append(zi - J_VEC.scale(bi))
            pc.append(zi - K_VEC.scale(ci))
            pd.append(K_VEC.scale(ci) - Vec2(ZERO, di))
            m1.append(yi + J_VEC.scale(bi))
            m2.append(yi - K_VEC.scale(di))
            ys.append(yi)

        self.tracker.require_pos(-ys[1].x, cat, "neg_Yx")
        self.tracker.require_pos(-ys[1].y, cat, "neg_Yy")
        self.tracker.require_pos(ys[1].cross(ys[2]), cat, "curvature_ccw")
        return ys

    def verify_geometry(self):
        cat = f"{self.tag}_geom"
        tr = self.tracker
        jet0 = self.eval_jet(ZERO, 2)
        jet1 = self.eval_jet(ONE, 2)
        # Verify exact curve endpoints Gamma(0) = U and Gamma(1) = V, plus tangency at V!
        tol = 1 << (P_BITS - 230)
        must(jet0[0].x.abs_hi() < tol and jet0[0].y.abs_hi() < tol, "Gamma(0) != U")
        must((jet1[0] - (self.V - self.U)).norm2().hi < tol, "Gamma(1) != V")
        must(((self.V - self.C1).dot(jet1[1])).abs_hi() < tol, "Gamma'(1) not tangent to VW")

        # Parameter ordering
        tr.require_pos(self.a, cat, "a_pos")
        tr.require_pos(self.c0 - self.a, cat, "c0_gt_a")
        tr.require_pos(self.d0 - self.c0, cat, "d0_gt_c0")
        tr.require_pos(D_func(self.a) - self.d0, cat, "Da_gt_d0")
        tr.require_pos(R_HEX.div_int(3) - D_func(self.a), cat, "r3_gt_Da")
        tr.require_pos(self.b0, cat, "b0_pos")
        tr.require_pos(beta_fn(self.T) - self.b0, cat, "betaT_gt_b0")
        tr.require_pos(self.a - beta_fn(self.T), cat, "a_gt_betaT")

        # Slant / lower chord parameters
        tr.require_pos(-self.p.y, cat, "neg_py")
        tr.require_pos((-self.q).dot(J_VEC), cat, "neg_q_j")
        tr.require_pos(self.p.x, cat, "px_pos")
        tr.require_pos(self.s, cat, "s_pos")
        tr.require_pos(self.a - self.s, cat, "a_gt_s")
        tr.require_pos(E_DIR.dot(self.E2) - HALF, cat, "e_E2_gt_half")
        tr.require_pos(HALF - E_DIR.dot(self.E1), cat, "e_E1_lt_half")

        # Three outward normal sectors (Section 5)
        check_sector(
            (-U_VEC, self.E1 - self.Z, -(self.E2 - self.E1).perp(), self.E2 - self.Zb, -self.q, -V_VEC),
            tr, cat, "sector1"
        )
        check_sector(
            (-W_VEC, self.C1 - contact_M(self.a), self.p, U_VEC),
            tr, cat, "sector2"
        )
        check_sector(
            (V_VEC, self.I - contact_N(self.a), self.I - self.Q, self.T - self.Q,
             -(self.U - self.R).perp(), -jet0[1].perp(), self.V - self.C1, W_VEC),
            tr, cat, "sector3"
        )
        tr.require_pos(self.C1.x - self.V.x, cat, "V_left_of_C1")
        tr.require_pos(self.V.y - self.C1.y, cat, "V_above_C1")

        # Automatic arc support endpoint signs (Section 8)
        tr.require_pos(-(self.E1 - self.Z).y, cat, "arc_HE1")
        tr.require_pos(V_VEC.dot(self.q.perp()), cat, "arc_E2E3_vJq")
        tr.require_pos((self.E2 - self.Zb).dot(self.q.perp()), cat, "arc_E2E3_end")
        tr.require_pos(U_VEC.dot(self.p.perp()), cat, "arc_C1C2_uJp")
        tr.require_pos(-(self.C1 - contact_M(self.a)).dot(self.p.perp()), cat, "arc_C1C2_end")
        tr.require_pos((self.C1 - contact_M(self.a)).dot(K_VEC), cat, "arc_C1C2_k")
        tr.require_pos((self.I - contact_N(self.a)).dot(J_VEC), cat, "arc_PI_j")
        tr.require_pos((self.V - self.C1).dot(K_VEC), cat, "arc_VW_k")

        # Lower exit signs (Section 8)
        e_refl = reflect_axis(E_DIR)
        n_E_minus = e_refl.apply(-self.q)
        l_vec = self.O - self.Zs
        tr.require_pos(self.lam_star - ONE, cat, "lam_gt_1")
        tr.require_pos(Iv.from_int(2) - self.lam_star, cat, "lam_lt_2")
        tr.require_pos(n_E_minus.dot(self.E1) - HALF, cat, "nEm_E1")
        tr.require_pos(n_E_minus.dot(self.E2) - HALF, cat, "nEm_E2")
        tr.require_pos(-self.s - self.E1.y, cat, "E1_below_neg_s")
        tr.require_pos(-self.s - self.E2.y, cat, "E2_below_neg_s")
        tr.require_pos((self.E2 - self.Zs).dot(self.E1 - self.E2), cat, "chord_outside_Zs")
        tr.require_pos(l_vec.y, cat, "ell_y")
        tr.require_pos(l_vec.dot(F_DIR), cat, "ell_f")
        tr.require_pos(l_vec.dot(F_DIR.perp()) * self.cs - l_vec.dot(F_DIR) * self.sn, cat, "ell_slant")

        # Upper exit order & circle branches (Sections 5 & 8)
        for nm, pt in (("I", self.I), ("T", self.T), ("R", self.R), ("U", self.U)):
            tr.require_pos(HALF - V_VEC.dot(pt), cat, f"top_{nm}_v_hi")
            tr.require_pos(HALF - W_VEC.dot(pt), cat, f"top_{nm}_w_hi")
            tr.require_pos(V_VEC.dot(pt), cat, f"top_{nm}_v_lo")
            tr.require_pos(W_VEC.dot(pt), cat, f"top_{nm}_w_lo")
        tr.require_pos((self.I - contact_N(self.a)).dot(J_VEC), cat, "branch_I_j")
        tr.require_pos((self.I - self.Q).dot(K_VEC), cat, "branch_I_k")
        tr.require_pos((self.R - contact_N(self.b0)).dot(J_VEC), cat, "branch_R_j")
        tr.require_pos((self.R - contact_L(self.c0)).dot(K_VEC), cat, "branch_R_k")
        tr.require_pos((self.T - self.Q).dot(K_VEC), cat, "branch_T_k")
        tr.require_pos((self.R - contact_N(self.b0)).dot(self.T - self.R), cat, "d_beta_TR")
        tr.require_pos((self.U - contact_N(-self.b0)).dot(self.R - self.U), cat, "d_beta_RU")
        tr.require_pos((self.R - contact_L(self.c0)).dot(self.U - self.R), cat, "d_chi_RU")
        tr.require_pos(-self.T.x, cat, "T_left_of_0")
        tr.require_pos(self.I.y - self.T.y, cat, "Iy_gt_Ty")
        tr.require_pos(self.T.x - self.R.x, cat, "Tx_gt_Rx")
        tr.require_pos(self.T.y - self.R.y, cat, "Ty_gt_Ry")
        tr.require_pos(self.R.x - self.U.x, cat, "Rx_gt_Ux")
        tr.require_pos(self.R.y - self.U.y, cat, "Ry_gt_Uy")
        tr.require_pos(self.V.y, cat, "Vy_pos")
        tr.require_pos(V_VEC.dot(self.V) + HALF - R_HEX, cat, "vV_gt_r_minus_half")
        tr.require_pos(K_VEC.dot(self.V), cat, "kV_pos")
        Sq = S_REFL.apply(self.q)
        tr.require_pos(Sq.x, cat, "Sq_x_pos")
        tr.require_pos(Sq.y, cat, "Sq_y_pos")
        tr.require_pos(Sq.dot(self.V) - HALF, cat, "Sq_V_gt_half")

    def compute_area(self, cells=256):
        """
        Compute rigorous enclosure of Area(Omega) via:
          1) 18-vertex CCW polygon + 6 unit circular caps (using asin_iv)
          2) 256 closed-cell Taylor degree-7 + order-8 whole-cell remainder integration of Gamma
        """
        pts = (
            self.F, self.H, self.E1, self.E2, self.E3, contact_N(self.a), D_STAR,
            self.C1, self.C2, self.Z, self.B, self.P, self.I, self.T, self.R,
            self.U, self.V, self.W, self.F,
        )
        arc_centers = {
            1: (self.Z, "HE1"),
            3: (self.Zb, "E2E3"),
            7: (contact_M(self.a), "C1C2"),
            11: (contact_N(self.a), "PI"),
            12: (self.Q, "IT"),
            16: (self.C1, "VW"),
        }
        twice_fixed = ZERO
        for idx in range(len(pts) - 1):
            cr = pts[idx].cross(pts[idx + 1])
            self.tracker.require_pos(cr, f"{self.tag}_poly", f"edge_{idx}")
            twice_fixed = twice_fixed + cr
            if idx in arc_centers:
                ctr, nm = arc_centers[idx]
                twice_fixed = twice_fixed + cap_twice_area(
                    pts[idx], pts[idx + 1], ctr, self.tracker, f"{self.tag}_cap", nm
                )

        # Integrate F(xi) = [Y(xi) - U, Y'(xi)] over [0, 1] with `cells` closed cells
        order = 8
        twice_curve = ZERO
        prev_hi_num = 0
        for c_idx in range(cells):
            must(c_idx == prev_hi_num, "Curve cell gap")
            lo_iv = Iv.from_rat(c_idx, cells)
            hi_iv = Iv.from_rat(c_idx + 1, cells)
            mid_iv = Iv.from_rat(2 * c_idx + 1, 2 * cells)
            slab_iv = Iv(lo_iv.lo, hi_iv.hi)
            mid_jet = self.eval_jet(mid_iv, order)
            whole_jet = self.eval_jet(slab_iv, order + 1)

            def F_coeff(jet, k_deg):
                acc = ZERO
                for l in range(k_deg + 1):
                    acc = acc + jet[l].cross(jet[k_deg + 1 - l]) * (k_deg + 1 - l)
                return acc

            # Integral over [mu - h, mu + h] with h = 1 / (2 * cells)
            for k_deg in (0, 2, 4, 6, 8):
                fk = F_coeff(whole_jet if k_deg == 8 else mid_jet, k_deg)
                factor = Iv.from_rat(2, (k_deg + 1) * ((2 * cells) ** (k_deg + 1)))
                twice_curve = twice_curve + fk * factor
            prev_hi_num = c_idx + 1
        must(prev_hi_num == cells, "Curve cells did not cover [0, 1]")
        self.tracker.require_pos(twice_curve, f"{self.tag}_curve", "positive_cap")
        return (twice_fixed + twice_curve).div_int(2), cells


def verify_full_symmetries():
    """Verify exact sign preimage tables for D_f, R_{120}, D_w, S (Sections 8 & 9)."""
    # Angles in degrees: C=330, E=210, A=90; entries (deg, slant_sign)
    order = ((330, 1), (210, 1), (330, -1), (90, -1))
    specs = (
        ("D_f", 300, -1, ((330, -1), (90, -1), (330, 1), (210, 1))),
        ("R_120", -120, 1, ((210, 1), (90, 1), (210, -1), (330, -1))),
        ("D_w", 240, -1, ((270, -1), (30, -1), (270, 1), (150, 1))),
        ("S=D_v", 120, -1, ((150, -1), (270, -1), (150, 1), (30, 1))),
    )
    for nm, base, sense, expected in specs:
        actual = tuple(((base + sense * deg) % 360, sense * sgn) for deg, sgn in order)
        must(actual == expected, f"Symmetry preimage mismatch for {nm}")
    # Also verify S and D_w preserve the alternating triple {u, -v, w} modulo sign/order
    for axis in (V_VEC, W_VEC):
        refl = reflect_axis(axis)
        tol = 1 << (P_BITS - 250)
        # Check g_{refl(K)}(t) = g_K(-t) at t = 1/10 via independent rot_from_angle_iv
        t_test = Iv.from_rat(1, 10)
        R_pos = rot_from_angle_iv(t_test)
        R_neg = rot_from_angle_iv(-t_test)
        # {refl(R_pos(m))} should match {R_neg(m)} (up to opposite pairs? No, exact set {u,-v,w}!)
        # Wait: S(u)=w, S(-v)=-v, S(w)=u -> exact set!
        # D_w(u)=-v, D_w(-v)=u, D_w(w)=w -> exact set!
        src_set = [refl.apply(R_pos.apply(vec)) for vec in (U_VEC, -V_VEC, W_VEC)]
        dst_set = [R_neg.apply(vec) for vec in (U_VEC, -V_VEC, W_VEC)]
        used = set()
        for sv in src_set:
            hit = None
            for idx, dv in enumerate(dst_set):
                if idx not in used and (sv - dv).norm2().hi < tol:
                    hit = idx
                    break
            must(hit is not None, "Reflection g(t) -> g(-t) identity failed")
            used.add(hit)


def verify_full_signed_duals(
    model,
    tracker,
    upper_rows=FULL_UPPER_ROWS,
    upper_extra=FULL_UPPER_EXTRA,
    lower_rows=FULL_LOWER_ROWS,
    lower_extra=FULL_LOWER_EXTRA,
):
    """Independently verify Upper and Lower LP-dual certificates (Section 6)."""
    den34 = 10 ** 34

    # --- Upper pair: vars (ty, b, d, ax, ay), ty in [0,1], others in [-1,1] ---
    w_slack_u, w_face_u = upper_extra
    must(w_slack_u > 0 and w_face_u > 0, "Upper extra dual weights must be positive")
    n0u = model.rot_U.apply(U_VEC)
    n1u = model.rot_U.apply(V_VEC)
    n2u = model.rot_U.apply(W_VEC)

    def eval_upper(args):
        ty, b, d, ax, ay = args
        pts = (
            S_REFL.apply(model.U + (model.R - model.U).scale(ty)),
            contact_N(b),
            contact_M(d),
            Vec2(ax, ay),
        )
        slack = HALF - n0u.dot(pts[0]) + n1u.dot(pts[1]) - n2u.dot(pts[3])
        total = slack * w_slack_u + (HALF + W_VEC.dot(pts[3])) * w_face_u
        for i_p, j_p, dx, dy, wt in upper_rows:
            must(wt > 0, "Upper row weight must be positive")
            must(dx != 0 or dy != 0, "Upper row zero direction")
            dv = Vec2(Iv.from_rat(dx, den34), Iv.from_rat(dy, den34))
            unit_d = dv.scale(dv.norm().inv())
            total = total + (ONE - unit_d.dot(pts[i_p] - pts[j_p])) * wt
        return total * Iv.from_rat(1, den34)

    z5 = [ZERO] * 5
    off_u = eval_upper(z5)
    ub_u = off_u.hi
    for idx in range(5):
        e_vec = list(z5)
        e_vec[idx] = ONE
        coef = eval_upper(e_vec) - off_u
        if idx == 0:
            # ty >= 0 and c_ty < 0
            tracker.require_pos(-coef, "full_dual_upper", "neg_c_ty")
        else:
            ub_u += coef.abs_hi()
    must(ub_u < 0, f"Upper dual failed: ub={ub_u}")
    tracker.record_margin(-ub_u, "full_dual_upper", "upper_bound")

    # --- Lower pair: vars (tx, ty, d, b, fx, ax, ay) all in [-1, 1] ---
    w_slack_l, w_ba_l = lower_extra
    must(w_slack_l > 0 and w_ba_l > 0, "Lower extra dual weights must be positive")
    n0l = model.rot_L.apply(U_VEC)
    n1l = model.rot_L.apply(V_VEC)
    n2l = model.rot_L.apply(W_VEC)

    def eval_lower(args):
        tx, ty, d, b, fx, ax, ay = args
        pts = (
            model.E0 + (model.E2 - model.E0).scale(tx),
            DW_REFL.apply(model.E0 + (model.E2 - model.E0).scale(ty)),
            contact_M(d) + U_VEC,
            contact_N(b),
            (-model.p).scale(HALF) + model.p.perp().scale(fx),
            Vec2(ax, ay),
        )
        slack = HALF - n0l.dot(pts[5]) + n1l.dot(pts[3]) - n2l.dot(pts[4])
        total = slack * w_slack_l + (b + model.a) * w_ba_l
        for i_p, j_p, dx, dy, wt in lower_rows:
            must(wt > 0, "Lower row weight must be positive")
            must(dx != 0 or dy != 0, "Lower row zero direction")
            dv = Vec2(Iv.from_rat(dx, den34), Iv.from_rat(dy, den34))
            unit_d = dv.scale(dv.norm().inv())
            total = total + (ONE - unit_d.dot(pts[i_p] - pts[j_p])) * wt
        return total * Iv.from_rat(1, den34)

    z7 = [ZERO] * 7
    off_l = eval_lower(z7)
    ub_l = off_l.hi
    for idx in range(7):
        e_vec = list(z7)
        e_vec[idx] = ONE
        coef = eval_lower(e_vec) - off_l
        ub_l += coef.abs_hi()
    must(ub_l < 0, f"Lower dual failed: ub={ub_l}")
    tracker.record_margin(-ub_l, "full_dual_lower", "lower_bound")
    return -ub_u, -ub_l


def verify_full_mixed_rotations(model, tracker, full_triples=FULL_TRIPLES, div=128, drop_cell=None):
    """
    Verify all 4*div = 512 closed rotation cells covering the full circle [0, 2*pi]
    with explicit gap-free circle closure verification!
    """
    list_P = (
        (model.R, model.U),
        (S_REFL.apply(model.R), S_REFL.apply(model.U)),
        (contact_N(model.b0), contact_N(-model.b0)),
        (contact_N(model.b0) + V_VEC, contact_N(-model.b0) + V_VEC),
        (contact_L(model.c0), contact_L(model.d0)),
        (contact_L(model.c0) + W_VEC, contact_L(model.d0) + W_VEC),
        (contact_M(model.c0), contact_M(model.d0)),
        (contact_M(model.c0) + U_VEC, contact_M(model.d0) + U_VEC),
    )
    seg_G = (
        (-model.p).scale(HALF) - model.p.perp().scale(model.a),
        (-model.p).scale(HALF) + model.p.perp(),
    )
    list_Q = (
        (model.E1, model.E2),
        (DW_REFL.apply(model.E1), DW_REFL.apply(model.E2)),
        (contact_N(-model.a), contact_N(-model.s)),
        (contact_N(-model.a) + V_VEC, contact_N(-model.s) + V_VEC),
        (contact_M(-model.a), contact_M(-model.s)),
        (contact_M(-model.a) + U_VEC, contact_M(-model.s) + U_VEC),
        seg_G,
        (DW_REFL.apply(seg_G[0]), DW_REFL.apply(seg_G[1])),
    )

    cell_checker = build_projector(list_P, list_Q, full_triples, tracker, "full_rot")

    # Build ordered full-circle sequence of 4*div cells
    q_rots = (
        rot_from_unit(ONE, ZERO),    # 0 deg
        rot_from_unit(ZERO, ONE),    # 90 deg
        rot_from_unit(-ONE, ZERO),   # 180 deg
        rot_from_unit(ZERO, -ONE),   # 270 deg
    )
    cells = []
    for q_idx in range(4):
        qr = q_rots[q_idx]
        for i in range(div):
            if drop_cell == (q_idx, i):
                continue
            rl = qr.compose(rot_from_half_tan(Iv.from_rat(i, div))).assert_se2()
            rr = qr.compose(rot_from_half_tan(Iv.from_rat(i + 1, div))).assert_se2()
            cells.append((rl, rr, f"q{q_idx}_i{i}"))

    # Strictly certify ZERO GAPS around the entire circle S^1:
    # cell[k].right == cell[(k+1) % N].left and CCW step sin(dtheta) > 0!
    must(len(cells) >= 4, "Too few circle cells")
    tol = 1 << (P_BITS - 250)
    total_cells = len(cells)
    for k in range(total_cells):
        rl, rr, lbl = cells[k]
        next_rl = cells[(k + 1) % total_cells][0]
        # Check exact endpoint continuity (right of k equals left of k+1)
        must((rr.m00 - next_rl.m00).abs_hi() < tol and (rr.m10 - next_rl.m10).abs_hi() < tol,
             f"GAP in full-circle rotation grid after {lbl}!")
        # Check strictly CCW progression: sin(dtheta) = [col0(rl), col0(rr)] > 0
        sin_step = rl.m00 * rr.m10 - rl.m10 * rr.m00
        tracker.require_pos(sin_step, "full_rot_ccw", lbl)
        cell_checker(rl, rr, lbl)

    return total_cells


def verify_full_section(
    tracker,
    ue_num=CLAIM_UE_NUM,
    step3_params=FULL_STEP3_PARAMS,
    step3_den=FULL_STEP3_DEN,
    upper_rows=FULL_UPPER_ROWS,
    upper_extra=FULL_UPPER_EXTRA,
    lower_rows=FULL_LOWER_ROWS,
    lower_extra=FULL_LOWER_EXTRA,
    full_triples=FULL_TRIPLES,
    drop_cell=None,
    skip_step2=False,
):
    """Full clean-room verification of the full-isometry E(2) theorem + Step 2 comparison."""
    verify_full_symmetries()

    area_step2 = None
    cells_step2 = 0
    if not skip_step2:
        m2 = FullCoverModel(FULL_STEP2_PARAMS, FULL_STEP2_DEN, tracker, "full_step2")
        m2.verify_geometry()
        area_step2, cells_step2 = m2.compute_area(cells=256)
        tracker.require_pos(
            Iv.from_rat(8440809854371, 10 ** 13) - area_step2,
            "full_step2_bound", "below_step2_claim"
        )

    m3 = FullCoverModel(step3_params, step3_den, tracker, "full_step3")
    m3.verify_geometry()
    up_margin, lo_margin = verify_full_signed_duals(
        m3, tracker,
        upper_rows=upper_rows, upper_extra=upper_extra,
        lower_rows=lower_rows, lower_extra=lower_extra,
    )
    rot_cells = verify_full_mixed_rotations(
        m3, tracker, full_triples=full_triples, div=128, drop_cell=drop_cell
    )
    area_step3, cells_step3 = m3.compute_area(cells=256)

    ue_iv = Iv.from_rat(ue_num, CLAIM_DEN)
    tracker.require_pos(ue_iv - area_step3, "full_final_bound", "UE_minus_area")
    tracker.require_pos(area_step3 - (ue_iv - Iv.from_rat(1, CLAIM_DEN)), "full_final_bound", "tight_1e-24")
    tracker.require_pos(Iv.from_rat(844081119339, 10 ** 12) - ue_iv, "full_final_bound", "beat_PR1219")

    area_diff = None
    if area_step2 is not None:
        area_diff = area_step2 - area_step3
        tracker.require_pos(area_diff, "full_final_bound", "beat_step2_full")
        tracker.require_pos(area_diff - Iv.from_rat(331006, 10 ** 19), "full_final_bound", "diff_gt_3.31006e-14")
        tracker.require_pos(Iv.from_rat(331007, 10 ** 19) - area_diff, "full_final_bound", "diff_lt_3.31007e-14")

    return {
        "area_step2": area_step2,
        "area_step3": area_step3,
        "area_diff": area_diff,
        "curve_cells_step2": cells_step2,
        "curve_cells_step3": cells_step3,
        "rot_cells": rot_cells,
        "upper_dual_margin": up_margin,
        "lower_dual_margin": lo_margin,
    }


# ---------------------------------------------------------------------------
# 9. Negative Controls (10 adversarial tamper tests, temp files cleaned up)
# ---------------------------------------------------------------------------

def run_negative_controls(proper_path, base_rows):
    """
    Run 10 independent negative controls proving the blind verifier REJECTS:
      1. Tampered a_S bound (tightened by 10^-24)
      2. Tampered a_E bound (tightened by 10^-24)
      3. Tampered rotation-cell gap (proper grid gap AND full-circle gap)
      4. Tampered cut line (deepened H_1 without updating dual)
      5. Tampered dual weight (negative weight in proper cut dual AND full dual)
      6. Tampered direction triple (unbalanced/perturbed triple in proper AND full)
      7. Tampered proper.xz (temp file in /var/tmp, truncated & bit-flipped, cleaned up)
      8. Illegal reflection det = -1 injected into SE(2) proper-motion verifier
      9. Tampered cut sign-transfer angle T_1
     10. Tampered full-isometry parameter `a`
    """
    results = []

    def expect_reject(name, fn):
        try:
            fn()
        except RefutationError as err:
            results.append((name, "REJECTED", str(err)))
            return
        raise AssertionError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")

    # 1. Tampered a_S
    def nc1():
        tr = MarginTracker()
        verify_proper_section(base_rows, tr, us_num=CLAIM_US_NUM - 1)
    expect_reject("NC1_tampered_a_S", nc1)

    # 2. Tampered a_E
    def nc2():
        tr = MarginTracker()
        verify_full_section(tr, ue_num=CLAIM_UE_NUM - 1, skip_step2=True)
    expect_reject("NC2_tampered_a_E", nc2)

    # 3a. Tampered rotation-cell gap (proper 48-cell grid: shrink cell 20 slightly leaving a gap)
    def nc3a():
        tr = MarginTracker()
        gapped = [((8 * 48 + 53 * k, 48000), (8 * 48 + 53 * (k + 1), 48000)) for k in range(48)]
        a_l, a_r = gapped[20]
        gapped[20] = (a_l, (a_r[0] - 1, a_r[1]))  # gap before cell 21
        verify_proper_section(base_rows, tr, rot_grid_override=gapped)
    expect_reject("NC3a_proper_rotation_gap", nc3a)

    # 3b. Tampered rotation-cell gap (full 512-cell grid: drop one cell)
    def nc3b():
        tr = MarginTracker()
        verify_full_section(tr, drop_cell=(2, 63), skip_step2=True)
    expect_reject("NC3b_full_rotation_gap", nc3b)

    # 4. Tampered cut line (deepen H_1 by +10^8 -> deeper cut violates dominance/dual)
    def nc4():
        tr = MarginTracker()
        bad_rows = list(base_rows)
        r0 = list(bad_rows[0])
        r0[1] += 10 ** 8
        bad_rows[0] = tuple(r0)
        verify_proper_section(bad_rows, tr)
    expect_reject("NC4_tampered_cut_line", nc4)

    # 5a. Tampered dual weight (proper cut dual: flip one weight negative)
    def nc5a():
        tr = MarginTracker()
        bad_rows = list(base_rows)
        r60 = list(bad_rows[60])
        r60[3] = -r60[3]
        bad_rows[60] = tuple(r60)
        verify_proper_section(bad_rows, tr)
    expect_reject("NC5a_tampered_proper_dual_weight", nc5a)

    # 5b. Tampered dual weight (full upper LP dual: perturb weight breaking negativity)
    def nc5b():
        tr = MarginTracker()
        bad_upper = list(FULL_UPPER_ROWS)
        row0 = list(bad_upper[0])
        row0[4] = row0[4] + 10 ** 33
        bad_upper[0] = tuple(row0)
        verify_full_section(tr, upper_rows=tuple(bad_upper), skip_step2=True)
    expect_reject("NC5b_tampered_full_dual_weight", nc5b)

    # 6a. Tampered direction triple (unbalanced triple: all vectors in left half-plane x < 0)
    def nc6a():
        tr = MarginTracker()
        bad_triples = list(PROPER_TRIPLES)
        bad_triples[0] = ((-5, -1), (-5, 4), (-4, 1))
        verify_proper_section(base_rows, tr, proper_triples=tuple(bad_triples))
    expect_reject("NC6a_unbalanced_direction_triple", nc6a)

    # 6b. Tampered direction triple (valid balanced triple that fails to resolve rotation cells)
    def nc6b():
        tr = MarginTracker()
        bad_triples = list(PROPER_TRIPLES)
        bad_triples[2] = ((1, 0), (-1, 1), (0, -1))
        bad_triples[3] = ((1, 0), (-1, 1), (0, -1))
        verify_proper_section(base_rows, tr, proper_triples=tuple(bad_triples))
    expect_reject("NC6b_failing_direction_triple", nc6b)

    # 7. Tampered proper.xz (write temp corrupted xz in /var/tmp, verify rejection, clean up)
    def nc7():
        fd, tmp_path = tempfile.mkstemp(prefix="blind_nc7_", suffix=".xz", dir="/var/tmp")
        os.close(fd)
        try:
            # Corrupt row 10: change a single integer in its dual block so dual fails
            with lzma.open(proper_path, "rb") as fh:
                lines = fh.read().splitlines()
            parts = lines[10].decode("ascii").split()
            parts[10] = str(int(parts[10]) + 10 ** 17)
            lines[10] = " ".join(parts).encode("ascii")
            with lzma.open(tmp_path, "wb") as out:
                out.write(b"\n".join(lines) + b"\n")
            tr = MarginTracker()
            tampered_rows = load_proper_table(tmp_path)
            verify_proper_section(tampered_rows, tr)
        finally:
            if os.path.exists(tmp_path):
                os.remove(tmp_path)
    expect_reject("NC7_tampered_proper_xz", nc7)

    # 8. Illegal reflection (det = -1) passed into SE(2) proper-motion verifier
    def nc8():
        tr = MarginTracker()
        # S_REFL has det = -1 (reflection in axis v)
        verify_proper_section(base_rows, tr, extra_se2_matrix=S_REFL)
    expect_reject("NC8_illegal_reflection_det_minus1", nc8)

    # 9. Tampered cut sign-transfer angle T_1 (shift out of [8000, 61000])
    def nc9():
        tr = MarginTracker()
        bad_rows = list(base_rows)
        r0 = list(bad_rows[0])
        r0[2] = 62000
        bad_rows[0] = tuple(r0)
        verify_proper_section(bad_rows, tr)
    expect_reject("NC9_tampered_sign_angle", nc9)

    # 10. Tampered full-isometry parameter `a`
    def nc10():
        tr = MarginTracker()
        bad_p = list(FULL_STEP3_PARAMS)
        bad_p[0] += 10 ** 25
        verify_full_section(tr, step3_params=tuple(bad_p), skip_step2=True)
    expect_reject("NC10_tampered_full_param_a", nc10)

    return results


# ---------------------------------------------------------------------------
# 10. Process peak RSS reader (VmHWM in kB, pure int) & Main Entry
# ---------------------------------------------------------------------------

def read_vmhwm_kb():
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1])
    except OSError:
        return -1
    return -1


def main():
    t_start = time.monotonic_ns()
    script_path = os.path.abspath(__file__)
    script_sha256 = self_audit_source(script_path)

    proper_path = "/var/tmp/moonshot34-lebesgue-upper/codex_step3/proper.xz"
    if len(sys.argv) > 1 and not sys.argv[1].startswith("--"):
        proper_path = sys.argv[1]
    run_nc = "--no-negative-controls" not in sys.argv

    with open(proper_path, "rb") as fh:
        proper_sha256 = hashlib.sha256(fh.read()).hexdigest()

    print("=== CLEAN-ROOM BLIND REFEREE VERIFIER (ZERO FLOAT, ZERO CODEX) ===")
    print(f"Script path:      {script_path}")
    print(f"Script SHA-256:   {script_sha256}")
    print(f"Self-AST audit:   PASS (0 ast.Div, 0 float, 0 banned imports)")
    print(f"Precision:        S = 2^{P_BITS} (~96 decimal digits, independent Newton isqrt)")
    print(f"Independent pi:   {fmt_iv_bounds_dec(PI, 40)}")
    print(f"proper.xz SHA256: {proper_sha256}")

    tracker = MarginTracker()
    rows = load_proper_table(proper_path)

    # Part A: Proper motions SE(2)
    t_p0 = time.monotonic_ns()
    res_proper = verify_proper_section(rows, tracker)
    t_p1 = time.monotonic_ns()

    print("\n--- PART A: PROPER MOTIONS SE(2) (ZERO REFLECTIONS, det = +1) ---")
    print(f"Sprague unrounded area (3 methods): {fmt_iv_bounds_dec(res_proper['area_sprague'], 48)}")
    print(f"Exact Delta_S (242 cuts, 2 sums):   {fmt_iv_bounds_dec(res_proper['delta_s_iv'], 48)}")
    print(f"Exact ratio Delta_S/(11025/10^18):  {fmt_iv_bounds_dec(res_proper['ratio_iv'], 18)}")
    print(f"Proper Step 3 cover area:           {fmt_iv_bounds_dec(res_proper['area_proper'], 48)}")
    print(f"Claimed upper bound a_S:            0.{CLAIM_US_NUM:024d}")
    print(f"Proper area decrease vs Step 2:     {fmt_iv_bounds_dec(res_proper['step2_diff'], 48)}")
    print(f"Proper area enclosure width:        {fmt_sci_iv_val(res_proper['area_proper'].hi - res_proper['area_proper'].lo, 4)}")
    print(f"Verified counts: 242 corner cuts (121x2), {res_proper['cut_duals']} cut duals & sign transfers, "
          f"{res_proper['proper_cells']} SE(2) rotation cells (7 triples x 6 cyclic x 48 cells x 4 sides)")
    dt_p = t_p1 - t_p0
    print(f"Proper-motion verification time:    {dt_p // 10 ** 9}.{(dt_p % 10 ** 9):09d} s")

    # Part B: Full isometries E(2)
    t_f0 = time.monotonic_ns()
    res_full = verify_full_section(tracker)
    t_f1 = time.monotonic_ns()

    print("\n--- PART B: FULL EUCLIDEAN ISOMETRIES E(2) ---")
    print(f"Full Step 2 cover area:             {fmt_iv_bounds_dec(res_full['area_step2'], 48)}")
    print(f"Full Step 3 cover area:             {fmt_iv_bounds_dec(res_full['area_step3'], 48)}")
    print(f"Claimed upper bound a_E:            0.{CLAIM_UE_NUM:024d}")
    print(f"Full area decrease vs Step 2:       {fmt_iv_bounds_dec(res_full['area_diff'], 48)}")
    print(f"Full Step 3 area enclosure width:   {fmt_sci_iv_val(res_full['area_step3'].hi - res_full['area_step3'].lo, 4)}")
    print(f"Verified counts: {res_full['curve_cells_step3']} Step 3 closed-curve cells, "
          f"{res_full['curve_cells_step2']} Step 2 closed-curve cells, "
          f"{res_full['rot_cells']} full-circle rotation cells (11 triples), 2 signed LP duals")
    dt_f = t_f1 - t_f0
    print(f"Full-isometry verification time:    {dt_f // 10 ** 9}.{(dt_f % 10 ** 9):09d} s")

    t_main_end = time.monotonic_ns()
    dt_main = t_main_end - t_start
    rss_main_kb = read_vmhwm_kb()

    # Print strict margins by category and global minimum
    print("\n--- STRICT MARGIN SUMMARY (ALL INEQUALITIES) ---")
    total_checks = 0
    for cat in sorted(tracker.categories.keys()):
        m_val, lbl = tracker.categories[cat]
        cnt = tracker.counts[cat]
        total_checks += cnt
        print(f"  {cat:24s} ({cnt:5d} checks): min margin = {fmt_sci_iv_val(m_val, 6)}  [{lbl}]")
    g_val, g_cat, g_lbl = tracker.global_min()
    print(f"TOTAL STRICT INEQUALITIES CHECKED: {total_checks}")
    print(f"GLOBAL MINIMUM STRICT MARGIN:      {fmt_sci_iv_val(g_val, 6)}  [{g_cat}:{g_lbl}]")
    print(f"MAIN VERIFICATION WALL TIME:       {dt_main // 10 ** 9}.{(dt_main % 10 ** 9):09d} s")
    print(f"MAIN VERIFICATION PEAK RSS VmHWM:  {rss_main_kb} kB")

    # Negative controls
    if run_nc:
        t_nc0 = time.monotonic_ns()
        nc_results = run_negative_controls(proper_path, rows)
        t_nc1 = time.monotonic_ns()
        dt_nc = t_nc1 - t_nc0
        rss_final_kb = read_vmhwm_kb()
        print(f"\n--- NEGATIVE CONTROLS ({len(nc_results)}/{len(nc_results)} REJECTED AS EXPECTED) ---")
        for nm, status, reason in nc_results:
            print(f"  [{status}] {nm}: {reason}")
        print(f"NEGATIVE CONTROLS WALL TIME:       {dt_nc // 10 ** 9}.{(dt_nc % 10 ** 9):09d} s")
        print(f"OVERALL PEAK RSS VmHWM:            {rss_final_kb} kB")

    print("\nVERDICT: ACCEPT")


if __name__ == "__main__":
    main()
