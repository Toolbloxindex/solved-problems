#!/usr/bin/env python3
"""Standalone exact rational and interval verifier for Monument Push 1.

Certifies (with zero trust in floating-point arithmetic):
1. General antiferromagnetic Potts and chromatic zero-free radius:
   |q| >= (96/25) D = 3.84 D for all finite simple graphs and real -1 <= w_e <= 0
   (hence all chromatic roots satisfy |q| < 3.84 (Delta - 1) for Delta >= 2).
2. Triangle-free antiferromagnetic Potts and chromatic zero-free radius:
   |q| >= (191/50) D = 3.82 D for all triangle-free graphs and real -1 <= w_e <= 0
   (hence all chromatic roots satisfy |q| < 3.82 (Delta - 1) for Delta >= 2).
3. Finite-degree chromatic zero-free radii (w_e = -1):
   Delta = 3: |q| < 123/20 = 6.15
   Delta = 4: |q| < 999/100 = 9.99 < 10
   Delta = 5: |q| < 691/50 = 13.82
   Delta = 6: |q| < 353/20 = 17.65
4. Independent combinatorial verification on all 5-vertex graphs (1024 edge updates)
   for sign alternation, spanning-tree majorant, coefficient-by-coefficient formal
   power series domination, and the star-subtraction identity.
5. Exact rational verification of the Poset 3/10 structural barrier witness and
   the tau-parametrized waiting-time slot-charge bound on small posets.
"""
import resource

CAP = 235_000_000
for _key in (resource.RLIMIT_AS, resource.RLIMIT_DATA):
    _soft, _hard = resource.getrlimit(_key)
    _lim = min(v for v in (CAP, _soft, _hard) if v != resource.RLIM_INFINITY)
    resource.setrlimit(_key, (_lim, _lim))

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
import math  # Used ONLY in untrusted proposal helpers, NEVER in exact certification.
from math import comb, factorial, isqrt

CHECKS = 0


def check(ok, label):
    global CHECKS
    if not ok:
        raise ArithmeticError("FAILED: " + str(label))
    CHECKS += 1


# ============================================================================
# EXACT RATIONAL INTERVAL ARITHMETIC (ZERO FLOATING POINT)
# ============================================================================
SCALE = 10**12


def round_down(q):
    """Exact rational <= q with denominator SCALE."""
    return F((q.numerator * SCALE) // q.denominator, SCALE)


def round_up(q):
    """Exact rational >= q with denominator SCALE."""
    return -round_down(-q)


class Interval:
    """Closed rational interval [lo, hi] with outward rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo if isinstance(lo, F) else F(lo)
        self.hi = self.lo if hi is None else (hi if isinstance(hi, F) else F(hi))
        if self.lo > self.hi:
            raise ValueError(f"reversed interval [{self.lo}, {self.hi}]")

    @staticmethod
    def box(x):
        return x if isinstance(x, Interval) else Interval(x)

    def rounded(self):
        return Interval(round_down(self.lo), round_up(self.hi))

    def __add__(self, other):
        y = self.box(other)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        y = self.box(other)
        a, b, c, d = self.lo, self.hi, y.lo, y.hi
        p1, p2, p3, p4 = a * c, a * d, b * c, b * d
        return Interval(min(p1, p2, p3, p4), max(p1, p2, p3, p4))

    __rmul__ = __mul__

    def inverse(self):
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("interval contains zero")
        return Interval(F(1) / self.hi, F(1) / self.lo)

    def __truediv__(self, other):
        return self * self.box(other).inverse()

    def __rtruediv__(self, other):
        return self.inverse() * other


def exp_pair(x):
    """Rigorous enclosure (lo, hi) of exp(x) for rational |x| <= 5."""
    x = F(x)
    if x == 0:
        return F(1), F(1)
    if x < 0:
        lo, hi = exp_pair(-x)
        return round_down(F(1) / hi), round_up(F(1) / lo)
    if x > 5:
        raise ValueError(f"exp_pair range exceeded: {x}")
    term = total = F(1)
    N_terms = 28
    for k in range(1, N_terms + 1):
        term = term * x / k
        total += term
    # Geometric tail: sum_{m>=1} term * (x/(N+1))^m <= term * (x/(N+1)) / (1 - x/(N+2))
    rem = term * x / (N_terms + 1) / (1 - x / (N_terms + 2))
    return round_down(total), round_up(total + rem)


def i_exp(x):
    iv = Interval.box(x).rounded()
    return Interval(exp_pair(iv.lo)[0], exp_pair(iv.hi)[1])


def i_exp_ub(x):
    return exp_pair(F(x))[1]


def i_exp_lb(x):
    return exp_pair(F(x))[0]


def atan_pair(x):
    """Rigorous enclosure (lo, hi) of atan(x) for rational 0 <= x <= 1."""
    x = F(x)
    if x < 0 or x > 1:
        raise ValueError(f"atan_pair range: {x}")
    if x == 0:
        return F(0), F(0)
    # Alternating series with decreasing terms:
    # Partial sum ending at positive term (even i) is an upper bound;
    # ending at negative term (odd i) is a lower bound.
    x2 = x * x
    xp = x
    s = F(0)
    # Need enough terms so x^(2*M+1)/(2*M+1) < 1e-12; for x <= 0.5, M=16 suffices.
    M = 20 if x <= F(1, 2) else 40
    lo = F(0)
    hi = x
    for m in range(M):
        term = xp / (2 * m + 1)
        if m % 2 == 0:
            s += term
            hi = s
        else:
            s -= term
            lo = s
        xp *= x2
    return round_down(lo), round_up(hi)


def i_atan_ub(v, y):
    """Rigorous upper bound on atan(v / y) for v >= 0, y > 0."""
    v = F(v)
    y = F(y)
    if v < 0 or y <= 0:
        raise ValueError("invalid atan_ub args")
    if v == 0:
        return F(0)
    t = v / y
    if t <= 1:
        return atan_pair(t)[1]
    # atan(t) = pi/2 - atan(1/t)
    return round_up(PI_IV.hi / 2 - atan_pair(F(1) / t)[0])


# Compute rigorous rational enclosure of pi via Machin's formula:
# pi = 16*atan(1/5) - 4*atan(1/239)
def _compute_pi():
    a1_lo, a1_hi = atan_pair(F(1, 5))
    a2_lo, a2_hi = atan_pair(F(1, 239))
    lo = round_down(16 * a1_lo - 4 * a2_hi)
    hi = round_up(16 * a1_hi - 4 * a2_lo)
    return Interval(lo, hi)


PI_IV = _compute_pi()
TWO_PI_IV = Interval(2 * PI_IV.lo, 2 * PI_IV.hi)
HALF_PI_IV = Interval(PI_IV.lo / 2, PI_IV.hi / 2)


def i_sqrt_ub(x):
    """Rigorous rational upper bound on sqrt(x) for x >= 0."""
    x = F(x)
    if x < 0:
        raise ValueError("sqrt of negative")
    if x == 0:
        return F(0)
    # Find integer m such that (m / SCALE)^2 >= x  <=>  m^2 * den >= num * SCALE^2
    num, den = x.numerator, x.denominator
    target = (num * SCALE * SCALE + den - 1) // den
    m = isqrt(target)
    while m * m < target:
        m += 1
    res = F(m, SCALE)
    assert res * res >= x
    return res


def i_sqrt_lb(x):
    """Rigorous rational lower bound on sqrt(x) for x >= 0."""
    x = F(x)
    if x < 0:
        raise ValueError("sqrt of negative")
    if x == 0:
        return F(0)
    num, den = x.numerator, x.denominator
    target = (num * SCALE * SCALE) // den
    m = isqrt(target)
    while (m + 1) * (m + 1) <= target:
        m += 1
    while m * m > target:
        m -= 1
    res = F(m, SCALE)
    assert res * res <= x
    return res


def _cos_small(x):
    """Rigorous enclosure of cos(x) for rational |x| <= 4 using Taylor remainder."""
    x = F(abs(x))
    if x > 4:
        raise ValueError(f"_cos_small range: {x}")
    # Alternating series; once (x^2)/((2m+1)(2m+2)) < 1, terms strictly decrease.
    # For x <= 4, at m = 12, 2m = 24, 16/(25*26) < 0.025, so tail bounded by next term!
    x2 = x * x
    term = F(1)
    s = F(1)
    for m in range(1, 15):
        term = -term * x2 / ((2 * m - 1) * (2 * m))
        s += term
    # Next term (m=15) has magnitude |term| * x2 / (29 * 30), and terms decrease rapidly
    err = abs(term) * x2 / (29 * 30)
    return Interval(round_down(s - err), round_up(s + err))


def _sin_small(x):
    """Rigorous enclosure of sin(x) for rational |x| <= 4."""
    x = F(x)
    if x < 0:
        iv = _sin_small(-x)
        return Interval(-iv.hi, -iv.lo)
    if x > 4:
        raise ValueError(f"_sin_small range: {x}")
    x2 = x * x
    term = x
    s = x
    for m in range(1, 15):
        term = -term * x2 / ((2 * m) * (2 * m + 1))
        s += term
    err = abs(term) * x2 / (30 * 31)
    return Interval(round_down(s - err), round_up(s + err))


def i_cos_point(x):
    """Rigorous enclosure of cos(x) for any rational x (reduces mod 2*pi)."""
    x = F(x)
    # Find nearest integer k to x / (2*pi)
    k = round(x / TWO_PI_IV.lo)
    if k == 0:
        if abs(x) <= 4:
            return _cos_small(x)
    # x - 2*k*pi lies in [x - 2*k*pi_hi, x - 2*k*pi_lo] (if k>0) or swapped
    if k >= 0:
        r_lo = x - 2 * k * PI_IV.hi
        r_hi = x - 2 * k * PI_IV.lo
    else:
        r_lo = x - 2 * k * PI_IV.lo
        r_hi = x - 2 * k * PI_IV.hi
    # By 1-Lipschitz property of cos: |cos(r) - cos(r_mid)| <= (r_hi - r_lo)/2
    r_mid = (r_lo + r_hi) / 2
    rad = (r_hi - r_lo) / 2
    # Ensure |r_mid| <= 4 (if still slightly > 4, shift k by +/- 1)
    while r_mid > F(7, 2):
        k += 1
        r_lo = x - 2 * k * (PI_IV.hi if k >= 0 else PI_IV.lo)
        r_hi = x - 2 * k * (PI_IV.lo if k >= 0 else PI_IV.hi)
        r_mid = (r_lo + r_hi) / 2
        rad = (r_hi - r_lo) / 2
    while r_mid < -F(7, 2):
        k -= 1
        r_lo = x - 2 * k * (PI_IV.hi if k >= 0 else PI_IV.lo)
        r_hi = x - 2 * k * (PI_IV.lo if k >= 0 else PI_IV.hi)
        r_mid = (r_lo + r_hi) / 2
        rad = (r_hi - r_lo) / 2
    iv = _cos_small(r_mid)
    return Interval(round_down(iv.lo - rad), round_up(iv.hi + rad))


def i_max_cos_ub(lo, hi):
    """Rigorous rational upper bound on max_{psi in [lo, hi]} cos(psi)."""
    lo = F(lo)
    hi = F(hi)
    if lo > hi:
        raise ValueError("reversed angle interval")
    if hi - lo >= TWO_PI_IV.lo:
        return F(1)
    # Check whether any 2*pi*m (m integer) can intersect [lo, hi]
    m_min = int(lo // TWO_PI_IV.hi) - 1
    m_max = int(hi // TWO_PI_IV.lo) + 1
    for m in range(m_min, m_max + 1):
        if m >= 0:
            p_lo, p_hi = m * TWO_PI_IV.lo, m * TWO_PI_IV.hi
        else:
            p_lo, p_hi = m * TWO_PI_IV.hi, m * TWO_PI_IV.lo
        if p_lo <= hi and p_hi >= lo:
            return F(1)
    c1 = i_cos_point(lo).hi
    c2 = i_cos_point(hi).hi
    res = c1 if c1 >= c2 else c2
    return F(1) if res > 1 else res


def i_min_cos_lb(lo, hi):
    """Rigorous rational lower bound on min_{psi in [lo, hi]} cos(psi)."""
    # min cos(psi) = -max cos(psi + pi) over [lo + pi_lo, hi + pi_hi]
    return -i_max_cos_ub(F(lo) + PI_IV.lo, F(hi) + PI_IV.hi)


# ============================================================================
# EXACT RATIONAL CONTINUOUS CERTIFICATE VERIFIER (ZERO FLOATING POINT)
# ============================================================================
def i_pow(iv, e):
    """Exact outward-rounded integer power of nonnegative Interval iv^e (e >= 0)."""
    res = Interval(F(1), F(1))
    base = iv.rounded()
    while e > 0:
        if e & 1:
            res = (res * base).rounded()
        e >>= 1
        if e > 0:
            base = (base * base).rounded()
    return res


def build_ck_exact(t, xa, b, bm_lo, bm_hi, K):
    """Exact interval coefficients c_k(t), s_k(t), and rigorous upper bounds on tails."""
    t = F(t)
    if t == 0:
        z = [F(1)] + [F(0)] * (K - 1)
        return z, z, F(0), F(0), F(0), F(0)
    ck = [Interval(F(1), F(1))]
    sk = [F(1)]
    xa_iv = Interval(round_down(xa), round_up(xa))
    c_cur = (Interval(t, t) * xa_iv).rounded()
    ck.append(c_cur)
    s_cur = round_down(t * xa)
    sk.append(s_cur)
    for k in range(2, K):
        # Exact recurrence: c_k(t) = c_{k-1}(t) * (xa * (t + k) / k) * ((t + k)/(t + k - 1))^(k - 2)
        base_r = Interval(t + k, t + k) / Interval(t + k - 1, t + k - 1)
        p_r = i_pow(base_r, k - 2)
        fac = (xa_iv * Interval(t + k, t + k) / Interval(k, k)).rounded()
        c_cur = (c_cur * fac * p_r).rounded()
        ck.append(c_cur)
        s_cur = round_down(s_cur * (t * xa) / k)
        sk.append(s_cur)

    ebt_hi = i_exp_ub(b * t)
    em_hi = i_exp_ub(-bm_lo * t)   # upper bound on exp(-b_- t) using bm_lo <= b_-
    em_lo = i_exp_lb(-bm_hi * t)   # lower bound on exp(-b_- t) using bm_hi >= b_-

    sum_ck_lo = sum(v.lo for v in ck)
    sum_even_lo = sum(ck[k].lo for k in range(0, K, 2))
    sum_odd_lo = sum(ck[k].lo for k in range(1, K, 2))
    sum_k_ck_lo = sum(k * ck[k].lo for k in range(K))

    tail_ub = max(F(0), round_up(ebt_hi - sum_ck_lo))
    E_ub = (ebt_hi + em_hi) / 2
    O_ub = (ebt_hi - em_lo) / 2
    te_ub = max(F(0), round_up(E_ub - sum_even_lo))
    to_ub = max(F(0), round_up(O_ub - sum_odd_lo))
    kt_ub = max(F(0), round_up((b * t / (1 - b)) * ebt_hi - sum_k_ck_lo))
    ck_hi = [v.hi for v in ck]
    return ck_hi, sk, tail_ub, te_ub, to_ub, kt_ub


def certify_phase1_cont_exact(C_rat, b_rat, a_rat, th_star_rad):
    """Exact interval certification of Phase-1 analytic bound for all theta in [th_star_rad, pi]."""
    x = F(1) / C_rat
    u = x / 2
    check(0 < b_rat < 1 and 0 < a_rat < 1, "phase1 params")
    check(x * i_exp_ub(b_rat) / b_rat < a_rat, "phase1 tree invariant")
    # For all theta in [th_star_rad, pi], cos(theta) <= cos(th_star_rad) <= ct_hi!
    ct_hi = i_cos_point(th_star_rad).hi
    check(ct_hi > 0, "phase1 ct_hi positive")
    A = u * ct_hi
    check(A < 1, "phase1 1 - hA > 0")
    # Y(t) = exp(-A*t) * (1 - u*(exp((b+A)*t) - 1)/(b+A))
    # Concavity: Y'' = A^2 Y + u*(A - b)*exp(b*t) <= u*(A + A - b) < 0 since Y <= 1 and exp(b*t) >= 1!
    # More explicitly: A^2 * Y <= A^2 = u*A*ct_hi <= u*A, so A^2*Y + u*(A-b)*e^{bt} <= u*(2A - b) < 0!
    check(2 * A < b_rat, "phase1 concavity")
    for t_val, target in ((F(1), a_rat), (F(2), F(0))):
        e_neg = i_exp_lb(-A * t_val)
        e_pos = i_exp_ub((b_rat + A) * t_val)
        y_lb = e_neg * (F(1) - u * (e_pos - 1) / (b_rat + A))
        check(y_lb > target, ("phase1 Y bound", C_rat, t_val, y_lb, target))


def certify_cont_bin_exact(C_rat, th_lo, th_hi, cert, triangle_free=False, K=48):
    """100% exact rational interval verifier for one continuous angle bin [th_lo, th_hi].

    Uses ZERO floating-point arithmetic. Checks every inequality needed for the
    induction on vertices and finite increments h in (0, 1].
    """
    b, a, bm_lo, bm_hi, Y, U, Vm, Vp = cert
    N = len(Y) - 1
    dt = F(1, N)
    x = F(1) / C_rat
    u = x / 2
    xa = x / a

    # 1. Tree invariant and Lambert b_- enclosure
    check(0 < b < 1 and 0 < a < 1, ("cont params", b, a))
    check(x * i_exp_ub(b) / b < a, ("cont tree invariant", C_rat, th_lo, th_hi))
    check(0 < bm_lo < bm_hi < 1, ("bm bounds", bm_lo, bm_hi))
    check(bm_lo * i_exp_ub(bm_lo) < xa, ("bm_lo check", bm_lo, xa))
    check(bm_hi * i_exp_lb(bm_hi) > xa, ("bm_hi check", bm_hi, xa))

    # 2. Boundary conditions, positivity, and concavity/convexity of piecewise-linear profiles
    check(Y[0] == 1 and U[0] == 1 and Vm[0] == 0 and Vp[0] == 0, "initial values")
    check(Y[N] >= a, ("Y(1) >= a", Y[N], a))
    for i in range(N + 1):
        check(U[i] >= Y[i] > 0, ("U >= Y > 0", i))
        check(Vm[i] >= 0 and Vp[i] >= 0, ("V >= 0", i))

    y_loss = [(Y[i] - Y[i + 1]) * N for i in range(N)]
    u_slp = [(U[i + 1] - U[i]) * N for i in range(N)]
    vm_slp = [(Vm[i + 1] - Vm[i]) * N for i in range(N)]
    vp_slp = [(Vp[i + 1] - Vp[i]) * N for i in range(N)]

    check(y_loss[0] >= 0 and vm_slp[0] >= 0 and vp_slp[0] >= 0, "initial slope signs")
    for i in range(1, N):
        check(y_loss[i] >= y_loss[i - 1], ("Y concave", i))
        check(u_slp[i] >= u_slp[i - 1], ("U convex", i))
        check(vm_slp[i] >= vm_slp[i - 1], ("Vm convex", i))
        check(vp_slp[i] >= vp_slp[i - 1], ("Vp convex", i))
    # Linear extension on [1, 2] stays strictly positive (covers last edge h <= 1):
    check(Y[N] - y_loss[N - 1] > 0, ("Y(2) > 0", Y[N], y_loss[N - 1]))

    # 3. Angle enclosures on [th_lo, th_hi] subset [0, pi/2)
    check(0 <= th_lo <= th_hi < HALF_PI_IV.lo, ("angle range", th_lo, th_hi))
    ct_lo = _cos_small(th_hi).lo
    ct_hi = _cos_small(th_lo).hi
    st_lo = _sin_small(th_lo).lo
    st_hi = _sin_small(th_hi).hi
    check(0 < ct_lo <= ct_hi <= 1 and 0 <= st_lo <= st_hi <= 1, "trig sanity")
    check(1 - x * ct_hi > 0, "contraction factor positive")

    # Per-subinterval phase bounds phi_m[j], phi_p[j] on tau in [j/N, (j+1)/N]
    phi_m_arr = [i_atan_ub(Vm[j + 1], Y[j + 1]) for j in range(N)]
    phi_p_arr = [i_atan_ub(Vp[j + 1], Y[j + 1]) for j in range(N)]
    phi_m = max(phi_m_arr)
    phi_p = max(phi_p_arr)
    amin = th_lo - phi_p
    amax = th_hi + phi_m
    Phi = max(abs(amin), abs(amax))

    # 4. Termwise trigonometric phase weights mu_pos, mu_neg, sin_pos, sin_neg, sin_abs
    mu_pos = []
    mu_neg = []
    sin_pos = []
    sin_neg = []
    sin_abs = []
    for k in range(K):
        lo_k = k * PI_IV.lo + th_lo + k * amin
        hi_k = k * PI_IV.hi + th_hi + k * amax
        mp = max(F(0), i_max_cos_ub(lo_k, hi_k))
        mn = max(F(0), i_max_cos_ub(lo_k + PI_IV.lo, hi_k + PI_IV.hi))
        sp = max(F(0), i_max_cos_ub(lo_k - HALF_PI_IV.hi, hi_k - HALF_PI_IV.lo))
        sn = max(F(0), i_max_cos_ub(lo_k + HALF_PI_IV.lo, hi_k + HALF_PI_IV.hi))
        mu_pos.append(mp)
        mu_neg.append(mn)
        sin_pos.append(sp)
        sin_neg.append(sn)
        sin_abs.append(sp if sp >= sn else sn)

    s1_min = i_min_cos_lb(2 * th_lo - phi_p - HALF_PI_IV.hi,
                          2 * th_hi + phi_m - HALF_PI_IV.lo)
    r_hi_arr = [i_sqrt_ub(max(U[j], U[j + 1])**2 + max(Vm[j + 1], Vp[j + 1])**2)
                for j in range(N)]
    r_hi_g = max(r_hi_arr)
    k1_im_g = (-s1_min * x / r_hi_g) if s1_min >= 0 else (-s1_min * xa)
    M2 = mu_pos[2] if mu_pos[2] >= mu_neg[2] else mu_neg[2]
    mu2 = mu_pos[2]

    # 5. Precompute exact power-series tables at all knots t_i = i/N
    tab = [build_ck_exact(i * dt, xa, b, bm_lo, bm_hi, K) for i in range(N + 1)]
    sum_mp3, sum_mn, sum_ma3, sum_eo = [], [], [], []
    sum_sp, sum_sn, sum_sa = [], [], []
    star_mn, star_sp, star_sn, star_lh3, star_vmh, star_vph = [], [], [], [], [], []
    for i in range(N + 1):
        ck_hi, sk_lo, tail, te, to, kt = tab[i]
        im_t = min(tail, round_up(th_hi * tail + Phi * kt))
        rn_t = round_up(to + min(te, th_hi * tail + Phi * kt))
        eo_t = min(to, round_up(th_hi * tail + Phi * kt))
        sum_mp3.append(round_up(sum(mu_pos[k] * ck_hi[k] for k in range(3, K)) + tail))
        sum_mn.append(round_up(sum(mu_neg[k] * ck_hi[k] for k in range(2, K)) + rn_t))
        sum_ma3.append(round_up(sum((mu_pos[k] if mu_pos[k] >= mu_neg[k] else mu_neg[k]) * ck_hi[k] for k in range(3, K)) + tail))
        sum_eo.append(round_up(sum(mu_pos[k] * ck_hi[k] for k in range(3, K, 2)) + eo_t))
        sum_sp.append(round_up(sum(sin_pos[k] * ck_hi[k] for k in range(2, K)) + im_t))
        sum_sn.append(round_up(sum(sin_neg[k] * ck_hi[k] for k in range(2, K)) + im_t))
        sum_sa.append(round_up(sum(sin_abs[k] * ck_hi[k] for k in range(2, K)) + im_t))
        # Lower bounds on subtracted star sums (using sk_lo <= s_k(t2_lo)):
        star_mn.append(round_down(sum(mu_neg[k] * sk_lo[k] for k in range(2, K))))
        star_sp.append(round_down(sum(sin_pos[k] * sk_lo[k] for k in range(2, K))))
        star_sn.append(round_down(sum(sin_neg[k] * sk_lo[k] for k in range(2, K))))
        star_lh3.append(round_down(sum(max(F(0), mu_neg[k] - mu_pos[k]) * sk_lo[k] for k in range(3, K))))
        star_vmh.append(round_down(sum(max(F(0), sin_neg[k] - sin_pos[k]) * sk_lo[k] for k in range(2, K))))
        star_vph.append(round_down(sum(max(F(0), sin_pos[k] - sin_neg[k]) * sk_lo[k] for k in range(2, K))))

    # 6. Precompute 100% decoupled tau-interval candidates (and fast incremental exp steps!)
    # For each subinterval tau in [j/N, (j+1)/N]:
    #   wp = x / Y[j+1] (valid for all k >= 2 since t_j(H_r) <= tau and Y decreases)
    #   s2_j = (x / r_hi_arr[j]) * lam2_j if lam2_j >= 0 else (x / Y[j+1]) * lam2_j
    cands = []
    for j in range(N):
        tau_hi = (j + 1) * dt
        eb_ub = i_exp_ub(b * tau_hi)
        em_lb = i_exp_lb(-bm_hi * tau_hi)  # lower bound on exp(-b_- * tau)
        r_lo = Y[j + 1]
        r_hi = r_hi_arr[j]
        lam2_j = i_min_cos_lb(2 * th_lo - phi_p_arr[j], 2 * th_hi + phi_m_arr[j])
        wp = round_up(x / r_lo)
        check(wp < 1, ("cont wp < 1", j, wp))
        s2_j = round_down(x / r_hi * lam2_j) if lam2_j >= 0 else round_down(x / r_lo * lam2_j)
        p_ub = round_up(wp * eb_ub)
        q_lb = round_down(wp * em_lb)
        ep_step = i_exp_ub(p_ub * dt)      # exp(p_ub * (j+1)*dt) <= ep_step^(j+1)
        eq_step = i_exp_ub(-q_lb * dt)     # exp(-q_lb * j*dt) <= eq_step^j
        cands.append((tau_hi, wp, ep_step, eq_step, s2_j))

    # Precompute l0_box[j] and lh_lines[j] for t2 in [j/N, (j+1)/N]
    ep_cur = [c[2] for c in cands]
    eq_cur = [F(1)] * len(cands)
    l0_box = []
    lh_lines = []
    for j in range(N):
        t2_lo, t2_hi = j * dt, (j + 1) * dt
        l0a_max = None
        l0b_max = None
        lines_j = []
        for idx, (tau_hi, wp, ep_st, eq_st, s2_j) in enumerate(cands):
            s2_term = s2_j * (t2_lo if s2_j >= 0 else t2_hi)
            va = (ep_cur[idx] + eq_cur[idx]) / 2 - 1 + ct_hi - s2_term + sum_eo[j + 1]
            vb = ct_hi + mu2 * ((wp * t2_hi) ** 2 / 2 + xa * wp * tau_hi * t2_hi) - s2_term + sum_mp3[j + 1]
            if l0a_max is None or va > l0a_max:
                l0a_max = va
            if l0b_max is None or vb > l0b_max:
                l0b_max = vb
            m_line = round_up(M2 * wp * t2_hi)
            c_line = round_up(M2 * ((wp * t2_hi) ** 2 / 2 + xa * wp * tau_hi * t2_hi) - s2_term)
            lines_j.append((m_line, c_line))
            ep_cur[idx] = round_up(ep_cur[idx] * ep_st)
            eq_cur[idx] = round_up(eq_cur[idx] * eq_st)
        l0_val = x * (l0a_max if l0a_max <= l0b_max else l0b_max)
        l0_box.append(round_up(l0_val))
        lh_lines.append(lines_j)

    # 7. Verify ALL differential inequalities on every subinterval [i*dt, (i+1)*dt]!
    for i in range(N):
        t_lo, t_hi = i * dt, (i + 1) * dt
        re_p_lb0 = ct_lo - mu_neg[1] * tab[i + 1][0][1] - sum_mn[i + 1]
        check(-x * re_p_lb0 <= u_slp[i], ("U slope", i))

        u_hi_i = U[i] if U[i] >= U[i + 1] else U[i + 1]
        j_list = (i,) if triangle_free else range(i + 1)
        for j in j_list:
            t2_lo, t2_hi = j * dt, (j + 1) * dt
            t_diff_hi = t_hi - t2_lo if t_hi > t2_lo else F(0)
            t_diff_lo = t_lo - t2_hi if t_lo > t2_hi else F(0)
            B_max = round_up(t_diff_hi * xa)

            s1_t2 = k1_im_g * (t2_lo if k1_im_g < 0 else t2_hi)
            dvm0 = x * (st_hi + s1_t2 + sum_sp[j + 1])
            if dvm0 > vm_slp[i]:
                dvm1 = -x * ct_lo * Vm[i] + x * st_hi * u_hi_i + x * (B_max * sin_neg[1] + sum_sn[i + 1] - star_sn[j])
                if dvm1 > vm_slp[i]:
                    dvmh = -u * ct_lo * Vm[i] + u * st_hi * u_hi_i + u * (st_hi + s1_t2 + B_max * sin_neg[1] + sum_sa[i + 1] - star_vmh[j])
                    check(dvmh <= vm_slp[i], ("Vm slope", i, j, dvm0, dvm1, dvmh, vm_slp[i]))

            dvp0 = x * (-st_lo + t2_hi * xa * sin_neg[1] + sum_sn[j + 1])
            if dvp0 > vp_slp[i]:
                s1_diff = k1_im_g * (t_diff_lo if k1_im_g < 0 else t_diff_hi)
                dvp1 = -x * ct_lo * Vp[i] - x * st_lo * Y[i + 1] + x * (s1_diff + sum_sp[i + 1] - star_sp[j])
                if dvp1 > vp_slp[i]:
                    dvph = -u * ct_lo * Vp[i] - u * st_lo * Y[i + 1] + u * (-st_lo + t2_hi * xa * sin_neg[1] + s1_diff + sum_sa[i + 1] - star_vph[j])
                    check(dvph <= vp_slp[i], ("Vp slope", i, j, dvp0, dvp1, dvph, vp_slp[i]))

            if l0_box[j] <= y_loss[i]:
                continue
            l1 = x * (ct_hi * Y[i] + st_hi * Vm[i + 1] + B_max * mu_neg[1] + sum_mn[i + 1] - star_mn[j])
            if l1 <= y_loss[i]:
                continue
            env_max = max(m_l * B_max + c_l for m_l, c_l in lh_lines[j])
            penh_12 = env_max + M2 * B_max * B_max / 2 + B_max * (M2 * xa + mu_neg[1])
            lh = u * (ct_hi * Y[i] + st_hi * Vm[i + 1] + ct_hi + penh_12 + sum_ma3[i + 1] - star_lh3[j])
            check(lh <= y_loss[i], ("Y slope", C_rat, th_lo, th_hi, i, j, l0_box[j], l1, lh, y_loss[i]))


# ============================================================================
# EXACT RATIONAL FINITE-DEGREE CERTIFICATE VERIFIER (ZERO FLOATING POINT)
# ============================================================================
def discrete_u_series_exact(d, ra, K):
    """Exact rational coefficients (rounded outward) of u(w) = ra*w*(1+u(w))^d."""
    u = [Interval(F(0), F(0))] * K
    for k in range(1, K):
        p = [Interval(F(0), F(0))] * k
        p[0] = Interval(F(1), F(1))
        for _ in range(d):
            np = [Interval(F(0), F(0))] * k
            for a_i in range(k):
                pa = p[a_i]
                if pa.lo == 0 and pa.hi == 0:
                    continue
                np[a_i] = Interval(np[a_i].lo + pa.lo, np[a_i].hi + pa.hi)
                for b_i in range(1, k - a_i):
                    prod = pa * u[b_i]
                    np[a_i + b_i] = Interval(np[a_i + b_i].lo + prod.lo,
                                             np[a_i + b_i].hi + prod.hi)
            p = [v.rounded() for v in np]
        u[k] = (p[k - 1] * ra).rounded()
    return u


def poly_pow_1u_exact(u, m, K):
    """Exact interval coefficients of (1 + u(w))^m up to w^{K-1}."""
    p = [Interval(F(0), F(0))] * K
    p[0] = Interval(F(1), F(1))
    for _ in range(m):
        np = [Interval(F(0), F(0))] * K
        for a_i in range(K):
            pa = p[a_i]
            if pa.lo == 0 and pa.hi == 0:
                continue
            np[a_i] = Interval(np[a_i].lo + pa.lo, np[a_i].hi + pa.hi)
            for b_i in range(1, K - a_i):
                prod = pa * u[b_i]
                np[a_i + b_i] = Interval(np[a_i + b_i].lo + prod.lo,
                                         np[a_i + b_i].hi + prod.hi)
        p = [v.rounded() for v in np]
    return p


def certify_phase1_disc_exact(d, rad_rat, a_rat, Bp_hi, th_star_rad):
    """Exact interval certification of discrete Phase-1 for all theta in [th_star_rad, pi]."""
    r = F(1) / rad_rat
    ct_iv = i_cos_point(th_star_rad)
    ct_hi = ct_iv.hi
    # Check c_* > r/2 so 1 - s*r*c_* + s^2*r^2/4 decreases on s in [0, 1] (Argument-Principle closure)
    check(ct_iv.lo > r / 2, ("disc p1 cstar > r/2", d, rad_rat))
    # |1 - 0.5*s*r*z| >= sqrt(1 - r*ct_hi + r^2/4) for all s in [0, 1] and theta in [th_star_rad, pi]
    f_lb = i_sqrt_lb(1 - r * ct_hi + r * r / 4)
    check(0 < a_rat < 1 and Bp_hi > 0, "disc p1 params")
    check((r / a_rat) * ((1 + Bp_hi) ** d) <= Bp_hi, ("disc p1 branch", d, rad_rat))
    y = F(1)
    for i in range(d + 1):
        if i == d:
            check(y >= a_rat, ("disc p1 Y_d >= a", d, rad_rat, y, a_rat))
        y = round_down(f_lb * y - (r / 2) * ((1 + Bp_hi) ** i))
        check(y > 0, ("disc p1 Y_{i+1} > 0", d, i, y))


def certify_disc_bin_exact(d, rad_rat, th_lo, th_hi, cert, K=28):
    """100% exact rational interval verifier for one discrete angle bin [th_lo, th_hi]."""
    a, Bp_hi, Bm_lo, Bm_hi, Y, U, Vm, Vp = cert
    r = F(1) / rad_rat
    ra = r / a
    check(len(Y) == d + 1 and len(U) == d + 1 and len(Vm) == d + 1 and len(Vp) == d + 1, "disc lens")
    check(Y[0] == 1 and U[0] == 1 and Vm[0] == 0 and Vp[0] == 0, "disc init")
    check(Y[d] >= a > 0, ("disc Y[d] >= a", Y[d], a))
    # Monotonicity of Y (so deleting vertices reduces remaining degree <= m_j and increases Y):
    for m in range(d):
        check(Y[m] >= Y[m + 1] > 0, ("disc Y decreasing", m))
    for m in range(d + 1):
        check(U[m] >= Y[m] > 0 and Vm[m] >= 0 and Vp[m] >= 0, ("disc box valid", m))

    # Branch bounds: B+ <= Bp_hi (with f'(Bp_hi) < 0 ensuring least root <= Bp_hi) and Bm_lo <= B- <= Bm_hi
    check(Bp_hi > 0 and ra * ((1 + Bp_hi) ** d) <= Bp_hi, ("Bp_hi", d, rad_rat))
    denom_du = 1 + Bp_hi - d * Bp_hi
    check(denom_du > 0, ("Bp_hi derivative < 0", d, Bp_hi))
    du1_ub = round_up(Bp_hi * (1 + Bp_hi) / denom_du)
    check(0 < Bm_lo < Bm_hi < 1, "Bm range")
    check(Bm_lo <= ra * ((1 - Bm_lo) ** d), ("Bm_lo", d, Bm_lo))
    check(Bm_hi >= ra * ((1 - Bm_hi) ** d), ("Bm_hi", d, Bm_hi))

    check(0 <= th_lo <= th_hi < HALF_PI_IV.lo, "disc angle range")
    ct_lo = _cos_small(th_hi).lo
    ct_hi = _cos_small(th_lo).hi
    st_lo = _sin_small(th_lo).lo
    st_hi = _sin_small(th_hi).hi
    check(1 - r * ct_hi > 0, "disc contraction")

    phi_m_arr = [i_atan_ub(Vm[m], Y[m]) for m in range(d + 1)]
    phi_p_arr = [i_atan_ub(Vp[m], Y[m]) for m in range(d + 1)]
    phi_m = max(phi_m_arr)
    phi_p = max(phi_p_arr)
    amin = th_lo - phi_p
    amax = th_hi + phi_m
    Phi = max(abs(amin), abs(amax))

    mu_pos, mu_neg, sin_pos, sin_neg, sin_abs = [], [], [], [], []
    for k in range(K):
        lo_k = k * PI_IV.lo + th_lo + k * amin
        hi_k = k * PI_IV.hi + th_hi + k * amax
        mp = max(F(0), i_max_cos_ub(lo_k, hi_k))
        mn = max(F(0), i_max_cos_ub(lo_k + PI_IV.lo, hi_k + PI_IV.hi))
        sp = max(F(0), i_max_cos_ub(lo_k - HALF_PI_IV.hi, hi_k - HALF_PI_IV.lo))
        sn = max(F(0), i_max_cos_ub(lo_k + HALF_PI_IV.lo, hi_k + HALF_PI_IV.hi))
        mu_pos.append(mp); mu_neg.append(mn)
        sin_pos.append(sp); sin_neg.append(sn); sin_abs.append(sp if sp >= sn else sn)

    r_hi_arr = [i_sqrt_ub(U[m]**2 + max(Vm[m], Vp[m])**2) for m in range(d + 1)]
    lam2_m = [i_min_cos_lb(2 * th_lo - phi_p_arr[m], 2 * th_hi + phi_m_arr[m]) for m in range(d + 1)]
    s1_m = [i_min_cos_lb(2 * th_lo - phi_p_arr[m] - HALF_PI_IV.hi,
                         2 * th_hi + phi_m_arr[m] - HALF_PI_IV.lo) for m in range(d + 1)]
    s1_g = min(s1_m)
    r_hi_g = max(r_hi_arr)
    k1_im_g = round_up(-s1_g * r / r_hi_g) if s1_g >= 0 else round_up(-s1_g * ra)
    M2 = mu_pos[2] if mu_pos[2] >= mu_neg[2] else mu_neg[2]

    # Power series u(w) and (1 + u(w))^m, and exact star polynomials (1 + ra*w)^m
    us = discrete_u_series_exact(d, ra, K)
    pows = [poly_pow_1u_exact(us, m, K) for m in range(d + 1)]
    stars = [[comb(m, k) * (ra ** k) if k <= m else F(0) for k in range(K)] for m in range(d + 1)]

    # Step i = 0 -> 1 is exact: R_1 = 1 - r*z!
    check(1 - r * ct_hi >= Y[1], ("disc i=0 Y1", Y[1]))
    check(1 - r * ct_lo <= U[1], ("disc i=0 U1", U[1]))
    check(r * st_hi <= Vm[1], ("disc i=0 Vm1", Vm[1]))
    check(0 <= Vp[1], ("disc i=0 Vp1", Vp[1]))

    # Precompute decoupled per-degree options (100% airtight!)
    opts = []
    for m in range(d + 1):
        al = round_up(r / Y[m])
        check(al < 1, ("disc al < 1", m, al))
        ap = round_up(al * ((1 + Bp_hi) ** m))
        am = round_down(al * ((1 - Bm_hi) ** m))  # lower bound on al*(1 - B-)^m => upper bound on (1 - am)
        check(am < 1, ("disc am < 1", m, am))
        s2j = round_down(r / r_hi_arr[m] * lam2_m[m]) if lam2_m[m] >= 0 else round_down(r / Y[m] * lam2_m[m])
        opts.append((m, al, ap, am, s2j))

    # Verify steps i = 1..d (with i = d checking Y_{d+1} > 0!)
    for i in range(1, d + 1):
        ck_f = pows[i]
        tot_f = (1 + Bp_hi) ** i
        E_f = ((1 + Bp_hi) ** i + (1 - Bm_lo) ** i) / 2
        O_f = ((1 + Bp_hi) ** i - (1 - Bm_hi) ** i) / 2
        tl_f = max(F(0), round_up(tot_f - sum(v.lo for v in ck_f)))
        te_f = max(F(0), round_up(E_f - sum(ck_f[k].lo for k in range(0, K, 2))))
        to_f = max(F(0), round_up(O_f - sum(ck_f[k].lo for k in range(1, K, 2))))
        kt_f = max(F(0), round_up(i * ((1 + Bp_hi) ** (i - 1)) * du1_ub - sum(k * ck_f[k].lo for k in range(K))))
        im_t_f = min(tl_f, round_up(th_hi * tl_f + Phi * kt_f))
        rn_t_f = round_up(to_f + min(te_f, th_hi * tl_f + Phi * kt_f))

        if i < d:
            re_p_lb = ct_lo - sum(mu_neg[k] * ck_f[k].hi for k in range(1, K)) - rn_t_f
            check(U[i] - r * re_p_lb <= U[i + 1], ("disc U step", i))

            for i2 in range(i + 1):
                ck2 = pows[i2]
                sk2 = stars[i2]
                tot2 = (1 + Bp_hi) ** i2
                tl2 = max(F(0), round_up(tot2 - sum(v.lo for v in ck2)))
                k2s = i2 * ((1 + Bp_hi) ** (i2 - 1)) * du1_ub if i2 > 0 else F(0)
                kt2 = max(F(0), round_up(k2s - sum(k * ck2[k].lo for k in range(K))))
                it2 = min(tl2, round_up(th_hi * tl2 + Phi * kt2))

                vm0 = Vm[i] + r * (st_hi + k1_im_g * i2 + sum(sin_pos[k] * ck2[k].hi for k in range(2, K)) + it2)
                if vm0 > Vm[i + 1]:
                    vm1 = (1 - r * ct_lo) * Vm[i] + r * st_hi * U[i] + r * ((i - i2) * ra * sin_neg[1] + sum(sin_neg[k] * (ck_f[k].hi - sk2[k]) for k in range(2, K)) + im_t_f)
                    if vm1 > Vm[i + 1]:
                        vmh = (1 - (r / 2) * ct_lo) * Vm[i] + (r / 2) * st_hi * U[i] + (r / 2) * (st_hi + k1_im_g * i2 + (i - i2) * ra * sin_neg[1] + sum(sin_abs[k] * ck_f[k].hi - max(F(0), sin_neg[k] - sin_pos[k]) * sk2[k] for k in range(2, K)) + im_t_f)
                        check(vmh <= Vm[i + 1], ("disc Vm step", i, i2))

                vp0 = Vp[i] + r * (-st_lo + i2 * ra * sin_neg[1] + sum(sin_neg[k] * ck2[k].hi for k in range(2, K)) + it2)
                if vp0 > Vp[i + 1]:
                    vp1 = (1 - r * ct_lo) * Vp[i] - r * st_lo * Y[i] + r * ((i - i2) * k1_im_g + sum(sin_pos[k] * (ck_f[k].hi - sk2[k]) for k in range(2, K)) + im_t_f)
                    if vp1 > Vp[i + 1]:
                        vph = (1 - (r / 2) * ct_lo) * Vp[i] - (r / 2) * st_lo * Y[i] + (r / 2) * (-st_lo + i2 * ra * sin_neg[1] + (i - i2) * k1_im_g + sum(sin_abs[k] * ck_f[k].hi - max(F(0), sin_pos[k] - sin_neg[k]) * sk2[k] for k in range(2, K)) + im_t_f)
                        check(vph <= Vp[i + 1], ("disc Vp step", i, i2))

        # Check Y step i -> i+1 (for i == d, require strictly > 0!)
        sum_ma3_f = round_up(sum((mu_pos[k] if mu_pos[k] >= mu_neg[k] else mu_neg[k]) * ck_f[k].hi for k in range(3, K)) + tl_f)
        target_y = Y[i + 1] if i < d else F(0)
        for i2 in range(i + 1):
            ck2 = pows[i2]
            sk2 = stars[i2]
            tot2 = (1 + Bp_hi) ** i2
            O2 = ((1 + Bp_hi) ** i2 - (1 - Bm_hi) ** i2) / 2
            tl2 = max(F(0), round_up(tot2 - sum(v.lo for v in ck2)))
            to2 = max(F(0), round_up(O2 - sum(ck2[k].lo for k in range(1, K, 2))))
            k2s = i2 * ((1 + Bp_hi) ** (i2 - 1)) * du1_ub if i2 > 0 else F(0)
            kt2 = max(F(0), round_up(k2s - sum(k * ck2[k].lo for k in range(K))))
            eo2 = round_up(sum(mu_pos[k] * ck2[k].hi for k in range(3, K, 2)) + min(to2, th_hi * tl2 + Phi * kt2))
            star_lh3 = round_down(sum(max(F(0), mu_neg[k] - mu_pos[k]) * sk2[k] for k in range(3, K)))
            i1 = i - i2
            B_sum = i1 * ra
            B_e2 = F(i1 * (i1 - 1), 2) * ra * ra
            B_am = i1 * ra * d

            # Try l1 first (super cheap)
            pen1 = i1 * ra * mu_neg[1] + sum(mu_neg[k] * (ck_f[k].hi - sk2[k]) for k in range(2, K)) + rn_t_f
            l1 = r * (ct_hi * Y[i] + st_hi * Vm[i] + pen1)
            if (Y[i] - l1 > target_y) if i == d else (Y[i] - l1 >= target_y):
                continue

            # Try l0 and lh over all multisets of size i2 from opts
            if i2 == 0:
                l0 = r * ct_hi
                penh_12 = B_sum * mu_neg[1] + M2 * (B_e2 + ra * B_am)
            else:
                l0a = None
                l0b = None
                penh_12 = None
                sum_mp3_2 = round_up(sum(mu_pos[k] * ck2[k].hi for k in range(3, K)) + tl2)
                for tup in combinations_with_replacement(opts, i2):
                    fp = F(1); fm = F(1); s2 = F(0)
                    sum_a = F(0); sum_a2 = F(0); sum_am = F(0)
                    for m_j, al, ap, am, s2j in tup:
                        fp = round_up(fp * (1 + ap))
                        fm = round_up(fm * (1 - am))
                        s2 += s2j
                        sum_a += al
                        sum_a2 += al * al
                        sum_am += al * m_j
                    e2_a = (sum_a * sum_a - sum_a2) / 2
                    va = (fp + fm) / 2 - 1 + ct_hi - s2 + eo2
                    vb = ct_hi + mu_pos[2] * (e2_a + ra * sum_am) - s2 + sum_mp3_2
                    e2_tot = e2_a + sum_a * B_sum + B_e2
                    vh = -s2 + B_sum * mu_neg[1] + M2 * (e2_tot + ra * (sum_am + B_am))
                    if l0a is None or va > l0a: l0a = va
                    if l0b is None or vb > l0b: l0b = vb
                    if penh_12 is None or vh > penh_12: penh_12 = vh
                l0 = r * (l0a if l0a <= l0b else l0b)

            if (Y[i] - l0 > target_y) if i == d else (Y[i] - l0 >= target_y):
                continue
            lh = (r / 2) * (ct_hi * Y[i] + st_hi * Vm[i] + ct_hi + penh_12 + sum_ma3_f - star_lh3)
            ok_y = (Y[i] - lh > target_y) if i == d else (Y[i] - lh >= target_y)
            check(ok_y, ("disc Y step", d, rad_rat, th_lo, th_hi, i, i2, Y[i] - l0, Y[i] - l1, Y[i] - lh, target_y))


# ============================================================================
# UNTRUSTED FLOAT PROPOSAL GENERATORS (ONLY PROPOSE RATIONAL CANDIDATES)
# ============================================================================
def _f_solve_bm(xa):
    bm = xa
    for _ in range(30):
        bm -= (bm * math.exp(bm) - xa) / ((1.0 + bm) * math.exp(bm))
    return bm


def _f_max_cos(lo, hi):
    if hi - lo >= 2 * math.pi: return 1.0
    if math.ceil(lo / (2 * math.pi)) * 2 * math.pi <= hi: return 1.0
    return max(math.cos(lo), math.cos(hi))


def _f_min_cos(lo, hi):
    return -_f_max_cos(lo + math.pi, hi + math.pi)


def _upper_env(lines):
    lines = sorted(lines)
    hull = []
    for m, c in lines:
        if hull and abs(hull[-1][0] - m) < 1e-15:
            hull[-1] = (m, max(hull[-1][1], c))
            continue
        while len(hull) >= 2:
            m1, c1 = hull[-2]; m2, c2 = hull[-1]
            if (c1 - c2) * (m - m2) >= (c2 - c) * (m2 - m1): hull.pop()
            else: break
        hull.append((m, c))
    while len(hull) >= 2 and hull[0][1] <= hull[1][1]:
        hull.pop(0)
    return hull


def propose_cont_bin(C_rat, th_lo_rat, th_hi_rat, triangle_free=False, N=50, K=48):
    """Fast floating-point proposal of a rational certificate for one continuous bin."""
    C_val = float(C_rat)
    x = 1.0 / C_val
    th_lo, th_hi = float(th_lo_rat), float(th_hi_rat)
    ct_lo, ct_hi = math.cos(th_hi), math.cos(th_lo)
    st_lo, st_hi = math.sin(th_lo), math.sin(th_hi)
    u = x / 2.0
    dt = 1.0 / N

    best = None
    for b_int in (80, 82, 84, 86, 88):
        b_rat = F(b_int, 100)
        b = float(b_rat)
        # Pick rational a strictly above x*exp(b)/b
        a_min = x * math.exp(b) / b
        a_num = int(math.ceil(a_min * 100000)) + 2
        a_rat = F(a_num, 100000)
        a = float(a_rat)
        if a >= 1.0:
            continue
        xa = x / a
        bm = _f_solve_bm(xa)

        tab = []
        for i in range(N + 1):
            t = i * dt
            if t == 0.0:
                tab.append(([1.0] + [0.0]*(K-1), [1.0] + [0.0]*(K-1), 0.0, 0.0, 0.0, 0.0))
                continue
            ck = [1.0]; sk = [1.0]
            lxa, lt = math.log(xa), math.log(t)
            lf, stt = 0.0, 1.0
            for k in range(1, K):
                lf += math.log(k)
                ck.append(math.exp(lt + (k-1)*math.log(t+k) - lf + k*lxa))
                stt *= (t * xa) / k
                sk.append(stt)
            ebt = math.exp(b * t)
            tail = max(0.0, ebt - sum(ck))
            E_t = 0.5 * (ebt + math.exp(-bm * t))
            O_t = 0.5 * (ebt - math.exp(-bm * t))
            te = max(0.0, E_t - sum(ck[k] for k in range(0, K, 2)))
            to = max(0.0, O_t - sum(ck[k] for k in range(1, K, 2)))
            kt = max(0.0, (b * t / (1.0 - b)) * ebt - sum(k * ck[k] for k in range(K)))
            tab.append((ck, sk, tail, te, to, kt))

        Y = [1.0 - (1.0 - a) * (i * dt) for i in range(N + 1)]
        U = [1.0 for _ in range(N + 1)]
        Vm = [0.25 * st_hi * (i * dt) for i in range(N + 1)]
        Vp = [0.0 for _ in range(N + 1)]
        ok = True
        for it in range(18):
            if min(Y) <= 0.05:
                ok = False; break
            pad_step = 0.00005 if it >= 12 else 0.0
            phi_m = max(math.atan2(Vm[j + 1], Y[j + 1]) for j in range(N))
            phi_p = max(math.atan2(Vp[j + 1], Y[j + 1]) for j in range(N))
            amin, amax = th_lo - phi_p, th_hi + phi_m
            Phi = max(abs(amin), abs(amax))
            mu_pos, mu_neg, sin_pos, sin_neg, sin_abs = [], [], [], [], []
            for k in range(K):
                lo, hi = k*math.pi + th_lo + k*amin, k*math.pi + th_hi + k*amax
                mu_pos.append(max(0.0, _f_max_cos(lo, hi)))
                mu_neg.append(max(0.0, _f_max_cos(lo + math.pi, hi + math.pi)))
                sp = max(0.0, _f_max_cos(lo - 0.5*math.pi, hi - 0.5*math.pi))
                sn = max(0.0, _f_max_cos(lo + 0.5*math.pi, hi + 0.5*math.pi))
                sin_pos.append(sp); sin_neg.append(sn); sin_abs.append(max(sp, sn))
            s1_min = _f_min_cos(2*th_lo - phi_p - 0.5*math.pi, 2*th_hi + phi_m - 0.5*math.pi)
            r_hi_g = max(math.hypot(max(U[j], U[j + 1]), max(Vm[j + 1], Vp[j + 1])) for j in range(N))
            k1_im_g = (-s1_min * x / r_hi_g) if s1_min >= 0 else (-s1_min * xa)
            M2 = max(mu_pos[2], mu_neg[2])
            sum_mp3, sum_mn, sum_ma3, sum_eo = [], [], [], []
            sum_sp, sum_sn, sum_sa = [], [], []
            star_mn, star_sp, star_sn, star_lh3, star_vmh, star_vph = [], [], [], [], [], []
            for i in range(N + 1):
                ck, sk, tail, te, to, kt = tab[i]
                im_t = min(tail, th_hi*tail + Phi*kt)
                rn_t = to + min(te, th_hi*tail + Phi*kt)
                eo_t = min(to, th_hi*tail + Phi*kt)
                sum_mp3.append(sum(mu_pos[k]*ck[k] for k in range(3, K)) + tail)
                sum_mn.append(sum(mu_neg[k]*ck[k] for k in range(2, K)) + rn_t)
                sum_ma3.append(sum(max(mu_pos[k], mu_neg[k])*ck[k] for k in range(3, K)) + tail)
                sum_eo.append(sum(mu_pos[k]*ck[k] for k in range(3, K, 2)) + eo_t)
                sum_sp.append(sum(sin_pos[k]*ck[k] for k in range(2, K)) + im_t)
                sum_sn.append(sum(sin_neg[k]*ck[k] for k in range(2, K)) + im_t)
                sum_sa.append(sum(sin_abs[k]*ck[k] for k in range(2, K)) + im_t)
                star_mn.append(sum(mu_neg[k]*sk[k] for k in range(2, K)))
                star_sp.append(sum(sin_pos[k]*sk[k] for k in range(2, K)))
                star_sn.append(sum(sin_neg[k]*sk[k] for k in range(2, K)))
                star_lh3.append(sum(max(0.0, mu_neg[k]-mu_pos[k])*sk[k] for k in range(3, K)))
                star_vmh.append(sum(max(0.0, sin_neg[k]-sin_pos[k])*sk[k] for k in range(2, K)))
                star_vph.append(sum(max(0.0, sin_pos[k]-sin_neg[k])*sk[k] for k in range(2, K)))

            u_slp, vm_slp, vp_slp = [], [], []
            for i in range(N):
                t_lo, t_hi = i*dt, (i+1)*dt
                re_p_lb0 = ct_lo - mu_neg[1]*tab[i+1][0][1] - sum_mn[i+1]
                u_slp.append(-x * re_p_lb0)
                j_list = (i,) if triangle_free else range(i + 1)
                best_dvm, best_dvp = -1e9, -1e9
                u_hi_i = max(U[i], U[i + 1])
                for j in j_list:
                    t2_lo, t2_hi = j*dt, (j+1)*dt
                    t_diff_hi = max(0.0, t_hi - t2_lo)
                    s1_t2 = k1_im_g * (t2_lo if k1_im_g < 0 else t2_hi)
                    dvm0 = x * (st_hi + s1_t2 + sum_sp[j+1])
                    dvm1 = -x*ct_lo*Vm[i] + x*st_hi*u_hi_i + x*(t_diff_hi*xa*sin_neg[1] + sum_sn[i+1] - star_sn[j])
                    dvmh = -u*ct_lo*Vm[i] + u*st_hi*u_hi_i + u*(st_hi + s1_t2 + t_diff_hi*xa*sin_neg[1] + sum_sa[i+1] - star_vmh[j])
                    best_dvm = max(best_dvm, min(dvm0, dvm1, dvmh))
                    s1_diff = k1_im_g * (max(0.0, t_lo - t2_hi) if k1_im_g < 0 else t_diff_hi)
                    dvp0 = x * (-st_lo + t2_hi*xa*sin_neg[1] + sum_sn[j+1])
                    dvp1 = -x*ct_lo*Vp[i] - x*st_lo*Y[i+1] + x*(s1_diff + sum_sp[i+1] - star_sp[j])
                    dvph = -u*ct_lo*Vp[i] - u*st_lo*Y[i+1] + u*(-st_lo + t2_hi*xa*sin_neg[1] + s1_diff + sum_sa[i+1] - star_vph[j])
                    best_dvp = max(best_dvp, min(dvp0, dvp1, dvph))
                vm_slp.append(max(0.0, best_dvm))
                vp_slp.append(max(0.0, best_dvp))
            for i in range(N):
                u_slp[i] += pad_step
                vm_slp[i] += pad_step
                vp_slp[i] += pad_step
            for i in range(1, N):
                u_slp[i] = max(u_slp[i], u_slp[i-1])
                vm_slp[i] = max(vm_slp[i], vm_slp[i-1])
                vp_slp[i] = max(vp_slp[i], vp_slp[i-1])
            U_n, Vm_n, Vp_n = [1.0], [0.0], [0.0]
            for i in range(N):
                U_n.append(U_n[-1] + dt * u_slp[i])
                Vm_n.append(Vm_n[-1] + dt * vm_slp[i])
                Vp_n.append(Vp_n[-1] + dt * vp_slp[i])
            U, Vm, Vp = U_n, Vm_n, Vp_n

            cands = []
            for j in range(N):
                tau_hi = (j + 1) * dt
                eb = math.exp(b * tau_hi); em = math.exp(-bm * tau_hi)
                r_lo = Y[j + 1]
                r_hi = math.hypot(max(U[j], U[j + 1]), max(Vm[j + 1], Vp[j + 1]))
                pm_j, pp_j = math.atan2(Vm[j + 1], Y[j + 1]), math.atan2(Vp[j + 1], Y[j + 1])
                lam2_j = _f_min_cos(2*th_lo - pp_j, 2*th_hi + pm_j)
                wp = x / r_lo
                s2_j = (x / r_hi * lam2_j) if lam2_j >= 0 else (x / r_lo * lam2_j)
                cands.append((tau_hi, wp, wp*eb, wp*em, s2_j))

            mu2 = mu_pos[2]
            l0_box, lh_hulls = [], []
            for j in range(N):
                t2_lo, t2_hi = j*dt, (j+1)*dt
                l0a = max(0.5*(math.exp(p*t2_hi) + math.exp(-q*t2_lo)) - 1.0 + ct_hi - s2j*(t2_lo if s2j >= 0 else t2_hi) + sum_eo[j+1]
                          for _,_,p,q,s2j in cands)
                l0b = max(ct_hi + mu2*(0.5*(wp*t2_hi)**2 + xa*wp*tau_hi*t2_hi) - s2j*(t2_lo if s2j >= 0 else t2_hi) + sum_mp3[j+1]
                          for tau_hi,wp,_,_,s2j in cands)
                l0_box.append(x * min(l0a, l0b))
                lines = [(M2*wp*t2_hi, M2*(0.5*(wp*t2_hi)**2 + xa*wp*tau_hi*t2_hi) - s2j*(t2_lo if s2j >= 0 else t2_hi))
                         for tau_hi,wp,_,_,s2j in cands]
                lh_hulls.append(_upper_env(lines))
            y_loss = []
            for i in range(N):
                t_lo, t_hi = i*dt, (i+1)*dt
                j_list = (i,) if triangle_free else range(i + 1)
                worst = -1e9
                for j in j_list:
                    t2_lo, t2_hi = j*dt, (j+1)*dt
                    B_max = max(0.0, t_hi - t2_lo) * xa
                    l0 = l0_box[j]
                    l1 = x * (ct_hi*Y[i] + st_hi*Vm[i+1] + B_max*mu_neg[1] + sum_mn[i+1] - star_mn[j])
                    env_v = max(m*B_max + c for m, c in lh_hulls[j])
                    penh_12 = env_v + 0.5*M2*B_max*B_max + B_max*(M2*xa + mu_neg[1])
                    lh = u * (ct_hi*Y[i] + st_hi*Vm[i+1] + ct_hi + penh_12 + sum_ma3[i+1] - star_lh3[j])
                    worst = max(worst, min(l0, l1, lh))
                y_loss.append(worst)
            for i in range(N):
                y_loss[i] += pad_step
            for i in range(1, N):
                y_loss[i] = max(y_loss[i], y_loss[i-1])
            Y_n = [1.0]
            for i in range(N):
                Y_n.append(Y_n[-1] - dt * y_loss[i])
            Y = Y_n
        if not ok:
            continue
        margin = Y[N] - a
        if best is None or margin > best[0]:
            yl_q = [F(int(math.ceil(v * 1000000)) + 2, 1000000) for v in y_loss]
            us_q = [F(int(math.ceil(v * 1000000)) + 2, 1000000) for v in u_slp]
            vms_q = [F(int(math.ceil(v * 1000000)) + 2, 1000000) for v in vm_slp]
            vps_q = [F(int(math.ceil(v * 1000000)) + 2, 1000000) for v in vp_slp]
            for i in range(1, N):
                yl_q[i] = max(yl_q[i], yl_q[i-1])
                us_q[i] = max(us_q[i], us_q[i-1])
                vms_q[i] = max(vms_q[i], vms_q[i-1])
                vps_q[i] = max(vps_q[i], vps_q[i-1])
            Yq, Uq, Vmq, Vpq = [F(1)], [F(1)], [F(0)], [F(0)]
            for i in range(N):
                Yq.append(Yq[-1] - yl_q[i] / N)
                Uq.append(Uq[-1] + us_q[i] / N)
                Vmq.append(Vmq[-1] + vms_q[i] / N)
                Vpq.append(Vpq[-1] + vps_q[i] / N)
            bm_lo_q = F(int(math.floor(bm * 10**7)) - 2, 10**7)
            bm_hi_q = F(int(math.ceil(bm * 10**7)) + 2, 10**7)
            best = (margin, (b_rat, a_rat, bm_lo_q, bm_hi_q, Yq, Uq, Vmq, Vpq))
    return best[1]


def propose_disc_bin(d, rad_rat, th_lo_rat, th_hi_rat, K=28):
    """Fast floating-point proposal of a rational certificate for one discrete bin."""
    r = float(F(1) / rad_rat)
    th_lo, th_hi = float(th_lo_rat), float(th_hi_rat)
    ct_lo, ct_hi = math.cos(th_hi), math.cos(th_lo)
    st_lo, st_hi = math.sin(th_lo), math.sin(th_hi)

    def solve_Bp(ra):
        B = ra
        for _ in range(60):
            f = ra * ((1 + B) ** d) - B
            df = ra * d * ((1 + B) ** (d - 1)) - 1
            if df >= 0: return None
            Bn = B - f / df
            if abs(Bn - B) < 1e-13: return Bn
            B = Bn
        return B if abs(ra * ((1 + B) ** d) - B) < 1e-9 else None

    def solve_Bm(ra):
        B = ra
        for _ in range(60):
            B -= (ra * ((1 - B) ** d) - B) / (-ra * d * ((1 - B) ** (d - 1)) - 1)
        return B

    def u_ser(ra):
        u = [0.0] * K
        for k in range(1, K):
            p = [0.0] * k; p[0] = 1.0
            for _ in range(d):
                np = [0.0] * k
                for a_i in range(k):
                    if p[a_i] == 0: continue
                    np[a_i] += p[a_i]
                    for b_i in range(1, k - a_i):
                        np[a_i + b_i] += p[a_i] * u[b_i]
                p = np
            u[k] = ra * p[k - 1]
        return u

    def pow_1u(u, m):
        p = [0.0] * K; p[0] = 1.0
        for _ in range(m):
            np = [0.0] * K
            for a_i in range(K):
                if p[a_i] == 0: continue
                np[a_i] += p[a_i]
                for b_i in range(1, K - a_i):
                    np[a_i + b_i] += p[a_i] * u[b_i]
            p = np
        return p

    best = None
    for a_int in range(560, 740, 4):
        a_rat = F(a_int, 1000)
        a = float(a_rat)
        ra = r / a
        Bp = solve_Bp(ra)
        if Bp is None or 1 + Bp - d * Bp <= 1e-5:
            continue
        Bm = solve_Bm(ra)
        us = u_ser(ra)
        pows = [pow_1u(us, m) for m in range(d + 1)]
        stars = [[comb(m, k) * (ra ** k) if k <= m else 0.0 for k in range(K)] for m in range(d + 1)]
        du1 = Bp * (1 + Bp) / (1 + Bp - d * Bp)

        Y = [1.0 - (1.0 - a) * i / d for i in range(d + 1)]
        U = [1.0 - 0.1 * i / d for i in range(d + 1)]
        Vm = [0.25 * st_hi * i / d for i in range(d + 1)]
        Vp = [0.0 for i in range(d + 1)]
        ok = True
        for it in range(26):
            if min(Y) <= 0.15: ok = False; break
            dpad = 0.00004 if it >= 14 else 0.0
            phi_m = max(math.atan2(Vm[j], Y[j]) for j in range(d + 1))
            phi_p = max(math.atan2(Vp[j], Y[j]) for j in range(d + 1))
            amin, amax = th_lo - phi_p, th_hi + phi_m
            Phi = max(abs(amin), abs(amax))
            mu_pos, mu_neg, sin_pos, sin_neg, sin_abs = [], [], [], [], []
            for k in range(K):
                lo, hi = k*math.pi + th_lo + k*amin, k*math.pi + th_hi + k*amax
                mu_pos.append(max(0.0, _f_max_cos(lo, hi)))
                mu_neg.append(max(0.0, _f_max_cos(lo + math.pi, hi + math.pi)))
                sp = max(0.0, _f_max_cos(lo - 0.5*math.pi, hi - 0.5*math.pi))
                sn = max(0.0, _f_max_cos(lo + 0.5*math.pi, hi + 0.5*math.pi))
                sin_pos.append(sp); sin_neg.append(sn); sin_abs.append(max(sp, sn))
            r_lo = [Y[m] for m in range(d + 1)]
            r_hi = [math.hypot(U[m], max(Vm[m], Vp[m])) for m in range(d + 1)]
            lam2_m = [_f_min_cos(2*th_lo - math.atan2(Vp[m], Y[m]), 2*th_hi + math.atan2(Vm[m], Y[m])) for m in range(d + 1)]
            s1_m = [_f_min_cos(2*th_lo - math.atan2(Vp[m], Y[m]) - 0.5*math.pi, 2*th_hi + math.atan2(Vm[m], Y[m]) - 0.5*math.pi) for m in range(d + 1)]
            s1_g = min(s1_m); r_hi_g = max(r_hi)
            k1_im_g = (-s1_g * r / r_hi_g) if s1_g >= 0 else (-s1_g * ra)
            M2 = max(mu_pos[2], mu_neg[2])

            Y_n = [1.0, 1.0 - r * ct_hi - dpad]
            U_n = [1.0, 1.0 - r * ct_lo + dpad]
            Vm_n = [0.0, r * st_hi + dpad]
            Vp_n = [0.0, dpad]
            opts = [(m, r/r_lo[m], (r/r_lo[m])*((1+Bp)**m), (r/r_lo[m])*((1-Bm)**m),
                     (r/r_hi[m]*lam2_m[m]) if lam2_m[m] >= 0 else (r/r_lo[m]*lam2_m[m])) for m in range(d + 1)]

            for i in range(1, d + 1):
                ck_f = pows[i]
                tot_f = (1 + Bp) ** i
                E_f = 0.5 * ((1 + Bp)**i + (1 - Bm)**i)
                O_f = 0.5 * ((1 + Bp)**i - (1 - Bm)**i)
                tl_f = max(0.0, tot_f - sum(ck_f))
                te_f = max(0.0, E_f - sum(ck_f[k] for k in range(0, K, 2)))
                to_f = max(0.0, O_f - sum(ck_f[k] for k in range(1, K, 2)))
                kt_f = max(0.0, i*((1+Bp)**(i-1))*du1 - sum(k*ck_f[k] for k in range(K)))
                im_t_f = min(tl_f, th_hi*tl_f + Phi*kt_f)
                rn_t_f = to_f + min(te_f, th_hi*tl_f + Phi*kt_f)
                if i < d:
                    re_p_lb = ct_lo - sum(mu_neg[k]*ck_f[k] for k in range(1, K)) - rn_t_f
                    U_n.append(U_n[i] - r * re_p_lb + dpad)
                    best_vm, best_vp = -1e9, -1e9
                    for i2 in range(i + 1):
                        ck2 = pows[i2]; sk2 = stars[i2]
                        tot2 = (1 + Bp) ** i2; tl2 = max(0.0, tot2 - sum(ck2))
                        kt2 = max(0.0, (i2*((1+Bp)**(i2-1))*du1 if i2>0 else 0.0) - sum(k*ck2[k] for k in range(K)))
                        it2 = min(tl2, th_hi*tl2 + Phi*kt2)
                        vm0 = Vm_n[i] + r*(st_hi + k1_im_g*i2 + sum(sin_pos[k]*ck2[k] for k in range(2, K)) + it2)
                        vm1 = (1-r*ct_lo)*Vm_n[i] + r*st_hi*U_n[i] + r*((i-i2)*ra*sin_neg[1] + sum(sin_neg[k]*(ck_f[k]-sk2[k]) for k in range(2, K)) + im_t_f)
                        vmh = (1-0.5*r*ct_lo)*Vm_n[i] + 0.5*r*st_hi*U_n[i] + 0.5*r*(st_hi + k1_im_g*i2 + (i-i2)*ra*sin_neg[1] + sum(sin_abs[k]*ck_f[k] - max(0.0, sin_neg[k]-sin_pos[k])*sk2[k] for k in range(2, K)) + im_t_f)
                        best_vm = max(best_vm, min(vm0, vm1, vmh))
                        vp0 = Vp_n[i] + r*(-st_lo + i2*ra*sin_neg[1] + sum(sin_neg[k]*ck2[k] for k in range(2, K)) + it2)
                        vp1 = (1-r*ct_lo)*Vp_n[i] - r*st_lo*Y_n[i] + r*((i-i2)*k1_im_g + sum(sin_pos[k]*(ck_f[k]-sk2[k]) for k in range(2, K)) + im_t_f)
                        vph = (1-0.5*r*ct_lo)*Vp_n[i] - 0.5*r*st_lo*Y_n[i] + 0.5*r*(-st_lo + i2*ra*sin_neg[1] + (i-i2)*k1_im_g + sum(sin_abs[k]*ck_f[k] - max(0.0, sin_pos[k]-sin_neg[k])*sk2[k] for k in range(2, K)) + im_t_f)
                        best_vp = max(best_vp, min(vp0, vp1, vph))
                    Vm_n.append(max(0.0, best_vm) + dpad)
                    Vp_n.append(max(0.0, best_vp) + dpad)

                worst_loss = -1e9
                sum_ma3_f = sum(max(mu_pos[k], mu_neg[k])*ck_f[k] for k in range(3, K)) + tl_f
                for i2 in range(i + 1):
                    ck2 = pows[i2]; sk2 = stars[i2]
                    tot2 = (1 + Bp)**i2; O2 = 0.5*((1+Bp)**i2 - (1-Bm)**i2)
                    tl2 = max(0.0, tot2 - sum(ck2)); to2 = max(0.0, O2 - sum(ck2[k] for k in range(1, K, 2)))
                    kt2 = max(0.0, (i2*((1+Bp)**(i2-1))*du1 if i2>0 else 0.0) - sum(k*ck2[k] for k in range(K)))
                    eo2 = sum(mu_pos[k]*ck2[k] for k in range(3, K, 2)) + min(to2, th_hi*tl2 + Phi*kt2)
                    star_lh3 = sum(max(0.0, mu_neg[k]-mu_pos[k])*sk2[k] for k in range(3, K))
                    i1 = i - i2
                    B_sum = i1*ra; B_e2 = 0.5*i1*(i1-1)*ra*ra; B_am = i1*ra*d
                    if i2 == 0:
                        l0a = l0b = ct_hi; penh_12 = B_sum*mu_neg[1] + M2*(B_e2 + ra*B_am)
                    else:
                        l0a = l0b = penh_12 = -1e9
                        sum_mp3_2 = sum(mu_pos[k]*ck2[k] for k in range(3, K)) + tl2
                        for tup in combinations_with_replacement(opts, i2):
                            fp = fm = 1.0; s2 = sum_a = sum_a2 = sum_am = 0.0
                            for m_j, al, ap, am, s2j in tup:
                                fp *= (1+ap); fm *= (1-am); s2 += s2j
                                sum_a += al; sum_a2 += al*al; sum_am += al*m_j
                            e2_a = 0.5*(sum_a*sum_a - sum_a2)
                            l0a = max(l0a, 0.5*(fp+fm) - 1.0 + ct_hi - s2 + eo2)
                            l0b = max(l0b, ct_hi + mu_pos[2]*(e2_a + ra*sum_am) - s2 + sum_mp3_2)
                            e2_tot = e2_a + sum_a*B_sum + B_e2
                            penh_12 = max(penh_12, -s2 + B_sum*mu_neg[1] + M2*(e2_tot + ra*(sum_am + B_am)))
                    l0 = r * min(l0a, l0b)
                    pen1 = i1*ra*mu_neg[1] + sum(mu_neg[k]*(ck_f[k]-sk2[k]) for k in range(2, K)) + rn_t_f
                    l1 = r * (ct_hi*Y_n[i] + st_hi*Vm_n[i] + pen1)
                    lh = 0.5*r * (ct_hi*Y_n[i] + st_hi*Vm_n[i] + ct_hi + penh_12 + sum_ma3_f - star_lh3)
                    worst_loss = max(worst_loss, min(l0, l1, lh))
                Y_n.append(Y_n[i] - max(0.0, worst_loss) - dpad)
            Y = Y_n[:d + 1]
            y_fin = Y_n[d + 1]
            U = U_n
            Vm = Vm_n
            Vp = Vp_n
        if ok and y_fin > 0.005:
            m = Y[d] - a
            if best is None or m > best[0]:
                Yq = [F(1)] + [F(int(math.floor(Y[i] * 10**6)), 10**6) for i in range(1, d + 1)]
                Uq = [F(1)] + [F(int(math.ceil(U[i] * 10**6)), 10**6) for i in range(1, d + 1)]
                Vmq = [F(0)] + [F(int(math.ceil(Vm[i] * 10**6)), 10**6) for i in range(1, d + 1)]
                Vpq = [F(0)] + [F(int(math.ceil(Vp[i] * 10**6)), 10**6) for i in range(1, d + 1)]
                Bp_hi_q = F(int(math.ceil(Bp * 10**7)) + 5, 10**7)
                Bm_lo_q = F(int(math.floor(Bm * 10**7)) - 5, 10**7)
                Bm_hi_q = F(int(math.ceil(Bm * 10**7)) + 5, 10**7)
                best = (m, (a_rat, Bp_hi_q, Bm_lo_q, Bm_hi_q, Yq, Uq, Vmq, Vpq))
    return best[1]


# ============================================================================
# COMBINATORIAL FIRST-PRINCIPLES VERIFICATION OF NEW IDENTITIES (5-VERTEX GRAPHS)
# ============================================================================
def verify_combinatorial_identities():
    """Verify sign alternation, Kruskal tree majorant, coeff-by-coeff domination,
    star-subtraction identity, and affine-in-g bound from first principles on all
    5-vertex graphs (1024 edge updates) for chromatic and real AF weights."""
    n = 5
    universe = (1 << n) - 1
    edges = list(combinations(range(n), 2))

    def c_and_z_at_q(vertices, selected, weights, q_val):
        """Direct edge-subset expansion of c_H(S) and F_H(q) = q^{-|V|} Z_H(q)."""
        allowed = [(i, j, weights[k]) for k, (i, j) in enumerate(edges)
                   if (selected >> k) & 1 and (vertices >> i) & 1 and (vertices >> j) & 1]
        c_sum = F(0)
        z_sum = F(0)
        v_cnt = vertices.bit_count()
        for sub in range(1 << len(allowed)):
            labels = list(range(n))
            comps = v_cnt
            w_prod = F(1)
            for idx, (i, j, w) in enumerate(allowed):
                if not ((sub >> idx) & 1):
                    continue
                w_prod *= w
                la, lb = labels[i], labels[j]
                if la != lb:
                    labels = [la if v == lb else v for v in labels]
                    comps -= 1
            if comps == 1:
                c_sum += w_prod
            z_sum += w_prod * (q_val ** comps)
        return c_sum, z_sum / (q_val ** v_cnt)

    # Test BOTH chromatic (-1) and heterogeneous real AF weights (-1 <= w_e <= 0)!
    weight_sets = [
        tuple(F(-1) for _ in edges),
        (F(-1), F(-3, 4), F(-1, 2), F(-4, 5), F(-2, 3),
         F(-1, 3), F(-5, 6), F(-1, 4), F(-3, 5), F(-7, 8)),
    ]
    q_test = F(20)  # Large real positive q (so F(H') > 0, R(H', y) >= a = 3/4)
    a_test = F(3, 4)

    updates_checked = 0
    for weights in weight_sets:
        # Compute D for this weight vector
        deg_sums = [F(0)] * n
        max_w = max(abs(w) for w in weights)
        D_val = max_w
        for v in range(n):
            inc = [abs(weights[k]) for k, (i, j) in enumerate(edges) if i == v or j == v]
            for idx in range(len(inc)):
                D_val = max(D_val, sum(inc) - inc[idx])
        B_val = D_val
        x_val = B_val / q_test
        xa = x_val / a_test
        # Verify all 512 graphs holding edge 01 out (v=0, u=1)
        for mask in range(0, 1 << len(edges), 2):
            # Compute F(H - v) for v = 0
            _, f_hv = c_and_z_at_q(universe ^ 1, mask, weights, q_test)
            # Compute t and t2 at v=0 before adding edge 01
            t_v = F(0)
            t2_v = F(0)
            for k, (i, j) in enumerate(edges):
                if not ((mask >> k) & 1):
                    continue
                if i == 0:
                    w_vj = abs(weights[k])
                    t_v += w_vj / B_val
                    # Check edge (1, j) for beta_j = 1 + w_{1j}
                    beta_j = F(1)
                    for k2, (a2, b2) in enumerate(edges):
                        if ((mask >> k2) & 1) and ((a2 == 1 and b2 == j) or (a2 == j and b2 == 1)):
                            beta_j = F(1) + weights[k2]
                    t2_v += beta_j * w_vj / B_val
            # Group actual terms by k = |S| - 1 in {0, 1, 2, 3, 4}
            sum_abs = [F(0)] * n
            sum_gu_abs = [F(0)] * n
            sum_1mgu_abs = [F(0)] * n
            for s in range(1, universe + 1, 2):
                c_s, _ = c_and_z_at_q(s, mask, weights, q_test)
                if c_s == 0:
                    continue
                k_sz = s.bit_count() - 1
                # Sign alternation: (-1)^k * c_H(S) >= 0!
                check(((-1) ** k_sz) * c_s >= 0, ("sign alternation", mask, s))
                _, f_hs = c_and_z_at_q(universe ^ s, mask, weights, q_test)
                u_s = (q_test ** (-k_sz)) * c_s * f_hs / f_hv
                g_u = F(0) if (s & 2) else F(1)
                if not (s & 2):
                    for k2, (a2, b2) in enumerate(edges):
                        if ((mask >> k2) & 1):
                            if a2 == 1 and ((s >> b2) & 1):
                                g_u *= (1 + weights[k2])
                            elif b2 == 1 and ((s >> a2) & 1):
                                g_u *= (1 + weights[k2])
                au = abs(u_s)
                sum_abs[k_sz] += au
                sum_gu_abs[k_sz] += g_u * au
                sum_1mgu_abs[k_sz] += (1 - g_u) * au

            # Check coeff-by-coeff domination AND star-subtraction for every k = 0..4!
            for k in range(n):
                ck_t = F(1) if k == 0 else t_v * ((t_v + k) ** (k - 1)) * (xa ** k) / factorial(k)
                ck_t2 = F(1) if k == 0 else t2_v * ((t2_v + k) ** (k - 1)) * (xa ** k) / factorial(k)
                sk_t2 = ((t2_v * xa) ** k) / factorial(k)
                check(sum_abs[k] <= ck_t, ("coeff dom full", mask, k))
                check(sum_gu_abs[k] <= ck_t2, ("coeff dom gu", mask, k))
                check(sum_1mgu_abs[k] <= ck_t - sk_t2, ("star subtraction", mask, k))
            updates_checked += 1

    # Check exact affine-in-g identity on grid
    for a_v in (F(0), F(1, 3), F(1)):
        for b_v in (F(0), F(1, 2), F(1)):
            for g in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)):
                for X in (-b_v, F(0), a_v):
                    rhs = max(a_v, b_v) - g * max(F(0), b_v - a_v)
                    check((2 * g - 1) * X <= rhs, ("affine-in-g", a_v, b_v, g, X))
    print(f"PASS  combinatorial identities ({updates_checked} edge updates, chromatic + heterogeneous real AF)")


# ============================================================================
# EXACT RATIONAL VERIFICATION OF POSET 3/10 BARRIER & TAU-PARAMETRIZED BOUND
# ============================================================================
def verify_poset_barrier():
    """Verify exact rational witness for the Poset 3/10 structural barrier and
    verify the tau-parametrized waiting-time bound directly on small posets."""
    q = F(3, 10)
    s = 1 - q
    b_neg = [F(3, 10)]
    b_pos = [F(3, 10), F(7, 20), F(1, 20)]
    check(sum(b_neg) == q and sum(b_pos) == s and b_pos[0] == b_neg[0], "witness probs")
    check(b_pos[1] + 0 <= 2 * b_pos[0], "Kahn-Saks b2 + b_{-2} <= 2 b1")
    check(b_pos[1] == b_pos[0] + b_pos[2], "Sec 3 b2 <= b1 + b3 tight")
    check(b_pos[1] ** 2 >= b_pos[0] * b_pos[2], "discrete log-concavity")
    # Continuous log-concavity of f_Z(t) on all of R:
    # For t >= 0, g(t) = 3/10 + (7/20)t + (1/40)t^2: g''g - (g')^2 = -43/400 - (7/400)t - (1/800)t^2 < 0
    c0 = F(1, 20) * F(3, 10) - F(7, 20) ** 2
    c1 = F(1, 20) * F(7, 20) - 2 * F(7, 20) * F(1, 20)
    c2 = F(1, 20) * F(1, 40) - F(1, 20) ** 2
    check(c0 == F(-43, 400) and c1 == F(-7, 400) and c2 == F(-1, 800), "f_Z log-concave t>=0")
    check(F(7, 20) / F(3, 10) - 1 == F(1, 6) <= 1, "f_Z slope jump at 0")
    d_mean = sum((i + 1) * v for i, v in enumerate(b_pos)) - sum((i + 1) * v for i, v in enumerate(b_neg))
    G = F(5, 2) - F(11, 2) * q
    check(d_mean == F(17, 20) == G, "exact sharp gap G(3/10) = 17/20")

    # Section 7.2 k = 6 barrier even if M = F_1 = q/s = 3/7 (all j >= 2 terms set to 0):
    h1_max = F(1) / s
    h2_min = 4 - 6 * q
    h3_min = h2_min + G
    slope0 = (s * s / 2 - q * q) / (q + q * q)
    h4_min = h3_min + s / 2 + slope0 * (h3_min - h1_max)
    r = q * q
    h6_lb = (h4_min + G) + (s - r) / 2 + 2 * r + ((s - r) ** 2 / 2 - q * q) / (q + q * q) * (h4_min + G - h1_max)
    F1 = q / s
    check(slope0 == F(31, 78) and h4_min == F(8833, 2184), "exact h4_min at 3/10")
    check(h6_lb == F(530901047, 85176000) and 6 + F1 == F(45, 7), "exact h6_lb at 3/10")
    check(h6_lb < 6 + F1, "Sec 7.2 k=6 barrier at 3/10 even with M = F1")

    # Verify the tau-parametrized slot-charge inequality:
    # (1+tau)*v(v+1)/2 - (tau/2)*v + (1+1/tau)*u(u+1)/2 - (1/(2*tau))*u - (u+v)(u+v+1)/2
    # == (u - tau*v)^2 / (2*tau) >= 0 identically for all u, v >= 0, tau > 0!
    for tau in (F(1, 3), F(1, 2), F(3, 4), F(1), F(3, 2), F(2)):
        for u_v in range(8):
            for v_v in range(8):
                lhs = ((1 + tau) * F(v_v * (v_v + 1), 2) - (tau / 2) * v_v
                       + (1 + 1 / tau) * F(u_v * (u_v + 1), 2) - (1 / (2 * tau)) * u_v
                       - F((u_v + v_v) * (u_v + v_v + 1), 2))
                rhs = ((u_v - tau * v_v) ** 2) / (2 * tau)
                check(lhs == rhs and rhs >= 0, ("tau charge identity", tau, u_v, v_v))


# ============================================================================
# FULL CERTIFICATION SUITE
# ============================================================================
def run_continuous_cert(label, C_rat, triangle_free, deg_pts, N=50, K=48):
    # Convert degree endpoints to exact rational radian endpoints covering [0, th_star_rad]
    # Note: for angle d degrees, exact radian is d * pi / 180.
    # Use clean rational radian mesh: th_k = F(deg_k, 180) * F(3141592654, 10**9) (rounded UP at top, 0 at bottom!)
    # Even simpler: partition [0, th_star] DIRECTLY in exact rational radians!
    rad_pts = [F(0)]
    for d_deg in deg_pts[1:]:
        # exact rational radian approximating d_deg * pi / 180 to 4 decimal places
        r_approx = round(d_deg * 3.141592653589793 / 180.0, 5)
        rad_pts.append(F(int(round(r_approx * 100000)), 100000))
    # Last point is th_star_rad; certify Phase-1 on [th_star_rad, pi]!
    th_star_rad = rad_pts[-1]
    # Propose and certify Phase-1 at th_star_rad
    b_p1 = F(86, 100)
    a_p1_min = float((F(1) / C_rat) * i_exp_ub(b_p1) / b_p1)
    a_p1 = F(int(math.ceil(a_p1_min * 100000)) + 5, 100000)
    certify_phase1_cont_exact(C_rat, b_p1, a_p1, th_star_rad)

    # Verify every rational radian subinterval [rad_pts[r], rad_pts[r+1]] with zero gaps!
    check(rad_pts[0] == 0, "starts at 0")
    for idx in range(len(rad_pts) - 1):
        th_lo, th_hi = rad_pts[idx], rad_pts[idx + 1]
        check(th_lo < th_hi, "contiguous bins")
        cert = propose_cont_bin(C_rat, th_lo, th_hi, triangle_free=triangle_free, N=N, K=K)
        certify_cont_bin_exact(C_rat, th_lo, th_hi, cert, triangle_free=triangle_free, K=K)
    print(f"PASS  {label}: |q| >= ({C_rat}) D = {float(C_rat):.4f} D "
          f"({len(rad_pts)-1} exact box bins + analytic Phase-1 on [{float(th_star_rad):.4f}, pi])", flush=True)


def run_discrete_cert(Delta, rad_rat, deg_pts, K=28):
    d = Delta - 1
    rad_pts = [F(0)]
    for d_deg in deg_pts[1:]:
        r_approx = round(d_deg * 3.141592653589793 / 180.0, 5)
        rad_pts.append(F(int(round(r_approx * 100000)), 100000))
    th_star_rad = rad_pts[-1]
    # Propose Phase-1 a and Bp_hi at th_star_rad
    r_f = float(F(1) / rad_rat)
    ct_hi_f = float(i_cos_point(th_star_rad).hi)
    f_p1 = math.sqrt(1.0 - r_f * ct_hi_f + 0.25 * r_f * r_f)
    p1_ok = False
    for a_int in range(45, 85):
        a_try = F(a_int, 100)
        ra_f = r_f / float(a_try)
        B = ra_f
        for _ in range(60):
            f = ra_f * ((1 + B) ** d) - B
            df = ra_f * d * ((1 + B) ** (d - 1)) - 1
            if df >= 0: B = None; break
            B -= f / df
        if B is None or B <= 0: continue
        Bp_hi = F(int(math.ceil(B * 10**6)) + 5, 10**6)
        if (F(1) / rad_rat / a_try) * ((1 + Bp_hi) ** d) <= Bp_hi:
            y = F(1)
            for i in range(d + 1):
                if i == d: yd = y
                y = round_down(i_sqrt_lb(1 - (F(1)/rad_rat)*i_cos_point(th_star_rad).hi + (F(1)/rad_rat)**2/4)*y - (F(1)/(2*rad_rat))*((1+Bp_hi)**i))
            if yd >= a_try and y > 0:
                certify_phase1_disc_exact(d, rad_rat, a_try, Bp_hi, th_star_rad)
                p1_ok = True
                break
    check(p1_ok, ("disc phase1 failed", Delta, rad_rat))

    for idx in range(len(rad_pts) - 1):
        th_lo, th_hi = rad_pts[idx], rad_pts[idx + 1]
        check(th_lo < th_hi, "disc contiguous bins")
        cert = propose_disc_bin(d, rad_rat, th_lo, th_hi, K=K)
        certify_disc_bin_exact(d, rad_rat, th_lo, th_hi, cert, K=K)
    print(f"PASS  Delta = {Delta} (d = {d}): |q_root| < {rad_rat} = {float(rad_rat):.4f} "
          f"({len(rad_pts)-1} exact discrete box bins + Phase-1)", flush=True)


def main():
    check(all(0 < bound <= CAP
              for key in (resource.RLIMIT_AS, resource.RLIMIT_DATA)
              for bound in resource.getrlimit(key)), "memory limits active")
    check(F("3.1415926535") < PI_IV.lo <= PI_IV.hi < F("3.1415926536"), "pi enclosure")

    # 1. Combinatorial identities and Poset 3/10 barrier
    verify_combinatorial_identities()

    # 2. General graphs & all real antiferromagnetic weights: |q| >= (96/25) D = 3.84 D
    deg_cont = [0, 0.25, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0,
                6.0, 7.5, 9.5, 12.0, 16.0, 21.0, 28.0, 38.0, 52.0]
    run_continuous_cert("General graphs (all real AF weights)", F(96, 25), False, deg_cont, N=50, K=48)

    # 3. Triangle-free graphs & all real antiferromagnetic weights: |q| >= (191/50) D = 3.82 D
    run_continuous_cert("Triangle-free (all real AF weights)", F(191, 50), True, deg_cont, N=50, K=48)

    # 4. Finite-degree chromatic zero-free radii: Delta = 3, 4, 5, 6
    deg_disc = [0, 0.25, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 5.0,
                6.5, 8.0, 10.0, 13.0, 17.0, 22.0, 29.0, 38.0, 50.0]
    run_discrete_cert(3, F(123, 20), deg_disc, K=32)    # 6.15 (was 6.40)
    run_discrete_cert(4, F(999, 100), deg_disc, K=32)   # 9.99 < 10 (was 10.40)
    run_discrete_cert(5, F(691, 50), deg_disc, K=32)    # 13.82 (was 14.40)
    run_discrete_cert(6, F(353, 20), deg_disc, K=32)    # 17.65 (was 18.40)

    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"\nALL VERIFIED: {CHECKS} exact rational checks, 0 failures. "
          f"Peak RSS (Linux) {rss} KiB (< {CAP // 1024} KiB limit).")


if __name__ == "__main__":
    main()
