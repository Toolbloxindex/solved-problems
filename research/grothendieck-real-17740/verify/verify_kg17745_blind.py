#!/usr/bin/env python3
"""
Independent clean-room zero-float blind adversarial verifier for Moonshot 32 Step 3:
    K_G^R >= 1000000 / 563539 > 1.774500078965253

Constraints:
- Zero float literals, zero float() calls (checked by AST self-audit).
- Zero shared code or imports with codex_step3/*.py.
- Independent interval arithmetic at denominator S = 2^320.
- Independent pi via Stormer's formula (cross-checked against Machin's formula).
- Independent exp scaling (2^7 = 128, deg 74), cos (deg 104), Gaussian primitive (deg 145/335).
- Independent integer Schur PD elimination at scale 2^140.
- 100% exhaustive check of all 44 fibre forms / 2,590 intervals / 1,960 panels.
- 100% exhaustive check of all 625 continuum rectangles and all positive pivots.
- 8 negative controls verifying clean rejection of corrupted inputs.
"""

import ast
import copy
import multiprocessing
import os
import resource
import sys
import time
import zlib
from fractions import Fraction
from math import comb, factorial, gcd, isqrt

# ---------------------------------------------------------------------------
# 1. Constants and Interval Arithmetic (denominator S = 2^320)
# ---------------------------------------------------------------------------
SHIFT = 320
S = 1 << SHIFT
PD_SHIFT = 140
PD_S = 1 << PD_SHIFT
COL_SHIFT = 64
COL_D = 1 << COL_SHIFT
PACK_BYTES = 33
PACK_BITS = PACK_BYTES * 8  # 264 bits (independent of 256-bit / 32-byte layout)
PACK_HALF = 1 << 256
PACK_MASK = (1 << PACK_BITS) - 1

W_INT = 10 ** 6
PRICE_SCALE = 10 ** 10
CAP_SCALE = 10 ** 12
COV_SCALE = 10 ** 8
MUL_SCALE = 10 ** 14
FMAT_SCALE = 10 ** 16
L_COMMON = 4 * FMAT_SCALE

B_STAR = Fraction(563539, 1000000)
Q_SCALE = 10 ** 7
DEG_MAX = 25
N_MODES = 13  # odd degrees 1, 3, ..., 25
N_ALL = 26    # degrees 0, 1, ..., 25

NODES_NUM = (0, 5, 19, 39, 61, 81, 95, 100)
NODES_DEN = 100

ALPHA20_BY_PREFIX = {
    "p": 120,  # 6 * 20
    "z": 70,   # (7/2) * 20
    "x": 70,   # (7/2) * 20
    "v": 60,   # 3 * 20
    "w": 60,   # 3 * 20
    "h": 45,   # (9/4) * 20
}
ALPHA20_DEFAULT = 33  # (33/20) * 20

REPORTED_Q10E7 = [
    10000000, -6876500, -1015900, 869957, 869987, 868246, -37065,
    -380476, -392300, -210546, 17097, 130517, 102639,
]

REPORTED_CAPS = {
    "a675": 748424538608, "a720": 789901540360, "a740": 813147349491,
    "b775": 839897828384, "b820": 868223869249, "b850": 887425776464,
    "c740": 813054503725, "c790": 841871851909, "c840": 884609302201,
    "c870": 909495950039, "c890": 927021921267, "c910": 936990465170,
    "c940": 952941988471, "c970": 963801851999, "c990": 968898314376,
    "d795": 844017507923, "d850": 891299902951, "d900": 933476102307,
    "d950": 979116487660, "d985": 995768298141, "h865": 900428593170,
    "h885": 916244205128, "p999": 933751435746, "r310": 118603009183,
    "r345": 233045487937, "r365": 305485810022, "r390": 377731977825,
    "r425": 440374267671, "r480": 507466495145, "r555": 588589075214,
    "r620": 700150774724, "v930": 925595553331, "v947": 930722524196,
    "v980": 942791531916, "w940": 931769101724, "w970": 935429911657,
    "x990": 936662473618, "z835": 876991706642, "z857": 889590564812,
    "z875": 894206604997, "z890": 901245869291, "z902": 908951872880,
    "z915": 916450138156, "z992": 941629935789,
}

# Verified Taylor remainder bounds (< 1 / S) using exact integer multiplication
assert 1 * S < 171 * (5 ** 171)                      # Machin atan(1/5), 85 terms
assert 1 * S < 171 * (239 ** 171)                    # atan(1/239), 85 terms
assert 1 * S < 141 * (57 ** 141)                     # Stormer atan(1/57), 70 terms
assert 1 * S < 141 * (239 ** 141)                    # Stormer atan(1/239), 70 terms
assert 1 * S < 141 * (682 ** 141)                    # Stormer atan(1/682), 70 terms
assert 1 * S < 141 * (12943 ** 141)                  # Stormer atan(1/12943), 70 terms
# exp(x/128) for |x| <= 48 => |x/128| <= 3/8, deg 74, error <= 3*(3/8)^75 / 75!
assert 3 * (3 ** 75) * S < (8 ** 75) * factorial(75)
# cos(x) for |x| <= 2, deg 104, error <= 2^106 / 106!
assert (2 ** 106) * S < factorial(106)
# int_0^x exp(-t^2/2) dt:
# |x| <= 4, deg 145: error <= 4 * 8^146 / 146!
assert 4 * (8 ** 146) * S < factorial(146)
# |x| <= 9, deg 335: error <= 9 * (81/2)^336 / 336!
assert 9 * (81 ** 336) * S < (2 ** 336) * factorial(336)


def ceil_div(a, b):
    assert b > 0
    return -((-a) // b)


def floor_div(a, b):
    assert b > 0
    return a // b


def iv_zero():
    return (0, 0)


def iv_int(n):
    v = n << SHIFT
    return (v, v)


def iv_rat(p, q):
    if q < 0:
        p, q = -p, -q
    assert q > 0
    num = p << SHIFT
    return (num // q, ceil_div(num, q))


def iv_frac(f):
    return iv_rat(f.numerator, f.denominator)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_scale_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_mul_rat(a, p, q):
    if q < 0:
        p, q = -p, -q
    assert q > 0
    if p >= 0:
        return ((a[0] * p) // q, ceil_div(a[1] * p, q))
    return ((a[1] * p) // q, ceil_div(a[0] * p, q))


def iv_mul(a, b):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = min(p1, p2, p3, p4)
    hi = max(p1, p2, p3, p4)
    return (lo >> SHIFT, -((-hi) >> SHIFT))


def iv_inv(a):
    assert a[0] * a[1] > 0, "reciprocal interval contains zero"
    s2 = S * S
    if a[0] > 0:
        return (s2 // a[1], ceil_div(s2, a[0]))
    # both negative: a[0] <= x <= a[1] < 0 => 1/a[1] <= 1/x <= 1/a[0]
    return (-ceil_div(s2, -a[1]), -(s2 // (-a[0])))


def iv_div(a, b):
    return iv_mul(a, iv_inv(b))


def iv_pow(a, n):
    assert n >= 0
    res = iv_int(1)
    base = a
    while n > 0:
        if n & 1:
            res = iv_mul(res, base)
        n >>= 1
        if n:
            base = iv_mul(base, base)
    return res


def iv_sqrt(a):
    assert a[0] >= 0, "sqrt of negative interval"
    lo = isqrt(a[0] << SHIFT)
    h_val = a[1] << SHIFT
    hi = isqrt(h_val)
    if hi * hi < h_val:
        hi += 1
    return (lo, hi)


def iv_abs(a):
    if a[0] >= 0:
        return a
    if a[1] <= 0:
        return (-a[1], -a[0])
    return (0, max(-a[0], a[1]))


def iv_pad(a, ulps=1):
    return (a[0] - ulps, a[1] + ulps)


def _atan_inv_int(q, terms):
    """Exact interval for atan(1/q) using alternating series up to term index terms-1."""
    acc = iv_zero()
    q2 = q * q
    # Horner from top down or direct sum with exact rational terms
    pw = q
    for k in range(terms):
        term = iv_rat(1 if (k & 1) == 0 else -1, (2 * k + 1) * pw)
        acc = iv_add(acc, term)
        pw *= q2
    # Alternating series remainder lies strictly between 0 and next term
    if (terms & 1) == 0:
        return (acc[0], acc[1] + 1)
    return (acc[0] - 1, acc[1])


def _compute_constants():
    # Stormer's formula: pi/4 = 44 atan(1/57) + 7 atan(1/239) - 12 atan(1/682) + 24 atan(1/12943)
    pi4_s = iv_add(
        iv_scale_int(_atan_inv_int(57, 70), 44),
        iv_scale_int(_atan_inv_int(239, 70), 7),
    )
    pi4_s = iv_sub(pi4_s, iv_scale_int(_atan_inv_int(682, 70), 12))
    pi4_s = iv_add(pi4_s, iv_scale_int(_atan_inv_int(12943, 70), 24))
    pi_stormer = iv_scale_int(pi4_s, 4)

    # Cross-check with Machin's formula: pi = 16 atan(1/5) - 4 atan(1/239)
    pi_machin = iv_sub(
        iv_scale_int(_atan_inv_int(5, 85), 16),
        iv_scale_int(_atan_inv_int(239, 85), 4),
    )
    assert max(pi_stormer[0], pi_machin[0]) <= min(pi_stormer[1], pi_machin[1]), "pi cross-check failed"
    pi_iv = (max(pi_stormer[0], pi_machin[0]), min(pi_stormer[1], pi_machin[1]))

    sigma = iv_sqrt(iv_div(iv_int(2), pi_iv))
    half_sigma = iv_mul_rat(sigma, 1, 2)
    sqrt2 = iv_sqrt(iv_int(2))
    return pi_iv, sigma, half_sigma, sqrt2


PI, SIGMA, HALF_SIGMA, SQRT2 = _compute_constants()


def iv_exp(x):
    """Exact interval for exp(x), |x| <= 48."""
    assert abs(x[0]) <= (48 << SHIFT) and abs(x[1]) <= (48 << SHIFT), "exp arg out of range"
    y = (x[0] >> 7, ceil_div(x[1], 128))
    # Horner degree 74: 1 + y/1 * (1 + y/2 * (...))
    acc = iv_int(1)
    for k in range(74, 0, -1):
        acc = iv_add(iv_int(1), iv_mul_rat(iv_mul(y, acc), 1, k))
    acc = iv_pad(acc, 1)
    # 7 squarings -> power 128
    for _ in range(7):
        acc = iv_mul(acc, acc)
    return acc


def iv_cos(x):
    """Exact interval for cos(x), |x| <= 2."""
    assert abs(x[0]) <= (2 << SHIFT) and abs(x[1]) <= (2 << SHIFT), "cos arg out of range"
    x2 = iv_mul(x, x)
    # Horner for sum_{k=0}^{52} (-x^2)^k / (2k)!
    acc = iv_int(1)
    for k in range(52, 0, -1):
        acc = iv_sub(iv_int(1), iv_mul_rat(iv_mul(x2, acc), 1, (2 * k - 1) * (2 * k)))
    return iv_pad(acc, 1)


def iv_gauss_int(x):
    """Exact interval for int_0^x exp(-t^2/2) dt, |x| <= 9."""
    ax = max(abs(x[0]), abs(x[1]))
    assert ax <= (9 << SHIFT), "gauss_int arg out of range"
    deg = 145 if ax <= (4 << SHIFT) else 335
    u = iv_mul_rat(iv_mul(x, x), -1, 2)  # -x^2 / 2
    # Evaluate sum_{k=0}^{deg} u^k / (k! * (2k+1))
    # Use Horner for u^k / k! and keep running powers? Even better: direct term accumulation avoids division by (2k+1) growth
    # Or Horner directly:
    # S_k = u^k / (k!(2k+1)) => S_{k} = S_{k-1} * u * (2k-1) / (k * (2k+1))
    acc = iv_int(1)
    for k in range(deg, 0, -1):
        acc = iv_add(iv_int(1), iv_mul_rat(iv_mul(u, acc), 2 * k - 1, k * (2 * k + 1)))
    return iv_pad(iv_mul(x, acc), 1)


def iv_phi(x):
    return iv_mul(HALF_SIGMA, iv_exp(iv_mul_rat(iv_mul(x, x), -1, 2)))


def iv_Phi0(x):
    return iv_mul(HALF_SIGMA, iv_gauss_int(x))


# Precompute exact sqrt(m!) intervals for m = 0..25
SQRT_FACT = [iv_sqrt(iv_int(factorial(m))) for m in range(N_ALL)]

# Precompute 1 - sigma * exp(-32) / 8 lower bound for Lemma 2 tail
_TAIL_B8 = iv_sub(iv_int(1), iv_mul_rat(iv_mul(SIGMA, iv_exp(iv_int(-32))), 1, 8))

# Precompute tail error sqrt(2 * phi(9) / 9) at scale COL_D = 2^64
_TAIL_ERR_IV = iv_sqrt(iv_mul_rat(iv_phi(iv_int(9)), 2, 9))
TAIL_ERR_COL_HI = ceil_div(_TAIL_ERR_IV[1] * COL_D, S)


# ---------------------------------------------------------------------------
# 2. Exact Integer Schur Complement PD Check (scale 2^140)
# ---------------------------------------------------------------------------
def check_pd_int_schur(mat_iv):
    """
    Certify symmetric matrix mat_iv (list of rows of Iv) is strictly positive definite.
    Uses lower triangle quantized at scale 2^140, subtracting 2*m on diagonal for
    quantization error, then exact integer Schur complement subtracting trailing
    dimension at each step for floor-division error.
    Returns number of positive pivots checked (= dimension m).
    """
    m = len(mat_iv)
    assert m >= 1
    A = [[0] * m for _ in range(m)]
    for i in range(m):
        assert len(mat_iv[i]) == m
        for j in range(i + 1):
            iv = mat_iv[i][j]
            # Shift from 2^320 to 2^140: right shift by 180 bits
            q_lo = iv[0] >> (SHIFT - PD_SHIFT)
            # Check 0 <= 2^140 * x - q_lo <= 2 for all x in [iv[0]/S, iv[1]/S]
            # Upper bound check: (iv[1] >> (SHIFT-PD_SHIFT)) <= q_lo + 1 (so ceil <= q_lo + 2)
            assert iv[1] <= ((q_lo + 2) << (SHIFT - PD_SHIFT)), "interval too wide for PD quantization"
            A[i][j] = q_lo
            A[j][i] = q_lo
        A[i][i] -= 2 * m

    cur = A
    for step in range(m):
        k = m - step
        piv = cur[0][0]
        if piv <= 0:
            raise AssertionError(f"Non-positive pivot at step {step}/{m}: {piv}")
        if k == 1:
            break
        nxt = [[0] * (k - 1) for _ in range(k - 1)]
        for i in range(1, k):
            ci = cur[i][0]
            row_i = cur[i]
            nxt_i = nxt[i - 1]
            for j in range(1, i + 1):
                q_ij = (ci * cur[j][0]) // piv
                val = row_i[j] - q_ij
                if i == j:
                    val -= (k - 1)
                nxt_i[j - 1] = val
                nxt[j - 1][i - 1] = val
        cur = nxt
    return m


def is_zero_mat_frac(mat):
    for row in mat:
        for v in row:
            if v != 0:
                return False
    return True


def check_fibre_mat_zero_or_pd(mat_int, denom):
    """Check integer matrix mat_int/denom is either identically 0 or strictly PD."""
    zero = True
    m = len(mat_int)
    for i in range(m):
        for j in range(m):
            assert mat_int[i][j] == mat_int[j][i], "fibre matrix not symmetric"
            if mat_int[i][j] != 0:
                zero = False
    if zero:
        return 0
    mat_iv = [[iv_rat(mat_int[i][j], denom) for j in range(m)] for i in range(m)]
    return check_pd_int_schur(mat_iv)


# ---------------------------------------------------------------------------
# 3. Section 1, 3, 10 Checks
# ---------------------------------------------------------------------------
def verify_benchmarks_and_constants(q10e7):
    inv_b = Fraction(1, B_STAR)
    assert inv_b == Fraction(1000000, 563539)

    step1 = Fraction(15625, 8811)
    step2 = Fraction(62500, 35231)
    kawane = Fraction(10 ** 15, 563933885555270)
    thresh = Fraction(3549, 2000)
    tiru = Fraction(17796664745, 10 ** 10)
    dec_lb = Fraction(1774500078965253, 10 ** 15)

    assert inv_b > dec_lb
    assert inv_b > thresh
    assert 2000 * 1000000 - 3549 * 563539 == 89
    assert inv_b > step2 > step1 > kawane
    assert inv_b < tiru
    assert inv_b - step2 == Fraction(9812500, 19854042509)
    assert inv_b - kawane == Fraction(39488555527000000, 31779873793193130053)

    # Check q bounds
    assert q10e7 == REPORTED_Q10E7
    assert q10e7[0] == Q_SCALE
    for qv in q10e7:
        assert abs(qv) <= Q_SCALE

    # Complex phase test (Section 10)
    c_sum = Fraction(0)
    for j in range(N_MODES):
        q_j = Fraction(q10e7[j], Q_SCALE)
        cb = comb(2 * j, j)
        c_sum += q_j * Fraction(cb * cb, (16 ** j) * (j + 1))
    cplx_score = iv_mul(iv_mul_rat(PI, 1, 4), iv_frac(c_sum))
    cplx_bench = iv_rat(71313546549, 10 ** 11)
    assert cplx_score[0] > cplx_bench[1], "complex phase test failed"
    return {
        "gain_step2": inv_b - step2,
        "gain_kawane": inv_b - kawane,
        "cplx_gt_bench": True,
    }


def brute_force_B(N, weights):
    """Exact brute force of B_N fixing eps_0 = +1 (antiperiodic eps_{r+N} = -eps_r)."""
    best = None
    for mask in range(1 << (N - 1)):
        eps = [1] * N
        for r in range(1, N):
            eps[r] = 1 if ((mask >> (r - 1)) & 1) else -1
        total = 0
        for r in range(N):
            er = eps[r]
            for lag_idx, w in enumerate(weights):
                if w == 0:
                    continue
                j = lag_idx + 1
                idx = r + j
                ej = eps[idx] if idx < N else -eps[idx - N]
                total += w * er * ej
        if best is None or total > best:
            best = total
    return Fraction(best, N)


def compute_rotation_tables():
    b7 = brute_force_B(7, (1, 0, -1))
    b9 = brute_force_B(9, (2, -1))
    assert b7 == Fraction(4, 7), f"B_7={b7}"
    assert b9 == Fraction(1, 1), f"B_9={b9}"

    # Verify cos(j*pi/N) positivity and ordering
    c7_1 = iv_cos(iv_mul_rat(PI, 1, 7))
    c7_3 = iv_cos(iv_mul_rat(PI, 3, 7))
    assert c7_1[0] > c7_3[1] and c7_3[0] > 0

    c9_1 = iv_cos(iv_mul_rat(PI, 1, 9))
    c9_2 = iv_cos(iv_mul_rat(PI, 2, 9))
    assert c9_1[0] > c9_2[1] and c9_2[0] > 0

    g7 = []
    g9 = []
    for j in range(N_MODES):
        m = 2 * j + 1
        G7 = iv_sub(iv_pow(c7_1, m), iv_pow(c7_3, m))
        G9 = iv_sub(iv_scale_int(iv_pow(c9_1, m), 2), iv_pow(c9_2, m))
        g7.append(iv_mul_rat(G7, b7.denominator, b7.numerator))
        g9.append(iv_mul_rat(G9, b9.denominator, b9.numerator))
    return b7, b9, g7, g9


# ---------------------------------------------------------------------------
# 4. Panel Moment Builder (Section 7, independent Fraction Lagrange->Bernstein)
# ---------------------------------------------------------------------------
def _build_node_to_bernstein_matrix():
    """
    Precompute exact 8x8 Fraction matrix M such that for any degree <= 7 polynomial p(t),
    its Bernstein coefficients c_j in p(t) = sum_j c_j B_j(t) satisfy c = M @ [p(tau_d)].
    """
    taus = [Fraction(num, NODES_DEN) for num in NODES_NUM]
    n = len(taus)
    # Build Lagrange cardinal polynomials in monomial basis: L_d(t) = sum_k L[d][k] t^k
    mono_from_node = [[Fraction(0)] * n for _ in range(n)]
    for d in range(n):
        poly = [Fraction(1)]
        denom = Fraction(1)
        td = taus[d]
        for e in range(n):
            if e == d:
                continue
            te = taus[e]
            denom *= (td - te)
            nxt = [Fraction(0)] * (len(poly) + 1)
            for k, c in enumerate(poly):
                nxt[k] -= c * te
                nxt[k + 1] += c
            poly = nxt
        for k in range(n):
            mono_from_node[d][k] = poly[k] / denom

    # Bernstein from monomial: t^k = sum_{j=k}^7 (C(j,k)/C(7,k)) B_j(t)
    bern_from_node = [[Fraction(0)] * n for _ in range(n)]
    for d in range(n):
        for k in range(n):
            ck = mono_from_node[d][k]
            if ck == 0:
                continue
            c7k = comb(7, k)
            for j in range(k, n):
                bern_from_node[j][d] += ck * Fraction(comb(j, k), c7k)

    # Sanity check: Bernstein reproduces monomials t^k exactly at all nodes
    for k in range(n):
        vals = [t ** k for t in taus]
        cs = [sum(bern_from_node[j][d] * vals[d] for d in range(n)) for j in range(n)]
        for j in range(n):
            exp = Fraction(comb(j, k), comb(7, k)) if j >= k else Fraction(0)
            assert cs[j] == exp

    # Also build inverse map: monomial coefficients of sum_j c_j B_j(t)
    # B_j(t) = C(7,j) t^j (1-t)^(7-j) = sum_{r=0}^{7-j} C(7,j) C(7-j,r) (-1)^r t^{j+r}
    mono_from_bern = [[Fraction(0)] * n for _ in range(n)]
    for j in range(n):
        c7j = comb(7, j)
        for r in range(n - j):
            mono_from_bern[j + r][j] = Fraction(c7j * comb(7 - j, r) * (1 if (r & 1) == 0 else -1))

    # Build integer Gram matrix: GRAM[j][k] = 51! // (j + k + 1)
    f51 = factorial(51)
    gram = [[f51 // (j + k + 1) for k in range(N_ALL)] for j in range(N_ALL)]
    return bern_from_node, mono_from_bern, gram, f51


BERN_FROM_NODE, MONO_FROM_BERN, GRAM51, FACT51 = _build_node_to_bernstein_matrix()


def _hermite_poly_at_t(A_int, B_int):
    """
    Return exact polynomials P_m(t) = 256^m * H_m(A/256 + (w/256)*t) in monomial basis t^0..t^m
    with exact integer coefficients.
    """
    w_int = B_int - A_int
    polys = [[1]]
    if N_ALL > 1:
        polys.append([A_int, w_int])
    scale2 = 256 * 256
    for m in range(1, N_ALL - 1):
        pm = polys[m]
        pm1 = polys[m - 1]
        nxt = [0] * (m + 2)
        for k, c in enumerate(pm):
            nxt[k] += A_int * c
            nxt[k + 1] += w_int * c
        sub_fac = m * scale2
        for k, c in enumerate(pm1):
            nxt[k] -= sub_fac * c
        polys.append(nxt)
    return polys


def _poly_eval_int_scaled(poly, num, den):
    """Evaluate poly(num/den) * den^(deg) as exact integer."""
    deg = len(poly) - 1
    acc = 0
    pw_den = 1
    # Evaluate Horner? Wait: acc = sum poly[k] * num^k * den^(deg - k)
    for k in range(deg, -1, -1):
        acc = acc * num + poly[k] * pw_den
        pw_den *= den
    return acc


def _clear_frac_mat(mat):
    """Return common integer denominator D and integer matrix M with M[i][j]/D == mat[i][j]."""
    den = 1
    for row in mat:
        for f in row:
            den = den * f.denominator // gcd(den, f.denominator)
    M = [[int(f.numerator * (den // f.denominator)) for f in row] for row in mat]
    return den, M


DEN_BFN, INT_BFN = _clear_frac_mat(BERN_FROM_NODE)
DEN_MFB, INT_MFB = _clear_frac_mat(MONO_FROM_BERN)
assert DEN_MFB == 1  # Bernstein->monomial is purely integer!


def build_panel_data(pair):
    """
    Given knot pair (A_int, B_int) in units of 1/256, return:
      (pair, cols_8x26, err_26)
    where cols_8x26[j][m] is integer rounding of D * c_{jm} * beta_j (within 1),
    and err_26[m] is integer upper bound on D * panel_residual_err_m.
    """
    A_int, B_int = pair
    assert A_int < B_int
    w_int = B_int - A_int
    A_iv = iv_rat(A_int, 256)
    B_iv = iv_rat(B_int, 256)
    w_iv = iv_rat(w_int, 256)

    phiA = iv_phi(A_iv)
    phiB = iv_phi(B_iv)
    PhiA = iv_Phi0(A_iv)
    PhiB = iv_Phi0(B_iv)

    # U_k = int_A^B t^k phi(S) dS for k = 0..7
    U = [iv_sub(PhiB, PhiA)]
    inv_w = iv_inv(w_iv)
    for k in range(7):
        rhs = iv_sub(iv_neg(phiB), iv_mul(A_iv, U[k]))
        if k == 0:
            rhs = iv_add(rhs, phiA)
        else:
            rhs = iv_add(rhs, iv_scale_int(iv_mul(inv_w, U[k - 1]), k))
        U.append(iv_mul(inv_w, rhs))

    # Bernstein weights beta_j = sum_{k=j}^7 INT_MFB[k][j] * U[k]
    beta = []
    for j in range(8):
        acc = iv_zero()
        for k in range(j, 8):
            c = INT_MFB[k][j]
            if c:
                acc = iv_add(acc, iv_scale_int(U[k], c))
        assert acc[0] > 0, f"Non-positive Bernstein weight beta_{j} on [{A_int},{B_int}]"
        beta.append(acc)

    # Exact max phi on [A, B]
    if A_int <= 0 <= B_int:
        max_phi = iv_phi(iv_zero())
    elif B_int < 0:
        max_phi = phiB
    else:
        max_phi = phiA
    w_max_phi = iv_mul(w_iv, max_phi)

    polys = _hermite_poly_at_t(A_int, B_int)
    cols = [[0] * N_ALL for _ in range(8)]
    err_hi = [0] * N_ALL

    for m in range(N_ALL):
        pm = polys[m]
        deg = m
        # Evaluate P_m(tau_d) * 100^m as exact integer
        node_vals = [_poly_eval_int_scaled(pm, nd, NODES_DEN) for nd in NODES_NUM]
        # Bernstein coeffs of I_m * (DEN_BFN * 100^m * 256^m * sqrt(m!))
        c_scaled = [0] * 8
        for j in range(8):
            s_val = 0
            row = INT_BFN[j]
            for d in range(8):
                s_val += row[d] * node_vals[d]
            c_scaled[j] = s_val

        # Common scale for c_scaled[j]: DEN_BFN * 100^m * 256^m * sqrt(m!)
        denom_int = DEN_BFN * (NODES_DEN ** deg) * (256 ** deg)
        inv_sf = iv_inv(SQRT_FACT[m])
        # Convert each D * c_{jm} * beta_j to integer (full 320-bit precision!)
        s_denom = S * denom_int
        for j in range(8):
            num_iv = iv_mul(iv_scale_int(beta[j], c_scaled[j]), inv_sf)
            lo_d = (num_iv[0] * COL_D) // s_denom
            hi_d = ceil_div(num_iv[1] * COL_D, s_denom)
            v = (lo_d + hi_d) // 2
            assert lo_d >= v - 1 and hi_d <= v + 1, f"column interval too wide at ({A_int},{B_int}) j={j} m={m}"
            cols[j][m] = v

        # Residual error (exact 0 for m <= 7)
        if m <= 7:
            # Verify exact interpolation in monomial basis
            sc = DEN_BFN * (NODES_DEN ** deg)
            for k in range(8):
                i_k = 0
                for j in range(k + 1):
                    i_k += INT_MFB[k][j] * c_scaled[j]
                p_k = pm[k] * sc if k <= deg else 0
                assert i_k == p_k, f"interpolation mismatch m={m} k={k}"
            err_hi[m] = 0
        else:
            sc = DEN_BFN * (NODES_DEN ** deg)
            dif = [0] * (m + 1)
            for k in range(m + 1):
                p_k = pm[k] * sc
                i_k = 0
                if k < 8:
                    for j in range(k + 1):
                        i_k += INT_MFB[k][j] * c_scaled[j]
                dif[k] = p_k - i_k
            # Exact squared L2 norm * FACT51 * (denom_int^2 * m!)
            q_num = 0
            for j in range(m + 1):
                dj = dif[j]
                if dj == 0:
                    continue
                grow = GRAM51[j]
                s_row = dj * grow[j]
                for k in range(j + 1, m + 1):
                    dk = dif[k]
                    if dk:
                        s_row += 2 * dk * grow[k]
                q_num += dj * s_row
            assert q_num >= 0
            # norm_iv = sqrt(q_num / FACT51) / denom_iv
            # Note: compute q_num / FACT51 in Iv safely — wait, q_num can be huge!
            # Use pure integer sqrt: isqrt(ceil_div(q_num * S^2, FACT51))
            q_scaled = ceil_div(q_num * (S * S), FACT51)
            rt_hi = isqrt(q_scaled)
            if rt_hi * rt_hi < q_scaled:
                rt_hi += 1
            # Multiply by w_max_phi.hi and COL_D, divide by sqrt(m!).lo * denom_int * S
            # Upper bound on err_m = rt_hi/S * (S/SQRT_FACT[m][0]) / denom_int * w_max_phi[1]/S
            #                      = rt_hi * w_max_phi[1] / (SQRT_FACT[m][0] * denom_int * S)
            e_col = ceil_div(rt_hi * w_max_phi[1] * COL_D, SQRT_FACT[m][0] * denom_int * S)
            err_hi[m] = e_col

    return (pair, cols, err_hi)


# ---------------------------------------------------------------------------
# 5. Fibre Verification (Sections 6 & 8)
# ---------------------------------------------------------------------------
_WORKER_PANELS = None


def _init_worker(panels):
    global _WORKER_PANELS
    _WORKER_PANELS = panels


def _alpha20_for_key(key):
    return ALPHA20_BY_PREFIX.get(key[0], ALPHA20_DEFAULT)


def _check_lemma2(u0_int, d_int, t_int):
    assert d_int >= 0 and d_int < W_INT
    if d_int == 0:
        return
    assert t_int > 0
    disc_num = 4 * t_int * t_int - 3 * W_INT * W_INT
    assert disc_num > 0, "Lemma 2 discriminant <= 0"
    disc_iv = iv_rat(disc_num, W_INT * W_INT)
    rt = iv_sqrt(disc_iv)
    t_iv = iv_rat(t_int, W_INT)
    two_t = iv_scale_int(t_iv, 2)
    b_iv = iv_add(two_t, rt)
    # Rationalize a = 2t - sqrt(4t^2 - 3) = 3 / b (avoids cancellation!)
    a_iv = iv_div(iv_int(3), b_iv)
    assert a_iv[0] > 0, "Lemma 2 root a <= 0"

    # g(s) = sigma * (int_0^s e^{-z^2/2} dz + (t - s/4) e^{-s^2/2})
    def g_val(s):
        gi = iv_gauss_int(s)
        ex = iv_exp(iv_mul_rat(iv_mul(s, s), -1, 2))
        term = iv_mul(iv_sub(t_iv, iv_mul_rat(s, 1, 4)), ex)
        return iv_mul(SIGMA, iv_add(gi, term))

    ga = g_val(a_iv)
    if b_iv[1] <= (9 << SHIFT):
        gb = g_val(b_iv)
    else:
        assert b_iv[0] >= (8 << SHIFT), "Lemma 2 tail requires b >= 8"
        gb = _TAIL_B8

    # LHS = 1 - t*sigma + g(a) - g(b) + t*sigma*d
    t_sig = iv_mul(t_iv, SIGMA)
    d_iv = iv_rat(d_int, W_INT)
    lhs = iv_add(
        iv_sub(iv_add(iv_sub(iv_int(1), t_sig), ga), gb),
        iv_mul(t_sig, d_iv),
    )
    u0_iv = iv_rat(u0_int, W_INT)
    assert lhs[1] < u0_iv[0], f"Lemma 2 failed: lhs={lhs[1]} >= u0={u0_iv[0]}"


def _parse_lower_tri(vals, idx, m):
    mat = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1):
            v = vals[idx]
            idx += 1
            mat[i][j] = v
            mat[j][i] = v
    return mat, idx


def _pack_cols_by_coord(cols):
    """
    Pack columns[0..n-1][0..25] into 26 positive/negative big-ints
    with PACK_BITS guard spacing and PACK_HALF bias.
    """
    n = len(cols)
    pos = [0] * N_ALL
    neg = [0] * N_ALL
    for m in range(N_ALL):
        p_acc = 0
        n_acc = 0
        for j in range(n - 1, -1, -1):
            v = cols[j][m]
            p_acc <<= PACK_BITS
            n_acc <<= PACK_BITS
            if v >= 0:
                p_acc += v
            else:
                n_acc -= v
        pos[m] = p_acc
        neg[m] = n_acc
    return pos, neg


def _verify_one_form(args):
    key, path, panel_override, corrupt = args
    panels = _WORKER_PANELS if panel_override is None else panel_override
    with open(path, "rb") as f:
        raw = zlib.decompress(f.read()).decode("ascii")
    lines = [l.strip() for l in raw.splitlines() if l.strip()]
    hdr = [int(x) for x in lines[0].split()]
    assert len(hdr) == 496, f"{key}: bad header length {len(hdr)}"

    ell = hdr[:13]
    idx = 13
    M0, idx = _parse_lower_tri(hdr, idx, 13)
    M1, idx = _parse_lower_tri(hdr, idx, 13)
    M2, idx = _parse_lower_tri(hdr, idx, 14)
    M3, idx = _parse_lower_tri(hdr, idx, 13)
    Ni, idx = _parse_lower_tri(hdr, idx, 14)
    assert idx == 496

    if corrupt == "break_mat_pd":
        M0[0][0] = -10 ** 18

    pivots = 0
    for mat in (M0, M1, M2, M3, Ni):
        pivots += check_fibre_mat_zero_or_pd(mat, FMAT_SCALE)

    alpha20 = _alpha20_for_key(key)

    # Construct L * R0 (diagonal & cross 26x26), L * RN (26x26), L*l0, L*lN, L*c0, L*cN
    # where L = 4 * 10^16
    R0_d = [[0] * N_ALL for _ in range(N_ALL)]
    R0_c = [[0] * N_ALL for _ in range(N_ALL)]
    RN = [[0] * N_ALL for _ in range(N_ALL)]
    for j in range(13):
        ej = 2 * j
        oj = ej + 1
        for k in range(13):
            ek = 2 * k
            ok = ek + 1
            R0_d[ej][ek] = M0[j][k] + M2[j][k]
            R0_c[ej][ek] = M2[j][k] - M0[j][k]
            R0_d[oj][ok] = M1[j][k] + M3[j][k]
            R0_c[oj][ok] = M1[j][k] - M3[j][k]
            RN[ej][ek] = Ni[j][k]
            RN[oj][ok] = 0

    l0 = [0] * N_ALL
    lN = [0] * N_ALL
    for j in range(13):
        l0[2 * j] = -4 * M2[13][j]
        l0[2 * j + 1] = -4 * ell[j]
        lN[2 * j] = -4 * Ni[13][j]
    c0 = 4 * M2[13][13]
    cN = 4 * Ni[13][13]

    # Overflow bound verification for packed multiplication
    max_R = max(
        max(abs(x) for row in R0_d for x in row),
        max(abs(x) for row in R0_c for x in row),
        max(abs(x) for row in RN for x in row),
    )
    assert max_R < (1 << 90)

    # Precompute |R0_d|+|R0_c| and |RN| absolute row sums for E bound
    abs_R_sum = [[0] * N_ALL for _ in range(N_ALL)]
    abs_l_sum = [0] * N_ALL
    for j in range(N_ALL):
        # 2 halves: both diagonal + both cross = 2*(|R0_d| + |R0_c|), plus 4*|RN|
        abs_l_sum[j] = 2 * (abs(l0[j]) + abs(lN[j]))
        for k in range(N_ALL):
            abs_R_sum[j][k] = 2 * (abs(R0_d[j][k]) + abs(R0_c[j][k]) + 2 * abs(RN[j][k]))

    intervals = lines[1:]
    prev_u1 = 0
    cap12 = 0
    n_mirror = 0
    n_slopes = 0
    n_dpos = 0

    # For negative control: track whether we already corrupted
    for int_idx, line in enumerate(intervals):
        vals = [int(x) for x in line.split()]
        u0, u1, a_int, rho_int, d_int, t_int, mstar = vals[:7]
        if corrupt == "gap_fibre" and int_idx == 1:
            u0 += 1
        if corrupt == "bad_lemma2" and d_int > 0 and corrupt is not None:
            d_int = min(W_INT - 1, d_int + 400000)
            corrupt = "done_lemma2"

        assert u0 == prev_u1, f"{key} int {int_idx}: partition gap {prev_u1} -> {u0}"
        assert u0 < u1 <= W_INT, f"{key} int {int_idx}: bad interval [{u0},{u1}]"
        prev_u1 = u1
        assert 0 <= a_int <= W_INT
        assert rho_int > 0
        assert 0 <= d_int < W_INT
        assert mstar != 0

        if d_int > 0:
            _check_lemma2(u0, d_int, t_int)
            n_dpos += 1

        k_star = abs(mstar)
        n = 7 * (k_star - 1) + 1
        N = 2 * n
        knots = vals[7:7 + k_star]
        assert knots[0] == -2304 and knots[-1] == 2304
        for p in range(k_star - 1):
            assert knots[p] < knots[p + 1]

        if mstar > 0:
            assert len(vals) == 7 + k_star + 2 * n
            signs = vals[7 + k_star:7 + k_star + n]
            prices = vals[7 + k_star + n:]
            for sgn in signs:
                assert sgn == 1 or sgn == -1
            if corrupt == "flip_sign":
                signs[len(signs) // 2] = -signs[len(signs) // 2]
            n_mirror += 1
        else:
            assert len(vals) == 7 + k_star + n
            signs = None
            prices = vals[7 + k_star:]
            n_slopes += 1

        # Merge panel columns and accumulate error bound
        cols = [[0] * N_ALL for _ in range(n)]
        eps_col = [TAIL_ERR_COL_HI + 2 * n] * N_ALL
        for p in range(k_star - 1):
            pcols, perr = panels[(knots[p], knots[p + 1])]
            base = 7 * p
            for j in range(8):
                dst = cols[base + j]
                src = pcols[j]
                for m in range(N_ALL):
                    dst[m] += src[m]
            for m in range(N_ALL):
                eps_col[m] += perr[m]

        # Check column magnitude bound for packing safety
        for j in range(n):
            for m in range(N_ALL):
                assert abs(cols[j][m]) < (1 << 66)
        assert 26 * 26 * (1 << (90 + 66 + 66)) < PACK_HALF

        # Compute error E (upper bound at scale COL_D)
        # eps_col[m] is integer upper bound on COL_D * eps_m
        # abs_l_sum[m] is at scale L_COMMON
        # E_term1 = sum_m abs_l_sum[m] * eps_col[m] / (L_COMMON * COL_D)
        # E_term2 = sum_{j,k} abs_R_sum[j][k] * eps_col[j] * (2*COL_D + eps_col[k]) / (L_COMMON * COL_D^2)
        e_num1 = 0
        e_num2 = 0
        for j in range(N_ALL):
            ej = eps_col[j]
            e_num1 += abs_l_sum[j] * ej
            arow = abs_R_sum[j]
            inner = 0
            for k in range(N_ALL):
                ark = arow[k]
                if ark:
                    inner += ark * (2 * COL_D + eps_col[k])
            e_num2 += ej * inner
        # Convert to upper bound on COL_D * E
        DE_hi = ceil_div(e_num1, L_COMMON) + ceil_div(e_num2, L_COMMON * COL_D)

        # u error Delta: eps_0 + eps_2/2 + N/D
        delta_col = eps_col[0] + ceil_div(eps_col[2], 2) + N
        assert delta_col < COL_D, f"{key} int {int_idx}: Delta >= 1"
        # Upper bound on 3 * COL_D * rho * Delta = ceil(3 * rho_int * delta_col / W_INT)
        pen_err_hi = ceil_div(3 * rho_int * delta_col, W_INT)

        # Compute omega_j (within 1 of (-4 * v_0 - sqrt(2) * v_2) / 8)
        omega = [0] * n
        for j in range(n):
            v0 = cols[j][0]
            v2 = cols[j][2]
            num_iv = iv_sub(iv_int(-4 * v0), iv_scale_int(SQRT2, v2))
            om_iv = iv_mul_rat(num_iv, 1, 8)
            lo_o = om_iv[0] >> SHIFT
            hi_o = ceil_div(om_iv[1], S)
            om_j = (lo_o + hi_o) // 2
            assert lo_o >= om_j - 1 and hi_o <= om_j + 1
            omega[j] = om_j

        # eta = 20*W / (20*W + alpha20*d)
        eta_num = 20 * W_INT
        eta_den = 20 * W_INT + alpha20 * d_int

        # Linear term b_j = floor(v^t l0 / L) + floor(eta * floor(v^t lN / L)) + floor(2*rho*a*omega_j / W^2)
        b_vec = [0] * n
        rho_2a = 2 * rho_int * a_int
        W2 = W_INT * W_INT
        for j in range(n):
            cj = cols[j]
            s0 = 0
            sN = 0
            for m in range(N_ALL):
                s0 += cj[m] * l0[m]
                sN += cj[m] * lN[m]
            b_vec[j] = (
                (s0 // L_COMMON)
                + (((sN // L_COMMON) * eta_num) // eta_den)
                + ((rho_2a * omega[j]) // W2)
            )

        # Constant b0 = floor(D*(c0 + eta*cN)/L) - floor(D*rho*a^2/W^3)
        b0 = ((COL_D * (c0 * eta_den + cN * eta_num)) // (L_COMMON * eta_den)) - (
            (COL_D * rho_int * a_int * a_int) // (W_INT * W2)
        )

        # Pack columns for exact matrix products (only need j <= i)
        pos_pack, neg_pack = _pack_cols_by_coord(cols)
        diff_pack = [pos_pack[r] - neg_pack[r] for r in range(N_ALL)]
        DL = COL_D * L_COMMON
        DW = COL_D * W_INT
        # Precompute packed bias integer: PACK_HALF in each of the n 33-byte slots
        slot_unit = ((1 << (PACK_BITS * n)) - 1) // ((1 << PACK_BITS) - 1)
        bias_all = PACK_HALF * slot_unit
        n_bytes = PACK_BYTES * n
        fb = int.from_bytes
        pb = PACK_BYTES
        ph = PACK_HALF

        if signs is not None:
            # mirror bound (half-sum)
            half_qs = 0
            d_coeff = [0] * n
            for j in range(n):
                d_coeff[j] = -signs[j] * b_vec[j] * PRICE_SCALE
            for i in range(n):
                ci = cols[i]
                ud = [0] * N_ALL
                uc = [0] * N_ALL
                un = [0] * N_ALL
                for r in range(N_ALL):
                    sr0 = 0
                    sr1 = 0
                    srn = 0
                    rd = R0_d[r]
                    rc = R0_c[r]
                    rn = RN[r]
                    start = r & 1
                    for c in range(start, N_ALL, 2):
                        vc = ci[c]
                        sr0 += rd[c] * vc
                        sr1 += rc[c] * vc
                        if start == 0:
                            srn += rn[c] * vc
                    ud[r] = sr0
                    uc[r] = sr1
                    un[r] = srn
                acc_d = bias_all
                acc_c = bias_all
                acc_n = bias_all
                for r in range(N_ALL):
                    dp = diff_pack[r]
                    acc_d += ud[r] * dp
                    acc_c += uc[r] * dp
                    if (r & 1) == 0:
                        acc_n += un[r] * dp
                bd = acc_d.to_bytes(n_bytes, "little")
                bc = acc_c.to_bytes(n_bytes, "little")
                bn = acc_n.to_bytes(n_bytes, "little")
                si = signs[i]
                ti = prices[i]
                omi = omega[i]
                off = 0
                for j in range(i + 1):
                    vd = fb(bd[off:off + pb], "little") - ph
                    vc = fb(bc[off:off + pb], "little") - ph
                    vn = fb(bn[off:off + pb], "little") - ph
                    off += pb

                    pen = (rho_int * omi * omega[j]) // DW
                    ex = (((vn // DL) * eta_num) // eta_den)
                    aij = (vd // DL) + ex - pen
                    cij = (vc // DL) + ex - pen

                    if j == i:
                        half_qs += si * b_vec[i] + aij + cij
                        neg_a = aij if aij < 0 else 0
                        neg_c = cij if cij < 0 else 0
                        d_coeff[i] += (-2 * neg_a - 2 * neg_c) * PRICE_SCALE
                    else:
                        sj = signs[j]
                        sij = si * sj
                        al = sij * aij
                        be = sij * cij
                        half_qs += 2 * (al + be)
                        ga = (al if al > 0 else 0) + (be if be > 0 else 0)
                        hp = 2 * (ga - al - be) * PRICE_SCALE
                        dt = ti - prices[j]
                        if dt > PRICE_SCALE // 2:
                            dt = PRICE_SCALE // 2
                        elif dt < -(PRICE_SCALE // 2):
                            dt = -(PRICE_SCALE // 2)
                        shift_g = 4 * ga * dt
                        d_coeff[i] += hp + shift_g
                        d_coeff[j] += hp - shift_g

            pos_d = 0
            for dj in d_coeff:
                if dj > 0:
                    pos_d += dj
            q_bound = 2 * half_qs + b0 + ceil_div(4 * pos_d, PRICE_SCALE)
        else:
            # slopes bound (half-sum)
            half_V = 0
            d_coeff = [b_vec[j] * PRICE_SCALE for j in range(n)]
            for i in range(n):
                ci = cols[i]
                ud = [0] * N_ALL
                uc = [0] * N_ALL
                un = [0] * N_ALL
                for r in range(N_ALL):
                    sr0 = 0
                    sr1 = 0
                    srn = 0
                    rd = R0_d[r]
                    rc = R0_c[r]
                    rn = RN[r]
                    start = r & 1
                    for c in range(start, N_ALL, 2):
                        vc = ci[c]
                        sr0 += rd[c] * vc
                        sr1 += rc[c] * vc
                        if start == 0:
                            srn += rn[c] * vc
                    ud[r] = sr0
                    uc[r] = sr1
                    un[r] = srn
                acc_d = bias_all
                acc_c = bias_all
                acc_n = bias_all
                for r in range(N_ALL):
                    dp = diff_pack[r]
                    acc_d += ud[r] * dp
                    acc_c += uc[r] * dp
                    if (r & 1) == 0:
                        acc_n += un[r] * dp
                bd = acc_d.to_bytes(n_bytes, "little")
                bc = acc_c.to_bytes(n_bytes, "little")
                bn = acc_n.to_bytes(n_bytes, "little")
                ti = prices[i]
                omi = omega[i]
                off = 0
                for j in range(i + 1):
                    vd = fb(bd[off:off + pb], "little") - ph
                    vc = fb(bc[off:off + pb], "little") - ph
                    vn = fb(bn[off:off + pb], "little") - ph
                    off += pb

                    pen = (rho_int * omi * omega[j]) // DW
                    ex = (((vn // DL) * eta_num) // eta_den)
                    a = (vd // DL) + ex - pen
                    ap = (vc // DL) + ex - pen

                    ga = (a if a > 0 else 0) + (ap if ap > 0 else 0)
                    hp = ga - a - ap
                    if j == i:
                        half_V += ga + hp
                        c2 = 2 * ti
                        if c2 > PRICE_SCALE:
                            c2 = PRICE_SCALE
                        elif c2 < -PRICE_SCALE:
                            c2 = -PRICE_SCALE
                        d_coeff[i] -= 2 * hp * c2
                    else:
                        half_V += 2 * (ga + hp)
                        tj = prices[j]
                        cm = ti - tj
                        if cm > PRICE_SCALE:
                            cm = PRICE_SCALE
                        elif cm < -PRICE_SCALE:
                            cm = -PRICE_SCALE
                        cp = ti + tj
                        if cp > PRICE_SCALE:
                            cp = PRICE_SCALE
                        elif cp < -PRICE_SCALE:
                            cp = -PRICE_SCALE
                        d_coeff[i] += -2 * ga * cm - 2 * hp * cp
                        d_coeff[j] += 2 * ga * cm - 2 * hp * cp

            abs_d = 0
            for dj in d_coeff:
                abs_d += abs(dj)
            q_bound = 2 * half_V + b0 + ceil_div(2 * abs_d, PRICE_SCALE)

        budget = 4 * N * N + 4 * N + 2
        top = q_bound + budget + DE_hi + pen_err_hi
        rad = max(abs(u0 - a_int), abs(u1 - a_int))
        # Exact upper bound on CAP_SCALE * (top / COL_D + rho * rad^2 / W^3)
        debit = rho_int * rad * rad  # units of 1 / W^3
        # Combine exact rational: top/COL_D + debit/W^3
        c_val = ceil_div(CAP_SCALE * (top * (W_INT ** 3) + debit * COL_D), COL_D * (W_INT ** 3))
        if c_val > cap12:
            cap12 = c_val

    assert prev_u1 == W_INT, f"{key}: partition ends at {prev_u1}, expected {W_INT}"
    return (key, len(intervals), cap12, pivots, n_mirror, n_slopes, n_dpos)


# ---------------------------------------------------------------------------
# 6. Continuum Verifier (Section 5, all 625 rectangles)
# ---------------------------------------------------------------------------
def verify_continuum(cert_dir, caps_by_key, b_star_override=None, cover_lines_override=None,
                     corrupt_mode=None):
    b_star = B_STAR if b_star_override is None else b_star_override
    b_star_iv = iv_frac(b_star)

    if cover_lines_override is None:
        with open(os.path.join(cert_dir, "cover.txt")) as f:
            lines = [l.strip() for l in f if l.strip()]
    else:
        lines = list(cover_lines_override)

    q10e7 = [int(x) for x in lines[0].split()]
    keys = lines[1].split()
    assert len(q10e7) == N_MODES
    assert len(keys) == 44
    for k in keys:
        assert k in caps_by_key, f"Missing cap for key {k}"

    q_iv = [iv_rat(v, Q_SCALE) for v in q10e7]
    b7, b9, g7, g9 = compute_rotation_tables()
    caps_iv = [iv_rat(caps_by_key[k], CAP_SCALE) for k in keys]
    alpha_fracs = [Fraction(_alpha20_for_key(k), 20) for k in keys]

    # Load raw integer matrices and ell for each key (scale FMAT_SCALE)
    f_ell = []
    f_M = []  # list of 4 matrices per key (sizes 13, 13, 14, 13)
    f_N = []  # 14x14 per key
    for k in keys:
        with open(os.path.join(cert_dir, f"f{k}.z"), "rb") as f:
            raw = zlib.decompress(f.read()).decode("ascii")
        hdr = [int(x) for x in raw.splitlines()[0].split()]
        f_ell.append(hdr[:13])
        idx = 13
        m0, idx = _parse_lower_tri(hdr, idx, 13)
        m1, idx = _parse_lower_tri(hdr, idx, 13)
        m2, idx = _parse_lower_tri(hdr, idx, 14)
        m3, idx = _parse_lower_tri(hdr, idx, 13)
        ni, idx = _parse_lower_tri(hdr, idx, 14)
        f_M.append((m0, m1, m2, m3))
        f_N.append(ni)

    # Tiling state machine
    rect_lines = lines[2:]
    expected_x = 0
    expected_th = 0
    cur_x0 = None
    cur_x1 = None
    total_pivots = 0
    n_rects = 0

    for r_idx, line in enumerate(rect_lines):
        vals = [int(x) for x in line.split()]
        assert len(vals) == 6 + 44 + 6, f"rect {r_idx}: bad field count {len(vals)}"
        x0, x1, th0, th1, l_int, z_int = vals[:6]
        lams = vals[6:50]
        v7_int, v9_int, mu_int, e_int, c_int, rho2_int = vals[50:56]

        if corrupt_mode == "drop_rect" and r_idx == 10:
            continue
        if corrupt_mode == "neg_rho2" and rho2_int > 0:
            rho2_int = -rho2_int
            corrupt_mode = "done"

        # Nonnegativity assertions
        assert v7_int >= 0, f"rect {r_idx}: negative v7"
        assert v9_int >= 0, f"rect {r_idx}: negative v9"
        assert mu_int >= 0, f"rect {r_idx}: negative mu"
        assert c_int >= 0, f"rect {r_idx}: negative c"
        assert rho2_int >= 0, f"rect {r_idx}: negative rho_2"
        for lv in lams:
            assert lv >= 0, f"rect {r_idx}: negative lambda"
        assert l_int > 0 and z_int >= 0
        assert 0 <= x0 < x1 <= COV_SCALE
        assert 0 <= th0 < th1 <= 2 * COV_SCALE

        # Exact gap-free tiling check
        if expected_th == 0:
            assert x0 == expected_x, f"rect {r_idx}: x gap {expected_x} -> {x0}"
            cur_x0, cur_x1 = x0, x1
        else:
            assert x0 == cur_x0 and x1 == cur_x1, f"rect {r_idx}: x mismatch inside group"
        assert th0 == expected_th, f"rect {r_idx}: theta gap {expected_th} -> {th0}"
        expected_th = th1
        if expected_th == 2 * COV_SCALE:
            expected_th = 0
            expected_x = x1

        # Convert parameters to Iv
        x0_iv = iv_rat(x0, COV_SCALE)
        x1_iv = iv_rat(x1, COV_SCALE)
        th0_iv = iv_rat(th0, COV_SCALE)
        th1_iv = iv_rat(th1, COV_SCALE)
        l_iv = iv_rat(l_int, COV_SCALE)
        z_iv = iv_rat(z_int, COV_SCALE)

        one_minus_x0 = iv_sub(iv_int(1), x0_iv)
        z2 = iv_mul(z_iv, z_iv)
        D1 = iv_add(
            iv_add(iv_mul(z2, one_minus_x0), iv_mul(iv_mul(SIGMA, z_iv), iv_exp(iv_mul_rat(z2, -1, 2)))),
            iv_mul(iv_sub(iv_int(1), z2), iv_sub(iv_int(1), iv_mul(SIGMA, iv_gauss_int(z_iv)))),
        )
        D2 = iv_add(one_minus_x0, th1_iv)
        P_hi = min(D1[1], D2[1])
        P_iv = (P_hi, P_hi)  # upper bound on E Z^2 d_i

        # Multipliers
        v7_iv = iv_rat(v7_int, MUL_SCALE)
        v9_iv = iv_rat(v9_int, MUL_SCALE)
        mu_iv = iv_rat(mu_int, MUL_SCALE)
        e_iv = iv_rat(e_int, MUL_SCALE)
        c_iv = iv_rat(c_int, MUL_SCALE)
        rho2_iv = iv_rat(rho2_int, MUL_SCALE)
        c3_iv = iv_mul_rat(c_iv, 1, 3)

        # Accumulate M_s, L, B, N_P using exact integer sums where possible (fast!)
        denom_ML = MUL_SCALE * FMAT_SCALE
        M_s_int = [
            [[0] * 13 for _ in range(13)],
            [[0] * 13 for _ in range(13)],
            [[0] * 14 for _ in range(14)],
            [[0] * 13 for _ in range(13)],
        ]
        L_int = [0] * 13
        B_iv = iv_add(iv_add(v7_iv, v9_iv), iv_add(mu_iv, e_iv))
        N_P = [[iv_zero() for _ in range(14)] for _ in range(14)]

        for i_k, lv in enumerate(lams):
            if lv == 0:
                continue
            lam_iv = iv_rat(lv, MUL_SCALE)
            B_iv = iv_add(B_iv, iv_mul(lam_iv, caps_iv[i_k]))
            ell_k = f_ell[i_k]
            for j in range(13):
                L_int[j] += lv * ell_k[j]
            ms = f_M[i_k]
            for s in range(4):
                ms_s = ms[s]
                dst = M_s_int[s]
                dim = 14 if s == 2 else 13
                for r in range(dim):
                    src_r = ms_s[r]
                    dst_r = dst[r]
                    for cc in range(r + 1):
                        dst_r[cc] += lv * src_r[cc]
            # N_P term: lam_iv / (1 + alpha_i * P) * N_i
            den_i = iv_add(iv_int(1), iv_mul(iv_frac(alpha_fracs[i_k]), P_iv))
            wt_i = iv_div(lam_iv, den_i)
            nk = f_N[i_k]
            for r in range(14):
                nk_r = nk[r]
                np_r = N_P[r]
                for cc in range(r + 1):
                    v_ij = nk_r[cc]
                    if v_ij:
                        np_r[cc] = iv_add(np_r[cc], iv_mul_rat(wt_i, v_ij, FMAT_SCALE))

        # Convert M_s_int to Iv (lower triangle mirrored)
        M_s = []
        for s in range(4):
            dim = 14 if s == 2 else 13
            mat = [[iv_zero()] * dim for _ in range(dim)]
            src = M_s_int[s]
            for r in range(dim):
                for cc in range(r + 1):
                    v = iv_rat(src[r][cc], denom_ML)
                    mat[r][cc] = v
                    mat[cc][r] = v
            M_s.append(mat)
        for r in range(14):
            for cc in range(r):
                N_P[cc][r] = N_P[r][cc]
        L_iv = [iv_rat(v, denom_ML) for v in L_int]

        Gamma = [iv_add(iv_mul(v7_iv, g7[m]), iv_mul(v9_iv, g9[m])) for m in range(N_MODES)]

        # Check all D_{delta, r} for delta in {0,1}, r in 0..25
        A0 = None
        for delta in (0, 1):
            sgn_q = 2 * delta - 1
            for r in range(DEG_MAX + 1):
                p = 1 - (r & 1)
                s = 2 * delta + p
                dim = 14 if s == 2 else 13
                base = M_s[s]
                D = [list(row) for row in base]
                rh = r >> 1
                for j in range(13):
                    add_v = e_iv
                    m_deg = j + rh
                    if m_deg <= 12:
                        gm = Gamma[m_deg]
                        qm = q_iv[m_deg]
                        add_v = iv_add(add_v, iv_add(gm, qm if sgn_q > 0 else iv_neg(qm)))
                    D[j][j] = iv_add(D[j][j], add_v)
                if s == 2:
                    D[13][13] = iv_add(D[13][13], iv_mul(mu_iv, g7[rh]))
                    D[0][0] = iv_add(D[0][0], c_iv)
                    if r == 1:
                        for rr in range(14):
                            for cc in range(14):
                                D[rr][cc] = iv_add(D[rr][cc], N_P[rr][cc])
                elif s == 1 and r > 0:
                    D[0][0] = iv_add(D[0][0], c3_iv)
                    if r == 2:
                        D[0][0] = iv_sub(D[0][0], rho2_iv)

                if delta == 0 and r == 0:
                    A0 = D
                    continue
                if delta == 0 and r == 1:
                    # Delete row and column 0
                    D_sub = [row[1:] for row in D[1:]]
                    total_pivots += check_pd_int_schur(D_sub)
                else:
                    total_pivots += check_pd_int_schur(D)

        # Concavity check: (A0)_{00} < 0
        assert A0[0][0][1] < 0, f"rect {r_idx}: A0[0][0] not strictly negative"

        # Endpoint matrices E(x0) and E(x1)
        u_l = iv_exp(iv_mul_rat(iv_mul(l_iv, l_iv), -1, 2))
        y_l = iv_mul(SIGMA, iv_gauss_int(l_iv))
        y2 = iv_mul(y_l, y_l)
        two_y_sig_div_l = iv_div(iv_scale_int(iv_mul(y_l, SIGMA), 2), l_iv)
        th_bonus = iv_mul_rat(iv_mul(iv_mul(rho2_iv, iv_mul(SIGMA, SIGMA)), iv_mul(th0_iv, th0_iv)), 1, 2)
        base_last = iv_add(iv_sub(b_star_iv, B_iv), th_bonus)

        for x_end in (x0_iv, x1_iv):
            m0 = iv_mul(SIGMA, x_end)
            p_tan = iv_add(y2, iv_mul(two_y_sig_div_l, iv_sub(u_l, x_end)))
            last = iv_add(
                iv_sub(base_last, iv_mul(c_iv, p_tan)),
                iv_sub(iv_mul(A0[0][0], iv_mul(m0, m0)), iv_scale_int(iv_mul(L_iv[0], m0), 2)),
            )
            E = [[iv_zero()] * 13 for _ in range(13)]
            for j in range(1, 13):
                for cc in range(1, 13):
                    E[j - 1][cc - 1] = A0[j][cc]
                off = iv_sub(iv_mul(m0, A0[j][0]), L_iv[j])
                E[j - 1][12] = off
                E[12][j - 1] = off
            E[12][12] = last
            total_pivots += check_pd_int_schur(E)
        n_rects += 1

    assert expected_x == COV_SCALE and expected_th == 0, (
        f"Incomplete tiling: ended at x={expected_x}, th={expected_th}"
    )
    return n_rects, total_pivots


# ---------------------------------------------------------------------------
# 7. AST Zero-Float Self-Audit
# ---------------------------------------------------------------------------
def audit_zero_floats(script_path):
    with open(script_path) as f:
        src = f.read()
    tree = ast.parse(src, filename=script_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call found at line {node.lineno}")


def _expect_fail(name, fn):
    try:
        fn()
    except AssertionError as exc:
        print(f"  [PASS NC] {name}: rejected ({exc})")
        return True
    raise RuntimeError(f"Negative control FAILED to reject: {name}")


def run_negative_controls(cert_dir, caps_by_key, panel_cache):
    print("Running 8 negative controls...")
    with open(os.path.join(cert_dir, "cover.txt")) as f:
        cover_lines = [l.strip() for l in f if l.strip()]

    # NC1: Stronger claim b_* = 563538/1000000
    _expect_fail(
        "NC1 stronger claim b*=563538/1000000",
        lambda: verify_continuum(cert_dir, caps_by_key, b_star_override=Fraction(563538, 1000000)),
    )

    # NC2: Drop a continuum rectangle (gap in tiling)
    _expect_fail(
        "NC2 dropped continuum rectangle",
        lambda: verify_continuum(cert_dir, caps_by_key, corrupt_mode="drop_rect"),
    )

    # NC3: Negate rho_2 multiplier
    _expect_fail(
        "NC3 negative rho_2 multiplier",
        lambda: verify_continuum(cert_dir, caps_by_key, corrupt_mode="neg_rho2"),
    )

    # NC4: Corrupt fibre caps upward by +1e-6 (weakens bound B, fails continuum PD)
    bad_caps = dict(caps_by_key)
    for k in bad_caps:
        bad_caps[k] = bad_caps[k] + 10 ** 6
    _expect_fail(
        "NC4 inflated fibre caps (+1e-6)",
        lambda: verify_continuum(cert_dir, bad_caps),
    )

    # NC5: Corrupt fibre interval partition (gap in [0,1])
    _expect_fail(
        "NC5 gap in fibre interval partition",
        lambda: _verify_one_form(("a675", os.path.join(cert_dir, "fa675.z"), panel_cache, "gap_fibre")),
    )

    # NC6: Corrupt Lemma 2 d_i upward above 1 - A/sigma
    _expect_fail(
        "NC6 Lemma 2 d_i raised above bound",
        lambda: _verify_one_form(("a740", os.path.join(cert_dir, "fa740.z"), panel_cache, "bad_lemma2")),
    )

    # NC7: Flip a sign in mirror intervals (d850, 22 mirror intervals) -> cap exceeds reported cap
    def _nc7():
        _, _, bad_cap, _, n_mir, _, _ = _verify_one_form(
            ("d850", os.path.join(cert_dir, "fd850.z"), panel_cache, "flip_sign")
        )
        assert n_mir > 0
        assert bad_cap <= REPORTED_CAPS["d850"], f"flipped sign cap {bad_cap} > {REPORTED_CAPS['d850']}"

    _expect_fail("NC7 flipped sign in mirror interval (d850)", _nc7)

    # NC8: Corrupt a fibre matrix M0[0][0] negative (breaks PD)
    _expect_fail(
        "NC8 corrupted fibre matrix breaks PD",
        lambda: _verify_one_form(("a675", os.path.join(cert_dir, "fa675.z"), panel_cache, "break_mat_pd")),
    )


def main():
    t0 = time.monotonic()
    script_path = os.path.abspath(__file__)
    audit_zero_floats(script_path)
    print("AST zero-float audit: PASS (0 float literals, 0 float() calls)")

    cert_dir = sys.argv[1] if len(sys.argv) > 1 else "/var/tmp/moonshot32-grothendieck-real-complex/codex_step3"
    n_workers = int(sys.argv[2]) if len(sys.argv) > 2 else 7

    with open(os.path.join(cert_dir, "cover.txt")) as f:
        cover_lines = [l.strip() for l in f if l.strip()]
    q10e7 = [int(x) for x in cover_lines[0].split()]
    keys = cover_lines[1].split()
    assert len(keys) == 44

    # 1. Benchmarks, q, complex phase test
    cmp_info = verify_benchmarks_and_constants(q10e7)
    print(f"Benchmarks & complex phase test: PASS (gain over Step 2 = {cmp_info['gain_step2']})")

    # 2. Collect unique panels across all 44 fibre forms
    unique_panels = set()
    for k in keys:
        with open(os.path.join(cert_dir, f"f{k}.z"), "rb") as f:
            raw = zlib.decompress(f.read()).decode("ascii")
        for line in raw.splitlines()[1:]:
            vals = [int(x) for x in line.split()]
            ks = vals[7:7 + abs(vals[6])]
            for p in range(len(ks) - 1):
                unique_panels.add((ks[p], ks[p + 1]))
    sorted_panels = sorted(unique_panels)
    print(f"Building {len(sorted_panels)} unique Gaussian panels with {n_workers} workers...")
    t_p = time.monotonic()
    panel_cache = {}
    with multiprocessing.Pool(processes=n_workers) as pool:
        for pair, cols, err_hi in pool.imap_unordered(build_panel_data, sorted_panels, chunksize=16):
            panel_cache[pair] = (cols, err_hi)
    print(f"Panels built in {time.monotonic() - t_p:.2f}s")

    # 3. Verify all 44 fibre forms (2,590 intervals)
    print(f"Verifying all 44 fibre forms with {n_workers} workers...")
    t_f = time.monotonic()
    tasks = [(k, os.path.join(cert_dir, f"f{k}.z"), None, None) for k in keys]
    caps_by_key = {}
    total_int = 0
    total_piv_fibre = 0
    total_mirror = 0
    total_slopes = 0
    total_dpos = 0
    with multiprocessing.Pool(processes=n_workers, initializer=_init_worker, initargs=(panel_cache,)) as pool:
        for key, n_int, cap12, pivs, n_mir, n_slp, n_dp in pool.imap_unordered(_verify_one_form, tasks):
            assert cap12 == REPORTED_CAPS[key], f"Cap mismatch for {key}: {cap12} != {REPORTED_CAPS[key]}"
            caps_by_key[key] = cap12
            total_int += n_int
            total_piv_fibre += pivs
            total_mirror += n_mir
            total_slopes += n_slp
            total_dpos += n_dp
    print(
        f"Fibres verified in {time.monotonic() - t_f:.2f}s: "
        f"forms={len(caps_by_key)}, intervals={total_int} "
        f"(mirror={total_mirror}, slopes={total_slopes}, d>0={total_dpos}), "
        f"fibre_pivots={total_piv_fibre}"
    )

    # 4. Verify all 625 continuum rectangles
    print("Verifying all 625 continuum rectangles...")
    t_c = time.monotonic()
    n_rects, cont_pivots = verify_continuum(cert_dir, caps_by_key)
    total_pivots = total_piv_fibre + cont_pivots
    print(
        f"Continuum verified in {time.monotonic() - t_c:.2f}s: "
        f"rectangles={n_rects}, cont_pivots={cont_pivots}, total_pivots={total_pivots}"
    )

    # 5. Run negative controls
    t_nc = time.monotonic()
    run_negative_controls(cert_dir, caps_by_key, panel_cache)
    print(f"Negative controls passed in {time.monotonic() - t_nc:.2f}s")

    rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"Total elapsed: {time.monotonic() - t0:.2f}s, parent peak RSS: {rss_kb} KiB")
    print("VERDICT: PASS  K_G^R >= 1000000/563539 > 1.774500078965253")


if __name__ == "__main__":
    main()
