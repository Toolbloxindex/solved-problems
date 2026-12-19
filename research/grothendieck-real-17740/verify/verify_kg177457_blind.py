#!/usr/bin/env python3
"""Independent zero-float clean-room verifier for Step 4 real Grothendieck bound.

Theorem claimed:
    K_G^R >= 1000000000000 / 563515105477 > 1.774575322437057

Constraints:
- Python 3 standard library only (os, sys, zlib, time, hashlib, gc).
- Zero floats, zero math/numpy/scipy/fractions, zero imports from codex_step4/.
- Independent 352-bit dyadic integer interval arithmetic.
- Independent Stormer formula for pi (with Gaussian-integer proof).
- Independent positive-term Dawson/Kummer series for Gaussian integral.
- Independent alternating Taylor series for cos (verified via Chebyshev cubics).
- Independent dyadic argument reduction + reciprocal exp (zero cancellation).
- Independent exact Bernstein-Vandermonde inverse for panel interpolation.
- Independent Gershgorin-compensated integer Schur-complement PD verification
  at 192-bit scale (tracking exact lower bound of every single pivot).
"""

import gc
import hashlib
import os
import sys
import time
import zlib

# ==============================================================================
# Constants & Scales
# ==============================================================================
PBITS = 352
ONE = 1 << PBITS
ONE_SQ = ONE * ONE

QBITS = 192
QSCALE = 1 << QBITS

D_CUBE = 1 << 64          # Cube moment scale
W_SCALE = 10**8           # Node / rectangle parameter scale
T_PRICE = 10**9           # Dual price scale
Q_OP_SCALE = 10**7        # Operator coefficient scale
CAP_SCALE = 10**12        # Fibre cap & target b_* scale
U_MULT = 10**14           # Matrix block & multiplier scale
L_FORM = 4 * 49 * U_MULT  # Common denominator for expanded row forms

TARGET_NUM = 563515105477
TARGET_DEN = 10**12

EXPECTED_Q = [
    10000000, -6917500, -894700, 827000, 1068200, 424800, -77900,
    -215100, -273500, -157500, -6200, 83800, 84200, 24300,
]

PANEL_NODES = (0, 5, 19, 39, 61, 81, 95, 100)  # / 100
KNOT_DEN = 256
MAX_DEG = 27
KNOT_LO = -9 * KNOT_DEN
KNOT_HI = 9 * KNOT_DEN


# ==============================================================================
# Pure Integer Utilities (no math module)
# ==============================================================================
def cdiv(a, b):
    """Ceiling division for integers with b > 0."""
    return -((-a) // b)


def rdiv_nearest(a, b):
    """Round-to-nearest integer division for b > 0 (error <= 1/2)."""
    return (2 * a + b) // (2 * b)


def isqrt(n):
    """Exact integer square root floor(sqrt(n)) for n >= 0."""
    if n < 0:
        raise ValueError("isqrt of negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def gcd(a, b):
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def lcm(a, b):
    return (a // gcd(a, b)) * b


def comb(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    r = 1
    for i in range(1, k + 1):
        r = (r * (n - k + i)) // i
    return r


def fmt_rat(num, den, digits=18):
    """Format rational num/den as decimal string using pure integer arithmetic."""
    if den < 0:
        num, den = -num, -den
    sign = "-" if num < 0 else ""
    num = abs(num)
    ip = num // den
    rem = num % den
    frac = []
    for _ in range(digits):
        rem *= 10
        frac.append(str(rem // den))
        rem %= den
    return sign + str(ip) + "." + "".join(frac)


def fmt_sci_pos(num, den, sig=8):
    """Format strictly positive rational num/den in scientific notation."""
    if num <= 0 or den <= 0:
        return fmt_rat(num, den, 12)
    exp10 = 0
    n, d = num, den
    while n < d:
        n *= 10
        exp10 -= 1
    while n >= 10 * d:
        d *= 10
        exp10 += 1
    digits = []
    for _ in range(sig):
        q = n // d
        digits.append(str(q))
        n = (n % d) * 10
    s = digits[0] + ("." + "".join(digits[1:]) if sig > 1 else "")
    return s + "e" + (f"+{exp10}" if exp10 >= 0 else str(exp10))


def read_vmhwm_kib():
    try:
        with open("/proc/self/status", "r", encoding="ascii") as f:
            for line in f:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1])
    except OSError:
        pass
    return -1


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 16)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


# ==============================================================================
# Dyadic Integer Interval Arithmetic: tuple (lo, hi) representing [lo/ONE, hi/ONE]
# ==============================================================================
def iv_int(n):
    v = n * ONE
    return (v, v)


def iv_rat(p, q):
    assert q > 0
    return ((p * ONE) // q, cdiv(p * ONE, q))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_div_int(a, k):
    assert k > 0
    return (a[0] // k, cdiv(a[1], k))


def iv_mul(a, b):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    mn = p0 if p0 <= p1 else p1
    if p2 < mn:
        mn = p2
    if p3 < mn:
        mn = p3
    mx = p0 if p0 >= p1 else p1
    if p2 > mx:
        mx = p2
    if p3 > mx:
        mx = p3
    return (mn >> PBITS, cdiv(mx, ONE))


def iv_sq(a):
    lo, hi = a
    if lo >= 0:
        return ((lo * lo) >> PBITS, cdiv(hi * hi, ONE))
    if hi <= 0:
        return ((hi * hi) >> PBITS, cdiv(lo * lo, ONE))
    m = lo * lo if -lo >= hi else hi * hi
    return (0, cdiv(m, ONE))


def iv_inv(a):
    lo, hi = a
    if lo > 0:
        return (ONE_SQ // hi, cdiv(ONE_SQ, lo))
    if hi < 0:
        pos = iv_inv((-hi, -lo))
        return (-pos[1], -pos[0])
    raise ZeroDivisionError("interval inversion straddles zero")


def iv_div(a, b):
    return iv_mul(a, iv_inv(b))


def iv_sqrt(a):
    lo, hi = a
    assert lo >= 0, "iv_sqrt of negative interval"
    slo = isqrt(lo * ONE)
    r = isqrt(hi * ONE)
    shi = r if r * r == hi * ONE else r + 1
    return (slo, shi)


def iv_pow(a, n):
    assert n >= 0
    res = (ONE, ONE)
    base = a
    while n > 0:
        if n & 1:
            res = iv_mul(res, base)
        n >>= 1
        if n:
            base = iv_sq(base)
    return res


def iv_overlap(a, b):
    return a[0] <= b[1] and b[0] <= a[1]


# ==============================================================================
# Independent Transcendental Functions with Self-Verified Error Bounds
# ==============================================================================
def _gauss_pow(re, im, n):
    rr, ri = 1, 0
    br, bi = re, im
    while n > 0:
        if n & 1:
            rr, ri = rr * br - ri * bi, rr * bi + ri * br
        n >>= 1
        if n:
            br, bi = br * br - bi * bi, 2 * br * bi
    return rr, ri


def _verify_stormer_identity():
    # Prove (57+i)^44 (239+i)^7 (682-i)^12 (12943+i)^24 = c * (1+i) with c > 0.
    z = (1, 0)
    for re, im, pw in ((57, 1, 44), (239, 1, 7), (682, -1, 12), (12943, 1, 24)):
        pr, pi = _gauss_pow(re, im, pw)
        z = (z[0] * pr - z[1] * pi, z[0] * pi + z[1] * pr)
    assert z[0] == z[1] and z[0] > 0, "Stormer identity failed"
    # Verify total angle is strictly inside (0, pi/2):
    # Using atan(u) in (u/(1+u^2), u) for u > 0:
    # Lower: 44*57/(57^2+1) + 7*239/(239^2+1) - 12/682 + 24*12943/(12943^2+1) > 0
    # Upper: 44/57 + 7/239 - 12*682/(682^2+1) + 24/12943 < 1 < pi/2
    assert 44 * 57 * 682 > 12 * (57 * 57 + 1)
    assert 44 * 239 * 12943 + 7 * 57 * 12943 + 24 * 57 * 239 < 57 * 239 * 12943


def _atan_inv_int(q):
    """Alternating series for atan(1/q), integer q >= 2, rigorous bracket."""
    assert q >= 2
    guard = ONE * (1 << 24)
    # Accumulate exact interval term by term using 1/(q^(2k+1)) scaled by ONE
    lo = 0
    hi = 0
    q2 = q * q
    # Track exact numerator/denominator power of q: power = q^(2k+1)
    # Maintain strict upper/lower bounds on ONE / ((2k+1) * power)
    pwr = q
    k = 0
    while True:
        den = (2 * k + 1) * pwr
        t_lo = ONE // den
        t_hi = cdiv(ONE, den)
        if k % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        if den > guard:
            # Alternating series remainder has sign of next term (k+1)
            # and magnitude <= 1 / den_next < 1 / den
            next_den = (2 * k + 3) * pwr * q2
            rem_hi = cdiv(ONE, next_den)
            if k % 2 == 0:
                lo -= rem_hi
            else:
                hi += rem_hi
            return (lo, hi)
        pwr *= q2
        k += 1


def compute_pi():
    _verify_stormer_identity()
    a1 = _atan_inv_int(57)
    a2 = _atan_inv_int(239)
    a3 = _atan_inv_int(682)
    a4 = _atan_inv_int(12943)
    # pi = 4 * (44*a1 + 7*a2 - 12*a3 + 24*a4)
    s = iv_add(iv_mul_int(a1, 44), iv_mul_int(a2, 7))
    s = iv_sub(s, iv_mul_int(a3, 12))
    s = iv_add(s, iv_mul_int(a4, 24))
    pi = iv_mul_int(s, 4)
    # Sanity cross-check against known digits 3.14159265358979323846
    assert 314159265358979323846 * ONE < pi[0] * 10**20
    assert pi[1] * 10**20 < 314159265358979323847 * ONE
    return pi


def iv_exp(x):
    """Independent exp(x): reciprocal for negative, dyadic squaring for >= 0."""
    lo, hi = x
    if hi < 0:
        return iv_inv(iv_exp((-hi, -lo)))
    if lo < 0 < hi:
        return (iv_exp((lo, 0))[0], iv_exp((0, hi))[1])
    # Now 0 <= lo <= hi
    if hi == 0:
        return (ONE, ONE)
    # Reduce by 2^m so r <= 1/2
    m = 0
    r_hi = hi
    half = ONE >> 1
    while r_hi > half:
        m += 1
        r_hi >>= 1
    r = (lo >> m, cdiv(hi, 1 << m))
    # Evaluate sum_{k=0}^{N} r^k / k! with N=80
    # Tail bound for 0 <= r <= 1/2: sum_{k>=N+1} r^k/k! <= 2 * (1/2)^(N+1) / (N+1)!
    N = 80
    fact = 1
    for j in range(1, N + 2):
        fact *= j
    # Verify tail <= 1 / (ONE * 2^16)
    assert fact * (1 << N) >= ONE * (1 << 16)
    # Horner evaluation from k=N down to 0
    acc = (ONE, ONE)
    for k in range(N, 0, -1):
        acc = iv_add((ONE, ONE), iv_div_int(iv_mul(acc, r), k))
    # Add rigorous tail upper bound 1 (in units of 1/ONE)
    acc = (acc[0], acc[1] + 1)
    for _ in range(m):
        acc = iv_sq(acc)
    return acc


def iv_cos(x):
    """Alternating Taylor series for cos(x) with |x| <= 2."""
    lo, hi = x
    if hi < 0:
        return iv_cos((-hi, -lo))
    assert -2 * ONE <= lo and hi <= 2 * ONE
    x2 = iv_sq(x)
    N = 70  # last term degree 2N=140, remainder <= 2^142 / 142!
    fact = 1
    for j in range(1, 2 * N + 3):
        fact *= j
    assert fact >= (1 << (2 * N + 2)) * ONE * (1 << 16)
    # Evaluate sum_{k=0}^N (-1)^k (x^2)^k / (2k)! via Horner
    acc = (ONE, ONE)
    for k in range(N, 0, -1):
        term = iv_div_int(iv_mul(acc, x2), (2 * k - 1) * (2 * k))
        acc = iv_sub((ONE, ONE), term)
    # Enlarge by rigorous tail bound 1 unit of 1/ONE
    return (acc[0] - 1, acc[1] + 1)


def iv_erf_int(x):
    """Compute int_0^x exp(-t^2/2) dt via positive-term Kummer/Dawson series.

    Identity: exp(-x^2/2) * sum_{k=0}^infty x^{2k+1} / (2k+1)!! = int_0^x exp(-t^2/2) dt.
    Zero cancellation for all x >= 0.
    """
    lo, hi = x
    if hi < 0:
        pos = iv_erf_int((-hi, -lo))
        return (-pos[1], -pos[0])
    if lo < 0 < hi:
        return (iv_erf_int((lo, 0))[0], iv_erf_int((0, hi))[1])
    if hi == 0:
        return (0, 0)
    assert hi <= 9 * ONE, "erf_int domain exceeded"
    # Choose N so tail ratio x^2 / (2N+3) <= 1/2 and 2 * t_N < 1/(ONE*2^20)
    x2 = iv_sq(x)
    # Compute t_0 = x, t_k = t_{k-1} * x^2 / (2k+1)
    # Wait: even tighter, compute at exact endpoints lo and hi using monotonicity!
    # Since erf_int(u) is strictly increasing, lower = erf_int_pt(lo), upper = erf_int_pt(hi)!
    if lo == hi:
        return _erf_int_point(lo)
    return (_erf_int_point(lo)[0], _erf_int_point(hi)[1])


def _erf_int_point(x_int):
    """Enclosure of int_0^{x_int/ONE} exp(-t^2/2) dt for 0 <= x_int <= 9*ONE."""
    if x_int == 0:
        return (0, 0)
    # Work in fixed-point shifted by EXTRA bits to make summation tight
    EXTRA = 64
    SCALE = ONE << EXTRA
    # Represent x^2 at SCALE
    x_s = x_int << EXTRA
    x2_s = (x_int * x_int) >> (PBITS - EXTRA)
    x2_s_hi = cdiv(x_int * x_int, 1 << (PBITS - EXTRA))
    # Accumulate positive terms t_k = x^{2k+1} / (2k+1)!!
    s_lo = x_s
    s_hi = x_s
    t_lo = x_s
    t_hi = x_s
    k = 1
    # Need 2*k+1 >= 2 * (x^2) before trusting geometric tail <= 2 * t_k
    two_x2_ceil = 2 * cdiv(x2_s_hi, SCALE)
    # Guard ensures tail error << 1/ONE even after multiplying by exp(-x^2/2) <= 1
    tol = 1 << EXTRA
    while True:
        d = 2 * k + 1
        t_lo = (t_lo * x2_s) // (SCALE * d)
        t_hi = cdiv(t_hi * x2_s_hi, SCALE * d)
        s_lo += t_lo
        s_hi += t_hi
        if d >= two_x2_ceil and t_hi * 4 < tol:
            # Remaining sum <= t_hi * (1/2 + 1/4 + ...) = t_hi (actually <= 2*t_next <= t_hi)
            # Add conservative 2 * t_hi to s_hi
            s_hi += 2 * t_hi
            break
        k += 1
        assert k < 600, "erf_int_point failed to converge"
    dawson = (s_lo >> EXTRA, cdiv(s_hi, 1 << EXTRA))
    # Multiply by exp(-x^2/2)
    ex = iv_exp(iv_div_int(iv_neg(iv_sq((x_int, x_int))), 2))
    return iv_mul(ex, dawson)


# Initialize global transcendentals
PI = compute_pi()
SIGMA = iv_sqrt(iv_div(iv_int(2), PI))
HALF_SIGMA = iv_div_int(SIGMA, 2)


def iv_phi(x):
    """Standard Gaussian density phi(x) = exp(-x^2/2) / sqrt(2*pi)."""
    ex = iv_exp(iv_div_int(iv_neg(iv_sq(x)), 2))
    return iv_mul(HALF_SIGMA, ex)


def iv_Phi0(x):
    """int_0^x phi(t) dt = (sigma/2) * int_0^x exp(-t^2/2) dt."""
    return iv_mul(HALF_SIGMA, iv_erf_int(x))


# ==============================================================================
# Rotation Constants (independently enumerated & Chebyshev-verified)
# ==============================================================================
def compute_rotation_constants():
    # Enumerate B_7 with weights (1, 0, -1)
    best7 = -10**9
    for mask in range(1 << 6):
        eps = [1] + [1 if (mask >> i) & 1 else -1 for i in range(6)]
        s = 0
        for r in range(7):
            e1 = eps[r + 1] if r + 1 < 7 else -eps[r + 1 - 7]
            e3 = eps[r + 3] if r + 3 < 7 else -eps[r + 3 - 7]
            s += eps[r] * e1 - eps[r] * e3
        if s > best7:
            best7 = s
    assert best7 == 4, f"Expected 7*B_7=4, got {best7}"

    # Enumerate B_9 with weights (2, -1)
    best9 = -10**9
    for mask in range(1 << 8):
        eps = [1] + [1 if (mask >> i) & 1 else -1 for i in range(8)]
        s = 0
        for r in range(9):
            e1 = eps[r + 1] if r + 1 < 9 else -eps[r + 1 - 9]
            e2 = eps[r + 2] if r + 2 < 9 else -eps[r + 2 - 9]
            s += 2 * eps[r] * e1 - eps[r] * e2
        if s > best9:
            best9 = s
    assert best9 == 9, f"Expected 9*B_9=9, got {best9}"

    c7_1 = iv_cos(iv_div_int(PI, 7))
    c7_3 = iv_cos(iv_div_int(iv_mul_int(PI, 3), 7))
    c9_1 = iv_cos(iv_div_int(PI, 9))
    c9_2 = iv_cos(iv_div_int(iv_mul_int(PI, 2), 9))

    # Cross-check minimal polynomials:
    # 8*cos(pi/7)^3 - 4*cos(pi/7)^2 - 4*cos(pi/7) + 1 = 0
    poly7 = iv_add(
        iv_sub(
            iv_sub(iv_mul_int(iv_pow(c7_1, 3), 8), iv_mul_int(iv_sq(c7_1), 4)),
            iv_mul_int(c7_1, 4),
        ),
        iv_int(1),
    )
    assert poly7[0] <= 0 <= poly7[1], "cos(pi/7) minimal polynomial failed"
    # 8*cos(pi/9)^3 - 6*cos(pi/9) - 1 = 0
    poly9 = iv_sub(
        iv_sub(iv_mul_int(iv_pow(c9_1, 3), 8), iv_mul_int(c9_1, 6)),
        iv_int(1),
    )
    assert poly9[0] <= 0 <= poly9[1], "cos(pi/9) minimal polynomial failed"

    # Monotonicity required for semigroup residual nonnegativity
    assert c7_1[0] > c7_3[1] and c7_3[0] > 0
    assert c9_1[0] > c9_2[1] and c9_2[0] > 0

    g7 = []
    g9 = []
    hs = []
    for j in range(14):
        m = 2 * j + 1
        # g7_j = (7/4) * (cos(pi/7)^m - cos(3pi/7)^m)
        g7_j = iv_div_int(iv_mul_int(iv_sub(iv_pow(c7_1, m), iv_pow(c7_3, m)), 7), 4)
        # g9_j = 2*cos(pi/9)^m - cos(2pi/9)^m
        g9_j = iv_sub(iv_mul_int(iv_pow(c9_1, m), 2), iv_pow(c9_2, m))
        # h*_j = (5*cos(pi/7)^(2j) - cos(3pi/7)^(2j)) / 4
        hs_j = iv_div_int(iv_sub(iv_mul_int(iv_pow(c7_1, 2 * j), 5), iv_pow(c7_3, 2 * j)), 4)
        g7.append(g7_j)
        g9.append(g9_j)
        hs.append(hs_j)
    return g7, g9, hs


# ==============================================================================
# Independent Integer Gershgorin-Compensated Schur-Complement PD Checker
# ==============================================================================
def check_pd_iv(mat, label=""):
    """Prove symmetric interval matrix `mat` is strictly positive definite.

    Uses 192-bit integer scaling, exact Gershgorin row-sum error compensation
    for the initial interval-to-integer lower bound, and exact integer Schur
    complement elimination (floor on diagonal, nearest on off-diagonals,
    subtracting ceil((r-2)/2) from diagonals at each step of size r).

    Returns (pivot_count, min_pivot_num) where true pivot > min_pivot_num / QSCALE.
    """
    m = len(mat)
    assert m >= 1
    # Build symmetric integer midpoint matrix at QSCALE and exact Gershgorin radii
    M = [[0] * m for _ in range(m)]
    rad = [0] * m
    for i in range(m):
        for j in range(i, m):
            lo, hi = mat[i][j]
            assert lo <= hi, f"invalid interval in {label}"
            c = ((lo + hi) * QSCALE) // (2 * ONE)
            e1 = c * ONE - lo * QSCALE
            if e1 < 0:
                e1 = -e1
            e2 = hi * QSCALE - c * ONE
            if e2 < 0:
                e2 = -e2
            e = e1 if e1 >= e2 else e2
            M[i][j] = c
            M[j][i] = c
            if i == j:
                rad[i] += e
            else:
                rad[i] += e
                rad[j] += e
    for i in range(m):
        M[i][i] -= cdiv(rad[i], ONE)

    min_piv = None
    # Eliminate pivots 0 .. m-1
    for step in range(m):
        r = m - step
        d = M[0][0]
        if d <= 0:
            raise AssertionError(f"Non-positive pivot in {label} at step {step}: {d}")
        if min_piv is None or d < min_piv:
            min_piv = d
        if r == 1:
            break
        # Compensation for off-diagonal round-to-nearest (error <= 1/2 each):
        # 2 * |e_ij| * |v_i v_j| <= (1/2)(v_i^2 + v_j^2); r-2 off-diag neighbors per row
        comp = cdiv(r - 2, 2) if r > 2 else 0
        col = [M[i][0] for i in range(1, r)]
        S = [[0] * (r - 1) for _ in range(r - 1)]
        for i in range(r - 1):
            ci = col[i]
            row_i = M[i + 1]
            Si = S[i]
            # Diagonal: floor division (exact - floor >= 0) minus comp
            Si[i] = (row_i[i + 1] * d - ci * ci) // d - comp
            for j in range(i + 1, r - 1):
                q = rdiv_nearest(row_i[j + 1] * d - ci * col[j], d)
                Si[j] = q
                S[j][i] = q
        M = S
    return m, min_piv


def check_pd_scaled_int(mat, scale_den, label=""):
    """Prove exact integer symmetric matrix `mat / scale_den` is PD."""
    m = len(mat)
    M = [[(mat[i][j] * QSCALE) // scale_den for j in range(m)] for i in range(m)]
    # Check exact symmetry and entrywise rounding error <= 1
    rad = [0] * m
    for i in range(m):
        for j in range(i, m):
            assert mat[i][j] == mat[j][i], f"asymmetric matrix in {label}"
            c = ((mat[i][j] * QSCALE) // scale_den)
            e = abs(mat[i][j] * QSCALE - c * scale_den)
            M[i][j] = c
            M[j][i] = c
            if i == j:
                rad[i] += e
            else:
                rad[i] += e
                rad[j] += e
    for i in range(m):
        M[i][i] -= cdiv(rad[i], scale_den)
    min_piv = None
    for step in range(m):
        r = m - step
        d = M[0][0]
        if d <= 0:
            raise AssertionError(f"Non-positive pivot in {label} at step {step}: {d}")
        if min_piv is None or d < min_piv:
            min_piv = d
        if r == 1:
            break
        comp = cdiv(r - 2, 2) if r > 2 else 0
        col = [M[i][0] for i in range(1, r)]
        S = [[0] * (r - 1) for _ in range(r - 1)]
        for i in range(r - 1):
            ci = col[i]
            row_i = M[i + 1]
            Si = S[i]
            Si[i] = (row_i[i + 1] * d - ci * ci) // d - comp
            for j in range(i + 1, r - 1):
                q = rdiv_nearest(row_i[j + 1] * d - ci * col[j], d)
                Si[j] = q
                S[j][i] = q
        M = S
    return m, min_piv


# ==============================================================================
# Independent Panel Interpolation Engine (exact Bernstein-Vandermonde inverse)
# ==============================================================================
def _inv_int_matrix(mat):
    """Exact fraction-free inverse of integer square matrix mat via Gauss-Jordan."""
    n = len(mat)
    # Work with exact reduced (num, den) pairs? Simple: maintain scaled integer rows with gcd
    aug = [[(mat[i][j], 1) for j in range(n)] + [(1 if i == j else 0, 1) for j in range(n)] for i in range(n)]

    def rsub(a, b, f):
        # a - b * f
        num = a[0] * b[1] * f[1] - b[0] * f[0] * a[1]
        den = a[1] * b[1] * f[1]
        g = gcd(num, den)
        return (num // g, den // g)

    def rdiv(a, b):
        num = a[0] * b[1]
        den = a[1] * b[0]
        if den < 0:
            num, den = -num, -den
        g = gcd(num, den)
        return (num // g, den // g)

    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col][0] != 0:
                piv = r
                break
        assert piv is not None, "singular matrix"
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [rdiv(x, pv) for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col][0] != 0:
                fac = aug[r][col]
                aug[r] = [rsub(aug[r][j], aug[col][j], fac) for j in range(2 * n)]
    # Clear common denominator
    cd = 1
    for i in range(n):
        for j in range(n):
            cd = lcm(cd, aug[i][n + j][1])
    inv = [[(aug[i][n + j][0] * cd) // aug[i][n + j][1] for j in range(n)] for i in range(n)]
    # Verify mat * inv == cd * I
    for i in range(n):
        for j in range(n):
            s = sum(mat[i][k] * inv[k][j] for k in range(n))
            assert s == (cd if i == j else 0)
    return inv, cd


def build_panel_constants():
    # Bernstein-Vandermonde matrix V[r][j] = binom(7, j) * u_r^j * (100 - u_r)^(7-j)
    # (scaled by 100^7 so entries are exact integers)
    V = []
    for u in PANEL_NODES:
        row = [comb(7, j) * (u**j) * ((100 - u) ** (7 - j)) for j in range(8)]
        V.append(row)
    invV, cdV = _inv_int_matrix(V)
    # So for f evaluated at u_r/100, Bernstein coeffs c_j satisfy:
    # c_j = (100^7 / cdV) * sum_r invV[j][r] * f(u_r/100)
    # Remove any common factor between 100^7 and cdV
    p100_7 = 100**7
    g = gcd(p100_7, cdV)
    m_bern_scale = p100_7 // g
    d_bern = cdV // g
    M_bern = [[invV[j][r] * m_bern_scale for r in range(8)] for j in range(8)]

    # Matrix expanding Bernstein B_j(t) into monomials t^k (k = 0..7)
    # B_j(t) = binom(7,j) * sum_{s=0}^{7-j} (-1)^s binom(7-j,s) t^{j+s}
    M_pow = [[0] * 8 for _ in range(8)]  # M_pow[k][j] = coeff of t^k in B_j(t)
    for j in range(8):
        cj = comb(7, j)
        for s in range(8 - j):
            M_pow[j + s][j] = cj * comb(7 - j, s) * (-1 if s % 2 else 1)

    # Exact LCM(1..55) Gram matrix for unweighted L2[0,1] norm of degree <= 27 polynomials
    lcm55 = 1
    for k in range(1, 2 * MAX_DEG + 2):
        lcm55 = lcm(lcm55, k)
    gram_size = 2 * MAX_DEG + 1
    gram_lcm = [lcm55 // (k + 1) for k in range(gram_size)]

    # sqrt(m!) lower bounds (and exact m!)
    facts = [1] * (MAX_DEG + 1)
    for m in range(1, MAX_DEG + 1):
        facts[m] = facts[m - 1] * m
    sqrt_facts = [iv_sqrt(iv_int(facts[m])) for m in range(MAX_DEG + 1)]

    # Tail error: sqrt(2 * phi(9) / 9)
    phi9 = iv_phi(iv_int(9))
    tail_err = iv_sqrt(iv_div_int(iv_mul_int(phi9, 2), 9))

    return M_bern, d_bern, M_pow, lcm55, gram_lcm, facts, sqrt_facts, tail_err


def _poly_hermite_panel(ai, bi):
    """Exact integer coeffs of P_m(t) = 256^m * H_m(ai/256 + ((bi-ai)/256)*t), m=0..27."""
    wi = bi - ai
    polys = [[1]]
    if MAX_DEG >= 1:
        polys.append([ai, wi])
    c256_sq = KNOT_DEN * KNOT_DEN
    for m in range(1, MAX_DEG):
        pm = polys[m]
        pm1 = polys[m - 1]
        deg = m + 1
        nxt = [0] * (deg + 1)
        for k in range(m + 1):
            nxt[k] += ai * pm[k]
            nxt[k + 1] += wi * pm[k]
        sub_fac = c256_sq * m
        for k in range(m):
            nxt[k] -= sub_fac * pm1[k]
        polys.append(nxt)
    return polys


def compute_panel(ai, bi, knot_cache, pc):
    """Compute integer columns (8 x 28) and panel L1 error bounds (28,) for [ai/256, bi/256]."""
    assert ai < bi
    M_bern, d_bern, M_pow, lcm55, gram_lcm, facts, sqrt_facts, _ = pc

    for ki in (ai, bi):
        if ki not in knot_cache:
            xk = iv_rat(ki, KNOT_DEN)
            knot_cache[ki] = (iv_phi(xk), iv_Phi0(xk))
    phiA, PhiA = knot_cache[ai]
    phiB, PhiB = knot_cache[bi]

    # Moment integrals U_k = int_A^B t^k phi(S) dS using integration-by-parts recurrence
    # w * U_{k+1} = (k/w) * U_{k-1} + (phi(A) if k==0 else 0) - phi(B) - A * U_k
    wi = bi - ai
    A_iv = iv_rat(ai, KNOT_DEN)
    w_iv = iv_rat(wi, KNOT_DEN)
    inv_w = iv_inv(w_iv)
    U = [iv_sub(PhiB, PhiA)]
    for k in range(7):
        rhs = iv_sub(iv_neg(phiB), iv_mul(A_iv, U[k]))
        if k == 0:
            rhs = iv_add(rhs, phiA)
        else:
            rhs = iv_add(rhs, iv_mul(iv_mul_int(inv_w, k), U[k - 1]))
        U.append(iv_mul(rhs, inv_w))

    # Bernstein basis masses beta_j = sum_k M_pow[k][j] * U[k]
    beta = []
    beta_sum = (0, 0)
    for j in range(8):
        bj = (0, 0)
        for k in range(j, 8):
            c = M_pow[k][j]
            if c:
                bj = iv_add(bj, iv_mul_int(U[k], c))
        assert bj[0] > 0, f"non-positive Bernstein mass on ({ai},{bi}) j={j}"
        beta.append(bj)
        beta_sum = iv_add(beta_sum, bj)
    assert iv_overlap(beta_sum, U[0]), f"Bernstein mass sum mismatch on ({ai},{bi})"

    # Max density on [A, B]
    max_phi_hi = max(phiA[1], phiB[1])
    if ai < 0 < bi:
        if 0 not in knot_cache:
            knot_cache[0] = (iv_phi(iv_int(0)), (0, 0))
        max_phi_hi = max(max_phi_hi, knot_cache[0][0][1])
    w_maxphi = iv_mul(w_iv, (0, max_phi_hi))

    polys = _poly_hermite_panel(ai, bi)
    cols = [[0] * (MAX_DEG + 1) for _ in range(8)]
    errs = [0] * (MAX_DEG + 1)  # upper endpoints in units of 1/ONE

    p256 = 1
    p100 = 1
    for m in range(MAX_DEG + 1):
        pm = polys[m]
        # Evaluate pm(u/100) * 100^m exactly in integers at all 8 nodes
        y_vals = []
        for u in PANEL_NODES:
            acc = 0
            for k in range(m, -1, -1):
                acc = acc * u + pm[k] * (100 ** (m - k))
            y_vals.append(acc)
        # Bernstein coeffs c_j (numerator over d_bern * p100 * p256 * sqrt(m!))
        c_num = [sum(M_bern[j][r] * y_vals[r] for r in range(8)) for j in range(8)]
        den_int = d_bern * p100 * p256
        sf = sqrt_facts[m]
        # Scale factor D_CUBE / (den_int * sqrt(m!))
        # Compute integer col[j][m] approximating c_j * beta_j * D_CUBE
        for j in range(8):
            num_iv = iv_div_int(iv_mul_int(beta[j], c_num[j] * D_CUBE), den_int)
            val_iv = iv_div(num_iv, sf)
            mid = (val_iv[0] + val_iv[1]) >> (PBITS + 1)
            # Check enclosure within 1 unit of 1/D_CUBE (i.e., |val - mid| <= 1)
            if mid * ONE - val_iv[0] > ONE or val_iv[1] - mid * ONE > ONE:
                raise AssertionError(f"panel col rounding > 1 on ({ai},{bi}) m={m} j={j}")
            cols[j][m] = mid

        # Interpolation residual error for m >= 8 (exact for m <= 7)
        if m >= 8:
            # I_m monomial coeffs (numerator over den_int)
            im_num = [sum(M_pow[k][j] * c_num[j] for j in range(k + 1)) for k in range(8)]
            # r_k = pm[k] * d_bern * p100 - im_num[k] (for k <= 7), pm[k]*d_bern*p100 (for k > 7)
            scale_pm = d_bern * p100
            r = [pm[k] * scale_pm - (im_num[k] if k < 8 else 0) for k in range(m + 1)]
            # Exact squared L2[0,1] norm * lcm55
            s_gram = 0
            for j in range(m + 1):
                rj = r[j]
                if not rj:
                    continue
                s_gram += rj * rj * gram_lcm[2 * j]
                acc_off = 0
                for k in range(j + 1, m + 1):
                    acc_off += r[k] * gram_lcm[j + k]
                s_gram += 2 * rj * acc_off
            assert s_gram >= 0
            # Norm upper bound: sqrt(s_gram / lcm55) / (den_int * sqrt(m!))
            # Avoid huge iv_int overflow by computing isqrt directly:
            # ceil(sqrt(s_gram) * ONE / isqrt?) -> do exact integer sqrt:
            # We need ceil(sqrt(s_gram / (lcm55 * den_int^2 * m!)) * ONE)
            den_sq = lcm55 * den_int * den_int * facts[m]
            # Let q = ceil(s_gram * ONE^2 / den_sq), then ceil(sqrt(q))
            q_num = cdiv(s_gram * ONE_SQ, den_sq)
            sq = isqrt(q_num)
            if sq * sq < q_num:
                sq += 1
            err_iv = iv_mul(w_maxphi, (0, sq))
            errs[m] = err_iv[1]

        p256 *= KNOT_DEN
        p100 *= 100

    return cols, errs


# ==============================================================================
# Fibre Form Unpacking, Exact Expansion, Cubic Bonus & Price Bound
# ==============================================================================
def unpack_fibre_bytes(raw_bytes):
    lines = zlib.decompress(raw_bytes).splitlines()
    toks = list(map(int, lines[0].split()))
    it = iter(toks)
    rot = next(it)
    alpha = next(it)
    M = next(it)
    lam = next(it)
    a_row = next(it)
    kappa = next(it)
    assert rot in (0, 1)
    assert min(alpha, M, lam, a_row, kappa) >= 0
    assert M <= W_SCALE
    assert 92 * M * lam + 2 * lam * W_SCALE < W_SCALE * W_SCALE
    n = 14 + rot
    lin = [next(it) for _ in range(n)]
    blocks = []
    for d in (14, n, n, 14, n):
        mat = [[0] * d for _ in range(d)]
        for i in range(d):
            for j in range(i + 1):
                v = next(it)
                mat[i][j] = v
                mat[j][i] = v
        blocks.append(mat)
    assert next(it, None) is None
    if rot == 1:
        assert alpha == 0 and kappa == 0
        for row in blocks[4]:
            assert all(x == 0 for x in row), "rot=1 row must have zero N"
    # Parse node lists
    branches = []
    li = 1
    ranges = [(0, 35 * W_SCALE // 100), (35 * W_SCALE // 100, W_SCALE)] if rot else [(0, W_SCALE)]
    for lo, hi in ranges:
        rows = []
        while True:
            assert li < len(lines), "truncated node list"
            vals = list(map(int, lines[li].split()))
            li += 1
            u, d, t, p, b, k = vals[:6]
            pts = vals[6 : 6 + k]
            prices = vals[6 + k :]
            assert k >= 2
            assert len(prices) == 7 * (k - 1) + 1
            assert 0 <= d <= W_SCALE and 0 <= t <= 9 * W_SCALE and 0 <= p <= 20 * W_SCALE
            assert pts[0] == KNOT_LO and pts[-1] == KNOT_HI
            for pa, pb in zip(pts, pts[1:]):
                assert pa < pb
            rows.append((u, d, t, p, b, tuple(pts), tuple(prices)))
            if u == hi:
                break
        assert rows[0][0] == lo
        for r0, r1 in zip(rows, rows[1:]):
            assert r0[0] < r1[0] <= hi
        branches.append((bool(rot and lo == 0), rows))
    assert li == len(lines), "extra trailing lines in fibre file"
    return (rot, alpha, M, lam, a_row, kappa), lin, blocks, branches


def expand_branch_forms(meta, lin, blocks, left):
    """Expand eq (8) to exact integer matrices/vectors with common denominator L_FORM."""
    rot, _, _, _, _, kappa = meta
    M0, M1, M2, M3, Nmat = blocks
    n = 14 + rot
    # Maps from v = (m1 + m2)/2 to 7*V1 and 7*V2:
    # V1_j = v_{2j+1} for j=0..13; if rot and left: V1_14 = 1 + (20/7)*v_0
    # V2_j = -v_{2j}  for j=0..13; if rot and left: V2_14 = -(20/7)*v_0; if rot and not left: V2_14 = 1
    P7 = [[0] * 28 for _ in range(n)]
    Q7 = [[0] * 28 for _ in range(n)]
    p1 = [0] * n  # offset in units of 1
    q1 = [0] * n
    for j in range(14):
        P7[j][2 * j + 1] = 7
        Q7[j][2 * j] = -7
    if rot:
        if left:
            P7[14][0] = 20
            p1[14] = 1
            Q7[14][0] = -20
        else:
            q1[14] = 1

    # R_49 = P7^T M1 P7 + Q7^T M2 Q7 + 49*kappa * e0 e0^T  (denom = 49*U_MULT)
    def quad_form(S, mat):
        # Compute S^T mat S for sparse S (n x 28)
        nz = []
        for c in range(28):
            entries = [(r, S[r][c]) for r in range(n) if S[r][c] != 0]
            nz.append(entries)
        out = [[0] * 28 for _ in range(28)]
        for i in range(28):
            if not nz[i]:
                continue
            for j in range(i, 28):
                if not nz[j]:
                    continue
                s = 0
                for ri, ai in nz[i]:
                    mrow = mat[ri]
                    for rj, aj in nz[j]:
                        s += ai * aj * mrow[rj]
                out[i][j] = s
                out[j][i] = s
        return out

    R1 = quad_form(P7, M1)
    R2 = quad_form(Q7, M2)
    R = [[R1[i][j] + R2[i][j] for j in range(28)] for i in range(28)]
    R[0][0] += 49 * kappa

    # J_49 = 49 * (embed_even(M0) + embed_odd(M3))
    J = [[0] * 28 for _ in range(28)]
    for i in range(14):
        for j in range(14):
            J[2 * i][2 * j] = 49 * M0[i][j]
            J[2 * i + 1][2 * j + 1] = 49 * M3[i][j]

    # Diagonal block of L*R0 is R + J; cross block is R - J
    A_blk = [[R[i][j] + J[i][j] for j in range(28)] for i in range(28)]
    B_blk = [[R[i][j] - J[i][j] for j in range(28)] for i in range(28)]
    # Block of L*RN is 49 * embed_even(N[:14, :14])
    X_blk = [[0] * 28 for _ in range(28)]
    for i in range(14):
        for j in range(14):
            X_blk[2 * i][2 * j] = 49 * Nmat[i][j]

    # Linear term per half: ell_half = P^T(M1 p1 - lin) + Q^T M2 q1
    # Multiplied by L_FORM = 4 * 49 * U_MULT = 196 * U_MULT:
    # Since P = P7/7, 196 * P^T = 28 * P7^T
    v_m1 = [sum(M1[r][c] * p1[c] for c in range(n)) - lin[r] for r in range(n)]
    v_m2 = [sum(M2[r][c] * q1[c] for c in range(n)) for r in range(n)]
    ell_half = [
        28 * (sum(P7[r][j] * v_m1[r] for r in range(n)) + sum(Q7[r][j] * v_m2[r] for r in range(n)))
        for j in range(28)
    ]

    # Constant c0 * L_FORM = 196 * (p1^T M1 p1 + q1^T M2 q1 - 2 lin^T p1)
    c0_L = 196 * (
        sum(p1[r] * M1[r][c] * p1[c] for r in range(n) for c in range(n))
        + sum(q1[r] * M2[r][c] * q1[c] for r in range(n) for c in range(n))
        - 2 * sum(lin[r] * p1[r] for r in range(n))
    )

    # Sanity self-check of expansion against direct eq (6) on a test vector (m1, m2)
    m1_t = [(j * 2 - 5) for j in range(28)]
    m2_t = [(j * 4 + 1) for j in range(28)]
    # Evaluate direct with scale 14 (= 2*7)
    # 14*v = 7*(m1+m2), 14*w = 7*(m1-m2)
    v14 = [7 * (m1_t[j] + m2_t[j]) for j in range(28)]
    w14 = [7 * (m1_t[j] - m2_t[j]) for j in range(28)]
    V0 = [-w14[2 * j] for j in range(14)]
    V3 = [w14[2 * j + 1] for j in range(14)]
    V1 = [v14[2 * j + 1] for j in range(14)]
    V2 = [-v14[2 * j] for j in range(14)]
    if rot:
        if left:
            V1.append(14 + 20 * (m1_t[0] + m2_t[0]))
            V2.append(-20 * (m1_t[0] + m2_t[0]))
        else:
            V1.append(0)
            V2.append(14)
    # Ensure exactness: pick even sums so //2 is exact!
    assert all((m1_t[j] + m2_t[j]) % 2 == 0 for j in range(28))
    lhs_dir = (
        sum(V0[i] * M0[i][j] * V0[j] for i in range(14) for j in range(14))
        + sum(V1[i] * M1[i][j] * V1[j] for i in range(n) for j in range(n))
        + sum(V2[i] * M2[i][j] * V2[j] for i in range(n) for j in range(n))
        + sum(V3[i] * M3[i][j] * V3[j] for i in range(14) for j in range(14))
        - 2 * 14 * sum(lin[i] * V1[i] for i in range(n))
        + kappa * (v14[0] * v14[0])
    )
    # lhs_exp at scale 196 = 14^2
    rhs_exp = (
        sum(m1_t[i] * A_blk[i][j] * m1_t[j] for i in range(28) for j in range(28))
        + sum(m2_t[i] * A_blk[i][j] * m2_t[j] for i in range(28) for j in range(28))
        + 2 * sum(m1_t[i] * B_blk[i][j] * m2_t[j] for i in range(28) for j in range(28))
        + sum(ell_half[j] * (m1_t[j] + m2_t[j]) for j in range(28))
        + c0_L
    )
    assert lhs_dir == rhs_exp, f"form expansion mismatch: {lhs_dir} != {rhs_exp}"

    return A_blk, B_blk, X_blk, ell_half, c0_L


def check_tangent_lemma2(u_int, d_int, t_int):
    """Verify d <= 1 - exp(-t^2/2) + (t/sigma) * (u - sigma * erf_int(t))."""
    tv = iv_rat(t_int, W_SCALE)
    uv = iv_rat(u_int, W_SCALE)
    rhs = iv_add(
        iv_sub(iv_int(1), iv_exp(iv_div_int(iv_neg(iv_sq(tv)), 2))),
        iv_mul(iv_div(tv, SIGMA), iv_sub(uv, iv_mul(SIGMA, iv_erf_int(tv)))),
    )
    assert rhs[0] * W_SCALE >= d_int * ONE, f"Lemma 2 tangent failed: u={u_int} d={d_int} t={t_int}"


def cubic_bonus_upper(meta, a_int):
    """Rigorous upper bound on kappa * (G(a) + lam * a_row^2) as an interval upper endpoint."""
    _, _, M_i, lam_i, arow_i, kappa_i = meta
    if kappa_i == 0 or lam_i == 0:
        return 0
    M = iv_rat(M_i, W_SCALE)
    lam = iv_rat(lam_i, W_SCALE)
    arow = iv_rat(arow_i, W_SCALE)
    a = iv_rat(a_int, W_SCALE)
    hstar = iv_sub(iv_int(1), iv_mul_int(iv_mul(M, lam), 92))
    assert hstar[0] > 2 * lam[1], "cubic h_* <= 2*lam"

    def f0(z):
        # lam * z^4 / 3 - hstar * (z - a)^2
        return iv_sub(iv_div_int(iv_mul(lam, iv_pow(z, 4)), 3), iv_mul(hstar, iv_sq(iv_sub(z, a))))

    def df0(z):
        # (4/3) * lam * z^3 - 2 * hstar * (z - a)
        return iv_sub(
            iv_div_int(iv_mul_int(iv_mul(lam, iv_pow(z, 3)), 4), 3),
            iv_mul_int(iv_mul(hstar, iv_sub(z, a)), 2),
        )

    # Branch [0, 1]: strictly concave (f0'' <= 4*lam - 2*hstar < 0)
    lo = (0, 0)
    hi = (ONE, ONE)
    for _ in range(70):
        mid_pt = (lo[0] + hi[1]) >> 1
        dm = df0((mid_pt, mid_pt))
        if dm[0] >= 0:
            lo = (mid_pt, mid_pt)
        elif dm[1] <= 0:
            hi = (mid_pt, mid_pt)
        else:
            break
    fl = f0(lo)
    gl = df0(lo)
    # Upper bound on [lo[0], hi[1]] using concavity at exact point lo[0]:
    # f0(z) <= f0(lo) + f0'(lo) * (z - lo)
    ub0 = fl[1]
    t_right = cdiv(gl[1] * (hi[1] - lo[0]), ONE)
    t_left = cdiv((-gl[0]) * lo[0], ONE)
    if t_right > 0:
        ub0 += t_right
    if t_left > 0:
        ub0 += t_left

    # Branch [1, inf): f1(z) = lam*(z*(z-2/3) + M*(z^2-1)) - hstar*(z-a)^2
    def f1(z):
        p1 = iv_mul(z, iv_sub(z, iv_rat(2, 3)))
        p2 = iv_mul(M, iv_sub(iv_sq(z), iv_int(1)))
        return iv_sub(iv_mul(lam, iv_add(p1, p2)), iv_mul(hstar, iv_sq(iv_sub(z, a))))

    def df1(z):
        # 2*lam*((1+M)*z - 1/3) - 2*hstar*(z-a)
        t1 = iv_mul_int(iv_mul(lam, iv_sub(iv_mul(iv_add(iv_int(1), M), z), iv_rat(1, 3))), 2)
        t2 = iv_mul_int(iv_mul(hstar, iv_sub(z, a)), 2)
        return iv_sub(t1, t2)

    denom = iv_sub(hstar, iv_mul(lam, iv_add(iv_int(1), M)))
    assert denom[0] > 0
    z0 = iv_div(iv_sub(iv_mul(hstar, a), iv_div_int(lam, 3)), denom)
    t_pt = max(ONE, z0[0])
    t_iv = (t_pt, t_pt)
    ft = f1(t_iv)
    gt = df1(t_iv)
    ub1 = ft[1]
    if gt[1] > 0 and z0[1] > t_pt:
        ub1 += cdiv(gt[1] * (z0[1] - t_pt), ONE)

    g_ub = max(ub0, ub1)
    total_iv = iv_add((0, g_ub), iv_mul(lam, iv_sq(arow)))
    # Multiply by kappa = kappa_i / U_MULT
    return cdiv(total_iv[1] * kappa_i, U_MULT)


def pack_cols_256(cols):
    """Pre-pack n integer 28-vectors into 28 (pos, neg) big-ints (256-bit lanes)."""
    n = len(cols)
    BIAS = 1 << 250
    p_pos = [0] * 28
    p_neg = [0] * 28
    for s in range(28):
        pv = 0
        nv = 0
        for lane in range(n):
            val = cols[lane][s]
            if val > 0:
                pv |= val << (lane << 8)
            elif val < 0:
                nv |= (-val) << (lane << 8)
        p_pos[s] = pv
        p_neg[s] = nv
    bias_pack = 0
    for lane in range(n):
        bias_pack |= BIAS << (lane << 8)
    return p_pos, p_neg, bias_pack, BIAS


def packed_rows_floor(cols, packed, R_blk, div_den, target_js, label=""):
    """Compute full rows j in target_js of floor(cols[j]^T R_blk cols[k] / div_den)."""
    n = len(cols)
    if not target_js:
        return {}
    max_v = max(abs(x) for col in cols for x in col)
    max_R = max(abs(x) for row in R_blk for x in row)
    if max_R == 0:
        zrow = [0] * n
        return {j: zrow for j in target_js}
    assert 28 * 28 * max_v * max_v * max_R < (1 << 249), f"packing bound failed in {label}"
    p_pos, p_neg, bias_pack, BIAS = packed
    nbytes = n * 32
    out = {}
    nz_cols = [[s for s in range(28) if R_blk[r][s]] for r in range(28)]
    nz_rows = [r for r in range(28) if nz_cols[r]]
    for j in target_js:
        cj = cols[j]
        acc = bias_pack
        for r in nz_rows:
            mrow = R_blk[r]
            ur = 0
            for s in nz_cols[r]:
                ur += mrow[s] * cj[s]
            if ur:
                acc += ur * p_pos[r] - ur * p_neg[r]
        raw = acc.to_bytes(nbytes, "little")
        out[j] = [
            (int.from_bytes(raw[k * 32 : (k + 1) * 32], "little") - BIAS) // div_den
            for k in range(n)
        ]
    return out


def packed_matrix_floor(cols, R_blk, div_den, label=""):
    """Convenience wrapper returning full lower triangle for standalone tests."""
    n = len(cols)
    if n == 0:
        return []
    packed = pack_cols_256(cols)
    rows = packed_rows_floor(cols, packed, R_blk, div_den, range(n), label=label)
    return [rows[j][: j + 1] for j in range(n)]


def price_cube_bound(n, A_in, A_cr, lin_b, b0, prices):
    """Rigorous upper bound on max_{xi in [-1,1]^{2n}} xi^T A xi + b^T xi + b0.

    Uses the symmetric pair bound eps*x*y <= 1 - lam*(x - eps*y) for |lam| <= 1,
    evaluated exactly at price scale T_PRICE = 10^9.
    """
    half_c = 0
    d_T = [lin_b[j] * T_PRICE for j in range(n)]

    def clip_T(v):
        if v > T_PRICE:
            return T_PRICE
        if v < -T_PRICE:
            return -T_PRICE
        return v

    for j in range(n):
        tj = prices[j]
        row_in = A_in[j]
        row_cr = A_cr[j]
        # Off-diagonal k < j
        dj_acc = d_T[j]
        for k in range(j):
            a = row_in[k]
            ap = row_cr[k]
            G = (a if a > 0 else 0) + (ap if ap > 0 else 0)
            H = G - a - ap
            if G == 0 and H == 0:
                continue
            half_c += 2 * (G + H)
            tk = prices[k]
            lp = clip_T(tj - tk) if G else 0
            lm = clip_T(tj + tk) if H else 0
            two_G_lp = 2 * G * lp
            two_H_lm = 2 * H * lm
            dj_acc += -two_G_lp - two_H_lm
            d_T[k] += two_G_lp - two_H_lm
        # Diagonal k == j
        a = row_in[j]
        ap = row_cr[j]
        G = (a if a > 0 else 0) + (ap if ap > 0 else 0)
        H = G - a - ap
        half_c += G + H
        if H:
            dj_acc -= 2 * H * clip_T(2 * tj)
        d_T[j] = dj_acc

    l1_T = 0
    for v in d_T:
        l1_T += -v if v < 0 else v
    return 2 * half_c + b0 + cdiv(2 * l1_T, T_PRICE)


def verify_fibre(key, raw_bytes, panel_cache, pc, expected_cap=None):
    """Independently verify one fibre file f<key>.z.

    Returns (meta, cap_int, interval_count, block_pivots, min_block_piv, node_count).
    """
    meta, lin, blocks, branches = unpack_fibre_bytes(raw_bytes)
    rot, alpha, M_i, lam_i, arow_i, kappa_i = meta

    # Verify every row block is identically zero or strictly PD
    block_pivs = 0
    min_piv = None
    for bi, blk in enumerate(blocks):
        if all(x == 0 for row in blk for x in row):
            continue
        cnt, mp = check_pd_scaled_int(blk, U_MULT, label=f"f{key}.block{bi}")
        block_pivs += cnt
        if min_piv is None or mp < min_piv:
            min_piv = mp

    tail_err = pc[7]
    interval_count = 0
    node_count = 0
    max_cap_int = 0
    bonus_cache = {}

    for left, rows in branches:
        A_blk, B_blk, X_blk, ell_half, c0_L = expand_branch_forms(meta, lin, blocks, left)

        # Verify tangent constraints along this branch
        prev_ud = None
        for u, d, t, p, b, pts, prices in rows:
            if prev_ud is not None and alpha > 0:
                pu, pd = prev_ud
                if not (pd == 0 and d == 0):
                    check_tangent_lemma2(pu, pd, t)
                    check_tangent_lemma2(u, d, t)
            prev_ud = (u, d)

        # Precompute absolute sums for error bound E
        abs_A = [[abs(A_blk[j][k]) for k in range(28)] for j in range(28)]
        abs_B = [[abs(B_blk[j][k]) for k in range(28)] for j in range(28)]
        abs_X = [[abs(X_blk[j][k]) for k in range(28)] for j in range(28)]
        abs_ell = [abs(x) for x in ell_half]
        pair_abs = [[2 * abs_A[j][k] + 2 * abs_B[j][k] + 4 * abs_X[j][k] for k in range(28)] for j in range(28)]

        DL = D_CUBE * L_FORM
        node_bounds = []  # (u, p, b, T_num_over_D)

        # Incremental reuse of exact matrices from the immediately preceding node
        prev_col_idx = {}
        prev_A = prev_B = prev_X = prev_lin = None
        spot_checked = False

        for u, d, t, p, b, pts, prices in rows:
            node_count += 1
            k = len(pts)
            n = 7 * (k - 1) + 1
            merged = [[0] * 28 for _ in range(n)]
            err_sum = [tail_err[1]] * 28
            for pi_idx, (pa, pb) in enumerate(zip(pts, pts[1:])):
                pcols, perrs = panel_cache[(pa, pb)]
                base_j = 7 * pi_idx
                for j_loc in range(8):
                    tgt = merged[base_j + j_loc]
                    src = pcols[j_loc]
                    for m in range(28):
                        tgt[m] += src[m]
                for m in range(28):
                    err_sum[m] += perrs[m]
            col_err_one = cdiv(2 * n * ONE, D_CUBE)
            eps = [err_sum[m] + col_err_one for m in range(28)]
            omega = [(-merged[j][0]) // 2 for j in range(n)]
            Delta_one = eps[0] + cdiv(2 * n * ONE, D_CUBE)
            assert Delta_one < ONE, f"Delta >= 1 in f{key}"

            # Rigorous upper bound on D_CUBE * E
            DE_lin = 2 * sum(abs_ell[j] * eps[j] for j in range(28))
            DE_quad = 0
            for j in range(28):
                ej = eps[j]
                if not ej:
                    continue
                pa_row = pair_abs[j]
                s_k = sum(pa_row[k] * (2 * ONE + eps[k]) for k in range(28))
                DE_quad += ej * s_k
            DE_ub = cdiv(D_CUBE * DE_lin, L_FORM * ONE) + cdiv(D_CUBE * DE_quad, L_FORM * ONE_SQ)

            # Map columns to previous node for exact O(1) entry reuse
            col_tuples = [tuple(c) for c in merged]
            old_pos = [prev_col_idx.get(ct, -1) for ct in col_tuples]
            new_js = [j for j, op in enumerate(old_pos) if op < 0]

            # Build full base_A, base_B, base_X reusing unchanged pairs
            if new_js:
                packed = pack_cols_256(merged)
                new_A = packed_rows_floor(merged, packed, A_blk, DL, new_js, label=f"f{key}.A")
                new_B = packed_rows_floor(merged, packed, B_blk, DL, new_js, label=f"f{key}.B")
                new_X = (
                    packed_rows_floor(merged, packed, X_blk, DL, new_js, label=f"f{key}.X")
                    if alpha > 0
                    else None
                )
            else:
                new_A = new_B = new_X = {}

            def rebuild(prev_mat, new_rows):
                mat = [[0] * n for _ in range(n)]
                for j in range(n):
                    if j in new_rows:
                        rj = new_rows[j]
                        mat[j] = rj
                    else:
                        opj = old_pos[j]
                        pm_row = prev_mat[opj]
                        row = mat[j]
                        for k2 in range(n):
                            opk = old_pos[k2]
                            if opk >= 0:
                                row[k2] = pm_row[opk]
                            else:
                                row[k2] = new_rows[k2][j]
                return mat

            base_A = rebuild(prev_A, new_A)
            base_B = rebuild(prev_B, new_B)
            base_X = rebuild(prev_X, new_X) if alpha > 0 else None
            base_lin = [
                prev_lin[old_pos[j]]
                if old_pos[j] >= 0
                else sum(merged[j][m] * ell_half[m] for m in range(28)) // L_FORM
                for j in range(n)
            ]

            prev_col_idx = {ct: j for j, ct in enumerate(col_tuples)}
            prev_A = base_A
            prev_B = base_B
            prev_X = base_X
            prev_lin = base_lin

            if not spot_checked and n >= 2:
                spot_checked = True
                ci, cj = merged[n - 1], merged[n // 2]
                chk = sum(ci[r] * A_blk[r][s] * cj[s] for r in range(28) for s in range(28)) // DL
                assert chk == base_A[n - 1][n // 2], f"packed matmul mismatch in f{key}"
                assert base_A[n - 1][n // 2] == base_A[n // 2][n - 1], f"symmetry mismatch in f{key}"

            N = 2 * n

            # Rigorous upper bound on D_CUBE * (5*rho + |b|) * Delta
            D_linpen_ub = cdiv(D_CUBE * (5 * p + abs(b)) * Delta_one, W_SCALE * ONE)

            # Build integer matrices A_in, A_cr (lower triangle needed) at scale D_CUBE
            eta_den = W_SCALE + alpha * d
            WD = W_SCALE * D_CUBE
            A_in = []
            A_cr = []
            for j in range(n):
                oj = omega[j]
                bA_row = base_A[j]
                bB_row = base_B[j]
                bX_row = base_X[j] if alpha > 0 else None
                if alpha > 0:
                    row_in = []
                    row_cr = []
                    for k in range(j + 1):
                        ext = (bX_row[k] * W_SCALE) // eta_den
                        pen = (p * oj * omega[k]) // WD
                        row_in.append(bA_row[k] + ext - pen)
                        row_cr.append(bB_row[k] + ext - pen)
                else:
                    row_in = [bA_row[k] - (p * oj * omega[k]) // WD for k in range(j + 1)]
                    row_cr = [bB_row[k] - (p * oj * omega[k]) // WD for k in range(j + 1)]
                A_in.append(row_in)
                A_cr.append(row_cr)

            # Linear term b_j = floor(v_j . ell_half / L) + floor((2*p*u + b*W) * omega_j / W^2)
            tilt_fac = 2 * p * u + b * W_SCALE
            W2 = W_SCALE * W_SCALE
            lin_b = [base_lin[j] + (tilt_fac * omega[j]) // W2 for j in range(n)]
            # Constant term b0 = floor(D*c0 / L) - floor(D*(p*u^2 + b*u*W) / W^3)
            W3 = W_SCALE * W_SCALE * W_SCALE
            b0 = (D_CUBE * c0_L) // L_FORM - (D_CUBE * (p * u * u + b * u * W_SCALE)) // W3

            # Price upper bound on the full cube
            pb_int = price_cube_bound(n, A_in, A_cr, lin_b, b0, prices)
            round_budget = 4 * N * N + 4 * N + 2
            tot_D = pb_int + round_budget + DE_ub + D_linpen_ub

            # Convert to interval upper bound at scale ONE and add cubic bonus
            T_one = cdiv(tot_D * ONE, D_CUBE)
            if kappa_i > 0:
                if u not in bonus_cache:
                    bonus_cache[u] = cubic_bonus_upper(meta, u)
                T_one += bonus_cache[u]

            node_bounds.append((u, p, b, T_one))

        # Interpolate adjacent node bounds to get exact fibre cap
        for (u0, p0, b0n, T0), (u1, p1, b1n, T1) in zip(node_bounds, node_bounds[1:]):
            interval_count += 1
            du = u1 - u0
            # Z = max(0, (du/W)^2 * max(p0,p1)/W + (du/W)*(b1-b0)/W)
            Z_num = du * du * max(p0, p1) + du * (b1n - b0n) * W_SCALE
            if Z_num < 0:
                Z_num = 0
            W3 = W_SCALE * W_SCALE * W_SCALE
            Z_one = cdiv(Z_num * ONE, W3)
            # Maximize T0 + (T1 - T0 + Z)*t - Z*t^2 over t in [0, 1]
            diff = abs(T1 - T0)
            if Z_one <= diff:
                iv_max_one = max(T0, T1)
            else:
                s = T1 - T0 + Z_one
                iv_max_one = T0 + cdiv(s * s, 4 * Z_one)
            cap_i = cdiv(iv_max_one * CAP_SCALE, ONE)
            if cap_i > max_cap_int:
                max_cap_int = cap_i

    if expected_cap is not None:
        assert max_cap_int == expected_cap, f"cap mismatch f{key}: {max_cap_int} != {expected_cap}"

    return meta, max_cap_int, interval_count, block_pivs, min_piv, node_count


# ==============================================================================
# Continuum Cover Verification (1,039 rectangles, gap-free [0,1] x [0,2])
# ==============================================================================
def parse_cover(text):
    lines = text.splitlines()
    assert len(lines) >= 3
    q_int = list(map(int, lines[0].split()))
    assert len(q_int) == 14
    keys = lines[1].split()
    nkeys = len(keys)
    rects = []
    for li, line in enumerate(lines[2:], start=3):
        vals = list(map(int, line.split()))
        assert len(vals) == 7 + nkeys + 6, f"bad column count on cover line {li}"
        params = tuple(vals[:7])  # x-, x+, t-, t+, l, z, a* (scaled by W_SCALE)
        ws = tuple(vals[7 : 7 + nkeys])  # scaled by U_MULT
        aux = tuple(vals[7 + nkeys :])  # v7, v9, mu, e, c, rho2 (scaled by U_MULT)
        rects.append((params, ws, aux))
    return q_int, keys, rects


def check_gap_free_cover(rects):
    xs_set = set()
    for (xm, xp, tm, tp, lv, zv, ast), ws, aux in rects:
        assert 0 <= xm <= xp <= W_SCALE
        assert 0 <= tm <= tp <= 2 * W_SCALE
        assert lv > 0 and zv >= 0 and ast >= 0
        assert all(w >= 0 for w in ws)
        v7, v9, mu, e, c, rho2 = aux
        assert v7 >= 0 and v9 >= 0 and mu >= 0 and c >= 0 and rho2 >= 0
        xs_set.add(xm)
        xs_set.add(xp)
    xs = sorted(xs_set)
    assert xs[0] == 0 and xs[-1] == W_SCALE, f"x cover endpoints invalid: {xs[0]}..{xs[-1]}"
    for xa, xb in zip(xs, xs[1:]):
        segs = []
        for (xm, xp, tm, tp, *_), _, _ in rects:
            if xm <= xa and xp >= xb:
                segs.append((tm, tp))
        assert segs, f"empty x strip [{xa}, {xb}]"
        segs.sort()
        assert segs[0][0] == 0, f"theta gap at 0 in strip [{xa}, {xb}]"
        reach = segs[0][1]
        for ta, tb in segs[1:]:
            if ta > reach:
                raise AssertionError(f"theta gap ({reach}, {ta}) in strip [{xa}, {xb}]")
            if tb > reach:
                reach = tb
        assert reach == 2 * W_SCALE, f"theta incomplete ({reach}) in strip [{xa}, {xb}]"
    return len(xs) - 1


def verify_continuum_cover(q_int, keys, rects, fibre_info, g7, g9, hs, target_num=TARGET_NUM):
    # Validate operator coefficients
    assert q_int[0] == Q_OP_SCALE
    assert all(abs(x) <= Q_OP_SCALE for x in q_int)
    q_iv = [iv_rat(x, Q_OP_SCALE) for x in q_int]
    bstar = iv_rat(target_num, TARGET_DEN)

    n_strips = check_gap_free_cover(rects)

    # Pre-convert fibre blocks and metadata to intervals
    nkeys = len(keys)
    f_meta = []
    f_cap = []
    f_blocks = []  # for each key: 5 matrices of intervals
    f_lin = []
    for key in keys:
        meta, cap_int, blocks, lin = fibre_info[key]
        f_meta.append(meta)
        f_cap.append(iv_rat(cap_int, CAP_SCALE))
        f_blocks.append([[[iv_rat(x, U_MULT) for x in row] for row in blk] for blk in blocks])
        f_lin.append([iv_rat(x, U_MULT) for x in lin])

    # Caches for l and z dependent transcendentals
    l_cache = {}
    z_cache = {}

    total_pivs = 0
    min_piv = None
    min_piv_info = None
    min_ep_piv = None
    min_ep_info = None
    max_A00_hi = None

    for ri, ((xm_i, xp_i, tm_i, tp_i, lv_i, zv_i, ast_i), ws_i, aux_i) in enumerate(rects):
        xm = iv_rat(xm_i, W_SCALE)
        xp = iv_rat(xp_i, W_SCALE)
        tm = iv_rat(tm_i, W_SCALE)
        tp = iv_rat(tp_i, W_SCALE)
        ast = iv_rat(ast_i, W_SCALE)
        one_minus_xm = iv_sub(iv_int(1), xm)

        # l-dependent quantities for tangent bound on p(x)^2
        if lv_i not in l_cache:
            lv = iv_rat(lv_i, W_SCALE)
            ul = iv_exp(iv_div_int(iv_neg(iv_sq(lv)), 2))
            yl = iv_mul(SIGMA, iv_erf_int(lv))
            y2 = iv_sq(yl)
            slope = iv_div(iv_mul(iv_mul_int(yl, 2), SIGMA), lv)
            l_cache[lv_i] = (ul, y2, slope)
        ul, y2, slope_l = l_cache[lv_i]

        def P_l(x_iv):
            return iv_add(y2, iv_mul(slope_l, iv_sub(ul, x_iv)))

        Pl_xm = P_l(xm)

        # z-dependent quantities for Lemma 3 bound D1
        if zv_i not in z_cache:
            zv = iv_rat(zv_i, W_SCALE)
            z2 = iv_sq(zv)
            ez = iv_exp(iv_div_int(iv_neg(z2), 2))
            tail_prob = iv_sub(iv_int(1), iv_mul(SIGMA, iv_erf_int(zv)))
            const_z = iv_add(iv_mul(SIGMA, iv_mul(zv, ez)), iv_mul(iv_sub(iv_int(1), z2), tail_prob))
            z_cache[zv_i] = (z2, const_z)
        z2, const_z = z_cache[zv_i]

        D1 = iv_add(iv_mul(z2, one_minus_xm), const_z)
        D2 = iv_add(one_minus_xm, tp)
        P_hi = D1[1] if D1[1] <= D2[1] else D2[1]
        P_iv = (P_hi, P_hi)  # exact valid upper bound on min(D1, D2)

        v7 = iv_rat(aux_i[0], U_MULT)
        v9 = iv_rat(aux_i[1], U_MULT)
        mu = iv_rat(aux_i[2], U_MULT)
        e_iv = iv_rat(aux_i[3], U_MULT)
        c_iv = iv_rat(aux_i[4], U_MULT)
        rho2 = iv_rat(aux_i[5], U_MULT)

        # Gamma_m = v7*g7_m + v9*g9_m
        gamma = [iv_add(iv_mul(v7, g7[m]), iv_mul(v9, g9[m])) for m in range(14)]

        # Aggregate active rows
        M0 = [[(0, 0)] * 14 for _ in range(14)]
        M1 = [[(0, 0)] * 15 for _ in range(15)]
        M2 = [[(0, 0)] * 15 for _ in range(15)]
        M3 = [[(0, 0)] * 14 for _ in range(14)]
        NP = [[(0, 0)] * 14 for _ in range(14)]
        Lvec = [(0, 0)] * 15
        B_sum = iv_add(iv_add(iv_add(v7, v9), mu), e_iv)
        J_sum = (0, 0)

        for idx in range(nkeys):
            wi_int = ws_i[idx]
            if wi_int == 0:
                continue
            wi = iv_rat(wi_int, U_MULT)
            rot, alpha, M_i, lam_i, arow_i, kappa_i = f_meta[idx]
            n = 14 + rot
            blks = f_blocks[idx]

            # Accumulate M_s^\circ
            b0 = blks[0]
            for i in range(14):
                for j in range(14):
                    M0[i][j] = iv_add(M0[i][j], iv_mul(wi, b0[i][j]))
            b1 = blks[1]
            for i in range(n):
                for j in range(n):
                    M1[i][j] = iv_add(M1[i][j], iv_mul(wi, b1[i][j]))
            b2 = blks[2]
            for i in range(n):
                for j in range(n):
                    M2[i][j] = iv_add(M2[i][j], iv_mul(wi, b2[i][j]))
            b3 = blks[3]
            for i in range(14):
                for j in range(14):
                    M3[i][j] = iv_add(M3[i][j], iv_mul(wi, b3[i][j]))

            # Accumulate L
            lv_vec = f_lin[idx]
            for i in range(n):
                Lvec[i] = iv_add(Lvec[i], iv_mul(wi, lv_vec[i]))

            # Accumulate N_P = sum w_i N_i / (1 + alpha_i P)
            if alpha > 0:
                wp = iv_div(wi, iv_add(iv_int(1), iv_mul_int(P_iv, alpha)))
            else:
                wp = wi
            bN = blks[4]
            for i in range(14):
                for j in range(14):
                    NP[i][j] = iv_add(NP[i][j], iv_mul(wp, bN[i][j]))

            # Lemma 5 adjustments for cubic term
            Ci = f_cap[idx]
            if kappa_i > 0 and lam_i > 0:
                Mi_iv = iv_rat(M_i, W_SCALE)
                lam_iv = iv_rat(lam_i, W_SCALE)
                arow_iv = iv_rat(arow_i, W_SCALE)
                kap_iv = iv_rat(kappa_i, U_MULT)
                # Valid positive upper enclosure D^(i) >= max(M_i, P_l(x_-))
                Di_hi = max(Mi_iv[1], Pl_xm[1])
                assert Di_hi > 0
                Di_iv = (Di_hi, Di_hi)
                beta_iv = iv_div(Mi_iv, Di_iv)
                Bi_p = iv_add(
                    Ci,
                    iv_mul(iv_mul(kap_iv, lam_iv), iv_sub(iv_mul(beta_iv, iv_sq(ast)), iv_sq(arow_iv))),
                )
                Ji_p = iv_mul(
                    kap_iv,
                    iv_add(
                        iv_int(1),
                        iv_mul(
                            iv_mul(beta_iv, lam_iv),
                            iv_add(iv_sub(iv_mul_int(ast, 2), Di_iv), Mi_iv),
                        ),
                    ),
                )
            else:
                Bi_p = Ci
                Ji_p = iv_rat(kappa_i, U_MULT)
            B_sum = iv_add(B_sum, iv_mul(wi, Bi_p))
            J_sum = iv_add(J_sum, iv_mul(wi, Ji_p))

        Ms = (M0, M1, M2, M3)

        # Build and check D_{delta, r} for all r = 0..27, delta = 0, 1
        A0 = None
        for r in range(28):
            p_par = 1 - (r & 1)
            r_half = r >> 1
            for delta in (0, 1):
                s = 2 * delta + p_par
                base = Ms[s]
                dim = len(base)
                Dmat = [row[:] for row in base]
                sign_q = 2 * delta - 1
                for j in range(14):
                    add = e_iv
                    m = j + r_half
                    if m <= 13:
                        add = iv_add(add, iv_add(gamma[m], iv_mul_int(q_iv[m], sign_q)))
                    Dmat[j][j] = iv_add(Dmat[j][j], add)
                if s == 2:
                    Dmat[14][14] = iv_add(Dmat[14][14], iv_mul(mu, g7[r_half]))
                    Dmat[0][0] = iv_add(Dmat[0][0], c_iv)
                    if r == 1:
                        for i in range(14):
                            for j in range(14):
                                Dmat[i][j] = iv_add(Dmat[i][j], NP[i][j])
                    if r == 3:
                        Dmat[0][0] = iv_add(Dmat[0][0], J_sum)
                if s == 1:
                    Dmat[14][14] = iv_add(Dmat[14][14], iv_mul(mu, hs[r_half]))
                    if r > 0:
                        Dmat[0][0] = iv_add(Dmat[0][0], iv_div_int(c_iv, 3))
                        if r == 2:
                            Dmat[0][0] = iv_sub(Dmat[0][0], rho2)

                if delta == 0 and r == 0:
                    A0 = Dmat
                    continue
                if delta == 0 and r == 1:
                    # Delete row and column 0 (E Y_j h = 0)
                    Dmat = [row[1:] for row in Dmat[1:]]

                cnt, mp = check_pd_iv(Dmat, label=f"rect{ri}.d{delta}.r{r}")
                total_pivs += cnt
                if min_piv is None or mp < min_piv:
                    min_piv = mp
                    min_piv_info = f"rect={ri} d={delta} r={r} x=[{xm_i},{xp_i}] t=[{tm_i},{tp_i}]"

        # Check (A0)_{00} < 0 (strict concavity in x)
        assert A0 is not None
        if max_A00_hi is None or A0[0][0][1] > max_A00_hi:
            max_A00_hi = A0[0][0][1]
        assert A0[0][0][1] < 0, f"A0[0][0] not strictly negative in rect {ri}"

        # Build and check endpoint matrices at x_- and x_+
        rho_term = iv_div_int(iv_mul(iv_mul(rho2, iv_sq(SIGMA)), iv_sq(tm)), 2)
        base_const = iv_add(iv_sub(bstar, B_sum), rho_term)
        for tag, x_pt in (("lo", xm), ("hi", xp)):
            m0 = iv_mul(SIGMA, x_pt)
            ep = [[(0, 0)] * 15 for _ in range(15)]
            for i in range(14):
                for j in range(14):
                    ep[i][j] = A0[i + 1][j + 1]
            for j in range(14):
                v = iv_sub(iv_mul(m0, A0[j + 1][0]), Lvec[j + 1])
                ep[14][j] = v
                ep[j][14] = v
            diag = iv_sub(base_const, iv_mul(c_iv, P_l(x_pt)))
            diag = iv_add(diag, iv_mul(A0[0][0], iv_sq(m0)))
            diag = iv_sub(diag, iv_mul_int(iv_mul(Lvec[0], m0), 2))
            ep[14][14] = diag
            cnt, mp = check_pd_iv(ep, label=f"rect{ri}.ep_{tag}")
            total_pivs += cnt
            if min_piv is None or mp < min_piv:
                min_piv = mp
                min_piv_info = f"rect={ri} ep={tag} x=[{xm_i},{xp_i}] t=[{tm_i},{tp_i}]"
            if min_ep_piv is None or mp < min_ep_piv:
                min_ep_piv = mp
                min_ep_info = f"rect={ri} ep={tag} x=[{xm_i},{xp_i}] t=[{tm_i},{tp_i}]"

    return {
        "n_strips": n_strips,
        "n_rects": len(rects),
        "cover_pivs": total_pivs,
        "min_piv": min_piv,
        "min_piv_info": min_piv_info,
        "min_ep_piv": min_ep_piv,
        "min_ep_info": min_ep_info,
        "max_A00_hi": max_A00_hi,
    }


# ==============================================================================
# Full Verification Driver (with optional in-memory tamper mode for negative tests)
# ==============================================================================
def run_verification(cert_dir, tamper=None, verbose=True):
    """Verify the entire Step 4 certificate from scratch.

    tamper: optional dict for in-memory negative controls:
      - {"target_num": int}
      - {"rect_gap": (rect_idx, delta_theta_hi)}
      - {"cap_delta": (key, delta_int)}
      - {"cubic_M_delta": (key, delta_int)}
      - {"q_delta": (idx, delta_int)}
      - {"tangent_delta": (key, node_idx, delta_int)}
    """
    t0 = time.monotonic()
    tamper = tamper or {}

    cover_path = os.path.join(cert_dir, "cover.txt")
    with open(cover_path, "r", encoding="ascii") as f:
        cover_text = f.read()
    q_int, keys, rects = parse_cover(cover_text)
    if tamper.get("check_expected_q", True) and "q_delta" not in tamper:
        assert q_int == EXPECTED_Q, "cover.txt q does not match theorem operator"

    if "q_delta" in tamper:
        qi, qd = tamper["q_delta"]
        q_int = list(q_int)
        q_int[qi] += qd

    if "rect_gap" in tamper:
        ri, dtp = tamper["rect_gap"]
        p, ws, aux = rects[ri]
        rects[ri] = ((p[0], p[1], p[2], p[3] + dtp, p[4], p[5], p[6]), ws, aux)

    target_num = tamper.get("target_num", TARGET_NUM)

    # Read all fibre files and collect unique panels
    raw_fibres = {}
    unique_panels = set()
    for key in keys:
        fpath = os.path.join(cert_dir, f"f{key}.z")
        with open(fpath, "rb") as f:
            rb = f.read()
        if ("cubic_M_delta" in tamper and tamper["cubic_M_delta"][0] == key) or (
            "tangent_delta" in tamper and tamper["tangent_delta"][0] == key
        ):
            lines = zlib.decompress(rb).splitlines()
            if "cubic_M_delta" in tamper and tamper["cubic_M_delta"][0] == key:
                toks = list(map(int, lines[0].split()))
                toks[2] += tamper["cubic_M_delta"][1]  # perturb W*M
                lines[0] = " ".join(map(str, toks)).encode("ascii")
            if "tangent_delta" in tamper and tamper["tangent_delta"][0] == key:
                ni, dt = tamper["tangent_delta"][1], tamper["tangent_delta"][2]
                toks = list(map(int, lines[ni].split()))
                toks[2] += dt  # perturb W*t
                lines[ni] = " ".join(map(str, toks)).encode("ascii")
            rb = zlib.compress(b"\n".join(lines))
        raw_fibres[key] = rb
        _, _, _, branches = unpack_fibre_bytes(rb)
        for _, rows in branches:
            for _, _, _, _, _, pts, _ in rows:
                for pa, pb in zip(pts, pts[1:]):
                    unique_panels.add((pa, pb))

    # Build panel constants and compute every unique Gaussian panel once
    pc = build_panel_constants()
    knot_cache = {}
    panel_cache = {}
    for pa, pb in sorted(unique_panels):
        panel_cache[(pa, pb)] = compute_panel(pa, pb, knot_cache, pc)
    t_panels = time.monotonic()
    if verbose:
        print(f"panels verified: {len(panel_cache)} ({t_panels - t0:.2f}s)", flush=True)

    # Verify all 37 fibre forms exhaustively
    fibre_info = {}
    total_intervals = 0
    total_nodes = 0
    fibre_pivs = 0
    min_fibre_piv = None
    for key in keys:
        meta, cap_int, n_int, bpivs, mpiv, nnodes = verify_fibre(
            key, raw_fibres[key], panel_cache, pc
        )
        if "cap_delta" in tamper and tamper["cap_delta"][0] == key:
            cap_int += tamper["cap_delta"][1]
        _, lin, blocks, _ = unpack_fibre_bytes(raw_fibres[key])
        fibre_info[key] = (meta, cap_int, blocks, lin)
        total_intervals += n_int
        total_nodes += nnodes
        fibre_pivs += bpivs
        if mpiv is not None and (min_fibre_piv is None or mpiv < min_fibre_piv):
            min_fibre_piv = mpiv
        if verbose:
            print(f"  fibre f{key:>5}: intervals={n_int:3d} cap={cap_int}", flush=True)

    # Free panel cache before continuum sweep to minimize peak RSS
    panel_cache.clear()
    knot_cache.clear()
    raw_fibres.clear()
    gc.collect()
    t_fibres = time.monotonic()
    if verbose:
        print(f"fibres verified: {len(keys)}, intervals={total_intervals}, block_pivs={fibre_pivs} ({t_fibres - t_panels:.2f}s)", flush=True)

    # Verify rotation constants
    g7, g9, hs = compute_rotation_constants()

    # Verify continuum cover and all rectangle PD matrices
    cov = verify_continuum_cover(q_int, keys, rects, fibre_info, g7, g9, hs, target_num=target_num)
    t_end = time.monotonic()

    total_pivs = fibre_pivs + cov["cover_pivs"]
    overall_min_piv = cov["min_piv"]
    if min_fibre_piv is not None and min_fibre_piv < overall_min_piv:
        overall_min_piv = min_fibre_piv

    return {
        "wall_sec": t_end - t0,
        "panel_sec": t_panels - t0,
        "fibre_sec": t_fibres - t_panels,
        "cover_sec": t_end - t_fibres,
        "vmhwm_kib": read_vmhwm_kib(),
        "n_forms": len(keys),
        "n_intervals": total_intervals,
        "n_nodes": total_nodes,
        "n_panels": len(unique_panels),
        "n_strips": cov["n_strips"],
        "n_rects": cov["n_rects"],
        "fibre_pivs": fibre_pivs,
        "cover_pivs": cov["cover_pivs"],
        "total_pivs": total_pivs,
        "min_piv_num": overall_min_piv,
        "min_piv_info": cov["min_piv_info"],
        "min_ep_piv_num": cov["min_ep_piv"],
        "min_ep_info": cov["min_ep_info"],
        "max_A00_hi": cov["max_A00_hi"],
        "caps": {k: fibre_info[k][1] for k in keys},
        "target_num": target_num,
        "target_den": TARGET_DEN,
    }


def main():
    cert_dir = sys.argv[1] if len(sys.argv) > 1 else "/var/tmp/moonshot32-grothendieck-real-complex/codex_step4"
    mode = sys.argv[2] if len(sys.argv) > 2 else "full"

    if mode == "full":
        res = run_verification(cert_dir, verbose=True)
        # Verify claimed strict inequality 10^12 / 563515105477 > 1.774575322437057
        assert TARGET_DEN * 10**15 > 1774575322437057 * TARGET_NUM
        print("=" * 72)
        print("VERDICT: ACCEPT")
        print(f"verifier_sha256: {sha256_file(__file__)}")
        print(f"claim: K_G^R >= {TARGET_DEN}/{TARGET_NUM} = {fmt_rat(TARGET_DEN, TARGET_NUM, 18)}")
        print(f"wall_time_s: {res['wall_sec']:.2f} (panels={res['panel_sec']:.2f}, fibres={res['fibre_sec']:.2f}, cover={res['cover_sec']:.2f})")
        print(f"peak_rss_vmhwm_kib: {res['vmhwm_kib']}")
        print(f"forms: {res['n_forms']}")
        print(f"fibre_intervals: {res['n_intervals']}")
        print(f"unique_panels: {res['n_panels']}")
        print(f"continuum_strips: {res['n_strips']}")
        print(f"continuum_rectangles: {res['n_rects']}")
        print(f"fibre_block_pivots: {res['fibre_pivs']}")
        print(f"cover_pivots: {res['cover_pivs']}")
        print(f"total_positive_pivots: {res['total_pivs']}")
        print(f"min_pivot_lb: {fmt_sci_pos(res['min_piv_num'], QSCALE, 10)} ({res['min_piv_info']})")
        print(f"min_ep_pivot_lb: {fmt_sci_pos(res['min_ep_piv_num'], QSCALE, 10)} ({res['min_ep_info']})")
        print(f"max_A00_ub: {fmt_rat(res['max_A00_hi'], ONE, 12)}")
        print("=" * 72)
    elif mode == "negcontrols":
        # Fast targeted negative controls directly checking the blind verifier rejects all 6 tampers.
        controls = [
            ("tampered_target_b", {"target_num": TARGET_NUM - 1}),
            ("tampered_rect_gap", {"rect_gap": (0, -1)}),
            ("tampered_fibre_cap", {"cap_delta": ("1940", -1)}),
            ("tampered_cubic_M", {"cubic_M_delta": ("1940", 10**6)}),
            ("tampered_op_q", {"q_delta": (1, 1)}),
            ("tampered_tangent_t", {"tangent_delta": ("250", 2, 10**6)}),
        ]
        # Note: for cover-only tampers we can reuse legitimate fibre caps via fast verification;
        # for fibre tampers we run full fibre verification of the tampered fibre and check rejection.
        pc = build_panel_constants()
        g7, g9, hs = compute_rotation_constants()
        cover_text = open(os.path.join(cert_dir, "cover.txt"), "r", encoding="ascii").read()
        q_int, keys, rects = parse_cover(cover_text)
        # First compute real fibre info once
        raw_fibres = {}
        unique_panels = set()
        for key in keys:
            rb = open(os.path.join(cert_dir, f"f{key}.z"), "rb").read()
            raw_fibres[key] = rb
            _, _, _, branches = unpack_fibre_bytes(rb)
            for _, rows in branches:
                for _, _, _, _, _, pts, _ in rows:
                    for pa, pb in zip(pts, pts[1:]):
                        unique_panels.add((pa, pb))
        knot_cache = {}
        panel_cache = {p: compute_panel(p[0], p[1], knot_cache, pc) for p in sorted(unique_panels)}
        fibre_info = {}
        for key in keys:
            meta, cap_int, _, _, _, _ = verify_fibre(key, raw_fibres[key], panel_cache, pc)
            _, lin, blocks, _ = unpack_fibre_bytes(raw_fibres[key])
            fibre_info[key] = (meta, cap_int, blocks, lin)

        for name, spec in controls:
            try:
                if "target_num" in spec:
                    verify_continuum_cover(q_int, keys, rects, fibre_info, g7, g9, hs, target_num=spec["target_num"])
                elif "rect_gap" in spec:
                    ri, dtp = spec["rect_gap"]
                    r2 = list(rects)
                    p, ws, aux = r2[ri]
                    r2[ri] = ((p[0], p[1], p[2], p[3] + dtp, p[4], p[5], p[6]), ws, aux)
                    verify_continuum_cover(q_int, keys, r2, fibre_info, g7, g9, hs)
                elif "cap_delta" in spec:
                    k, dc = spec["cap_delta"]
                    fi2 = dict(fibre_info)
                    m, c0, bl, ln = fi2[k]
                    fi2[k] = (m, c0 + dc, bl, ln)
                    verify_continuum_cover(q_int, keys, rects, fi2, g7, g9, hs)
                elif "cubic_M_delta" in spec:
                    k, dm = spec["cubic_M_delta"]
                    lines = zlib.decompress(raw_fibres[k]).splitlines()
                    toks = list(map(int, lines[0].split()))
                    toks[2] += dm
                    lines[0] = " ".join(map(str, toks)).encode("ascii")
                    rb2 = zlib.compress(b"\n".join(lines))
                    meta2, cap2, _, _, _, _ = verify_fibre(k, rb2, panel_cache, pc)
                    _, lin2, blocks2, _ = unpack_fibre_bytes(rb2)
                    fi2 = dict(fibre_info)
                    fi2[k] = (meta2, cap2, blocks2, lin2)
                    verify_continuum_cover(q_int, keys, rects, fi2, g7, g9, hs)
                elif "q_delta" in spec:
                    qi, qd = spec["q_delta"]
                    q2 = list(q_int)
                    q2[qi] += qd
                    verify_continuum_cover(q2, keys, rects, fibre_info, g7, g9, hs)
                elif "tangent_delta" in spec:
                    k, ni, dt = spec["tangent_delta"]
                    lines = zlib.decompress(raw_fibres[k]).splitlines()
                    toks = list(map(int, lines[ni].split()))
                    toks[2] += dt
                    lines[ni] = " ".join(map(str, toks)).encode("ascii")
                    rb2 = zlib.compress(b"\n".join(lines))
                    verify_fibre(k, rb2, panel_cache, pc)
                print(f"NEG_CONTROL {name}: UNEXPECTED_PASS")
                sys.exit(1)
            except AssertionError as exc:
                print(f"NEG_CONTROL {name}: REJECTED ({exc})")
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    main()
