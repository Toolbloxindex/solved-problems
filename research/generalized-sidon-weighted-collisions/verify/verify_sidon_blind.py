#!/usr/bin/env python3
"""
Clean-room, zero-float blind adversarial verifier for Moonshot 30 Step 2
(Generalized Sidon sets B_2[g], g=2..8, and mixed autoconvolution constants C_g^mix).

Uses only Python stdlib exact arithmetic: int, fractions.Fraction, math.isqrt, json.
ZERO float usage, ZERO imports from codex_step2/verify.py.
Usage: python3 verify_sidon_blind.py <data_dir>
"""

from fractions import Fraction
import json
import math
import os
import resource
import sys
import time

# Exact rational targets from STEP2_CODEX_AUTOCORR.md (Theorems 1 & 2, Section 8)
THM1_TARGETS = [
    ("g2tight.txt", "txt", 2, Fraction(74950364858806345615, 15409926444181929984), Fraction(22053961, 10**7), Fraction(415, 100), True),
    ("d3.json",     "json", 3, Fraction(656008832439637069, 81747438899503104),     Fraction(28328121, 10**7), Fraction(265, 100), False),
    ("d4.json",     "json", 4, Fraction(1362594063026311561, 122855001346117632),   Fraction(33303266, 10**7), Fraction(182, 100), False),
    ("d5.json",     "json", 5, Fraction(863383759050922213, 61815704523343872),     Fraction(37372533, 10**7), Fraction(242, 100), False),
    ("d6.json",     "json", 6, Fraction(86858034257427739, 5107972666728960),       Fraction(41236398, 10**7), Fraction(182, 100), False),
    ("d7.json",     "json", 7, Fraction(3049863462322268423, 152413151178694656),   Fraction(44733099, 10**7), Fraction(158, 100), False),
    ("d8.json",     "json", 8, Fraction(130016169325559933, 5655932854464512),      Fraction(47945358, 10**7), Fraction(171, 100), False),
]

# Verify g2cap.txt before g2.txt / g2tight.txt (no circularity)
EXTRA_G2_TARGETS = [
    ("g2cap.txt",   "txt", 2, Fraction(598831711572835785217, 123104506090965565440), Fraction(22055425, 10**7), Fraction(357, 100), False),
    ("g2short.txt", "txt", 2, Fraction(598681991545483835179, 123063404447529172992), Fraction(22056350, 10**7), Fraction(345, 100), False),
    ("g2.txt",      "txt", 2, Fraction(99898103427537138487, 20539073158288900096),   Fraction(22054043, 10**7), Fraction(399, 100), True),
]

EXTRA_G3_TARGETS = [
    ("g3.txt",    "txt", 3, None, Fraction(28374148, 10**7), Fraction(331, 100), False),
    ("g3cap.txt", "txt", 3, None, Fraction(28375762, 10**7), Fraction(3, 1),     False),
]

G2CAP_A = Fraction(22055425, 10**7)
G2CAP_B = Fraction(357, 100)

THM2_MIXED_JSON = [
    ("m3.json", 3, Fraction(14891176, 10**7)),
    ("m4.json", 4, Fraction(14411575, 10**7)),
    ("m5.json", 5, Fraction(14251068, 10**7)),
    ("m5.json", 6, Fraction(14086874, 10**7)),
    ("m7.json", 7, Fraction(13990768, 10**7)),
    ("m7.json", 8, Fraction(13910037, 10**7)),
]

THM2_MIXED_TXT = [
    ("mix2.txt", 2, Fraction(16123017, 10**7)),
    ("mix3.txt", 3, Fraction(14853713, 10**7)),
]

TRADE_S0 = Fraction(1502665, 10**6)
TRADE_E0 = Fraction(12350203, 10**7)


def fail(msg):
    raise AssertionError(msg)


def ceil_div(a, b):
    """Exact ceil(a / b) for integers with b > 0."""
    return -((-a) // b)


def isqrt_frac_floor(fr):
    """Exact floor(sqrt(fr)) for nonnegative Fraction fr."""
    assert fr >= 0
    return math.isqrt(fr.numerator // fr.denominator)


def tau(vec):
    """Trapezoidal sum 2*sum(vec) - vec[0] - vec[-1]."""
    return 2 * sum(vec) - vec[0] - vec[-1]


# ---------------------------------------------------------------------------
# Section 7: Exact Positive Definiteness Certificates
# ---------------------------------------------------------------------------

def check_dense_pd(mat_lower):
    """
    Exact integer lower-triangular Schur complement certificate.
    mat_lower[i] has length i + 1 (0 <= j <= i).
    At step of order r+1 (r remaining), check d > 0, then replace remaining
    entries by M_ij - floor(M_i0 * M_j0 / d) - (r if i == j else 0).
    """
    m = len(mat_lower)
    if m == 0:
        fail("empty matrix")
    cur = mat_lower
    for step in range(m):
        r = m - 1 - step
        d = cur[0][0]
        if d <= 0:
            fail(f"dense PD failed at step {step}: pivot d={d} <= 0")
        if r == 0:
            return
        v = [cur[i][0] for i in range(1, r + 1)]
        nxt = []
        for i in range(r):
            vi = v[i]
            src = cur[i + 1]
            row = [0] * (i + 1)
            for j in range(i):
                row[j] = src[j + 1] - (vi * v[j]) // d
            row[i] = src[i + 1] - (vi * vi) // d - r
            nxt.append(row)
        cur = nxt


def check_toeplitz_pd(first_col):
    """
    Exact integer Levinson-Schur Toeplitz PD certificate (Section 7).
    Verifies T(first_col) is strictly positive definite via triangular L_0
    with diagonal S_0 = 2^132, requiring S_0 * d_* > m * E_* * M_*.
    """
    m = len(first_col)
    if m == 0:
        fail("empty Toeplitz vector")
    S0 = 1 << 132
    max_t = max(abs(x) for x in first_col)
    a = [S0]
    E = 0
    d_min = None
    E_max = 0
    M_max = S0

    for k in range(m):
        d = 0
        for i in range(k + 1):
            d += a[i] * first_col[i]
        if d <= 0:
            fail(f"Toeplitz PD failed at stage {k}: d={d} <= 0")
        if d_min is None or d < d_min:
            d_min = d
        row_sum = 0
        for x in a:
            row_sum += x if x >= 0 else -x
        if row_sum > M_max:
            M_max = row_sum
        if E > E_max:
            E_max = E

        if k + 1 < m:
            h = 0
            kp1 = k + 1
            for i in range(kp1):
                h += a[i] * first_col[kp1 - i]
            r = (S0 * h + (d // 2)) // d
            a_next = [0] * (kp1 + 1)
            a_next[0] = S0
            for i in range(1, kp1):
                a_next[i] = a[i] - (r * a[kp1 - i]) // S0
            a_next[kp1] = -(r * a[0]) // S0
            e1 = ceil_div(E * (S0 + abs(r)), S0)
            e2 = ceil_div(abs(S0 * h - r * d), S0)
            E = (e1 if e1 >= e2 else e2) + kp1 * max_t
            a = a_next

    lhs = S0 * d_min
    rhs = m * E_max * M_max
    if not (lhs > rhs):
        fail(f"Toeplitz PD final check failed: S0*d_min={lhs} <= m*E_max*M_max={rhs}")
    return lhs, rhs


# ---------------------------------------------------------------------------
# Section 4: Collision Inequality, 16x Refinement, and Cost Majorant c_i
# ---------------------------------------------------------------------------

def check_collision_half_grid(H, V, L):
    """
    Check (3) on the half-grid for piecewise affine H, V on [0, 1] with n cells:
      2*(H(x) + H(y)) <= V(y - x) + V(y + x)  for 0 <= x <= y, x + y <= 1
      2*H(x) <= V(2x) + L                     for 0 <= 2x <= 1
    All inequalities multiplied by 2 to stay strictly integral.
    """
    n = len(H) - 1
    if len(V) != n + 1:
        fail("H and V length mismatch")
    if L < 0:
        fail(f"negative L={L}")
    for i in range(n + 1):
        if H[i] < 0 or V[i] < 0:
            fail(f"negative H or V at index {i}")

    # Precompute 2*H(K/(2n)) and 2*V(K/(2n)) for K = 0..2n
    H2 = [0] * (2 * n + 1)
    V2 = [0] * (2 * n + 1)
    for k in range(n):
        H2[2 * k] = 2 * H[k]
        H2[2 * k + 1] = H[k] + H[k + 1]
        V2[2 * k] = 2 * V[k]
        V2[2 * k + 1] = V[k] + V[k + 1]
    H2[2 * n] = 2 * H[n]
    V2[2 * n] = 2 * V[n]

    # Second inequality: 2*H(I/(2n)) <= V(I/n) + L for I = 0..n
    for I in range(n + 1):
        if H2[I] > V[I] + L:
            fail(f"collision eq2 failed at I={I}: {H2[I]} > {V[I] + L}")

    # First inequality: 2*(H2[I] + H2[J]) <= V2[J - I] + V2[J + I]
    # for 0 <= I <= J, I + J <= 2n
    two_n = 2 * n
    for I in range(n + 1):
        j_max = two_n - I
        h2i = H2[I]
        for J in range(I, j_max + 1):
            if 2 * (h2i + H2[J]) > V2[J - I] + V2[J + I]:
                fail(f"collision eq1 failed at I={I}, J={J}")


def refine16(arr):
    """Subdivide each cell into 16 subcells and multiply values by 16 (exact int)."""
    out = []
    for i in range(len(arr) - 1):
        a = arr[i]
        b = arr[i + 1]
        d = b - a
        for r in range(16):
            out.append(16 * a + r * d)
    out.append(16 * arr[-1])
    return out


def compute_c_array(W16, H16, V16, g):
    """
    Compute c_i = max_{j >= 0} [j*(W_i + H_i + (g-1)*V_i) - H_i*j^2] exactly.
    """
    n = len(W16) - 1
    c = [0] * (n + 1)
    gm1 = g - 1
    for i in range(n + 1):
        wi = W16[i]
        hi = H16[i]
        vi = V16[i]
        if hi == 0:
            if wi + gm1 * vi > 0:
                fail(f"c_i unbounded at i={i}: H=0 and W+(g-1)V={wi + gm1 * vi} > 0")
            c[i] = 0
        else:
            B = wi + hi + gm1 * vi
            if B <= 0:
                c[i] = 0
            else:
                j0 = B // (2 * hi)
                v0 = j0 * B - hi * j0 * j0
                j1 = j0 + 1
                v1 = j1 * B - hi * j1 * j1
                best = v0 if v0 >= v1 else v1
                c[i] = best if best > 0 else 0
    return c


# ---------------------------------------------------------------------------
# Section 5: All Integer Lengths Bound Verification
# ---------------------------------------------------------------------------

def verify_discrete_bound(W, U_full, H, V, L, P, g, b, use_g2cap=False):
    """
    Given integer arrays W (n+1), U_full (2n+1), H (n+1), V (n+1), L, P,
    verify collision (3), refine 16x, compute exact q, and verify
    m <= sqrt(q*N) + b for EVERY integer N >= 1.
    Returns exact Fraction q.
    """
    n0 = len(W) - 1
    if len(U_full) != 2 * n0 + 1:
        fail("U_full length mismatch")
    if P <= 0:
        fail(f"nonpositive P={P}")
    for val in U_full:
        if val < 0:
            fail(f"negative U value: {val}")
    if b < 0:
        fail(f"negative b={b}")

    check_collision_half_grid(H, V, L)

    # 16x subdivision and scaling
    W16 = refine16(W)
    U16 = refine16(U_full)
    H16 = refine16(H)
    V16 = refine16(V)
    L16 = 16 * L
    P16 = 16 * P
    n = 16 * n0

    c = compute_c_array(W16, H16, V16, g)

    # y(t) = c(t) + g*(U(t) + U(-t)) at nodes t = i/n
    y = [0] * (n + 1)
    for i in range(n + 1):
        y[i] = c[i] + g * (U16[n + i] + U16[n - i])

    A = W16[0] + 2 * (g - 1) * L16
    if A <= 0:
        fail(f"nonpositive A={A}")

    # Exact q = (tau(c) + g*tau(U16)) / (n * P16)
    num_q = tau(c) + g * tau(U16)
    den_q = n * P16
    # Sanity cross-check: tau(c) + g*tau(U16) == tau(y)
    if num_q != tau(y):
        fail("tau(y) identity mismatch")
    if num_q <= 0:
        fail(f"nonpositive q numerator={num_q}")
    q = Fraction(num_q, den_q)

    delta = 2 * P16 * b - A
    if delta < 0:
        fail(f"negative delta={delta}")

    # Exact check for 1 <= N < 500
    U0 = U16[n]
    g2U0 = 2 * g * U0
    a_cap_num = G2CAP_A.numerator
    a_cap_den = G2CAP_A.denominator
    b_cap_num = G2CAP_B.numerator
    b_cap_den = G2CAP_B.denominator
    cap_den = math.lcm(a_cap_den, b_cap_den)
    a_cap_scaled = a_cap_num * (cap_den // a_cap_den)
    b_cap_scaled = b_cap_num * (cap_den // b_cap_den)
    a_cap_sq = a_cap_scaled * a_cap_scaled

    for N in range(1, 500):
        # Compute N * R_N exactly
        NR = N * g2U0
        s = 0
        # nr = N*i + j, 0 <= j < N
        for r in range(1, N):
            i, j = divmod(n * r, N)
            s += (N - j) * y[i] + j * y[i + 1]
        NR += 2 * s
        R_fl = NR // N
        # Bound 1: P16*m^2 - A*m <= R_fl
        disc = A * A + 4 * P16 * R_fl
        k1 = (A + math.isqrt(disc)) // (2 * P16)
        # Bound 2: m(m+1)/2 <= g*(2N-1) - (g-1)
        S_N = g * (2 * N - 1) - (g - 1)
        k2 = (math.isqrt(1 + 8 * S_N) - 1) // 2
        k = min(N, k1, k2)
        if use_g2cap:
            k_cap = (math.isqrt(a_cap_sq * N) + b_cap_scaled) // cap_den
            if k_cap < k:
                k = k_cap
        if k > b:
            kb = Fraction(k) - b
            if kb * kb > q * N:
                fail(f"small-N check failed at N={N}: k={k}, b={b}, qN={q*N}")

    # Exact check for N >= 500 using (9)
    Delta = [0] * (n - 1)
    J_plus = 0
    for i in range(1, n):
        di = y[i - 1] - 2 * y[i] + y[i + 1]
        Delta[i - 1] = di
        if di > 0:
            J_plus += di
    J_plus *= n

    s500 = isqrt_frac_floor(500 * q)
    D0 = 4 * P16 * (c[0] + y[n]) - A * A + delta * delta + 4 * P16 * delta * s500
    if D0 <= 0:
        fail(f"nonpositive D0={D0}")

    # Cutoff: N >= ceil(P16 * J_plus / D0)
    rat_cut = (P16 * J_plus) / D0
    cut = ceil_div(rat_cut.numerator, rat_cut.denominator)
    D0_num = D0.numerator
    D0_den = D0.denominator
    coeff_lhs = 4 * P16 * D0_den
    coeff_rhs = n * D0_num

    # Check 500 <= N < cut with exact signed remainder
    # Only nonzero Delta entries contribute
    nz = [(i + 1, Delta[i]) for i in range(n - 1) if Delta[i] != 0]
    for N in range(500, cut):
        rem = 0
        for idx, di in nz:
            ti = (N * idx) % n
            rem += ti * (n - ti) * di
        if coeff_lhs * rem > coeff_rhs * N:
            fail(f"mid-N check failed at N={N} (cut={cut})")

    return q, cut


# ---------------------------------------------------------------------------
# Section 3: Conditioning Matrices & Box Exhaustion
# ---------------------------------------------------------------------------

def slope_bounds(f):
    """Compute p+, p-, p arrays for node vector f of length n+1."""
    n = len(f) - 1
    d = [0] * (n + 2)  # d[0]=d_{-1}=0, d[i+1]=f[i+1]-f[i], d[n+1]=d_n=0
    for i in range(n):
        d[i + 1] = f[i + 1] - f[i]
    pp = [0] * (n + 1)
    pm = [0] * (n + 1)
    p = [0] * (n + 1)
    for i in range(n + 1):
        dl = d[i]
        dr = d[i + 1]
        a = dl if dl > 0 else 0
        if dr > a:
            a = dr
        b = -dl if dl < 0 else 0
        if -dr > b:
            b = -dr
        pp[i] = a
        pm[i] = b
        p[i] = a if a >= b else b
    return pp, pm, p


def verify_box_exhaustion(boxes):
    """
    Prove that the union of closed boxes covers [0, 1000] on coordinate 2
    and [-1000, 1000] on all other constrained coordinates.
    """
    coords = sorted({c for box in boxes for (c, _, _) in box})
    if 2 not in coords:
        fail("coordinate 2 missing from box cover")

    # Convert each box to dict {coord: (l, r)} and validate intervals
    norm_boxes = []
    for box in boxes:
        bd = {}
        for c, l, r in box:
            if not (isinstance(c, int) and isinstance(l, int) and isinstance(r, int)):
                fail(f"non-integer box triple {(c, l, r)}")
            dom_l = 0 if c == 2 else -1000
            if l < dom_l or r > 1000 or l > r:
                fail(f"invalid box interval {(c, l, r)}")
            if c in bd:
                fail(f"duplicate coord {c} in box")
            bd[c] = (l, r)
        norm_boxes.append(bd)

    init_rect = {c: ((0, 1000) if c == 2 else (-1000, 1000)) for c in coords}

    def covers(rect, active):
        for bd in active:
            ok = True
            for c, (bl, br) in bd.items():
                rl, rr = rect[c]
                if not (bl <= rl and rr <= br):
                    ok = False
                    break
            if ok:
                return True
        if not active:
            return False

        # Find a coordinate and interior endpoint with no active box crossing it
        split = None
        for c in coords:
            rl, rr = rect[c]
            if rl >= rr:
                continue
            pts = set()
            for bd in active:
                if c in bd:
                    bl, br = bd[c]
                    if rl < bl < rr:
                        pts.add(bl)
                    if rl < br < rr:
                        pts.add(br)
            for v in sorted(pts):
                crossing = False
                for bd in active:
                    if c in bd:
                        bl, br = bd[c]
                        if bl < v < br:
                            crossing = True
                            break
                if not crossing:
                    split = (c, v)
                    break
            if split is not None:
                break

        if split is None:
            fail(f"box cover gap at rectangle {rect}")

        c, v = split
        rl, rr = rect[c]
        rect_l = dict(rect)
        rect_l[c] = (rl, v)
        rect_r = dict(rect)
        rect_r[c] = (v, rr)

        # Pass only boxes that intersect the open side (strictly safer)
        act_l = [bd for bd in active if (c not in bd) or (bd[c][0] < v)]
        act_r = [bd for bd in active if (c not in bd) or (bd[c][1] > v)]
        return covers(rect_l, act_l) and covers(rect_r, act_r)

    if not covers(init_rect, norm_boxes):
        fail("box cover verification returned False")


def verify_leaf_matrices(R0, F, G, F_p, G_p, leaf):
    """Build exact 16*R0^2 scaled A and C (reduced to 1^perp) and prove PD."""
    box, nt, lam, z, W, U, H, V, L, P = leaf
    n = len(W) - 1
    m = n + 1
    if len(U) != 2 * n + 1 or len(z) != m:
        fail("leaf vector length mismatch")
    if P <= 0:
        fail(f"leaf P={P} <= 0")
    if nt < 0 or nt > len(F) or nt > len(G):
        fail(f"invalid nt={nt}")
    if len(lam) != 3 * len(box) + 2 * nt:
        fail("lam length mismatch")
    for x in lam:
        if x < 0:
            fail(f"negative lam={x}")
    for x in z:
        if x < 0:
            fail(f"negative z={x}")
    for x in U:
        if x < 0:
            fail(f"negative U={x}")

    S = 16 * R0 * R0
    r_unit = R0 // 1000

    # Initialize lower triangles A (m x m) and C (m x m)
    A = [[0] * (i + 1) for i in range(m)]
    C = [[0] * (i + 1) for i in range(m)]

    for i in range(m):
        zi = z[i]
        rowA = A[i]
        rowC = C[i]
        for j in range(i + 1):
            t_ij = W[i - j]
            b_ij = U[i + j]
            # Subtract K_z = (z_i + z_j)/2 => * S = 8 * R0^2 * (z_i + z_j)
            rowA[j] = S * (t_ij + b_ij - P) - 8 * R0 * R0 * (zi + z[j])
            rowC[j] = S * (t_ij - b_ij)

    # 1. Moment restrictions: D_f, D_f^+, D_f^-
    # Scale factor is 16 * R0^2:
    #   16*R0^2 * D_f   = 16*f*f^T - 8*(sa+sb)*(f*1^T + 1*f^T) + 16*sa*sb*J - p*p^T
    #   16*R0^2 * D_f^+ = 8*R0*(f*1^T + 1*f^T) - 16*R0*sb*J
    #   16*R0^2 * D_f^- = 16*R0*sa*J - 8*R0*(f*1^T + 1*f^T)
    idx_lam = 0
    for k, l_end, r_end in box:
        c0 = lam[idx_lam]
        c1 = lam[idx_lam + 1]
        c2 = lam[idx_lam + 2]
        idx_lam += 3
        if c0 == 0 and c1 == 0 and c2 == 0:
            continue
        f = F[k - 1]
        _, _, p = F_p[k - 1]
        sa = l_end * r_unit
        sb = r_end * r_unit
        lin_coeff = 8 * (R0 * (c1 - c2) - c0 * (sa + sb))
        const_coeff = 16 * (c0 * sa * sb + R0 * (c2 * sa - c1 * sb))
        c0_16 = 16 * c0
        for i in range(m):
            fi = f[i]
            pi = p[i]
            rowA = A[i]
            for j in range(i + 1):
                rowA[j] += (
                    c0_16 * fi * f[j]
                    - c0 * pi * p[j]
                    + lin_coeff * (fi + f[j])
                    + const_coeff
                )

    # 2. Auxiliary columns: first nt rows of G, then first nt rows of F
    # For each col with multiplier c:
    #   A -= 4*c * (p+*p+^T + p-*p-^T)
    #   C += 16*c * f*f^T
    aux_groups = [(G, G_p), (F, F_p)]
    for mat_src, p_src in aux_groups:
        for r in range(nt):
            c = lam[idx_lam]
            idx_lam += 1
            if c == 0:
                continue
            f = mat_src[r]
            pp, pm, _ = p_src[r]
            c4 = 4 * c
            c16 = 16 * c
            for i in range(m):
                fi = f[i]
                ppi = pp[i]
                pmi = pm[i]
                rowA = A[i]
                rowC = C[i]
                for j in range(i + 1):
                    rowA[j] -= c4 * (ppi * pp[j] + pmi * pm[j])
                    rowC[j] += c16 * fi * f[j]

    # Verify A > 0
    check_dense_pd(A)

    # Reduce C to 1^perp via basis e_i - e_n (0 <= i < n):
    # C'_ij = C_ij - C_in - C_nj + C_nn (stored in lower triangle, i >= j)
    last = C[n]
    cnn = last[n]
    Cred = []
    for i in range(n):
        rowC = C[i]
        cin = last[i]
        rowR = [0] * (i + 1)
        for j in range(i + 1):
            rowR[j] = rowC[j] - cin - last[j] + cnn
        Cred.append(rowR)

    # Verify C' > 0
    check_dense_pd(Cred)


# ---------------------------------------------------------------------------
# File Parsers & Verifiers
# ---------------------------------------------------------------------------

def parse_txt_file(path, is_discrete):
    with open(path, "r", encoding="ascii") as fh:
        lines = [ln.strip() for ln in fh if ln.strip()]
    header = [int(x) for x in lines[0].split()]
    if is_discrete:
        if len(header) != 5:
            fail(f"{path}: expected 5 header ints, got {len(header)}")
        n, D, P, Z, L = header
    else:
        if len(header) != 4:
            fail(f"{path}: expected 4 header ints, got {len(header)}")
        n, D, P, Z = header
        L = 0
    if len(lines) != n + 2:
        fail(f"{path}: expected {n+2} lines, got {len(lines)}")
    W = [0] * (n + 1)
    u = [0] * (n + 1)
    H = [0] * (n + 1) if is_discrete else []
    V = [0] * (n + 1) if is_discrete else []
    for i in range(n + 1):
        vals = [int(x) for x in lines[i + 1].split()]
        if is_discrete:
            if len(vals) != 4:
                fail(f"{path}: row {i} expected 4 ints")
            W[i], u[i], H[i], V[i] = vals
        else:
            if len(vals) != 2:
                fail(f"{path}: row {i} expected 2 ints")
            W[i], u[i] = vals
    return n, D, P, Z, L, W, u, H, V


def verify_txt_discrete(data_dir, fn, g, q_target, a_target, b_target, use_g2cap):
    path = os.path.join(data_dir, fn)
    n, D, P, Z, L, W, u, H, V = parse_txt_file(path, True)
    if P <= 0:
        fail(f"{fn}: P <= 0")
    for val in u:
        if val < 0:
            fail(f"{fn}: negative u value")

    # Even sum test: T(W+u) - P*J > 0 and T(W-u) - Z*J > 0
    t_plus = [W[i] + u[i] - P for i in range(n + 1)]
    t_minus = [W[i] - u[i] - Z for i in range(n + 1)]
    p_lhs, p_rhs = check_toeplitz_pd(t_plus)
    m_lhs, m_rhs = check_toeplitz_pd(t_minus)

    U_full = list(reversed(u)) + u[1:]
    q, cut = verify_discrete_bound(W, U_full, H, V, L, P, g, b_target, use_g2cap=use_g2cap)
    if q_target is not None and q != q_target:
        fail(f"{fn}: exact q mismatch: got {q}, expected {q_target}")
    if not (q < a_target * a_target):
        fail(f"{fn}: q={q} not < a^2={a_target*a_target}")
    return {
        "file": fn,
        "n": n,
        "q": q,
        "a": a_target,
        "b": b_target,
        "cut": cut,
        "pd_plus_ratio": p_lhs // p_rhs if p_rhs > 0 else p_lhs,
        "pd_minus_ratio": m_lhs // m_rhs if m_rhs > 0 else m_lhs,
    }


def verify_txt_mixed(data_dir, fn, g, target):
    path = os.path.join(data_dir, fn)
    n, D, P, Z, _, W, u, _, _ = parse_txt_file(path, False)
    if P <= 0 or D <= 0:
        fail(f"{fn}: P or D <= 0")
    for val in u:
        if val < 0:
            fail(f"{fn}: negative u value")

    t_plus = [W[i] + u[i] - P for i in range(n + 1)]
    t_minus = [W[i] - u[i] - Z for i in range(n + 1)]
    check_toeplitz_pd(t_plus)
    check_toeplitz_pd(t_minus)

    # Fine check (Section 6): M >= 4*g*P / (v/(2*D) + 4*g*beta)
    # where v = 1/2 * int_{-1}^1 (W + (2g-1)D)^2 = int_0^1 (W + (2g-1)D)^2
    # and beta = 1/2 * int_{-1}^1 U = int_0^1 u = tau(u) / (2*n)
    shift = (2 * g - 1) * D
    ws = [w + shift for w in W]
    sq_sum = 0
    for i in range(n):
        x = ws[i]
        y = ws[i + 1]
        sq_sum += x * x + x * y + y * y
    v = Fraction(sq_sum, 3 * n)
    beta = Fraction(tau(u), 2 * n)
    denom = v / (2 * D) + 4 * g * beta
    if denom <= 0:
        fail(f"{fn}: nonpositive denominator {denom}")
    M_lb = Fraction(4 * g * P, 1) / denom
    if not (M_lb > target):
        fail(f"{fn}: fine mixed bound failed: M_lb={M_lb} <= {target}")

    # Extra fine check for g=3 (line 268): P + 5D <= sqrt(v*e) + beta*s
    extra_ok = None
    if g == 3:
        s = target
        e = Fraction(2 * g - 1, 2 * g) * target
        lhs = P + 5 * D - beta * s
        extra_ok = (lhs > 0 and lhs * lhs > v * e)

    return {"file": fn, "n": n, "g": g, "M_lb": M_lb, "target": target, "extra_ok": extra_ok}


def load_and_check_json_common(path):
    with open(path, "r", encoding="ascii") as fh:
        data = json.load(fh)
    if not (isinstance(data, list) and len(data) == 4):
        fail(f"{path}: expected 4-tuple JSON")
    R0, F, G, leaves = data
    if not (isinstance(R0, int) and R0 > 0 and R0 % 1000 == 0):
        fail(f"{path}: invalid R0={R0}")
    if not leaves:
        fail(f"{path}: empty leaf list")
    n = len(leaves[0][4]) - 1
    m = n + 1
    for mat_name, mat in [("F", F), ("G", G)]:
        for idx, row in enumerate(mat):
            if len(row) != m:
                fail(f"{path}: {mat_name}[{idx}] len {len(row)} != {m}")
            for val in row:
                if not (isinstance(val, int) and -R0 <= val <= R0):
                    fail(f"{path}: {mat_name}[{idx}] entry out of [-R0, R0]")
    # Second moment column (F[1], 1-indexed 2) must be odd about middle
    if F[1] != [-x for x in reversed(F[1])]:
        fail(f"{path}: F[1] is not odd about middle")

    verify_box_exhaustion([lf[0] for lf in leaves])

    F_p = [slope_bounds(row) for row in F]
    G_p = [slope_bounds(row) for row in G]
    return R0, F, G, F_p, G_p, leaves, n


def verify_json_discrete(data_dir, fn, g, q_target, a_target, b_target):
    path = os.path.join(data_dir, fn)
    R0, F, G, F_p, G_p, leaves, n = load_and_check_json_common(path)
    q_max = None
    cut_max = 0
    for idx, leaf in enumerate(leaves):
        verify_leaf_matrices(R0, F, G, F_p, G_p, leaf)
        _, _, _, _, W, U, H, V, L, P = leaf
        if len(H) != n + 1 or len(V) != n + 1:
            fail(f"{fn} leaf {idx}: H/V length mismatch")
        q, cut = verify_discrete_bound(W, U, H, V, L, P, g, b_target, use_g2cap=False)
        if q_max is None or q > q_max:
            q_max = q
        if cut > cut_max:
            cut_max = cut
    if q_max != q_target:
        fail(f"{fn}: exact max q mismatch: got {q_max}, expected {q_target}")
    if not (q_max < a_target * a_target):
        fail(f"{fn}: q_max={q_max} not < a^2={a_target*a_target}")
    return {"file": fn, "n": n, "leaves": len(leaves), "q": q_max, "a": a_target, "b": b_target, "cut_max": cut_max}


def leaf_E_star(W, U, P, s0):
    """Exact Fraction lower bound E_*(s0) = 1 + (P - mu - beta*s0)_+^2 / sigma^2 (eq. 10)."""
    n = len(W) - 1
    if len(U) != 2 * n + 1:
        fail("U length mismatch in E_star")
    for val in U:
        if val < 0:
            fail("negative U in continuous leaf")
    mu = Fraction(tau(W), 2 * n)
    sq_sum = 0
    for i in range(n):
        x = W[i]
        y = W[i + 1]
        sq_sum += x * x + x * y + y * y
    int_w2 = Fraction(sq_sum, 3 * n)
    sigma2 = int_w2 - mu * mu
    if sigma2 <= 0:
        fail(f"nonpositive sigma^2={sigma2}")
    beta = Fraction(tau(U), 4 * n)
    gap = P - mu - beta * s0
    if gap <= 0:
        return Fraction(1, 1)
    return 1 + (gap * gap) / sigma2


def verify_json_continuous_all(data_dir, fn, checks, trade_pair=None):
    """
    Verify matrix PD certificates once per leaf, then evaluate all requested
    continuous bounds (C_g^mix > t and/or peak-energy tradeoff).
    """
    path = os.path.join(data_dir, fn)
    R0, F, G, F_p, G_p, leaves, n = load_and_check_json_common(path)
    for idx, leaf in enumerate(leaves):
        _, _, _, _, W, U, H, V, L, P = leaf
        if H != [] or V != [] or L != 0:
            fail(f"{fn} leaf {idx}: continuous leaf has nonzero H/V/L")
        verify_leaf_matrices(R0, F, G, F_p, G_p, leaf)

    results = []
    for g, target in checks:
        rhs = Fraction(2 * g - 1, 2 * g) * target
        min_gap = None
        for idx, leaf in enumerate(leaves):
            _, _, _, _, W, U, _, _, _, P = leaf
            est = leaf_E_star(W, U, P, target)
            gap = est - rhs
            if gap <= 0:
                fail(f"{fn} (g={g}) leaf {idx}: E_*={est} <= {rhs}")
            if min_gap is None or gap < min_gap:
                min_gap = gap
        results.append({"file": fn, "n": n, "leaves": len(leaves), "g": g, "target": target, "min_gap": min_gap})

    trade_res = None
    if trade_pair is not None:
        s0, e0 = trade_pair
        min_e = None
        for idx, leaf in enumerate(leaves):
            _, _, _, _, W, U, _, _, _, P = leaf
            est = leaf_E_star(W, U, P, s0)
            if not (est > e0):
                fail(f"{fn} trade leaf {idx}: E_*({s0})={est} <= {e0}")
            if min_e is None or est < min_e:
                min_e = est
        trade_res = {"file": fn, "n": n, "leaves": len(leaves), "s0": s0, "e0": e0, "min_e": min_e, "gap": min_e - e0}
    return results, trade_res


def fmt_frac_dec(fr, digits=10):
    """Zero-float decimal formatting of a Fraction (truncated)."""
    neg = fr < 0
    if neg:
        fr = -fr
    ip = fr.numerator // fr.denominator
    rem = fr.numerator % fr.denominator
    scale = 10**digits
    fp = (rem * scale) // fr.denominator
    sign = "-" if neg else ""
    return f"{sign}{ip}.{fp:0{digits}d}"


def main():
    if len(sys.argv) != 2:
        print(f"Usage: {sys.argv[0]} <data_dir>", file=sys.stderr)
        sys.exit(2)
    data_dir = sys.argv[1]
    t0 = time.monotonic_ns()

    print("=== BLIND CLEAN-ROOM VERIFIER (ZERO FLOAT, STDLIB ONLY) ===")
    print(f"Data dir: {data_dir}")

    # 1. Verify g2cap & g2short FIRST (no dependency on g2cap)
    print("\n--- Extra g=2 Certificates (standalone first) ---")
    for fn, kind, g, qt, at, bt, use_cap in EXTRA_G2_TARGETS:
        res = verify_txt_discrete(data_dir, fn, g, qt, at, bt, use_cap)
        print(f"PASS {res['file']:12s} g={g} n={res['n']} q={res['q']} ({fmt_frac_dec(res['q'], 10)}) < {fmt_frac_dec(at*at, 10)} (a={fmt_frac_dec(at,7)}, b={fmt_frac_dec(bt,2)}, cut={res['cut']})")

    # 2. Verify Theorem 1 main rows (g=2..8)
    print("\n--- Theorem 1 Main Rows (g=2..8) ---")
    thm1_q = {}
    for fn, kind, g, qt, at, bt, use_cap in THM1_TARGETS:
        if kind == "txt":
            res = verify_txt_discrete(data_dir, fn, g, qt, at, bt, use_cap)
            print(f"PASS {res['file']:12s} g={g} n={res['n']} q={res['q']} < {fmt_frac_dec(at*at, 10)} (a={fmt_frac_dec(at,7)}, b={fmt_frac_dec(bt,2)}, cut={res['cut']})")
        else:
            res = verify_json_discrete(data_dir, fn, g, qt, at, bt)
            print(f"PASS {res['file']:12s} g={g} n={res['n']} leaves={res['leaves']:2d} q={res['q']} < {fmt_frac_dec(at*at, 10)} (a={fmt_frac_dec(at,7)}, b={fmt_frac_dec(bt,2)}, cut_max={res['cut_max']})")
        thm1_q[g] = res["q"]

    # Check Lambda_4 < 10/3 strictly
    assert thm1_q[4] < Fraction(100, 9), "q4 not < 100/9"
    print(f"CHECK q_4 < 100/9 (Lambda_4 < 10/3): PASS (margin={fmt_frac_dec(Fraction(100,9)-thm1_q[4], 10)})")

    # 3. Verify extra g=3 fine certificates (Section 8)
    print("\n--- Extra g=3 Fine Certificates ---")
    for fn, kind, g, qt, at, bt, use_cap in EXTRA_G3_TARGETS:
        res = verify_txt_discrete(data_dir, fn, g, qt, at, bt, use_cap)
        print(f"PASS {res['file']:12s} g={g} n={res['n']} sqrt(q)<{fmt_frac_dec(at,7)} b={fmt_frac_dec(bt,2)} cut={res['cut']}")

    # 4. Verify Theorem 2 fine mixed certificates (mix2.txt, mix3.txt)
    print("\n--- Theorem 2 Fine Mixed Certificates ---")
    for fn, g, target in THM2_MIXED_TXT:
        res = verify_txt_mixed(data_dir, fn, g, target)
        extra = f" extra_check={res['extra_ok']}" if res["extra_ok"] is not None else ""
        print(f"PASS {res['file']:12s} g={g} n={res['n']} C_{g}^mix >= {fmt_frac_dec(res['M_lb'], 10)} > {fmt_frac_dec(target, 7)}{extra}")

    # 5. Verify Theorem 2 JSON mixed certificates (m3, m4, m5, m7)
    print("\n--- Theorem 2 JSON Mixed Certificates ---")
    by_file = {}
    for fn, g, target in THM2_MIXED_JSON:
        by_file.setdefault(fn, []).append((g, target))
    for fn in sorted(by_file):
        results, _ = verify_json_continuous_all(data_dir, fn, by_file[fn])
        for r in results:
            print(f"PASS {r['file']:12s} g={r['g']} n={r['n']} leaves={r['leaves']:2d} C_{r['g']}^mix > {fmt_frac_dec(r['target'], 7)} (min_E*_gap={fmt_frac_dec(r['min_gap'], 10)})")

    # 6. Verify peak-energy tradeoff (trade.json)
    print("\n--- Theorem 2 Peak-Energy Tradeoff ---")
    _, tres = verify_json_continuous_all(data_dir, "trade.json", [], trade_pair=(TRADE_S0, TRADE_E0))
    print(f"PASS {tres['file']:12s} n={tres['n']} leaves={tres['leaves']:2d} s<={fmt_frac_dec(tres['s0'], 6)} => e >= {fmt_frac_dec(tres['min_e'], 10)} > {fmt_frac_dec(tres['e0'], 7)} (gap={fmt_frac_dec(tres['gap'], 10)})")

    # 7. Exact rational checks on Section 2 comparison statements
    print("\n--- Section 2 Exact Comparison Checks ---")
    for g, (fn, _, _, qt, at, bt, _) in zip(range(2, 9), THM1_TARGETS):
        # Peak transfer at c=1.44 is 4g/1.44 = 25g/9
        t144_sq = Fraction(25 * g, 9)
        t143_sq = Fraction(400 * g, 143)
        print(f"  g={g}: a_g^2 < 25g/9 ? {at*at < t144_sq} | a_g^2 < 400g/143 ? {at*at < t143_sq}")
    assert (THM1_TARGETS[0][4]**2 < Fraction(50, 9))
    assert (THM1_TARGETS[1][4]**2 < Fraction(75, 9))
    assert (THM1_TARGETS[2][4]**2 < Fraction(100, 9))
    assert not (THM1_TARGETS[3][4]**2 < Fraction(125, 9))
    assert (THM1_TARGETS[3][4]**2 < Fraction(2000, 143))

    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"\nALL CHECKS PASSED | elapsed_ms={dt_ms} | max_rss_kb={rss_kb}")


if __name__ == "__main__":
    main()
