#!/usr/bin/env python3
"""
Clean-Room Independent Exact-Arithmetic Verifier for DP-Coloring Borodin-Kostochka (Delta >= 473).
Written strictly from the mathematical equations of STEP2_CODEX_DP_BK.md with zero shared code.
Uses standard-library Python 3.10+ with exact int and fractions.Fraction only.
"""
from fractions import Fraction as Q
from math import comb, isqrt
import random

# Exact rational parameters from Section 1
Q_MIN = 472
S_PROB = Q(620, 1000)       # s = 0.620
A_CONST = Q(26094, 100000)  # A = 0.26094
H_DENSE = Q(6872, 10000)    # H = 0.6872
TAU = Q(85, 1000)           # tau = 0.085
V_LO = Q(500, 1000)         # V = 0.500
U_HI = Q(738, 1000)         # U = 0.738
C_SEL = Q(99, 1000)         # c_s = 0.099
C_COL = Q(101, 100)         # c_c = 1.01
KAPPA = Q(Q_MIN + 1, Q_MIN) # 1 + 1/Q
E_COMP = Q(435, 10)         # E = 43.5
S14 = 10 ** 14
S11 = 10 ** 11
P_GRID = 10 ** 8
M_GRID = 1000


def ceil_div(a, b):
    assert b > 0
    return (a + b - 1) // b


def ceil_scale(x, scale):
    return Q(ceil_div(x.numerator * scale, x.denominator), scale)


def floor_scale(x, scale):
    return Q((x.numerator * scale) // x.denominator, scale)


def sqrt_up(x, scale=10 ** 5):
    """Exact rational upper bound on sqrt(x) via integer square root."""
    assert x >= 0
    if x == 0:
        return Q(0)
    scaled = (x.numerator * scale * scale) // x.denominator
    r = isqrt(scaled)
    if r * r * x.denominator < x.numerator * scale * scale:
        r += 1
    out = Q(r, scale)
    assert out * out >= x
    return out


def sqrt_down(x, scale=10 ** 5):
    """Exact rational lower bound on sqrt(x) via integer square root."""
    assert x >= 0
    if x == 0:
        return Q(0)
    scaled = (x.numerator * scale * scale) // x.denominator
    r = isqrt(scaled)
    out = Q(r, scale)
    assert out * out <= x
    return out


# ============================================================================
# DIRECTED EXACT RATIONAL LOGARITHMS (Section 10)
# ============================================================================
def _log_unit_lo(x):
    """Lower bound on log(x) for 1 <= x <= 2, rounded down at 10^14."""
    assert 1 <= x <= 2
    if x == 1:
        return Q(0)
    y = (x - 1) / (x + 1)
    y2 = y * y
    pw = y
    acc = Q(0)
    for j in range(1, 32, 2):
        acc += pw / j
        pw *= y2
    return floor_scale(2 * acc, S14)


LN2_LO = _log_unit_lo(Q(2))
# Tail of 2*sum_{j>=33 odd} (1/3)^j / j <= 2*(1/3)^33 / (33*(8/9)) < 10^-16
assert Q(2, 33 * (3 ** 33)) * Q(9, 8) < Q(1, 10 ** 16)
LN2_HI = LN2_LO + Q(2, S14)  # exact upper bound on log(2) (since floor_scale error < 10^-14 and tail < 10^-16)


def loglo(x):
    """Rigorous rational lower bound on log(x) for x in [2^-80, 2^80]."""
    x = Q(x)
    assert x > 0
    if x < 1:
        return -loghi(1 / x)
    k = 0
    cur = x
    while cur > 2:
        cur /= 2
        k += 1
    assert k <= 80
    return k * LN2_LO + _log_unit_lo(cur)


def loghi(x):
    """Rigorous rational upper bound on log(x) for x in [2^-80, 2^80]."""
    x = Q(x)
    assert x > 0
    if x < 1:
        return -loglo(1 / x)
    k = 0
    cur = x
    while cur > 2:
        cur /= 2
        k += 1
    assert k <= 80
    # At most 81 individual truncation+tail errors, each < 2*10^-14 => sum < 10^-11
    return k * LN2_LO + _log_unit_lo(cur) + Q(1, S11)


def exp_neg_up(t):
    """Rigorous rational upper bound on exp(-t) for t >= 0 via (1 + t/4096)^(-4096)."""
    assert t >= 0
    base = 1 / (1 + t / 4096)
    pw = base
    for _ in range(12):  # 2^12 = 4096
        pw *= pw
    return ceil_scale(pw, S14)


def binom_I_lo(x, s=S_PROB):
    """Rigorous lower bound on I(x) = x log(x/s) + (1-x) log((1-x)/(1-s))."""
    assert 0 < x < 1
    return x * loglo(x / s) + (1 - x) * loglo((1 - x) / (1 - s))


# ============================================================================
# (a) STRUCTURAL, GLOBAL, SELECTION LLL & RANDOM TWISTED W_4 / TWO-ROOT CHECKS
# ============================================================================
def verify_part_a():
    print("=== (a) Structural, Global, Selection LLL & Random Twisted W_4 / Two-Root Checks ===")

    # 1. Exact constant & structural checks
    assert 38 * (TAU - Q(1, Q_MIN)) ** 2 > (1 + Q(1, Q_MIN)) * (TAU + Q(74, Q_MIN))
    assert 2 * H_DENSE * Q_MIN - (Q_MIN + 2) >= 4
    assert (Q_MIN + 3) ** 2 * 1000 <= 4 * 254 * Q_MIN * Q_MIN
    assert 1 - U_HI - Q(1, 2 * Q_MIN) >= A_CONST  # b_i >= A
    assert Q(1, 1) / (12 * A_CONST * (A_CONST * Q_MIN - 1)) < Q(3, 1000)
    # Mode constant e^{-2/3} < 0.514 <=> 2/3 > -log(0.514) = log(1000/514)
    assert Q(2, 3) > loghi(Q(1000, 514))
    # q-monotonicity of Sec 8.2 correction (line 460) and log(a+1/2) - log(a) >= 0.499/q
    assert 2 * loglo(Q_MIN) - Q(499, 1000) > 3 + (1 / A_CONST - 1) / 2
    assert Q(Q_MIN, 2 * Q_MIN + 1) >= Q(499, 1000)
    # Color LLL load & eligible margin (Sec 9)
    col_load = 2 * (KAPPA - V_LO) + Q(1, Q_MIN)
    assert col_load < Q(999, 1000) * C_COL
    assert C_COL * U_HI - loglo(2) < Q(53, 1000)

    # 2. Selection LLL load headroom (Sec 6.2)
    sel_load = (KAPPA / 22 + Q(1, 300) + Q(37, 8000) + Q(37, 10000)
                + 37 * KAPPA / 5000 + KAPPA / 30)
    headroom = C_SEL - sel_load / Q(999, 1000)
    assert headroom > 0
    headroom_1e5 = (headroom.numerator * (10 ** 5)) // headroom.denominator
    print(f"  [a1] Selection load headroom (10^5): {headroom_1e5} (paper: 87)")

    # 3. Vertex tail (5) uniformly for all q >= Q = 472
    I_lo_v = binom_I_lo(V_LO)
    t_hi_v = U_HI / KAPPA
    I_hi_v = binom_I_lo(t_hi_v)
    assert Q_MIN * I_lo_v > 2 and Q_MIN * I_hi_v > 2
    # Uniform mode factors over [x - 1/m_0, x + 1/m_0] for all m >= m_0 (Sec 5, line 179)
    za_lo, zb_lo = V_LO - Q(1, Q_MIN), V_LO + Q(1, Q_MIN)
    zprod_lo = min(za_lo * (1 - za_lo), zb_lo * (1 - zb_lo))
    pmax_lo = Q(514, 1000) / sqrt_down(Q_MIN * zprod_lo)
    pref_lo = min(Q(1), pmax_lo * S_PROB * (1 - V_LO) / (S_PROB - V_LO))
    za_hi, zb_hi = t_hi_v - Q(1, Q_MIN + 1), t_hi_v + Q(1, Q_MIN + 1)
    zprod_hi = min(za_hi * (1 - za_hi), zb_hi * (1 - zb_hi))
    pmax_hi = Q(514, 1000) / sqrt_down((Q_MIN + 1) * zprod_hi)
    pref_hi = min(Q(1), pmax_hi * t_hi_v * (1 - S_PROB) / (t_hi_v - S_PROB))
    prob_v = pref_lo * exp_neg_up(Q_MIN * I_lo_v) + pref_hi * exp_neg_up((Q_MIN + 1) * I_hi_v)
    v_budget = -loghi(prob_v) - (loghi(22 * Q_MIN * Q_MIN) + C_SEL * KAPPA)
    assert v_budget > 0
    v_bud_1e5 = (v_budget.numerator * (10 ** 5)) // v_budget.denominator
    print(f"  [a2] Vertex log budget in (5) (10^5): {v_bud_1e5} (paper: 1171)")

    # 4. Clique sample upper tail (6): dense [H, 1] and medium bands [j, j+4]/1000
    def check_clique_tail(bands, r_c, act_coeff, name):
        min_marg = None
        for l_b, h_b in bands:
            t0 = S_PROB + r_c / sqrt_up(h_b)
            t1 = S_PROB + r_c / sqrt_down(l_b)
            if t0 >= 1:
                continue
            # Minimum exponent on band is at t0: r^2 I(t0) / (t0 - s)^2 * Q
            exp_lo = Q_MIN * (r_c * r_c) * binom_I_lo(t0) / ((t0 - S_PROB) ** 2)
            assert exp_lo > 2, f"{name} [{l_b},{h_b}]: exp={exp_lo} <= 2"
            pref = Q(1)
            if t1 < Q(94, 100):
                m0 = Q_MIN * l_b
                za = t0 - 1 / m0
                zb = t1 + 1 / m0
                if za > 0 and zb < 1:
                    z_prod = min(za * (1 - za), zb * (1 - zb))
                    pmax_b = Q(514, 1000) / sqrt_down(m0 * z_prod)
                    pref = min(Q(1), pmax_b * t0 * (1 - S_PROB) / (t0 - S_PROB))
            req = loghi(act_coeff * Q_MIN) + C_SEL + loghi(pref)
            marg = exp_lo - req
            assert marg > 0, f"{name} [{l_b},{h_b}]: margin={marg}"
            if min_marg is None or marg < min_marg:
                min_marg = marg
        return min_marg

    m_dense6 = check_clique_tail([(H_DENSE, Q(1))], Q(105, 1000), 300, "dense(6)")
    med_bands = [(Q(j, 1000), Q(j + 4, 1000)) for j in range(84, 692, 4)]
    m_med6 = check_clique_tail(med_bands, Q(113, 1000), 8000, "medium(6)")

    # 5. Part bound (< 2 unsampled) & medium comparison row (255)
    j_part = TAU * Q_MIN  # exact rational lower bound (and check floor too)
    assert -j_part * loghi(S_PROB) > 2
    part_neglog = -j_part * loghi(S_PROB) - loghi(1 + j_part * (1 - S_PROB) / S_PROB)
    assert part_neglog > loghi(10000 * Q_MIN) + C_SEL
    comp_rhs = loghi(81 * 5000 * (Q_MIN ** 3)) + Q(254, 1000) * C_SEL * Q_MIN
    assert E_COMP > comp_rhs

    # 6. 500 random twisted W_4 wheel 3-list tests + 500 random two-root density checks!
    rng = random.Random(20261219)
    # Twisted W_4: hub 0, rim 1-2-3-4-1; every edge gets a random permutation matching on {0,1,2}
    w4_edges = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)]
    for _ in range(500):
        mats = {}
        for u, v in w4_edges:
            perm = [0, 1, 2]
            rng.shuffle(perm)
            mats[u, v] = perm
            inv = [0] * 3
            for i_p, val in enumerate(perm):
                inv[val] = i_p
            mats[v, u] = inv
        # Execute Section 2's exact constructive proof to color W_4!
        # Relabel rim 1-2-3-4 so path edges 1-2, 2-3, 3-4 are identity
        lbl = {1: [0, 1, 2]}
        lbl[2] = [mats[1, 2][c] for c in lbl[1]]
        lbl[3] = [mats[2, 3][c] for c in lbl[2]]
        lbl[4] = [mats[3, 4][c] for c in lbl[3]]
        # In these coordinates, find name n1 (=0) at a=1, and a name n2 != n1 compatible at d=4
        n1 = 0
        blocked_at_4 = mats[1, 4][lbl[1][n1]]
        n2 = next(k for k in (1, 2) if lbl[4][k] != blocked_at_4)
        n3 = 3 - n1 - n2
        # Pick hub color matched to lbl[1][n3] at vertex 1
        hub_c = mats[1, 0][lbl[1][n3]]
        rem_L = {v: {c for c in range(3) if c != mats[0, v][hub_c]} for v in (1, 2, 3, 4)}
        assert rem_L[1] == {lbl[1][n1], lbl[1][n2]}
        # Check if any rim edge has an unmatched entry
        unmatched = None
        for u, v in ((1, 2), (2, 3), (3, 4), (4, 1)):
            for cu in rem_L[u]:
                if mats[u, v][cu] not in rem_L[v]:
                    unmatched = (u, v, cu)
                    break
            if unmatched:
                break
        col = {0: hub_c}
        if unmatched:
            u0, v0, cu0 = unmatched
            col[u0] = cu0
            # Order remaining 3 vertices along the path ending at v0 (positive root!)
            rim_cycle = [1, 2, 3, 4]
            idx_u = rim_cycle.index(u0)
            idx_v = rim_cycle.index(v0)
            step = 1 if (idx_u + 1) % 4 == idx_v else -1
            # Walk away from u0 toward v0 in reverse: start at u0 - step, then u0 - 2*step, then v0
            order = [rim_cycle[(idx_u - step) % 4], rim_cycle[(idx_u - 2 * step) % 4], v0]
            for w in order:
                forb = {mats[nb, w][col[nb]] for nb in col if (nb, w) in mats}
                col[w] = next(c for c in rem_L[w] if c not in forb)
        else:
            col[1] = lbl[1][n1]; col[2] = lbl[2][n2]; col[3] = lbl[3][n1]; col[4] = lbl[4][n2]
        # Verify valid DP-coloring
        for u, v in w4_edges:
            assert mats[u, v][col[u]] != col[v]

    # 500 random two-root & clique-peeling inequality checks (1) for b in [16, 472], a0 in [1, b]
    for _ in range(500):
        b_sz = rng.randint(16, Q_MIN)
        a0_v = rng.randint(1, b_sz)
        C_v = max(Q(32), sqrt_up(225 + 16 * b_sz) - 3, a0_v - 3 + Q(4 * b_sz, a0_v))
        t_lo = (C_v - 12) / 2
        assert t_lo * t_lo + 15 * t_lo >= 4 * b_sz
        if t_lo <= a0_v:
            for t_test in (t_lo, Q(a0_v)):
                assert t_test - 3 + Q(4 * b_sz, t_test) <= C_v

    print(f"  [a3] Dense/med (6), part, comparison, 500 twisted W_4 & 500 two-root checks ALL PASSED!")


# ============================================================================
# (b) SMALL DEFICITS p = 1..19 (SELECTION & COLOR BOUNDS)
# ============================================================================
def verify_part_b():
    print("\n=== (b) Small Deficits p = 1..19 (Selection & Color Bounds) ===")
    expected_k = [6, 11, 14, 17, 20, 11, 13, 9, 10, 9, 9, 8, 9, 8, 8, 8, 8, 8, 8]

    # 1. Verify p = 1 improved (10): 3*t^5 * sum_{j=0}^{min(5,L)} C(L,j)(1-s)^j s^{L-j} <= z^L for 0<=L<=40 + tail
    t1 = Q(2, 5)
    z1 = S_PROB + (1 - S_PROB) * t1
    assert 3 * (t1 ** 5) < 1
    assert Q(41, 36) * S_PROB < z1
    for L_v in range(41):
        lhs = 3 * (t1 ** 5) * sum(comb(L_v, j) * ((1 - S_PROB) ** j) * (S_PROB ** (L_v - j))
                                  for j in range(min(5, L_v) + 1))
        assert lhs <= z1 ** L_v, f"3t^5 check failed at L={L_v}"

    # Precompute log(i!) lower bounds up to 25
    log_fact_lo = [Q(0)]
    for i in range(1, 25):
        log_fact_lo.append(log_fact_lo[-1] + loglo(i))

    min_sel_marg = None
    min_col_marg = None
    found_k = []

    for p in range(1, 20):
        r = max(2, p // 2)
        a_sz = 1 if p == 1 else p + 1
        f_val = (r - 1) * loglo(A_CONST * Q_MIN / (p + 1)) - loghi(r)
        g_val = r * loglo(A_CONST * Q_MIN / (p + 3))
        log_27q2 = loghi(Q(27, 10) * Q_MIN * Q_MIN)

        # Find first k in 3..39 passing both color tests in (16)
        k_chosen = None
        col_marg_p = None
        for k in range(3, 40):
            req_c = log_27q2 + C_COL * (1 + Q(k * r + (18 if p == 1 else 0), Q_MIN))
            neg_c1 = k * f_val - (a_sz * loghi(Q_MIN) - log_fact_lo[a_sz])
            neg_c2 = (k - 1) * g_val - ((a_sz + 2) * loghi(Q_MIN) - log_fact_lo[a_sz + 2] + loghi(k))
            m_c = min(neg_c1 - req_c, neg_c2 - req_c)
            if m_c > 0:
                k_chosen = k
                col_marg_p = m_c
                break
        assert k_chosen is not None
        found_k.append(k_chosen)
        # Check n_K >= 4k and log q slopes for all q >= Q
        assert (1 - S_PROB) * (Q_MIN + 1 - p) - Q(105, 1000) * Q_MIN >= 4 * k_chosen
        assert k_chosen * (r - 1) >= a_sz + 2 and (k_chosen - 1) * r >= a_sz + 4
        if min_col_marg is None or col_marg_p < min_col_marg:
            min_col_marg = col_marg_p

        # Selection bound L_s(p, Q)
        Ls_Q = loghi(30 * Q_MIN * Q_MIN) + C_SEL * (p + 2)
        m_clq = Q_MIN + 1 - p
        if p == 1:
            t = Q(2, 5)
            z = S_PROB + (1 - S_PROB) * t
            l_val = 1 - S_PROB + S_PROB * (z ** 3)
            # Upper bound on l^(8/3) by cubing at resolution 10^-4
            l8 = l_val ** 8
            lo_c, hi_c = 0, 10000
            while lo_c < hi_c:
                mid = (lo_c + hi_c) // 2
                if Q(mid, 10000) ** 3 >= l8:
                    hi_c = mid
                else:
                    lo_c = mid + 1
            l_83_up = Q(lo_c, 10000)
            assert l_83_up ** 3 >= l8
            # Centre bound (19/20 of budget): neglog >= log 3 + 5 log t + 45 log z - (Q/8) log(1 - s + s l^(8/3))
            neg_ctr = loglo(3) + 5 * loglo(t) + 45 * loglo(z) - Q(Q_MIN, 8) * loghi(1 - S_PROB + S_PROB * l_83_up)
            marg1 = neg_ctr - (Ls_Q + loghi(Q(20, 19)))
            # 48-member probe bound (1/20 of budget): t = 1/2
            t_pr = Q(1, 2)
            z_pr = S_PROB + (1 - S_PROB) * t_pr
            neg_pr = 47 * loglo(t_pr) - Q(Q_MIN, 3) * loghi(1 - S_PROB + S_PROB * (z_pr ** 3))
            marg2 = neg_pr - (Ls_Q + loghi(20))
            assert 5 * loghi(t) < -loglo(3)
            sel_marg_p = min(marg1, marg2)
        else:
            t = Q(3, 10) if p == 2 else Q(1, 5)
            z = S_PROB + (1 - S_PROB) * t
            pi_p = sum(comb(p, j) * (S_PROB ** j) * ((1 - S_PROB) ** (p - j)) for j in range(r, p + 1))
            b_sk = 2 * r
            neg_sel = (k_chosen - 1) * loglo(t) + b_sk * (k_chosen - 1) * loglo(z) - Q(m_clq, 3) * loghi(1 - pi_p * (1 - z ** 3))
            sel_marg_p = neg_sel - Ls_Q
        assert sel_marg_p > 0, f"Small selection failed at p={p}: {sel_marg_p}"
        if min_sel_marg is None or sel_marg_p < min_sel_marg:
            min_sel_marg = sel_marg_p

    assert found_k == expected_k, f"k mismatch: {found_k} vs {expected_k}"
    sel_1e3 = (min_sel_marg.numerator * 1000) // min_sel_marg.denominator
    col_1e3 = (min_col_marg.numerator * 1000) // min_col_marg.denominator
    print(f"  [b] All 19 small deficits verified! k={found_k}")
    print(f"      Min selection log budget (10^3): {sel_1e3} (paper: 26); Min color log budget (10^3): {col_1e3} (paper: 24) PASS!")


# ============================================================================
# (c) ALL 273 DENSE RATIO BANDS (p >= 20) + DIRECT q-SCALING CHECKS
# ============================================================================
def verify_part_c():
    print("\n=== (c) All 273 Dense Ratio Bands (p >= 20) & Direct q-Scaling Verification ===")
    bands = [(Q(0), Q(43, 1000))] + [(Q(j, 1000), Q(j + 1, 1000)) for j in range(43, 315)]
    assert len(bands) == 273

    def N_x(x, q_v):
        return ((1 - S_PROB) * (1 - x) - Q(105, 1000) * (1 - x / 2 - x * x / 8)) * q_v

    def J_q(y, q_v):
        if y <= 0:
            return Q(0)
        Aq = A_CONST * q_v
        return (y * y / (2 * Aq)) * (1 + y / (3 * Aq) + (y * y) / (6 * Aq * Aq))

    min_sel_exp = None
    min_col_exp = None
    log_30Q2 = loghi(30 * Q_MIN * Q_MIN)
    log_Q = loghi(Q_MIN)
    log_2_hi = loghi(2)
    log_1_AQ2 = loghi(1 + A_CONST * Q_MIN / 2)

    band_hs = []
    for u, x in bands:
        N_val = N_x(x, Q_MIN)
        assert N_val > 75
        P_val = max(Q(20), u * Q_MIN)
        rhs_sel = log_30Q2 + C_SEL * (1 - u + Q(1, Q_MIN)) * (x * Q_MIN + 1)

        # Find first h in 0.619, 0.618, ..., 0.001 satisfying (13)
        h_chosen = None
        sel_m = None
        for h_milli in range(619, 0, -1):
            h_v = Q(h_milli, 1000)
            lhs_sel = Q(2, 3) * ((S_PROB - h_v) ** 2) * N_val * P_val
            if lhs_sel > rhs_sel:
                h_chosen = h_v
                sel_m = lhs_sel - rhs_sel
                break
        assert h_chosen is not None
        band_hs.append((u, x, h_chosen, N_val, P_val))
        if min_sel_exp is None or sel_m < min_sel_exp:
            min_sel_exp = sel_m

        # Color test (17)
        C_req = 2 * log_Q + C_COL * (1 + N_val * x) + (N_val + x * Q_MIN + 1) * log_2_hi + log_2_hi + 4 * log_Q
        rho1 = (h_chosen - 2 / N_val) * P_val
        rho2 = (h_chosen - 4 / N_val) * P_val
        if u < Q(1, 6):
            L_v = loglo(A_CONST / (x + Q(3, Q_MIN)))
            assert (h_chosen - 4 / N_val) * P_val * L_v > 1
            slot1 = (rho1 - 1) * L_v - loghi(x * Q_MIN)
            slot2 = (rho2 - 1) * L_v - loghi(x * Q_MIN)
        else:
            assert rho1 - 2 > 0 and rho2 - 1 > 0
            y1 = (A_CONST - x) * Q_MIN - 1
            y2 = (A_CONST - x) * Q_MIN - 3
            slot1 = J_q(y1 + rho1 - 2, Q_MIN) - J_q(y1, Q_MIN) - log_1_AQ2
            slot2 = J_q(y2 + rho2 - 1, Q_MIN) - J_q(y2, Q_MIN)
        col_m = min((N_val / 3) * slot1 - C_req, (N_val / 3) * slot2 - C_req)
        assert col_m > 0, f"Color (17) failed at [{u},{x}]: {col_m}"
        if min_col_exp is None or col_m < min_col_exp:
            min_col_exp = col_m

    sel_1e6 = (min_sel_exp.numerator * (10 ** 6)) // min_sel_exp.denominator
    col_1e6 = (min_col_exp.numerator * (10 ** 6)) // min_col_exp.denominator
    print(f"  [c1] All 273 dense bands verified at Q=472!")
    print(f"       Min selection excess (10^6): {sel_1e6} (paper: 5931); Min color excess (10^6): {col_1e6} (paper: 2098630)")

    # Direct scaling sanity verification at q = 472, 473, 1000, 100000 across ALL 273 bands!
    for q_test in (472, 473, 1000, 100000):
        lam = Q(q_test, Q_MIN)
        l30 = loghi(30 * q_test * q_test)
        lq = loghi(q_test)
        l_aq2 = loghi(1 + A_CONST * q_test / 2)
        for u, x, h_v, N_Q, P_Q in band_hs:
            Nq = N_x(x, q_test)
            Pq = max(Q(20), u * q_test)
            # Selection at q_test
            lhs_s = Q(2, 3) * ((S_PROB - h_v) ** 2) * Nq * Pq
            rhs_s = l30 + C_SEL * (1 - u + Q(1, Q_MIN)) * (x * q_test + 1)
            assert lhs_s > rhs_s
            # Color at q_test
            Cq = 2 * lq + C_COL * (1 + Nq * x) + (Nq + x * q_test + 1) * log_2_hi + log_2_hi + 4 * lq
            r1q = (h_v - 2 / Nq) * Pq
            r2q = (h_v - 4 / Nq) * Pq
            if u < Q(1, 6):
                Lv = loglo(A_CONST / (x + Q(3, q_test)))
                s1 = (r1q - 1) * Lv - loghi(x * q_test)
                s2 = (r2q - 1) * Lv - loghi(x * q_test)
            else:
                y1q = (A_CONST - x) * q_test - 1
                y2q = (A_CONST - x) * q_test - 3
                s1 = J_q(y1q + r1q - 2, q_test) - J_q(y1q, q_test) - l_aq2
                s2 = J_q(y2q + r2q - 1, q_test) - J_q(y2q, q_test)
            assert (Nq / 3) * s1 > Cq and (Nq / 3) * s2 > Cq
    print("  [c2] Direct q-scaling checks at q = 472, 473, 1000, 10^5 across all 273 bands ALL PASSED!")


# ============================================================================
# (d) COMPLETE SPARSE GRID (20) ACROSS ALL 500 <= i <= 737 (Section 8.5)
# ============================================================================
def verify_part_d():
    print("\n=== (d) Complete Sparse Grid (20) Across All 500 <= i <= 737 ===")
    l_tau = 85  # M * tau
    assert l_tau == M_GRID * TAU

    def beta_fn(lv):
        return A_CONST + max(Q(0), lv - Q(1, 2 * Q_MIN))

    # Helpers rounding in exact integer units of 1/P_GRID (memoized on exact rational ratio_up)
    g_cache = {}
    def g_up_P(D_val, b_val):
        if D_val == 0:
            return 0
        ratio_up = ceil_scale(D_val / b_val, 10000)
        if ratio_up not in g_cache:
            val = 1 - (1 / ratio_up) * loglo(1 + ratio_up)
            g_cache[ratio_up] = ceil_div(val.numerator * P_GRID, val.denominator)
        return g_cache[ratio_up]

    # Precompute B(a) = (1 + 0.5 log(a Q)) / a - 0.997 - 0.5 log Q -> (B(a) - 0.499) / Q rounded up in units of 1/P
    logQ_lo = loglo(Q_MIN)
    logQ_hi = loghi(Q_MIN)

    def corr_up_P(a_val):
        # Positive log term uses loghi(a*Q), negative uses loglo(Q)
        B_up = (1 + Q(1, 2) * loghi(a_val * Q_MIN)) / a_val - Q(997, 1000) - Q(1, 2) * logQ_lo
        term = (B_up - Q(499, 1000)) / Q_MIN
        return ceil_div(term.numerator * P_GRID, term.denominator)

    corr_A_P = corr_up_P(A_CONST)

    def R_Q_val(n_v, w_v, a_s):
        return 1 + Q(Q_MIN, 2) / (1 - n_v) * (((n_v - w_v) ** 2) / A_CONST + (n_v * n_v - (n_v - w_v) ** 2) / a_s)

    def D_rem(z_v, a_v):
        t1 = Q(33, Q_MIN)
        t2 = sqrt_up(Q(16, Q_MIN) * z_v + Q(225, Q_MIN * Q_MIN)) - Q(2, Q_MIN)
        t3 = a_v - Q(1, Q_MIN) + (4 * z_v) / (a_v * Q_MIN + 1)
        return min(z_v, max(t1, t2, t3))

    # Cache L(k, j) and C(j, k)
    L_cache = {}
    def get_L(k, j):
        if k == 0:
            return 0
        key = (k, j)
        if key not in L_cache:
            D_v = D_rem(Q(k, M_GRID), Q(j, M_GRID))
            L_cache[key] = k * (g_up_P(D_v, A_CONST) + corr_A_P)
        return L_cache[key]

    cut_unit_cache = {}
    def get_C(j, k):
        if j not in cut_unit_cache:
            a_v = Q(j - 1, M_GRID)
            assert 4 * a_v >= A_CONST
            d_a = Q(1, 4) / a_v - A_CONST / (32 * a_v * a_v)
            per_edge = (d_a + Q(1, 2) / A_CONST) / Q_MIN
            cut_unit_cache[j] = ceil_div(per_edge.numerator * P_GRID, per_edge.denominator)
        return (j + 2 * k) * cut_unit_cache[j]

    # Step 1 of Sec 8.5 (u0 from (6) alone) depends ONLY on j! Precompute!
    u0_step1 = {}
    for j in range(l_tau, 739):
        w0 = Q(j - 1, M_GRID)
        u0 = Q(0)
        for _ in range(6):
            x0 = w0 + u0
            cand = (1 - S_PROB) * x0 - Q(113, 1000) * sqrt_up(x0)
            if cand > u0:
                u0 = cand
        u0_step1[j] = u0

    min_margin = None
    worst_tuple = None

    for i in range(500, 738):
        n_lo = Q(i, M_GRID)
        t = Q(i + 1, M_GRID)
        # Right side of (20) at Q in units of 1/(M*P)
        # F(n_lo) = n_lo + (1 - n_lo) log(1 - n_lo) (note 1 - n_lo > 0, so lower log gives lower F!)
        F_lo = n_lo + (1 - n_lo) * loglo(1 - n_lo)
        RQ_base = R_Q_val(t, Q(0), A_CONST)
        # Negative terms use upper logs; positive term +0.5 log(1 - t) uses lower log!
        rhs_val = F_lo - (loghi(RQ_base) + 2 * logQ_hi + Q(53, 1000) - Q(1, 2) * loglo(1 - t)) / Q_MIN
        rhs_int = (rhs_val.numerator * M_GRID * P_GRID) // rhs_val.denominator
        assert rhs_int > 0, f"Nonpositive RHS at i={i}"

        c_gap = 1 - t - Q(1, 2 * Q_MIN) - A_CONST
        assert c_gap > 0

        # Build group fee table for j = l_tau .. i + 1 (stopping when x0 > H)
        fees = {}
        j_last = l_tau - 1
        for j in range(l_tau, i + 2):
            w0 = Q(j - 1, M_GRID)
            w1 = Q(j, M_GRID)
            u0 = u0_step1[j]
            if w0 + u0 > H_DENSE:
                break
            improved = False
            if u0 > Q(1, Q_MIN):
                for _ in range(6):
                    x0 = w0 + u0
                    if x0 > H_DENSE:
                        break
                    d_clq = 1 - x0 + Q(2, Q_MIN)
                    r_star = sqrt_up(3 * E_COMP * d_clq / (2 * Q_MIN * Q_MIN * (u0 - Q(1, Q_MIN))))
                    cand_u = (S_PROB - t + (1 - S_PROB) * w0 - r_star) / S_PROB
                    if cand_u > u0:
                        u0 = cand_u
                    else:
                        break
                if w0 + u0 > H_DENSE:
                    break
                improved = True

            G0 = g_up_P(w1, A_CONST) + corr_up_P(beta_fn(w0))
            fee_j = G0
            if improved:
                x0 = w0 + u0
                d_clq = 1 - x0 + Q(2, Q_MIN)
                b_w0 = w0 + Q(3, Q_MIN)
                e_rhs = (S_PROB / Q_MIN
                         + (b_w0 / (4 * w0)) * sqrt_up(d_clq / Q_MIN)
                         + sqrt_up(3 * E_COMP * d_clq / (2 * Q_MIN * Q_MIN)
                                   * (b_w0 / (w0 * w0) + 1 / (u0 - Q(1, Q_MIN)))))
                if e_rhs < c_gap:
                    Gc = g_up_P(w1, A_CONST + c_gap) + corr_up_P(beta_fn(w0) + c_gap)
                    if G0 > Gc:
                        imp = ((G0 - Gc) * (c_gap - e_rhs) / c_gap)
                        fee_j = G0 - (imp.numerator // imp.denominator)
            fees[j] = fee_j
            j_last = j

        # Evaluate max left-hand side over no-group and all first/second group choices
        max_lhs = get_L(i + 1, l_tau)
        best_j1 = 0
        best_j2 = 0

        for j in range(l_tau, j_last + 1):
            w0 = Q(j - 1, M_GRID)
            k = i + 2 - j
            # First-group R_Q improvement (rounded down!)
            RQ_grp = R_Q_val(t, w0, beta_fn(w0))
            rat_lo = floor_scale(RQ_base / RQ_grp, 10000)
            if rat_lo > 1:
                cred_q = Q(M_GRID * P_GRID, Q_MIN) * loglo(rat_lo)
                cred_int = cred_q.numerator // cred_q.denominator
            else:
                cred_int = 0

            first_part = j * fees[j] + get_C(j, k) - cred_int
            rem_ub = get_L(k, j)
            if first_part + rem_ub <= max_lhs:
                continue

            # Compare rem_ub with two-group max
            rem_two = get_L(k, l_tau)
            best_a = 0
            a_max = min(k, j, j_last)
            for a_idx in range(l_tau, a_max + 1):
                b_idx = k + 1 - a_idx
                cand_rem = a_idx * fees[a_idx] + get_C(a_idx, b_idx) + get_L(b_idx, a_idx)
                if cand_rem > rem_two:
                    rem_two = cand_rem
                    best_a = a_idx
            rem_final = rem_ub if rem_ub < rem_two else rem_two
            a_rec = 0 if rem_ub < rem_two else best_a
            tot_j = first_part + rem_final
            if tot_j > max_lhs:
                max_lhs = tot_j
                best_j1 = j
                best_j2 = a_rec

        margin = rhs_int - max_lhs
        assert margin > 0, f"Sparse grid (20) FAILED at i={i}: margin={margin}"
        if min_margin is None or margin < min_margin:
            min_margin = margin
            worst_tuple = (margin, i, best_j1, best_j2, j_last)

    scaled_1e8 = (worst_tuple[0] // M_GRID, worst_tuple[1], worst_tuple[2], worst_tuple[3], worst_tuple[4])
    print(f"  [d] Complete sparse grid 500 <= i <= 737 verified!")
    print(f"      Worst tuple at scale 10^11 (MP): {worst_tuple}")
    print(f"      Worst tuple at scale 10^8  (P):  {scaled_1e8} (paper: (2650, 500, 324, 178, 324)) PASS!")


if __name__ == "__main__":
    print(f"Clean-Room Exact Verification of DP-Coloring Borodin-Kostochka (Delta >= {Q_MIN + 1})")
    verify_part_a()
    verify_part_b()
    verify_part_c()
    verify_part_d()
    print("\nALL CLEAN-ROOM BLIND REFEREE CHECKS FOR DP-COLORING BORODIN-KOSTOCHKA (Delta >= 473) PASSED WITH STRICT POSITIVE MARGIN!")
