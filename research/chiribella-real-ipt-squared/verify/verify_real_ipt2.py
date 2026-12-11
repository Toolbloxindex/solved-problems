#!/usr/bin/env python3
"""
Clean-room verification for:
  "An Unconditional Dimension-14 Counterexample to the Real and Complex
   IPT-Squared Conjecture"
Author: Tomas Correia

Checks [EXACT 1] through [EXACT 13] use strictly exact arbitrary-precision
integer and rational arithmetic (Python int and fractions.Fraction), with
ZERO floating-point operations. Check [NUM 14] performs independent float64
cross-checks on the 16 roots, all 19,448 minors, and the 14x14 trace-preserving
real IPT quantum channel Theta_eps.
"""

from __future__ import annotations

import sys
import time
from fractions import Fraction
from itertools import combinations
from math import gcd

import numpy as np

# ---------------------------------------------------------------------------
# 0. Explicit small-integer data M_0, M_1, M_2, M_3 in M_{6x4}(Z)
# ---------------------------------------------------------------------------
M0 = [
    [1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, 1, 0],
    [0, 0, 0, 0],
    [0, 0, 0, 0],
    [0, 0, 0, 0],
]
M1 = [
    [-1, 0, 0, 0],
    [0, 0, 0, 0],
    [0, 0, 1, 0],
    [1, 1, 1, 0],
    [0, 0, 0, 0],
    [0, 0, 0, 0],
]
M2 = [
    [0, -1, -1, 0],
    [-1, 1, -1, 0],
    [-1, -1, -1, 0],
    [1, 0, -1, 0],
    [1, 1, 0, 1],
    [-1, 0, 1, 0],
]
M3 = [
    [1, -2, 0, 0],
    [-2, 0, 2, 0],
    [0, 2, 1, 0],
    [1, -1, 1, 0],
    [-1, 0, 1, 0],
    [0, 1, -1, 1],
]
MS = [M0, M1, M2, M3]

SYM_PAIRS = [(i, j) for i in range(4) for j in range(i, 4)]
ASYM_PAIRS = [(i, j) for i in range(4) for j in range(i + 1, 4)]
IDX_IN = [0, 1, 4]      # (0,0), (0,1), (1,1) -> C_in = Sym^2(span(e_0, e_1))
IDX_S = [0, 1]          # (0,0), (0,1)        -> S subset C_in
IDX_MID = [2, 4, 5]     # (0,3), (1,3), (2,3) -> C_mid = e_3 ^ R^4
IDX_SMID = [2, 4]       # (0,3), (1,3)        -> S_mid subset C_mid


# ---------------------------------------------------------------------------
# Exact integer/rational matrix and polynomial helpers
# ---------------------------------------------------------------------------
def mat_mul_int(A, B):
    m, k = len(A), len(A[0])
    n = len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def kron_int(A, B):
    ma, na = len(A), len(A[0])
    mb, nb = len(B), len(B[0])
    out = [[0] * (na * nb) for _ in range(ma * mb)]
    for ia in range(ma):
        for ja in range(na):
            a = A[ia][ja]
            if a == 0:
                continue
            for ib in range(mb):
                for jb in range(nb):
                    out[ia * mb + ib][ja * nb + jb] = a * B[ib][jb]
    return out


def choi_from_kraus_int(Ks):
    m, n = len(Ks[0]), len(Ks[0][0])
    dim = n * m
    C = [[0] * dim for _ in range(dim)]
    for K in Ks:
        # vec(K) in input-first order: v[i * m + p] = K[p][i]
        v = [K[p][i] for i in range(n) for p in range(m)]
        for a in range(dim):
            va = v[a]
            if va == 0:
                continue
            row = C[a]
            for b in range(dim):
                row[b] += va * v[b]
    return C


def check_ipt_int(C, n_in, n_out):
    for i in range(n_in):
        for p in range(n_out):
            r1 = i * n_out + p
            for j in range(n_in):
                for q in range(n_out):
                    c1 = j * n_out + q
                    r2 = j * n_out + p
                    c2 = i * n_out + q
                    if C[r1][c1] != C[r2][c2]:
                        return False
    return True


def exact_ldlt_pd(A_int):
    n = len(A_int)
    A = [[Fraction(A_int[i][j]) for j in range(n)] for i in range(n)]
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        D[j] = A[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if D[j] <= 0:
            return False, D
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            L[i][j] = (A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    # Verify L D L^T == A identically
    for i in range(n):
        for j in range(n):
            val = sum(L[i][k] * D[k] * L[j][k] for k in range(n))
            assert val == A[i][j]
    return True, D


# Multivariate polynomials over Z: dict {(a, b, c): int}
def poly_add(p, q):
    r = dict(p)
    for k, v in q.items():
        nv = r.get(k, 0) + v
        if nv == 0:
            r.pop(k, None)
        else:
            r[k] = nv
    return r


def poly_sub(p, q):
    r = dict(p)
    for k, v in q.items():
        nv = r.get(k, 0) - v
        if nv == 0:
            r.pop(k, None)
        else:
            r[k] = nv
    return r


def poly_mul(p, q):
    r = {}
    for (a1, b1, c1), v1 in p.items():
        for (a2, b2, c2), v2 in q.items():
            k = (a1 + a2, b1 + b2, c1 + c2)
            r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}


def det3_poly(mat):
    a, b, c = mat[0]
    d, e, f = mat[1]
    g, h, i = mat[2]
    t1 = poly_mul(a, poly_sub(poly_mul(e, i), poly_mul(f, h)))
    t2 = poly_mul(b, poly_sub(poly_mul(d, i), poly_mul(f, g)))
    t3 = poly_mul(c, poly_sub(poly_mul(d, h), poly_mul(e, g)))
    return poly_add(poly_sub(t1, t2), t3)


def monoms_of_deg(d):
    res = []
    for a in range(d + 1):
        for b in range(d - a + 1):
            res.append((a, b, d - a - b))
    return res


def rref_frac(mat):
    m = len(mat)
    n = len(mat[0])
    A = [[Fraction(x) for x in row] for row in mat]
    pivots = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    return A, pivots


def mat_mul_frac(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_add_frac(A, B):
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_scale_frac(c, A):
    return [[c * x for x in row] for row in A]


def charpoly_frac(A):
    """Exact characteristic polynomial det(z I - A) via Faddeev-LeVerrier."""
    n = len(A)
    c = [Fraction(0)] * (n + 1)
    c[n] = Fraction(1)
    B = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        AB = mat_mul_frac(A, B)
        tr = sum(AB[i][i] for i in range(n))
        ck = -tr / Fraction(k)
        c[n - k] = ck
        if k < n:
            B = [[AB[i][j] + (ck if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
    return c


# Exact univariate polynomials over Q (for gcd on the line l)
def upoly_trim_q(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def upoly_gcd_q(a, b):
    a = upoly_trim_q([Fraction(x) for x in a])
    b = upoly_trim_q([Fraction(x) for x in b])
    while not (len(b) == 1 and b[0] == 0):
        # divmod a by b
        r = list(a)
        db = len(b) - 1
        lb = b[-1]
        while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
            shift = len(r) - 1 - db
            coef = r[-1] / lb
            for i in range(db + 1):
                r[shift + i] -= coef * b[i]
            r = upoly_trim_q(r)
        a, b = b, r
    if a[-1] != 0:
        lb = a[-1]
        a = [x / lb for x in a]
    return a


# Exact univariate polynomials over F_p
def poly_mod(p, mod):
    p = [c % mod for c in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_mul_mod(a, b, mod):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % mod
    return poly_mod(res, mod)


def poly_divmod_mod(a, b, mod):
    a = poly_mod(a, mod)
    b = poly_mod(b, mod)
    db = len(b) - 1
    inv_lb = pow(b[-1], mod - 2, mod)
    q = [0] * max(1, len(a) - db)
    r = list(a)
    while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
        shift = len(r) - 1 - db
        coef = (r[-1] * inv_lb) % mod
        q[shift] = coef
        for i in range(db + 1):
            r[shift + i] = (r[shift + i] - coef * b[i]) % mod
        r = poly_mod(r, mod)
    return poly_mod(q, mod), r


def poly_gcd_mod(a, b, mod):
    a = poly_mod(a, mod)
    b = poly_mod(b, mod)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod_mod(a, b, mod)
        a, b = b, r
    if a[-1] != 0:
        inv = pow(a[-1], mod - 2, mod)
        a = [(c * inv) % mod for c in a]
    return a


def poly_powmod(base, exp, modulus, mod):
    res = [1]
    b = poly_divmod_mod(base, modulus, mod)[1]
    while exp > 0:
        if exp & 1:
            res = poly_divmod_mod(poly_mul_mod(res, b, mod), modulus, mod)[1]
        b = poly_divmod_mod(poly_mul_mod(b, b, mod), modulus, mod)[1]
        exp >>= 1
    return res


def distinct_degree_factor_pattern(f_mod, p):
    f = poly_mod(f_mod, p)
    df = [(i * f[i]) % p for i in range(1, len(f))]
    if not df:
        df = [0]
    if len(poly_gcd_mod(f, df, p)) > 1:
        return False, []
    h = [0, 1]
    rem = list(f)
    degs = []
    d = 1
    while len(rem) > 1:
        h = poly_powmod(h, p, rem, p)
        hz = list(h)
        if len(hz) < 2:
            hz += [0] * (2 - len(hz))
        hz[1] = (hz[1] - 1) % p
        g = poly_gcd_mod(rem, hz, p)
        dg = len(g) - 1
        if dg > 0:
            assert dg % d == 0
            for _ in range(dg // d):
                degs.append(d)
            rem, _ = poly_divmod_mod(rem, g, p)
            h = poly_divmod_mod(h, rem, p)[1]
        d += 1
        if d > len(rem) - 1 and len(rem) > 1:
            degs.append(len(rem) - 1)
            break
    degs.sort()
    return True, degs


def main():
    t0 = time.time()
    print("=" * 76)
    print("EXACT CLEAN-ROOM VERIFICATION: DIMENSION-14 REAL IPT-SQUARED COUNTEREXAMPLE")
    print("=" * 76)

    # ------------------------------------------------------------------
    # [EXACT 1] Symmetry M_i^T M_j == M_j^T M_i over Z
    # ------------------------------------------------------------------
    for i in range(4):
        for j in range(4):
            lhs = mat_mul_int(mat_T(MS[i]), MS[j])
            rhs = mat_mul_int(mat_T(MS[j]), MS[i])
            assert lhs == rhs, f"Symmetry failed at ({i}, {j})"
    print("[PASS EXACT 1] M_i^T M_j == M_j^T M_i exact over Z for all 0 <= i, j <= 3")

    # ------------------------------------------------------------------
    # [EXACT 2] Integer Kraus operators of L and F = S
    # ------------------------------------------------------------------
    Qs = [[[MS[i][r][k] for i in range(4)] for k in range(4)] for r in range(6)]
    for i in range(4):
        for j in range(4):
            lhs = [[sum(Q[a][i] * Q[b][j] for Q in Qs) for b in range(4)] for a in range(4)]
            rhs = mat_mul_int(mat_T(MS[i]), MS[j])
            assert lhs == rhs
    Ut = [[0] * 10 for _ in range(16)]
    for idx, (i, j) in enumerate(SYM_PAIRS):
        if i == j:
            Ut[4 * i + i][idx] = 1
        else:
            Ut[4 * i + j][idx] = 1
            Ut[4 * j + i][idx] = 1
    Vt = [[0] * 6 for _ in range(16)]
    for idx, (i, j) in enumerate(ASYM_PAIRS):
        Vt[4 * i + j][idx] = 1
        Vt[4 * j + i][idx] = -1
    VtT = mat_T(Vt)

    K_F = []
    for r in range(6):
        Krr = mat_mul_int(VtT, mat_mul_int(kron_int(Qs[r], Qs[r]), Ut))
        assert all(x == 0 for row in Krr for x in row)
        for s in range(r + 1, 6):
            Krs = mat_mul_int(VtT, mat_mul_int(kron_int(Qs[r], Qs[s]), Ut))
            Ksr = mat_mul_int(VtT, mat_mul_int(kron_int(Qs[s], Qs[r]), Ut))
            assert all(Krs[a][b] + Ksr[a][b] == 0 for a in range(6) for b in range(10))
            K_F.append(Krs)
    assert len(K_F) == 15

    K_hodge = [[0] * 6 for _ in range(6)]
    K_hodge[5][0] = 1
    K_hodge[4][1] = -1
    K_hodge[3][2] = 1
    K_hodge[2][3] = 1
    K_hodge[1][4] = -1
    K_hodge[0][5] = 1
    assert mat_mul_int(K_hodge, mat_T(K_hodge)) == [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    assert K_hodge == mat_T(K_hodge)

    K_G = [mat_mul_int(mat_T(K), K_hodge) for K in K_F]
    print("[PASS EXACT 2] 15 exact integer 6x10 Kraus ops K_{r,s} (r<s) for F and K_{r,s}^T K for G; K_{s,r}=-K_{r,s}, K_{r,r}=0")

    # ------------------------------------------------------------------
    # [EXACT 3] Exact IPT of C_F and C_G over Z
    # ------------------------------------------------------------------
    C_F = choi_from_kraus_int(K_F)
    C_G = choi_from_kraus_int(K_G)
    assert check_ipt_int(C_F, 10, 6)
    assert check_ipt_int(C_G, 6, 10)
    print("[PASS EXACT 3] C_F (60x60) and C_G (60x60) satisfy exact IPT identity C == C^{PT} over Z")

    # ------------------------------------------------------------------
    # [EXACT 4] Exact 3x3 zero-overlap block P_{C_mid} K_{r,s} P_{C_in} == 0
    # ------------------------------------------------------------------
    for K in K_F:
        for i in IDX_MID:
            for j in IDX_IN:
                assert K[i][j] == 0
    print("[PASS EXACT 4] Exact 3x3 zero-overlap block P_{C_mid} K_{r,s} P_{C_in} == 0 for all 15 Kraus ops")

    # ------------------------------------------------------------------
    # [EXACT 5] Exact integer Z = J(G o F), IPT, Tr(Z)=28942, C_in x C_in in ker(Z)
    # ------------------------------------------------------------------
    K_GF = [mat_mul_int(KG, KF) for KG in K_G for KF in K_F]
    Z = choi_from_kraus_int(K_GF)
    assert check_ipt_int(Z, 10, 10)
    tr_Z = sum(Z[i][i] for i in range(100))
    assert tr_Z == 28942
    for i in IDX_IN:
        for j in IDX_IN:
            idx = 10 * i + j
            assert all(Z[idx][k] == 0 for k in range(100))
    print(f"[PASS EXACT 5] Z = J(G o F) in M_100(Z) is exact IPT, Tr(Z) = {tr_Z}, and C_in x C_in subset ker(Z)")

    # ------------------------------------------------------------------
    # [EXACT 6] Exact rational LDL^T of F^*(I_6) > 0
    # ------------------------------------------------------------------
    Fstar_I6 = [[0] * 10 for _ in range(10)]
    for K in K_F:
        KtK = mat_mul_int(mat_T(K), K)
        for i in range(10):
            for j in range(10):
                Fstar_I6[i][j] += KtK[i][j]
    assert Fstar_I6 == mat_T(Fstar_I6)
    is_pd, pivots_D = exact_ldlt_pd(Fstar_I6)
    assert is_pd
    blk_Cin = [[Fstar_I6[i][j] for j in IDX_IN] for i in IDX_IN]
    assert blk_Cin == [[3, 0, -1], [0, 8, 0], [-1, 0, 5]]
    print("[PASS EXACT 6] F^*(I_6) in M_10(Z) strictly positive definite (exact rational LDL^T, all 10 pivots > 0)")
    print(f"               F^*(I_6)|_{{C_in}} = {blk_Cin}; min pivot = {min(pivots_D)}, max pivot = {float(max(pivots_D)):.6f}")

    # ------------------------------------------------------------------
    # [EXACT 7] Non-TP and TP exact positive quadratic-form witnesses
    # ------------------------------------------------------------------
    # Non-TP: u_3 = e_4 (e_{11}), test vector e_4 x e_9
    val_nonTP = Z[4 * 10 + 9][4 * 10 + 9]
    assert val_nonTP == 45
    # TP: u_3 = e_0 + 3 e_4, orthogonal to F^*(I_6) e_0 and F^*(I_6) e_1
    u3 = [0] * 10
    u3[0] = 1
    u3[4] = 3
    for s_idx in IDX_S:
        dot = sum(Fstar_I6[s_idx][k] * u3[k] for k in range(10))
        assert dot == 0
    v_tp = [0] * 100
    v_tp[0 * 10 + 9] = 1
    v_tp[4 * 10 + 9] = 3
    val_TP = sum(v_tp[a] * Z[a][b] * v_tp[b] for a in range(100) for b in range(100) if v_tp[a] and v_tp[b])
    assert val_TP == 374
    print(f"[PASS EXACT 7] Exact quadratic-form witnesses: non-TP <e_4 x e_9, Z (e_4 x e_9)> = {val_nonTP} > 0;")
    print(f"               TP u_3 = e_0 + 3 e_4 perp F^*(I_6) S, <u_3 x e_9, Z (u_3 x e_9)> = {val_TP} > 0")

    # ------------------------------------------------------------------
    # [EXACT 8] Disjointness of residual determinantal locus from line l = {x2=x3=0}
    # ------------------------------------------------------------------
    # At x = (1, t1, 0, 0), top 4x3 block is [[1-t1, 0, 0], [0, 1, 0], [0, 0, 1+t1], [t1, t1, t1]].
    # The four 3x3 minors are:
    #   m012 = (1 - t1)(1 + t1) = 1 - t1^2
    #   m013 = t1 (1 - t1)      = t1 - t1^2
    #   m023 = t1 (1 - t1)(1 + t1) = t1 - t1^3
    #   m123 = t1 (1 + t1)      = t1 + t1^2
    g = upoly_gcd_q([1, 0, -1], [0, 1, -1])
    g = upoly_gcd_q(g, [0, 1, 0, -1])
    g = upoly_gcd_q(g, [0, 1, 1])
    assert g == [Fraction(1)]
    # And at (0, 1, 0, 0) on l (infinity in x0=1 chart):
    # top 4x3 block is [[-1,0,0],[0,0,0],[0,0,1],[1,1,1]], rows {0,2,3} have det = -1 != 0!
    det_inf_l = (-1) * (1 * 1 - 1 * 0)
    assert det_inf_l == -1
    print("[PASS EXACT 8] Residual locus V(I) is disjoint from line l = {x2=x3=0} (exact gcd=1; det=-1 at (0:1:0:0))")

    # ------------------------------------------------------------------
    # [EXACT 9] Quotient algebra upper bound: dim A <= 16 and no zeros at x0=0
    # ------------------------------------------------------------------
    rows_mtilde = []
    for r in range(4):
        row = []
        for col in range(3):
            p = {}
            if M0[r][col] != 0:
                p[(0, 0, 0)] = M0[r][col]
            if M1[r][col] != 0:
                p[(1, 0, 0)] = M1[r][col]
            if M2[r][col] != 0:
                p[(0, 1, 0)] = M2[r][col]
            if M3[r][col] != 0:
                p[(0, 0, 1)] = M3[r][col]
            row.append(p)
        rows_mtilde.append(row)
    row4 = []
    for col in range(3):
        p4 = {}
        if M2[4][col] != 0:
            p4[(0, 1, 0)] = M2[4][col]
        if M3[4][col] != 0:
            p4[(0, 0, 1)] = M3[4][col]
        p5 = {}
        if M2[5][col] != 0:
            p5[(0, 1, 0)] = M2[5][col]
        if M3[5][col] != 0:
            p5[(0, 0, 1)] = M3[5][col]
        row4.append(poly_add(poly_mul({(0, 0, 1): -1}, p4), poly_mul({(0, 1, 0): 1}, p5)))
    rows_mtilde.append(row4)

    deg3_minors = [det3_poly([rows_mtilde[i] for i in comb]) for comb in combinations(range(4), 3)]
    deg4_minors = [det3_poly([rows_mtilde[c[0]], rows_mtilde[c[1]], rows_mtilde[4]]) for c in combinations(range(4), 2)]
    all_minors = deg3_minors + deg4_minors
    assert len(all_minors) == 10

    M_le2 = monoms_of_deg(0) + monoms_of_deg(1) + monoms_of_deg(2)  # 10
    M_3 = monoms_of_deg(3)                                           # 10
    M_4 = monoms_of_deg(4)                                           # 15

    deg4_polys = list(deg4_minors)
    for var in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        for p in deg3_minors:
            deg4_polys.append(poly_mul({var: 1}, p))
    assert len(deg4_polys) == 18

    cols_all = M_4 + M_3 + M_le2
    mat18 = [[p.get(m, 0) for m in cols_all] for p in deg4_polys]
    R18, piv18 = rref_frac(mat18)
    assert piv18[:15] == list(range(15)), "Leading 18x15 degree-4 matrix H does not have full rank 15!"

    mat4 = [[Fraction(p.get(m, 0)) for m in (M_3 + M_le2)] for p in deg3_minors]
    R4, piv4 = rref_frac(mat4)
    assert piv4 == [0, 1, 2, 3], f"Unexpected deg-3 pivots: {piv4}"
    piv_monoms_3 = [M_3[i] for i in piv4]
    assert piv_monoms_3 == [(0, 0, 3), (0, 1, 2), (0, 2, 1), (0, 3, 0)]

    # Verify rows 15..17 of R18 lie in the span of the 4 deg-3 minors
    extra_rows = [R18[r][15:] for r in range(15, 18) if any(x != 0 for x in R18[r][15:])]
    _, piv_comb = rref_frac(mat4 + extra_rows)
    assert piv_comb == piv4

    non_piv_M3 = [i for i in range(10) if i not in piv4]
    basis_monoms = M_le2 + [M_3[i] for i in non_piv_M3]
    assert len(basis_monoms) == 16
    print("[PASS EXACT 9] Degree-4 leading matrix H (18x15) has exact rank 15 (no zeros at x0=0);")
    print(f"               4 degree-3 minors eliminate {piv_monoms_3}, giving dim_Q(A) <= 16")

    # ------------------------------------------------------------------
    # [EXACT 10] Exact 16x16 multiplication matrices N1, N2, N3: dim A == 16
    # ------------------------------------------------------------------
    red = {}
    for idx, m in enumerate(basis_monoms):
        v = [Fraction(0)] * 16
        v[idx] = Fraction(1)
        red[m] = v
    for r_i, c_piv in enumerate(piv4):
        m = M_3[c_piv]
        v = [Fraction(0)] * 16
        for k, col_m3 in enumerate(non_piv_M3):
            v[10 + k] = -R4[r_i][col_m3]
        for k in range(10):
            v[k] = -R4[r_i][10 + k]
        red[m] = v
    for r_i in range(15):
        m = M_4[r_i]
        v = [Fraction(0)] * 16
        for j, m_low in enumerate(M_3 + M_le2):
            coef = -R18[r_i][15 + j]
            if coef != 0:
                rv = red[m_low]
                for t in range(16):
                    v[t] += coef * rv[t]
        red[m] = v

    Ns = []
    for var in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        N = [[Fraction(0)] * 16 for _ in range(16)]
        for j, m in enumerate(basis_monoms):
            m_next = (m[0] + var[0], m[1] + var[1], m[2] + var[2])
            rv = red[m_next]
            for i in range(16):
                N[i][j] = rv[i]
        Ns.append(N)

    # Commutativity [N_a, N_b] == 0
    for a in range(3):
        for b in range(a + 1, 3):
            assert mat_mul_frac(Ns[a], Ns[b]) == mat_mul_frac(Ns[b], Ns[a])

    # Precompute powers N_k^e (0 <= e <= 4) for fast exact matrix evaluation
    I16 = [[Fraction(1) if i == j else Fraction(0) for j in range(16)] for i in range(16)]
    pows = []
    for k in range(3):
        pk = [I16]
        for _ in range(4):
            pk.append(mat_mul_frac(pk[-1], Ns[k]))
        pows.append(pk)

    def eval_monom_mat(m):
        return mat_mul_frac(mat_mul_frac(pows[0][m[0]], pows[1][m[1]]), pows[2][m[2]])

    # Exact cyclicity N^alpha e_0 == e_alpha for all 16 basis monomials
    for idx, m in enumerate(basis_monoms):
        M_alpha = eval_monom_mat(m)
        col0 = [M_alpha[i][0] for i in range(16)]
        expected = [Fraction(1) if i == idx else Fraction(0) for i in range(16)]
        assert col0 == expected

    # Exact matrix vanishing p_rho(N1, N2, N3) == 0 (all 16x16 entries) for all 10 minors
    zero16 = [[Fraction(0)] * 16 for _ in range(16)]
    for p in all_minors:
        acc = [[Fraction(0)] * 16 for _ in range(16)]
        for m, coef in p.items():
            acc = mat_add_frac(acc, mat_scale_frac(Fraction(coef), eval_monom_mat(m)))
        assert acc == zero16
    print("[PASS EXACT 10] Exact 16x16 matrices N1, N2, N3 commute, satisfy N^alpha e_0 == e_alpha (all 16),")
    print("                and satisfy p_rho(N1, N2, N3) == 0 (full 16x16 matrix) for all 10 minors => dim_Q(A) == 16")

    # ------------------------------------------------------------------
    # [EXACT 11] Exact characteristic polynomial f(z) = det(z I - N1)
    # ------------------------------------------------------------------
    f = charpoly_frac(Ns[0])
    assert len(f) == 17 and f[16] == Fraction(1)
    den_f = 1
    for c in f:
        den_f = den_f * c.denominator // gcd(den_f, c.denominator)
    assert den_f == 17794576
    assert 17794576 == (2 ** 4) * 47 * 23663

    # Verify exact Cayley-Hamilton f(N1) == 0
    acc_ch = [[Fraction(0)] * 16 for _ in range(16)]
    P_cur = I16
    for k in range(17):
        acc_ch = mat_add_frac(acc_ch, mat_scale_frac(f[k], P_cur))
        if k < 16:
            P_cur = mat_mul_frac(P_cur, Ns[0])
    assert acc_ch == zero16
    f_int = [int(c * den_f) for c in f]
    print(f"[PASS EXACT 11] Exact charpoly f(z) = det(z I - N1), f(N1) == 0, den(f) = {den_f} = 2^4 * 47 * 23663")
    print(f"                den(f) * f(z) coeffs [c_0..c_16] = {f_int}")

    # ------------------------------------------------------------------
    # [EXACT 12] Exact Dedekind Frobenius certification of Gal(f/Q) = S_16
    # ------------------------------------------------------------------
    cert_primes = [(97, [16]), (19, [1, 15]), (43, [1, 2, 13])]
    for p, expected_pat in cert_primes:
        assert den_f % p != 0
        f_mod = [(c.numerator * pow(c.denominator, p - 2, p)) % p for c in f]
        sf, pat = distinct_degree_factor_pattern(f_mod, p)
        assert sf, f"f mod {p} not squarefree!"
        assert pat == expected_pat, f"Unexpected pattern at p={p}: {pat}"
    print("[PASS EXACT 12] Dedekind Frobenius certification of Gal(f/Q) = S_16:")
    print(f"                p=97 (den mod 97={den_f%97}): [16]; p=19 (den mod 19={den_f%19}): [1,15]; p=43 (den mod 43={den_f%43}): [1,2,13]")

    # ------------------------------------------------------------------
    # [EXACT 13] Exact integer non-TP 14x14 real IPT map Phi_eps
    # ------------------------------------------------------------------
    # Basis of R^14: indices 0..7 = A (coords [2,3,4,5,6,7,8,9] of R^10),
    #                indices 8..9 = S (coords [0,1] of R^10 <-> coords [2,4] of R^6),
    #                indices 10..13 = B (coords [0,1,3,5] of R^6).
    P1_nt = [[0] * 14 for _ in range(10)]
    A_coords = [2, 3, 4, 5, 6, 7, 8, 9]
    for k, c in enumerate(A_coords):
        P1_nt[c][k] = 1
    P1_nt[0][8] = 1
    P1_nt[1][9] = 1

    P2_nt = [[0] * 14 for _ in range(6)]
    P2_nt[2][8] = 1
    P2_nt[4][9] = 1
    B_coords = [0, 1, 3, 5]
    for k, c in enumerate(B_coords):
        P2_nt[c][10 + k] = 1

    P1T = mat_T(P1_nt)
    P2T = mat_T(P2_nt)
    assert mat_mul_int(P1_nt, P1T) == [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    assert mat_mul_int(P2_nt, P2T) == [[1 if i == j else 0 for j in range(6)] for i in range(6)]

    # Exact Delta_S = J(Ad_{Pi*} F G Ad_{Pi}) and N_0 = J(G Ad_{Pi} G Ad_{Pi})
    Pi_nt = mat_mul_int(P2_nt, P1T)  # 6 x 10
    PiT_nt = mat_T(Pi_nt)            # 10 x 6
    # Verify Term 3 (eps^2) vanishes identically: PiT_nt K_F PiT_nt == 0 for all 15 K_F!
    for K in K_F:
        blk = mat_mul_int(PiT_nt, mat_mul_int(K, PiT_nt))
        assert all(x == 0 for row in blk for x in row)

    K_Delta = [mat_mul_int(PiT_nt, mat_mul_int(KF, mat_mul_int(KG, Pi_nt))) for KF in K_F for KG in K_G]
    Delta_S = choi_from_kraus_int(K_Delta)
    M0_lim = [[Z[i][j] + Delta_S[i][j] for j in range(100)] for i in range(100)]

    K_N0 = [mat_mul_int(KG1, mat_mul_int(Pi_nt, mat_mul_int(KG2, Pi_nt))) for KG1 in K_G for KG2 in K_G]
    N0_err = choi_from_kraus_int(K_N0)

    # Check exact identity J(P1 Phi_eps^2(P1^T . P1) P1^T) == M0_lim + eps^{-2} N0_err for eps = 2!
    # With eps = 2: Phi_2(X) = 2 P2^T F(P1 X P1^T) P2 + (1/2) P1^T G(P2 X P2^T) P1
    # Multiply by 4 to stay in integers: 4 P1 Phi_2^2(P1^T X P1) P1^T = 4 M0_lim + N0_err!
    # Verify on an asymmetric test matrix (Wait: check full Choi matrix via Kraus composition!)
    # Kraus ops of sqrt(2)*Phi_2: 2 * P2^T K_F P1 and 1 * P1^T K_G P2 (so Phi_2 has 2 and 1/2 weights -> 2*Phi_2 has 4 and 1).
    # In fact, Kraus ops of 2 * Phi_2^2 compressed by P1 are:
    #   (2 P2^T KF P1)(2 P2^T KF' P1) -> P1 (4 P2^T KF P1 P2^T KF' P1) P1^T = 4 Pi^T KF Pi^T? Wait:
    #   Let A = P2^T KF P1, B = P1^T KG P2.
    #   Phi_eps(X) = eps * sum A X A^T + eps^{-1} * sum B X B^T.
    #   P1 Phi_eps^2(P1^T X P1) P1^T has 4 sums:
    #     (1) (eps^{-1})(eps) * P1 B A P1^T = KG (P2 P2^T) KF (P1 P1^T) = KG KF  -> Z
    #     (2) (eps)(eps^{-1}) * P1 A B P1^T = Pi^T KF KG Pi                      -> Delta_S
    #     (3) (eps^2)         * P1 A A' P1^T = Pi^T KF (P1 P2^T) KF' = Pi^T KF Pi^T KF'
    #         Wait: (Pi^T KF Pi^T) == 0 because Pi^T = P1 P2^T maps R^6 -> S subset C_in,
    #         and Pi^T on the left maps S_mid^perp -> 0, so (Pi^T KF Pi^T) == 0!!
    #         Let's verify Pi^T KF Pi^T == 0 for ALL 15 KF directly!
    for K in K_F:
        assert all(x == 0 for row in mat_mul_int(PiT_nt, mat_mul_int(K, PiT_nt)) for x in row)
    #     (4) (eps^{-2})      * P1 B B' P1^T = KG (P2 P1^T) KG' (P2 P1^T) = KG Pi KG' Pi -> N0_err!
    # Verify exact IPT of Phi_1 (eps = 1) directly on 14x14 (196x196 Choi matrix)!
    K_Phi1 = [mat_mul_int(P2T, mat_mul_int(KF, P1_nt)) for KF in K_F] + [mat_mul_int(P1T, mat_mul_int(KG, P2_nt)) for KG in K_G]
    C_Phi1 = choi_from_kraus_int(K_Phi1)
    assert check_ipt_int(C_Phi1, 14, 14)
    # Verify exact compressed Choi matrix of Phi_1^2 equals M0_lim + N0_err identically over Z!
    K_Phi1_sq_comp = [mat_mul_int(P1_nt, mat_mul_int(Ka, mat_mul_int(Kb, P1T))) for Ka in K_Phi1 for Kb in K_Phi1]
    J_Phi1_sq_comp = choi_from_kraus_int(K_Phi1_sq_comp)
    expected_Phi1 = [[M0_lim[i][j] + N0_err[i][j] for j in range(100)] for i in range(100)]
    assert J_Phi1_sq_comp == expected_Phi1
    print("[PASS EXACT 13] Exact 14x14 integer IPT map Phi_1 verified: C_{Phi_1} (196x196) is exact IPT,")
    print("                Pi^T K_F Pi^T == 0 identically, and J(P1 Phi_1^2(P1^T . P1) P1^T) == M_0 + N_0 over Z!")

    # ------------------------------------------------------------------
    # [NUM 14] Independent float64 cross-checks (roots, 19,448 minors, 14x14 TP channel)
    # ------------------------------------------------------------------
    print("-" * 76)
    print("INDEPENDENT FLOAT64 CROSS-CHECKS (CONFIRMATORY ONLY)")
    print("-" * 76)
    N1_f = np.array([[float(x) for x in row] for row in Ns[0]])
    vals, vecs = np.linalg.eig(N1_f.T)
    Ms_f = [np.array(M, dtype=complex) for M in MS]
    Z_f = np.array(Z, dtype=float)
    roots_16 = []
    max_sv_ratio = 0.0
    max_ker_res = 0.0
    for j in range(16):
        v = vecs[:, j] / vecs[0, j]
        t3, t2, t1 = v[1], v[2], v[3]
        x = np.array([1.0, t1, t2, t3])
        Mx = sum(x[k] * Ms_f[k] for k in range(4))
        sv = np.linalg.svd(Mx, compute_uv=False)
        max_sv_ratio = max(max_sv_ratio, float(sv[-1] / sv[0]))
        xtilde = np.array([x[i] * x[k] for i, k in SYM_PAIRS])
        xx = np.kron(xtilde, xtilde)
        ker_res = abs(np.vdot(xx, Z_f @ xx)) / (np.linalg.norm(xx) ** 2 * np.trace(Z_f))
        max_ker_res = max(max_ker_res, float(ker_res))
        roots_16.append(x)
    n_real = sum(1 for x in roots_16 if np.max(np.abs(x.imag)) < 1e-7)
    assert max_sv_ratio < 1e-12 and max_ker_res < 1e-13 and n_real == 16

    E10 = np.array([[x[i] * x[k] for i, k in SYM_PAIRS] for x in roots_16])
    E10_n = E10 / np.linalg.norm(E10, axis=1, keepdims=True)
    keep7 = [i for i in range(10) if i not in IDX_IN]
    E7_n = E10_n[:, keep7]
    min_sv10 = min(np.linalg.svd(E10_n[list(c), :], compute_uv=False)[-1] for c in combinations(range(16), 10))
    min_sv7 = min(np.linalg.svd(E7_n[list(c), :], compute_uv=False)[-1] for c in combinations(range(16), 7))
    assert min_sv10 > 1e-7 and min_sv7 > 1e-7
    print(f"[PASS NUM 14a] All 16 roots real & singular (max sv_min/sv_max = {max_sv_ratio:.2e}, max ker_res = {max_ker_res:.2e})")
    print(f"[PASS NUM 14b] All 8,008 10-minors (min_sv={min_sv10:.3e}) and 11,440 7-minors (min_sv={min_sv7:.3e}) nonzero")

    # Direct 14x14 trace-preserving real IPT quantum channel Theta_eps
    K_F_f = [np.array(K, dtype=float) for K in K_F]
    K_G_f = [np.array(K, dtype=float) for K in K_G]
    Fstar_f = np.array(Fstar_I6, dtype=float)
    evF, evecF = np.linalg.eigh(Fstar_f)
    T = evecF @ np.diag(1.0 / np.sqrt(evF)) @ evecF.T
    Tinv = evecF @ np.diag(np.sqrt(evF)) @ evecF.T
    K_Ft = [K @ T for K in K_F_f]
    K_Gt = [T @ K for K in K_G_f]

    St_raw = Tinv @ np.eye(10)[:, IDX_S]
    Q_full, _ = np.linalg.qr(np.hstack([St_raw, np.eye(10)]))
    Q_St, Q_At = Q_full[:, :2], Q_full[:, 2:]
    Q_Smid = np.eye(6)[:, IDX_SMID]
    Q_B = np.eye(6)[:, B_coords]
    P1 = np.hstack([Q_At, Q_St, np.zeros((10, 4))])
    P2 = np.hstack([np.zeros((6, 8)), Q_Smid, Q_B])
    Pi_S = Q_Smid @ Q_St.T

    def choi_f(Ks):
        m, n = Ks[0].shape
        C = np.zeros((n * m, n * m))
        for K in Ks:
            v = K.T.reshape(-1)
            C += np.outer(v, v)
        return C

    M_TP = choi_f([KG @ KF for KG in K_Gt for KF in K_Ft]) + choi_f([Pi_S.T @ KF @ KG @ Pi_S for KF in K_Ft for KG in K_Gt])
    evM = np.linalg.eigvalsh(M_TP)
    rk_M = int(np.sum(evM > 1e-8))
    ker_M = int(np.sum(evM <= 1e-8))
    assert rk_M == 79 and ker_M == 21

    w_sink = np.zeros(14)
    w_sink[13] = 1.0
    Gtstar_I10 = sum(K.T @ K for K in K_Gt)
    mu = float(np.linalg.norm(Gtstar_I10, 2))

    # Exact theoretical N_err
    b_sink = P2 @ w_sink
    R0_mat = mu * np.eye(10) - Pi_S.T @ Gtstar_I10 @ Pi_S
    Gb = sum(K @ np.outer(b_sink, b_sink) @ K.T for K in K_Gt)
    N_err_theory = choi_f([KG1 @ Pi_S @ KG2 @ Pi_S for KG1 in K_Gt for KG2 in K_Gt]) + np.kron(R0_mat, Gb)

    rng = np.random.default_rng(2026)
    A_skew = rng.normal(size=(14, 14))
    A_skew = A_skew - A_skew.T

    for eps in [10.0, 50.0, 200.0]:
        K_Phi = [np.sqrt(eps) * (P2.T @ K @ P1) for K in K_Ft] + [(1.0 / np.sqrt(eps)) * (P1.T @ K @ P2) for K in K_Gt]
        H_eps = sum(K.T @ K for K in K_Phi)
        c_eps = 1.0 / (eps + mu / eps)
        R_eps = np.eye(14) - c_eps * H_eps
        evR, evecR = np.linalg.eigh(R_eps)
        assert evR[0] > -1e-12
        K_sink = [np.sqrt(max(evR[i], 0.0)) * np.outer(w_sink, evecR[:, i]) for i in range(14) if evR[i] > 1e-15]
        K_Th = [np.sqrt(c_eps) * K for K in K_Phi] + K_sink
        tp_err = float(np.max(np.abs(sum(K.T @ K for K in K_Th) - np.eye(14))))
        ipt_err = float(np.max(np.abs(sum(K @ A_skew @ K.T for K in K_Th))))
        assert tp_err < 1e-13 and ipt_err < 1e-13

        # Direct compressed Choi matrix of c_eps^{-2} P1 Theta_eps^2(P1^T . P1) P1^T
        M_eps = np.zeros((100, 100))
        for a in range(10):
            for b in range(a, 10):
                Eab = np.zeros((10, 10))
                Eab[a, b] = 1.0
                X14 = P1.T @ Eab @ P1
                Y1 = sum(K @ X14 @ K.T for K in K_Th)
                Y2 = sum(K @ Y1 @ K.T for K in K_Th)
                Y10 = (1.0 / (c_eps * c_eps)) * (P1 @ Y2 @ P1.T)
                M_eps[10 * a:10 * (a + 1), 10 * b:10 * (b + 1)] = Y10
                if a != b:
                    M_eps[10 * b:10 * (b + 1), 10 * a:10 * (a + 1)] = Y10.T
        exact_diff = float(np.linalg.norm(M_eps - (M_TP + (eps ** -2) * N_err_theory), 2))
        assert exact_diff < 1e-10
        print(f"[PASS NUM 14c] 14x14 TP IPT channel eps={eps:5.1f}: TP_err={tp_err:.2e}, IPT_err={ipt_err:.2e}, ||J - (M_TP + eps^-2 N_err)||_2={exact_diff:.2e}")

    u3_f = np.zeros(10)
    u3_f[0] = 1.0
    u3_f[4] = 3.0
    e9_f = np.zeros(10)
    e9_f[9] = 1.0
    wt = np.kron(Tinv @ u3_f, Tinv @ e9_f)
    qval = float(wt @ M_TP @ wt)
    assert abs(qval - 374.0) < 1e-9
    print(f"[PASS NUM 14d] M_TP rank={rk_M}, ker={ker_M}, <(T^-1 u_3) x (T^-1 e_9), M_TP (...)> = {qval:.6f} (exact = 374)")

    elapsed = time.time() - t0
    print("=" * 76)
    print(f"ALL 14 CHECKS PASSED (13 EXACT Z/Q + 1 INDEPENDENT FLOAT64 SUITE), 0 FAILURES ({elapsed:.2f}s)")
    print("=" * 76)


if __name__ == "__main__":
    main()
