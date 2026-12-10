#!/usr/bin/env python3
"""
Independent clean-room exact-rational verification and adversarial stress-test
for the audit of:
  "Sharp disproof of the Zhang-Tepedelenlioglu nonnegative projection conjecture
   and unconditional rescue of its peeling lemmas" (paper.tex)

Primary source verified against:
  Y. Zhang and C. Tepedelenlioglu, IEEE Trans. Inform. Theory 60(1), 2014,
  pp. 72-83 (arXiv:1302.1484v1).

Written completely from scratch using only Python standard library
(fractions.Fraction) for zero-tolerance exact arithmetic over Q.
"""

from fractions import Fraction
import random
import sys
import time


# =============================================================================
# 1. Exact Rational Linear Algebra Engine (from scratch over Q)
# =============================================================================

F = Fraction


def to_frac_mat(M):
    return [[F(x) for x in row] for row in M]


def mat_dims(M):
    return len(M), len(M[0]) if M else 0


def mat_transpose(M):
    m, n = mat_dims(M)
    return [[M[i][j] for i in range(m)] for j in range(n)]


def mat_mul(A, B):
    m, k = mat_dims(A)
    k2, n = mat_dims(B)
    assert k == k2, f"Dimension mismatch: {k} != {k2}"
    return [
        [sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)]
        for i in range(m)
    ]


def mat_vec(A, v):
    m, n = mat_dims(A)
    assert n == len(v)
    return [sum(A[i][j] * v[j] for j in range(n)) for i in range(m)]


def vec_dot(u, v):
    assert len(u) == len(v)
    return sum(a * b for a, b in zip(u, v))


def vec_sub(u, v):
    return [a - b for a, b in zip(u, v)]


def vec_add(u, v):
    return [a + b for a, b in zip(u, v)]


def vec_scale(c, u):
    return [c * a for a in u]


def vec_norm2_sq(u):
    return sum(a * a for a in u)


def vec_inf_norm(u):
    return max((abs(a) for a in u), default=F(0))


def mat_eye(n):
    return [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_ones(m, n):
    return [[F(1) for _ in range(n)] for _ in range(m)]


def mat_add(A, B):
    m, n = mat_dims(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(m)]


def mat_scale(c, A):
    return [[c * x for x in row] for row in A]


def mat_eq(A, B):
    return mat_dims(A) == mat_dims(B) and all(
        A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0]))
    )


def mat_col(M, j):
    return [M[i][j] for i in range(len(M))]


def mat_from_cols(cols):
    n = len(cols)
    m = len(cols[0])
    return [[cols[j][i] for j in range(n)] for i in range(m)]


def mat_drop_col(M, k):
    m, n = mat_dims(M)
    return [[M[i][j] for j in range(n) if j != k] for i in range(m)]


def mat_inv_and_det(A):
    """Exact Gauss-Jordan inverse and determinant over Q. Returns (inv, det) or (None, 0)."""
    n, n2 = mat_dims(A)
    assert n == n2
    aug = [
        [F(A[i][j]) for j in range(n)] + [F(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    det = F(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None, F(0)
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        pv = aug[col][col]
        det *= pv
        inv_pv = F(1) / pv
        aug[col] = [x * inv_pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [aug[r][c] - factor * aug[col][c] for c in range(2 * n)]
    inv = [row[n:] for row in aug]
    return inv, det


def solve_linear(A, b):
    inv, det = mat_inv_and_det(A)
    assert det != 0, "Singular matrix in solve_linear"
    return mat_vec(inv, b)


def gram_matrix(G):
    return mat_mul(mat_transpose(G), G)


def ls_solve(G, h):
    """Exact unconstrained least squares min_x ||h - G x||_2^2 via normal equations."""
    Gt = mat_transpose(G)
    A = mat_mul(Gt, G)
    rhs = mat_vec(Gt, h)
    return solve_linear(A, rhs)


def direct_col_projection(G, k):
    """Compute x_hat^(k) = argmin_x ||g_k - G_{-k} x||_2^2 directly via normal equations."""
    gk = mat_col(G, k)
    Gmk = mat_drop_col(G, k)
    xhat = ls_solve(Gmk, gk)
    res = vec_sub(gk, mat_vec(Gmk, xhat))
    return xhat, vec_norm2_sq(res)


def cyclic_shift(n):
    """C_n defined by C_n e_j = e_{(j+1) mod n}, i.e., (C_n)_{i,j} = delta_{i, (j+1) mod n}."""
    return [[F(1 if i == (j + 1) % n else 0) for j in range(n)] for i in range(n)]


def mat_pow(A, p):
    n, _ = mat_dims(A)
    res = mat_eye(n)
    base = A
    e = p
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def vec_stack_cols(M):
    """Column-stacking vectorization vec(M), matching ZT14 Section V."""
    m, n = mat_dims(M)
    out = []
    for j in range(n):
        for i in range(m):
            out.append(M[i][j])
    return out


def is_row_stochastic(M):
    return all(x >= 0 for row in M for x in row) and all(sum(row) == 1 for row in M)


def is_col_stochastic(M):
    return is_row_stochastic(mat_transpose(M))


def is_doubly_stochastic(M):
    return is_row_stochastic(M) and is_col_stochastic(M)


def is_matrix_symmetric(M):
    return mat_eq(M, mat_transpose(M))


def is_dmc_symmetric(M):
    """Cover-Thomas / ZT14 Definition 6: rows are permutations of each other, columns are permutations of each other."""
    rows_sorted = [sorted(row) for row in M]
    cols_sorted = [sorted(mat_col(M, j)) for j in range(len(M[0]))]
    return all(r == rows_sorted[0] for r in rows_sorted) and all(
        c == cols_sorted[0] for c in cols_sorted
    )


# =============================================================================
# 2. Suite 1: Lemma 2 (Schur-complement criterion, dual cone, scaling, openness)
# =============================================================================

def verify_lemma_2():
    rng = random.Random(20261210)
    checks = 0
    for trial in range(60):
        n = rng.randint(2, 6)
        m = rng.randint(n, n + 4)
        signed = trial >= 30
        while True:
            if signed:
                G = [[F(rng.randint(-5, 5)) for _ in range(n)] for _ in range(m)]
            else:
                G = [[F(rng.randint(0, 6)) for _ in range(n)] for _ in range(m)]
            A = gram_matrix(G)
            P, detA = mat_inv_and_det(A)
            if detA != 0:
                break

        # (a) Projection coords and residual 1/P_{kk}
        for k in range(n):
            assert P[k][k] > 0
            x_dir, res2_dir = direct_col_projection(G, k)
            x_schur = [-P[j][k] / P[k][k] for j in range(n) if j != k]
            assert x_dir == x_schur, f"Schur mismatch at trial {trial}, col {k}"
            assert res2_dir == F(1) / P[k][k], f"Residual mismatch at trial {trial}, col {k}"

        # (b) Dual rays U = G P
        U = mat_mul(G, P)
        assert mat_eq(mat_mul(mat_transpose(U), G), mat_eye(n))
        assert mat_eq(mat_mul(mat_transpose(U), U), P)

        # (c) Positive diagonal scaling invariance
        d = [F(rng.randint(1, 7), rng.randint(1, 5)) for _ in range(n)]
        D = [[d[i] if i == j else F(0) for j in range(n)] for i in range(n)]
        Gt = mat_mul(G, D)
        Pt, _ = mat_inv_and_det(gram_matrix(Gt))
        for k in range(n):
            xt, _ = direct_col_projection(Gt, k)
            x0, _ = direct_col_projection(G, k)
            j_list = [j for j in range(n) if j != k]
            for idx, j in enumerate(j_list):
                assert xt[idx] == (d[k] / d[j]) * x0[idx]
                assert Pt[j][k] == P[j][k] / (d[j] * d[k])
        checks += 1
    return checks


# =============================================================================
# 3. Suite 2: Theorem 3 (Sharpness n <= 3) & Corollary 4 (2x2 DMC, BSC/BEC)
# =============================================================================

def verify_theorem_3_and_cor_4():
    rng = random.Random(20261211)
    checks = 0

    # (a) Explicit G_{3,uniq}
    G3u = to_frac_mat([[1, 0, 1], [0, 1, 1], [0, 0, 1]])
    A3u = gram_matrix(G3u)
    P3u, det3u = mat_inv_and_det(A3u)
    assert mat_eq(A3u, to_frac_mat([[1, 0, 1], [0, 1, 1], [1, 1, 3]]))
    assert mat_eq(P3u, to_frac_mat([[2, 1, -1], [1, 2, -1], [-1, -1, 1]]))
    x1, _ = direct_col_projection(G3u, 0)
    x2, _ = direct_col_projection(G3u, 1)
    x3, r3 = direct_col_projection(G3u, 2)
    assert x1 == [F(-1, 2), F(1, 2)]
    assert x2 == [F(-1, 2), F(1, 2)]
    assert x3 == [F(1), F(1)]
    assert r3 == F(1)
    checks += 1

    # (b) Adversarial edge cases for n = 3: exact ties (2-way and 3-way), zeros, near-collinear
    edge_G3 = [
        # 3-way tie: orthogonal columns
        [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        # 3-way tie: symmetric simplex
        [[2, 1, 1], [1, 2, 1], [1, 1, 2]],
        # 2-way tie for minimum inner product (a12 = a13 = 0 < a23)
        [[1, 0, 0], [0, 1, 1], [0, 0, 1]],
        # 2-way tie for minimum nonzero inner product
        [[2, 1, 1], [0, 2, 1], [0, 0, 1]],
        # Near-collinear columns with huge entries
        [[1000, 1000, 1000], [1, 0, 0], [0, 1, 2]],
        # Boundary zero-heavy rectangular 5x3
        [[1, 0, 0], [0, 1, 0], [1, 1, 1], [0, 0, 1], [0, 0, 0]],
        # Exact equality a12 = a13 * a23 (so P12 = 0, boundary of uniqueness!)
        [[1, 0, 1], [0, 1, 1], [1, 1, 2]],  # Wait: check rank -> col3 = col1+col2, skip if singular
        [[1, 0, 1], [0, 1, 1], [1, 1, 2], [0, 0, 1]],
    ]
    for raw in edge_G3:
        G = to_frac_mat(raw)
        A = gram_matrix(G)
        P, detA = mat_inv_and_det(A)
        if detA == 0:
            continue
        # Check EVERY minimizer pair (i0, j0) of a_{ij}^2 = A_{ij}^2 / (A_{ii} A_{jj})
        pairs = [(0, 1), (0, 2), (1, 2)]
        sq_vals = {p: (A[p[0]][p[1]] ** 2) / (A[p[0]][p[0]] * A[p[1]][p[1]]) for p in pairs}
        mval = min(sq_vals.values())
        for (i0, j0), val in sq_vals.items():
            if val == mval:
                kstar = 3 - i0 - j0
                xk, _ = direct_col_projection(G, kstar)
                assert all(v >= 0 for v in xk), f"n=3 tie failure on {raw}, k*={kstar}: {xk}"
                # Check strict uniqueness condition: a_{i0 j0} < a_{i0 k*} a_{j0 k*}
                # Since all A_{ij} >= 0, this is equivalent to A_{i0 j0} * A_{k* k*} < A_{i0 k*} * A_{j0 k*}
                if A[i0][j0] * A[kstar][kstar] < A[i0][kstar] * A[j0][kstar]:
                    for other in (i0, j0):
                        xo, _ = direct_col_projection(G, other)
                        assert min(xo) < 0, f"Uniqueness claim failed on {raw}"
        checks += 1

    # (c) Random n = 2 and n = 3 matrices (sparse and dense)
    for _ in range(500):
        m = rng.randint(2, 6)
        while True:
            G = [[F(rng.randint(0, 5)) for _ in range(2)] for _ in range(m)]
            _, detA = mat_inv_and_det(gram_matrix(G))
            if detA != 0:
                break
        x0, _ = direct_col_projection(G, 0)
        x1, _ = direct_col_projection(G, 1)
        assert x0[0] >= 0 and x1[0] >= 0
        checks += 1

    for _ in range(2000):
        m = rng.randint(3, 7)
        while True:
            # Bias toward zeros to stress boundary cases
            G = [
                [F(0 if rng.random() < 0.4 else rng.randint(1, 7)) for _ in range(3)]
                for _ in range(m)
            ]
            A = gram_matrix(G)
            _, detA = mat_inv_and_det(A)
            if detA != 0:
                break
        pairs = [(0, 1), (0, 2), (1, 2)]
        sq_vals = {p: (A[p[0]][p[1]] ** 2) / (A[p[0]][p[0]] * A[p[1]][p[1]]) for p in pairs}
        mval = min(sq_vals.values())
        for (i0, j0), val in sq_vals.items():
            if val == mval:
                kstar = 3 - i0 - j0
                xk, _ = direct_col_projection(G, kstar)
                assert all(v >= 0 for v in xk)
                if A[i0][j0] * A[kstar][kstar] < A[i0][kstar] * A[j0][kstar]:
                    for other in (i0, j0):
                        xo, _ = direct_col_projection(G, other)
                        assert min(xo) < 0
        checks += 1

    # (d) Corollary 4: BSC(p) and BEC(eps)^T formulas, plus audit of 2x3 BEC(eps) rank
    for p in [F(1, 10), F(1, 5), F(1, 3), F(3, 7)]:
        BSC = [[1 - p, p], [p, 1 - p]]
        x0, _ = direct_col_projection(BSC, 0)
        x1, _ = direct_col_projection(BSC, 1)
        expected = 2 * p * (1 - p) / (p * p + (1 - p) * (1 - p))
        assert x0 == [expected] and x1 == [expected] and expected > 0
        checks += 1

    for eps in [F(1, 10), F(1, 3), F(1, 2), F(4, 5)]:
        BEC_row_stoch = [[1 - eps, eps, F(0)], [F(0), eps, 1 - eps]]
        assert mat_dims(BEC_row_stoch) == (2, 3)
        # Verify 2x3 BEC(eps) has linearly dependent columns (rank 2, 3 columns)
        _, det_bec = mat_inv_and_det(gram_matrix(BEC_row_stoch))
        assert det_bec == 0, "2x3 BEC(eps) must have linearly dependent columns"
        BEC_T = mat_transpose(BEC_row_stoch)
        assert mat_dims(BEC_T) == (3, 2) and is_col_stochastic(BEC_T)
        x0, _ = direct_col_projection(BEC_T, 0)
        x1, _ = direct_col_projection(BEC_T, 1)
        expected = (eps * eps) / ((1 - eps) ** 2 + eps * eps)
        assert x0 == [expected] and x1 == [expected] and expected > 0
        checks += 1

    return checks


# =============================================================================
# 4. Suite 3: Theorem 5 & Table 1 (All 7 minimal n = 4 witnesses)
# =============================================================================

def verify_theorem_5():
    checks = 0
    # 1. G4
    G4 = to_frac_mat([
        [1, 0, 0, 1],
        [1, 1, 0, 0],
        [0, 1, 1, 0],
        [0, 0, 1, 2],
    ])
    G4_inv, det_G4 = mat_inv_and_det(G4)
    assert det_G4 == 1
    G4_inv_expected = to_frac_mat([
        [2, -1, 1, -1],
        [-2, 2, -1, 1],
        [2, -2, 2, -1],
        [-1, 1, -1, 1],
    ])
    assert mat_eq(G4_inv, G4_inv_expected)
    assert mat_vec(G4_inv, [F(1)] * 4) == [F(1), F(0), F(1), F(0)]

    A4 = gram_matrix(G4)
    P4, det_A4 = mat_inv_and_det(A4)
    assert det_A4 == 1
    assert mat_eq(A4, to_frac_mat([
        [2, 1, 0, 1],
        [1, 2, 1, 0],
        [0, 1, 2, 2],
        [1, 0, 2, 5],
    ]))
    assert mat_eq(P4, to_frac_mat([
        [7, -8, 9, -5],
        [-8, 10, -11, 6],
        [9, -11, 13, -7],
        [-5, 6, -7, 4],
    ]))
    expected_xhats_G4 = [
        [F(8, 7), F(-9, 7), F(5, 7)],
        [F(4, 5), F(11, 10), F(-3, 5)],
        [F(-9, 13), F(11, 13), F(7, 13)],
        [F(5, 4), F(-3, 2), F(7, 4)],
    ]
    for k in range(4):
        xk, _ = direct_col_projection(G4, k)
        assert xk == expected_xhats_G4[k]
    checks += 1

    # 2. G4+ = 100 G4 + J4
    G4p = mat_add(mat_scale(F(100), G4), mat_ones(4, 4))
    assert all(x > 0 for row in G4p for x in row)
    _, det_G4p = mat_inv_and_det(G4p)
    assert det_G4p == F(102_000_000)
    full_xhats_G4p = [direct_col_projection(G4p, k)[0] for k in range(4)]
    # Verify remaining coordinates on cols 2 & 4 stay strictly positive (confirming -3/5 and -3/2 are minima)
    assert full_xhats_G4p[1] == [F(271, 340), F(373, 340), F(-3, 5)]
    assert full_xhats_G4p[3] == [F(127, 102), F(-3, 2), F(89, 51)]
    mins_G4p = [min(xk) for xk in full_xhats_G4p]
    assert mins_G4p == [F(-46462, 36109), F(-3, 5), F(-46462, 67219), F(-3, 2)]
    checks += 1

    # 3. W4 = G4 diag(1/2, 1/2, 1/2, 1/3)
    D_W4 = [[F(1, 2) if i == j and i < 3 else (F(1, 3) if i == j == 3 else F(0)) for j in range(4)] for i in range(4)]
    W4 = mat_mul(G4, D_W4)
    assert is_col_stochastic(W4)
    mins_W4 = [min(direct_col_projection(W4, k)[0]) for k in range(4)]
    assert mins_W4 == [F(-9, 7), F(-9, 10), F(-9, 13), F(-1)]
    checks += 1

    # 4. W4+ = G4+ diag(1/204, 1/204, 1/204, 1/304)
    D_W4p = [[F(1, 204) if i == j and i < 3 else (F(1, 304) if i == j == 3 else F(0)) for j in range(4)] for i in range(4)]
    W4p = mat_mul(G4p, D_W4p)
    assert is_col_stochastic(W4p) and all(x > 0 for row in W4p for x in row)
    mins_W4p = [min(direct_col_projection(W4p, k)[0]) for k in range(4)]
    assert mins_W4p == [F(-46462, 36109), F(-76, 85), F(-46462, 67219), F(-153, 152)]
    checks += 1

    # 5. W4^(2/3) = (2/3) I4 + (1/3) C4
    C4 = cyclic_shift(4)
    W4c = mat_add(mat_scale(F(2, 3), mat_eye(4)), mat_scale(F(1, 3), C4))
    assert is_doubly_stochastic(W4c)
    # Audit check: NOT a symmetric matrix, IS a symmetric DMC (Cover-Thomas / ZT14 Def 6)
    assert not is_matrix_symmetric(W4c), "W4^(2/3) is NOT a symmetric matrix!"
    assert is_dmc_symmetric(W4c), "W4^(2/3) IS a symmetric DMC (ZT14 Def 6)"
    P_W4c, _ = mat_inv_and_det(gram_matrix(W4c))
    circ_row = [F(17, 5), F(-10, 5), F(8, 5), F(-10, 5)]
    P_W4c_exp = [[circ_row[(j - i) % 4] for j in range(4)] for i in range(4)]
    assert mat_eq(P_W4c, P_W4c_exp)
    for k in range(4):
        xk, _ = direct_col_projection(W4c, k)
        # In cyclic offset order (k+1, k+2, k+3) mod 4, coords are (10/17, -8/17, 10/17).
        # In increasing-index order j in {0,1,2,3}\{k}, cols 2 & 3 (k=1,2) differ:
        if k in (0, 3):
            assert xk == [F(10, 17), F(-8, 17), F(10, 17)]
        elif k == 1:
            assert xk == [F(10, 17), F(10, 17), F(-8, 17)]
        else:
            assert xk == [F(-8, 17), F(10, 17), F(10, 17)]
    checks += 1

    # 6. W4_tilde = (99/100) W4^(2/3) + (1/400) J4
    W4t = mat_add(mat_scale(F(99, 100), W4c), mat_scale(F(1, 400), mat_ones(4, 4)))
    assert is_doubly_stochastic(W4t) and all(x > 0 for row in W4t for x in row)
    vals = {x for row in W4t for x in row}
    assert vals == {F(265, 400), F(133, 400), F(1, 400)}
    for k in range(4):
        xk, _ = direct_col_projection(W4t, k)
        assert min(xk) == F(-7089, 15089), f"Got {min(xk)}"
    checks += 1

    # 7. 16x4 G_dict(W4^(2/3))
    cols = [vec_stack_cols(mat_mul(W4c, mat_pow(C4, j))) for j in range(4)]
    Gdict4 = mat_from_cols(cols)
    assert mat_dims(Gdict4) == (16, 4)
    assert mat_eq(gram_matrix(Gdict4), mat_scale(F(4), gram_matrix(W4c)))
    for k in range(4):
        xk, _ = direct_col_projection(Gdict4, k)
        assert min(xk) == F(-8, 17)
    checks += 1

    return checks


# =============================================================================
# 5. Suite 4: Theorems 6, 7, 8, Corollary 9, & Table 2
# =============================================================================

def verify_infinite_families():
    checks = 0

    # --- Theorem 6: Odd n = 5..19 ---
    for n in range(5, 20, 2):
        Cn = cyclic_shift(n)
        Gn = mat_add(mat_eye(n), Cn)
        Wn = mat_scale(F(1, 2), Gn)
        assert is_doubly_stochastic(Wn)
        assert not is_matrix_symmetric(Wn)
        assert is_dmc_symmetric(Wn)

        Gn_inv, det_Gn = mat_inv_and_det(Gn)
        assert det_Gn == F(2)
        _, det_Wn = mat_inv_and_det(Wn)
        assert det_Wn == F(2, 2 ** n)

        # Check eq. (9) exact inverse
        for i in range(n):
            for j in range(n):
                exp = F((-1) ** ((i - j) % n), 2)
                assert Gn_inv[i][j] == exp

        # Check eq. (10) exact Gram inverse
        Pn, _ = mat_inv_and_det(gram_matrix(Gn))
        for i in range(n):
            for j in range(n):
                d = (i - j) % n
                exp = F(((-1) ** d) * (n - 2 * d), 4)
                assert Pn[i][j] == exp

        # Check eq. (11) projection coords, residual, negative count, min
        for k in range(n):
            xk, res2 = direct_col_projection(Wn, k)
            assert res2 == F(1, n)
            # Map back to full indices
            j_list = [j for j in range(n) if j != k]
            xmap = dict(zip(j_list, xk))
            for d in range(1, n):
                idx = (k + d) % n
                assert xmap[idx] == F(((-1) ** (d + 1)) * (n - 2 * d), n)
            neg_count = sum(1 for v in xk if v < 0)
            assert neg_count == 2 * ((n - 1) // 4)
            assert min(xk) == F(-(n - 4), n)
        checks += 1

    # --- Theorem 7: Even n = 4..18 ---
    for n in range(4, 20, 2):
        Cn = cyclic_shift(n)
        Gn = mat_add(mat_eye(n), Cn)
        Gn[n - 1][n - 1] += F(1)

        Gn_inv, det_Gn = mat_inv_and_det(Gn)
        assert det_Gn == F(1)

        # Check eq. (12) exact integer inverse
        for i in range(n):
            for j in range(n):
                c_ij = 2 if (0 <= j <= i <= n - 2) else 1
                assert Gn_inv[i][j] == F(((-1) ** (i + j)) * c_ij)

        # Check eq. (13) exact integer Gram inverse
        Pn, _ = mat_inv_and_det(gram_matrix(Gn))
        for i in range(n):
            for k in range(n):
                a, b = min(i, k), max(i, k)
                if b <= n - 2:
                    mag = n + 3 + 2 * a + b
                elif a <= n - 2 and b == n - 1:
                    mag = n + 1 + a
                else:
                    mag = n
                assert Pn[i][k] == F(((-1) ** (i + k)) * mag)

        # Check negative count and extrema eq. (14)
        col_mins = []
        for k in range(n):
            xk, _ = direct_col_projection(Gn, k)
            j_list = [j for j in range(n) if j != k]
            neg_indices = [j for j, v in zip(j_list, xk) if v < 0]
            assert neg_indices == [j for j in range(n) if j != k and (j % 2) == (k % 2)]
            assert len(neg_indices) == n // 2 - 1
            col_mins.append(min(xk))
        assert max(col_mins) == F(-(2 * n - 5), 2 * n - 3)
        assert min(col_mins) == F(-(2 * n - 2), n)
        # Verify the upper bounds omitted from proof of Thm 7(c) (line 577):
        for k in range(0, n - 3, 2):  # even k <= n-4
            assert F(2 * n + 1 + 2 * k, n + 3 + 3 * k) < F(2 * n - 2, n)
        for k in range(1, n - 4, 2):  # odd k <= n-5
            assert F(2 * n + 2 * k, n + 3 + 3 * k) < F(2 * n - 2, n)
        checks += 1

    # --- Theorem 8: Unified family W_n^(alpha) for n = 4..12, BOTH alpha < 1/2 and alpha > 1/2 ---
    alphas = [F(1, 5), F(1, 3), F(2, 5), F(3, 5), F(2, 3), F(4, 5)]
    for n in range(4, 13):
        Cn = cyclic_shift(n)
        for alpha in alphas:
            W = mat_add(mat_scale(alpha, mat_eye(n)), mat_scale(1 - alpha, Cn))
            W_comp = mat_add(mat_scale(1 - alpha, mat_eye(n)), mat_scale(alpha, Cn))
            assert is_doubly_stochastic(W)
            # Check Gram symmetry W^(1-alpha)^T W^(1-alpha) == W^(alpha)^T W^(alpha)
            assert mat_eq(gram_matrix(W), gram_matrix(W_comp))

            # Check eq. (13) and (14) for ALL alpha != 1/2 (not just alpha > 1/2!)
            r = (1 - alpha) / alpha
            W_inv, det_W = mat_inv_and_det(W)
            assert det_W != 0
            denom_inv = alpha * (1 - (-r) ** n)
            for i in range(n):
                for j in range(n):
                    d = (i - j) % n
                    assert W_inv[i][j] == ((-r) ** d) / denom_inv

            P, _ = mat_inv_and_det(gram_matrix(W))
            denom_P = (alpha ** 2) * ((1 - (-r) ** n) ** 2) * (1 - r * r)
            for i in range(n):
                for j in range(n):
                    d = (i - j) % n
                    num = ((-1) ** d) * (r ** d) * (1 - r ** (2 * (n - d))) + (
                        (-1) ** (n - d)
                    ) * (r ** (n - d)) * (1 - r ** (2 * d))
                    assert P[i][j] == num / denom_P

            # Check P_{(k+2) mod n, k} > 0 and x_hat < 0 on every column
            for k in range(n):
                assert P[(k + 2) % n][k] > 0
                xk, _ = direct_col_projection(W, k)
                j_list = [j for j in range(n) if j != k]
                xmap = dict(zip(j_list, xk))
                assert xmap[(k + 2) % n] < 0
            checks += 1

        # Also check strictly positive doubly stochastic perturbation for one alpha
        alpha = F(2, 3)
        W = mat_add(mat_scale(alpha, mat_eye(n)), mat_scale(1 - alpha, Cn))
        eps = F(1, 100)
        Wp = mat_add(mat_scale(1 - eps, W), mat_scale(eps / n, mat_ones(n, n)))
        assert is_doubly_stochastic(Wp) and all(x > 0 for row in Wp for x in row)
        for k in range(n):
            xk, _ = direct_col_projection(Wp, k)
            assert min(xk) < 0
        checks += 1

    # --- Corollary 9: Channel-inclusion dictionary G_dict for n = 4, 5, 6, 7 ---
    for n, alpha in [(4, F(2, 3)), (5, F(1, 2)), (5, F(3, 5)), (6, F(2, 3)), (7, F(1, 2))]:
        Cn = cyclic_shift(n)
        K1 = mat_add(mat_scale(alpha, mat_eye(n)), mat_scale(1 - alpha, Cn))
        cols = [vec_stack_cols(mat_mul(K1, mat_pow(Cn, j))) for j in range(n)]
        Gdict = mat_from_cols(cols)
        assert mat_dims(Gdict) == (n * n, n)
        assert mat_eq(gram_matrix(Gdict), mat_scale(F(n), gram_matrix(K1)))
        for k in range(n):
            xk_d, _ = direct_col_projection(Gdict, k)
            xk_1, _ = direct_col_projection(K1, k)
            assert xk_d == xk_1 and min(xk_d) < 0

        # Also verify strict inclusion K2 subset K1 for a strict convex combination g > 0
        g = [F(j + 1, n * (n + 1) // 2) for j in range(n)]
        assert sum(g) == 1 and all(v > 0 for v in g)
        K2 = [[F(0)] * n for _ in range(n)]
        for j in range(n):
            K2 = mat_add(K2, mat_scale(g[j], mat_mul(K1, mat_pow(Cn, j))))
        assert is_doubly_stochastic(K2)
        # First rows v1, v2: check v1 does NOT majorize? No: v2 prec v1 (so K2 <= K1), and v1 NOT prec v2 (so K1 not<= K2)
        v1_sorted = sorted(K1[0], reverse=True)
        v2_sorted = sorted(K2[0], reverse=True)
        # Partial sums of v1 >= v2 (v2 prec v1)
        assert all(sum(v1_sorted[:t]) >= sum(v2_sorted[:t]) for t in range(1, n + 1))
        # Strict failure of v1 prec v2 at t = 2: sum(v1[:2]) = 1 > sum(v2[:2]) since v2 > 0
        assert sum(v1_sorted[:2]) == 1 and sum(v2_sorted[:2]) < 1
        checks += 1

    return checks


# =============================================================================
# 6. Suite 5: Proposition 10 & Adversarial Torture Test of Theorem 11
# =============================================================================

def run_peeling_chain(G, y, tie_selector="first"):
    """
    Execute Theorem 11's minimum-residual peeling rule over exact Q and verify
    every assertion of Theorem 11(a) and (b).
    tie_selector in {'first', 'last', 'all_on_first_step'}.
    """
    m, n = mat_dims(G)
    h = mat_vec(G, y)
    strict_pos_y = all(v > 0 for v in y)

    # First-step test across ALL tied minimizers if requested
    A0 = gram_matrix(G)
    P0, det0 = mat_inv_and_det(A0)
    assert det0 != 0
    scores0 = [(y[k] * y[k]) / P0[k][k] for k in range(n)]
    min_score0 = min(scores0)
    tied_ks = [k for k in range(n) if scores0[k] == min_score0]
    assert len(tied_ks) >= 1

    for kstar in tied_ks:
        Gmk = mat_drop_col(G, kstar)
        xk = ls_solve(Gmk, h)
        # Verify linear formula (16) and residual formula (17)
        j_list = [j for j in range(n) if j != kstar]
        xk_formula = [y[j] - y[kstar] * P0[j][kstar] / P0[kstar][kstar] for j in j_list]
        assert xk == xk_formula
        res_k = vec_sub(h, mat_vec(Gmk, xk))
        assert vec_norm2_sq(res_k) == scores0[kstar]
        if strict_pos_y:
            assert all(v > 0 for v in xk), f"Strict positivity violated at k*={kstar}: {xk}"
        else:
            assert all(v >= 0 for v in xk), f"Nonnegativity violated at k*={kstar}: {xk}"

    # Build full peeling order pi by iterating part (a)
    cur_indices = list(range(n))
    cur_y = list(y)
    peeled_order_rev = []
    while len(cur_indices) > 1:
        Gcur = mat_from_cols([mat_col(G, idx) for idx in cur_indices])
        Pcur, detcur = mat_inv_and_det(gram_matrix(Gcur))
        assert detcur != 0
        scores = [(cur_y[i] * cur_y[i]) / Pcur[i][i] for i in range(len(cur_indices))]
        ms = min(scores)
        cands = [i for i, sc in enumerate(scores) if sc == ms]
        pick = cands[0] if tie_selector == "first" else cands[-1]
        peeled_order_rev.append(cur_indices[pick])
        Gnext = mat_drop_col(Gcur, pick)
        # Verify projection of h onto Gnext equals projection of Gcur*cur_y onto Gnext
        next_y = ls_solve(Gnext, h)
        next_y_sub = ls_solve(Gnext, mat_vec(Gcur, cur_y))
        assert next_y == next_y_sub
        if strict_pos_y:
            assert all(v > 0 for v in next_y)
        else:
            assert all(v >= 0 for v in next_y)
        cur_indices = [idx for i, idx in enumerate(cur_indices) if i != pick]
        cur_y = next_y
    peeled_order_rev.append(cur_indices[0])
    pi = list(reversed(peeled_order_rev))

    # Verify prefix chain t = 1..n and positive inner products (eq. 20)
    r_prev = list(h)
    for t in range(1, n + 1):
        Gpref = mat_from_cols([mat_col(G, idx) for idx in pi[:t]])
        gt = ls_solve(Gpref, h)
        rt = vec_sub(h, mat_vec(Gpref, gt))
        if strict_pos_y:
            assert all(v > 0 for v in gt), f"Prefix {t} not strictly positive: {gt}"
            col_t = mat_col(G, pi[t - 1])
            ip = vec_dot(r_prev, col_t)
            expected_ip = (vec_norm2_sq(r_prev) - vec_norm2_sq(rt)) / gt[t - 1]
            assert ip == expected_ip, f"IP formula mismatch: {ip} != {expected_ip}"
            assert ip > 0, f"IP not strictly positive: {ip}"
        else:
            assert all(v >= 0 for v in gt)
        r_prev = rt
    assert r_prev == [F(0)] * m
    return len(tied_ks)


def verify_prop_10_and_theorem_11():
    rng = random.Random(20261212)
    checks = 0

    # --- Proposition 10: Universal column failure on G4 and W5 with y = 10 e_k + 1 ---
    # AUDIT FINDING: for y = 10 e_k + 1, y_k = 11 (NOT 10!), so y_j + y_k * x_hat = 1 + 11 * x_hat!
    # On G4: max_k min_j = 1 + 11*(-3/5) = -28/5 (paper.tex line 700 erroneously writes 1 + 10*min <= -5).
    # On W5: min_j = 1 + 11*(-1/5) = -6/5 (paper.tex line 700 erroneously writes 1 + 10*(-1/5) = -1).
    G4 = to_frac_mat([[1, 0, 0, 1], [1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 2]])
    g4_mins = []
    for k in range(4):
        y = [F(11 if j == k else 1) for j in range(4)]
        xk = ls_solve(mat_drop_col(G4, k), mat_vec(G4, y))
        g4_mins.append(min(xk))
        assert min(xk) < 0
    assert max(g4_mins) == F(-28, 5), f"Expected -28/5 on G4, got {max(g4_mins)}"
    C5 = cyclic_shift(5)
    W5 = mat_scale(F(1, 2), mat_add(mat_eye(5), C5))
    for k in range(5):
        y = [F(11 if j == k else 1) for j in range(5)]
        xk = ls_solve(mat_drop_col(W5, k), mat_vec(W5, y))
        assert min(xk) == F(-6, 5) < 0, f"Expected -6/5 on W5, got {min(xk)}"
    checks += 2

    # --- Theorem 11 on Conjecture-1 counterexamples (G4, W5, G6, W4^(2/3), G_dict) ---
    C4 = cyclic_shift(4)
    W4c = mat_add(mat_scale(F(2, 3), mat_eye(4)), mat_scale(F(1, 3), C4))
    Gdict4 = mat_from_cols([vec_stack_cols(mat_mul(W4c, mat_pow(C4, j))) for j in range(4)])
    C6 = cyclic_shift(6)
    G6 = mat_add(mat_eye(6), C6)
    G6[5][5] += F(1)

    witness_mats = [G4, W5, W4c, Gdict4, G6]
    for G in witness_mats:
        _, n = mat_dims(G)
        # Adversarial y vectors: uniform, skewed (10 e_k + 1), extreme scale, zeros
        y_list = [
            [F(1)] * n,
            [F(11 if j == 0 else 1) for j in range(n)],
            [F(10 ** (3 * j)) for j in range(n)],
            [F(1 if j % 2 == 0 else 0) for j in range(n)],
            [F(0)] * n,
        ]
        for y in y_list:
            run_peeling_chain(G, y, "first")
            run_peeling_chain(G, y, "last")
            checks += 1

    # --- Adversarial EXACT ALL-WAY TIES: construct y_k = sqrt(P_kk) rationally! ---
    # For any circulant matrix (W4^(2/3), W5, W7), P_kk is CONSTANT across all k!
    # So y = (1, 1, ..., 1) creates an EXACT n-WAY TIE across ALL columns!
    # Also construct non-circulant matrices where P_kk are all perfect squares so y_k = sqrt(P_kk) gives an exact n-way tie!
    tied_count_W4c = run_peeling_chain(W4c, [F(1)] * 4)
    assert tied_count_W4c == 4, "Expected exact 4-way tie on W4^(2/3)"
    tied_count_W5 = run_peeling_chain(W5, [F(1)] * 5)
    assert tied_count_W5 == 5, "Expected exact 5-way tie on W5"
    checks += 2

    # Construct SIGNED matrix with exact all-way tie via rational P_kk = perfect squares:
    # Take any invertible matrix L; if G = (L^{-1})^T then P = (G^T G)^{-1} = L L^T,
    # whose diagonal entries are squared norms of rows of L! Pick rows of L with Pythagorean norms!
    L_pyth = to_frac_mat([
        [3, 4, 0, 0],     # norm^2 = 25 -> sqrt = 5
        [-5, 12, 0, 0],   # norm^2 = 169 -> sqrt = 13
        [0, 8, -15, 0],   # norm^2 = 289 -> sqrt = 17
        [2, -3, 6, 6],    # 4+9+36+36 = 85? Wait: use (2, -6, 3, 0) -> 49 -> sqrt = 7!
    ])
    L_pyth[3] = [F(2), F(-6), F(3), F(0)]
    # Ensure L_pyth is invertible by using a 4th Pythagorean quadruple (1, -2, 2, 0) -> wait need col 4 nonzero:
    # 1^2 + 2^2 + 4^2 + 2^2 = 25 -> sqrt = 5!
    L_pyth[3] = [F(1), F(-2), F(4), F(2)]
    L_inv, det_L = mat_inv_and_det(L_pyth)
    assert det_L != 0
    # G = L^{-1} gives G^T G = (L^{-1})^T L^{-1} = (L L^T)^{-1}, so P = L L^T
    # has diagonal [25, 169, 289, 25] -> y = [5, 13, 17, 5] gives EXACT 4-way tie!
    G_signed_tie = L_inv
    tied_signed = run_peeling_chain(G_signed_tie, [F(5), F(13), F(17), F(5)])
    assert tied_signed == 4, f"Expected 4-way tie on signed matrix, got {tied_signed}"
    checks += 1

    # --- Adversarial near-singular (ill-conditioned) signed & nonnegative matrices ---
    # Hilbert matrix H_5 (famous ill-conditioned SPD matrix!)
    H5 = [[F(1, i + j + 1) for j in range(5)] for i in range(5)]
    run_peeling_chain(H5, [F(1, 10 ** 6), F(10 ** 6), F(3, 7), F(1, 10 ** 9), F(10 ** 9)])
    # Signed near-singular Vandermonde-like matrix
    V5 = [[F(((-1) ** j) * ((i + 1) ** j), 1000) + F(1 if i == j else 0, 10 ** 8) for j in range(5)] for i in range(5)]
    run_peeling_chain(V5, [F(1), F(2), F(3), F(4), F(5)])
    checks += 2

    # --- 300 random signed matrices & 300 random nonnegative matrices (n = 2..6), including zeros ---
    for trial in range(600):
        n = rng.randint(2, 6)
        m = rng.randint(n, n + 3)
        signed = trial < 300
        while True:
            if signed:
                G = [[F(rng.randint(-6, 6)) for _ in range(n)] for _ in range(m)]
            else:
                G = [[F(rng.randint(0, 6)) for _ in range(n)] for _ in range(m)]
            _, detA = mat_inv_and_det(gram_matrix(G))
            if detA != 0:
                break
        if trial % 10 == 0:
            # Include zero coordinates
            y = [F(0 if rng.random() < 0.4 else rng.randint(1, 10)) for _ in range(n)]
        else:
            y = [F(rng.randint(1, 20), rng.randint(1, 7)) for _ in range(n)]
        run_peeling_chain(G, y, "first")
        checks += 1

    return checks


# =============================================================================
# 7. Suite 6: Verbatim Algorithm 2 Simulation (Original vs Repaired) + DMC Tests
# =============================================================================

def alg2_verbatim(A, h, s, eps, tie_break="first", repair_mode="none", max_iters=50000):
    """
    Exact rational implementation of Algorithm 2 from Zhang & Tepedelenlioglu
    (arXiv:1302.1484v1, p. 15, Lines 01-22).

    repair_mode:
      - "none": verbatim published pseudocode (exhibits the t = s defect)
      - "remark3": inner-loop check on Lines 09 & 15 (computing r_t inside inner loop)
      - "line18": literal one-line fix on Line 18 (only increment t if t < s or ||r_t||_inf < eps)
    """
    p, q = mat_dims(A)
    r = {0: list(h)}
    Lambda = [0] * (s + 1)  # 1-indexed: 1..s
    A_sel_cols = [None] * (s + 1)  # 1-indexed columns
    P = [[F(0)] * q for _ in range(s + 1)]  # 1-indexed rows 1..s
    g = {}
    t = 1
    t_act = 0

    def argmax_idx(row):
        best = max(row)
        cands = [j for j, v in enumerate(row) if v == best]
        return cands[0] if tie_break == "first" else cands[-1]

    trace = []
    while 1 <= t <= s and vec_inf_norm(r[t - 1]) >= eps:
        assert t_act < max_iters, "Exceeded max_iters in alg2_verbatim"
        if max(P[t]) <= 0 and min(P[t]) < 0:
            P[t] = [F(0)] * q
            t -= 1
        else:
            if all(x == 0 for x in P[t]):
                P[t] = [vec_dot(r[t - 1], mat_col(A, j)) for j in range(q)]
            g_t = [F(-1)] * t
            r_cand = None

            def inner_cond():
                if max(P[t]) <= 0:
                    return False
                if min(g_t) < 0:
                    return True
                if repair_mode == "remark3" and t == s and vec_inf_norm(r_cand) >= eps:
                    return True
                return False

            while inner_cond():
                lam = argmax_idx(P[t])
                Lambda[t] = lam
                A_sel_cols[t] = mat_col(A, lam)
                G_cur = mat_from_cols([A_sel_cols[i] for i in range(1, t + 1)])
                g_t = ls_solve(G_cur, h)
                r_cand = vec_sub(h, mat_vec(G_cur, g_t))
                P[t][lam] = F(-1)
                trace.append((t_act, t, lam + 1, list(g_t), list(r_cand)))

            g[t] = g_t
            failed_step = min(g_t) < 0 or (
                repair_mode == "remark3" and t == s and vec_inf_norm(r_cand) >= eps
            )
            if failed_step:
                P[t] = [F(0)] * q
                t -= 1
            else:
                G_cur = mat_from_cols([A_sel_cols[i] for i in range(1, t + 1)])
                r[t] = vec_sub(h, mat_vec(G_cur, g_t))
                if repair_mode == "line18":
                    if t < s or vec_inf_norm(r[t]) < eps:
                        t += 1
                else:
                    t += 1
        t_act += 1

    if t >= 1 and vec_inf_norm(r[t - 1]) < eps:
        f = 1
        s1 = t - 1
        return f, s1, Lambda[1 : s1 + 1], g.get(s1, []), r[s1], t_act, trace
    else:
        return 0, None, None, None, r.get(t - 1), t_act, trace


def verify_algorithm_2():
    checks = 0
    eps = F(1, 10 ** 6)

    # 1. Exact Remark 3 witness A_bug, h_bug, s = 2
    A_bug = to_frac_mat([
        [2, 1, 0],
        [2, 0, 1],
        [1, 0, 0],
    ])
    h_bug = [F(1), F(1), F(0)]

    # Test BOTH tie-break rules on verbatim Algorithm 2
    for tb in ("first", "last"):
        f, s1, lam, g_sol, r_fin, t_act, trace = alg2_verbatim(
            A_bug, h_bug, s=2, eps=eps, tie_break=tb, repair_mode="none"
        )
        assert f == 0, f"Expected verbatim Alg 2 to FAIL on A_bug (tie_break={tb})"
        # Verify step-by-step numbers in Remark 3
        assert trace[0][1] == 1 and trace[0][2] == 1
        assert trace[0][3] == [F(4, 9)]
        assert trace[0][4] == [F(1, 9), F(1, 9), F(-4, 9)]
        assert trace[1][1] == 2
        assert trace[1][3] == [F(2, 5), F(1, 5)]
        if tb == "first":
            assert trace[1][2] == 2
            assert trace[1][4] == [F(0), F(1, 5), F(-2, 5)]
        else:
            assert trace[1][2] == 3
            assert trace[1][4] == [F(1, 5), F(0), F(-2, 5)]
        checks += 1

    # Verify BOTH repair modes succeed on A_bug under both tie-break rules
    for mode in ("remark3", "line18"):
        for tb in ("first", "last"):
            f, s1, lam, g_sol, r_fin, t_act, _ = alg2_verbatim(
                A_bug, h_bug, s=2, eps=eps, tie_break=tb, repair_mode=mode
            )
            assert f == 1 and s1 == 2
            assert set(lam) == {1, 2}  # 0-indexed cols 1 and 2 (i.e. a_2 and a_3)
            assert g_sol == [F(1), F(1)]
            assert r_fin == [F(0), F(0), F(0)]
            checks += 1

    # 2. Bonus adversarial test: does the t = s bug ALSO occur on a COLUMN-STOCHASTIC matrix?
    # Construct a_2 = (8/10, 1/10, 1/10), a_3 = (1/10, 8/10, 1/10), a_1 = (5/10, 5/10, 0)
    # h = (1/2) a_2 + (1/2) a_3 = (9/20, 9/20, 2/20)
    A_stoch_bug = to_frac_mat([
        [F(1, 2), F(4, 5), F(1, 10)],
        [F(1, 2), F(1, 10), F(4, 5)],
        [F(0),    F(1, 10), F(1, 10)],
    ])
    assert is_col_stochastic(A_stoch_bug)
    h_stoch = [F(9, 20), F(9, 20), F(1, 10)]
    f_orig, _, _, _, _, _, _ = alg2_verbatim(A_stoch_bug, h_stoch, s=2, eps=eps, repair_mode="none")
    assert f_orig == 0, "Expected verbatim Alg 2 to fail even on column-stochastic A_stoch_bug"
    for mode in ("remark3", "line18"):
        f_fix, s1, lam, g_sol, r_fin, _, _ = alg2_verbatim(
            A_stoch_bug, h_stoch, s=2, eps=eps, repair_mode=mode
        )
        assert f_fix == 1 and s1 == 2 and set(lam) == {1, 2} and g_sol == [F(1, 2), F(1, 2)]
    checks += 1

    # 3. Test repaired Algorithm 2 on genuine Conjecture-1 counterexample dictionaries
    #    augmented with deceptive distractor columns!
    C4 = cyclic_shift(4)
    W4c = mat_add(mat_scale(F(2, 3), mat_eye(4)), mat_scale(F(1, 3), C4))
    Gdict4 = mat_from_cols([vec_stack_cols(mat_mul(W4c, mat_pow(C4, j))) for j in range(4)])
    # Add 2 distractor columns (e.g. convex combos / perturbed columns)
    y_true = [F(1, 10), F(2, 10), F(3, 10), F(4, 10)]
    h_dict = mat_vec(Gdict4, y_true)
    # Distractor strongly aligned with h_dict but outside span of wrong triples
    d1 = [h_dict[i] + (F(1, 5) if i == 0 else F(0)) for i in range(16)]
    d2 = [h_dict[i] + (F(1, 5) if i == 5 else F(0)) for i in range(16)]
    A_aug = mat_from_cols([d1, d2] + [mat_col(Gdict4, j) for j in range(4)])

    f_orig_d, _, _, _, _, _, _ = alg2_verbatim(A_aug, h_dict, s=4, eps=eps, repair_mode="none")
    for mode in ("remark3", "line18"):
        f_fix_d, s1, lam, g_sol, r_fin, _, _ = alg2_verbatim(
            A_aug, h_dict, s=4, eps=eps, repair_mode=mode
        )
        assert f_fix_d == 1 and vec_inf_norm(r_fin) < eps and all(v >= 0 for v in g_sol)
        # Reconstruct h_dict
        recon = [F(0)] * 16
        for idx, coeff in zip(lam, g_sol):
            recon = vec_add(recon, vec_scale(coeff, mat_col(A_aug, idx)))
        assert recon == h_dict
    checks += 1

    # 4. Also check Remark 1's claim that 2x3 DMCs already permit n = 4 failures!
    # Build a 2x3 row-stochastic K1 and look for 4 linearly independent pure (R, T) atoms violating Conjecture 1
    K1_2x3 = to_frac_mat([[F(3, 5), F(2, 5), F(0)], [F(0), F(1, 5), F(4, 5)]])
    # Pure 2x2 R matrices (4 of them) and pure 3x3 T matrices (27 of them)
    R_list = []
    for r0 in range(2):
        for r1 in range(2):
            R_list.append([[F(1 if j == r0 else 0) for j in range(2)], [F(1 if j == r1 else 0) for j in range(2)]])
    T_list = []
    for t0 in range(3):
        for t1 in range(3):
            for t2 in range(3):
                T_list.append([
                    [F(1 if j == t0 else 0) for j in range(3)],
                    [F(1 if j == t1 else 0) for j in range(3)],
                    [F(1 if j == t2 else 0) for j in range(3)],
                ])
    atom_cols = []
    seen = set()
    for R in R_list:
        RK = mat_mul(R, K1_2x3)
        for T in T_list:
            v = tuple(vec_stack_cols(mat_mul(RK, T)))
            if v not in seen:
                seen.add(v)
                atom_cols.append(list(v))
    # Search for a 4-column submatrix of 2x3 dictionary violating Conjecture 1
    found_2x3_fail = False
    rng = random.Random(42)
    for _ in range(300):
        idxs = rng.sample(range(len(atom_cols)), 4)
        G_sub = mat_from_cols([atom_cols[i] for i in idxs])
        P_sub, det_sub = mat_inv_and_det(gram_matrix(G_sub))
        if det_sub == 0:
            continue
        if all(any(P_sub[j][k] > 0 for j in range(4) if j != k) for k in range(4)):
            found_2x3_fail = True
            break
    assert found_2x3_fail, "Expected a 2x3 DMC dictionary 6x4 submatrix violating Conjecture 1"
    checks += 1

    # 5. 60-instance adversarial backtracking stress test of repaired Algorithm 2
    #    (covering s1 = s, s1 < s, duplicate columns, signed matrices, high-correlation distractors)
    rng_alg = random.Random(99999)
    orig_fail_count = 0
    for trial in range(60):
        p = rng_alg.randint(4, 6)
        s1 = rng_alg.randint(2, min(4, p))
        s_bound = s1 if trial % 2 == 0 else s1 + 1
        q = s1 + rng_alg.randint(2, 4)
        signed = trial >= 40
        while True:
            if signed:
                G_supp = [[F(rng_alg.randint(-4, 4)) for _ in range(s1)] for _ in range(p)]
            else:
                G_supp = [[F(rng_alg.randint(0, 5)) for _ in range(s1)] for _ in range(p)]
            _, det_s = mat_inv_and_det(gram_matrix(G_supp))
            if det_s != 0:
                break
        y_t = [F(rng_alg.randint(1, 5)) for _ in range(s1)]
        h_t = mat_vec(G_supp, y_t)
        cols_t = [mat_col(G_supp, j) for j in range(s1)]
        for d_idx in range(q - s1):
            if trial % 5 == 0 and d_idx == 0:
                cols_t.append(list(cols_t[0]))  # exact duplicate column
            elif d_idx == 0:
                cols_t.append([h_t[i] + F(1 if i == (trial % p) else 0) for i in range(p)])
            else:
                if signed:
                    cols_t.append([F(rng_alg.randint(-4, 4)) for _ in range(p)])
                else:
                    cols_t.append([F(rng_alg.randint(0, 5)) for _ in range(p)])
        rng_alg.shuffle(cols_t)
        A_t = mat_from_cols(cols_t)

        f0, _, _, _, _, _, _ = alg2_verbatim(A_t, h_t, s=s_bound, eps=eps, repair_mode="none")
        if f0 == 0:
            orig_fail_count += 1
        for mode in ("remark3", "line18"):
            f_m, s_out, lam_m, g_m, r_m, _, _ = alg2_verbatim(
                A_t, h_t, s=s_bound, eps=eps, repair_mode=mode
            )
            assert f_m == 1 and s_out <= s_bound and all(v >= 0 for v in g_m) and vec_inf_norm(r_m) < eps
        checks += 1
    assert orig_fail_count > 0, "Expected verbatim Alg 2 to fail on at least some hard instances"

    return checks


# =============================================================================
# Main Runner
# =============================================================================

def main():
    t0 = time.time()
    suites = [
        ("Suite 1 (Lemma 2: Schur, dual cone, scaling)", verify_lemma_2),
        ("Suite 2 (Thm 3 sharpness n<=3 & Cor 4 audit)", verify_theorem_3_and_cor_4),
        ("Suite 3 (Thm 5 & Table 1: all 7 n=4 witnesses)", verify_theorem_5),
        ("Suite 4 (Thms 6-8, Cor 9, Table 2: all n>=4)", verify_infinite_families),
        ("Suite 5 (Prop 10 & Thm 11 adversarial torture)", verify_prop_10_and_theorem_11),
        ("Suite 6 (Rem 3 Alg 2 verbatim vs repaired + 2x3 DMC)", verify_algorithm_2),
    ]
    total = 0
    for name, fn in suites:
        ts = time.time()
        c = fn()
        dt = time.time() - ts
        total += c
        print(f"[PASS] {name}: {c} checks in {dt:.2f}s")
    print(f"ALL SUITES PASSED: {total} exact-rational checks in {time.time() - t0:.2f}s (0 errors)")


if __name__ == "__main__":
    main()
