#!/usr/bin/env python3
"""
Clean-Room Exact-Arithmetic Verification Suite
==============================================
Target: Yuan Zhang and Cihan Tepedelenlioglu,
  "Analytical and Numerical Characterizations of Shannon Ordering for Discrete
   Memoryless Channels", IEEE Trans. Inf. Theory 60(1) (2014), 72-83
  (DOI: 10.1109/TIT.2013.2284771; arXiv:1302.1484v1, Feb. 2013), Conjecture 1
  (Sec. V, p. 16), Theorem 7 (p. 16), Algorithm 2 (pp. 14-15), and Appendix H
  (pp. 25-29).

Dependency policy: Pure Python standard library only (fractions.Fraction exact
rational arithmetic throughout; zero third-party packages, zero floating-point
tolerances).

Verified results (numbered to match paper.tex):
  Suite 1: Block-inverse / Schur-complement identity, dual-cone Gram identity,
           and positive column-scaling invariance (Lemma 2).
  Suite 2: Minimal 4x4 witnesses over Q: unimodular G_4 (det = 1), strictly
           positive 100*G_4 + J_4, column-stochastic W_4 and W_4^+, doubly
           stochastic symmetric circulant W_4^(2/3) and strictly positive
           doubly stochastic perturbation, plus exact 16x4 channel-inclusion
           dictionary G_dict(W_4^(2/3)) (Theorem 5).
  Suite 3: Closed-form doubly stochastic circulant family W_n = (I_n + C_n)/2
           for all odd n = 5, 7, 9, 11, 13, 15 (exact G_n^{-1}, exact Gram
           inverse P_{ij} = (-1)^d (n - 2d)/4, exact projection coordinate
           -(n - 4)/n < 0, exact negative-entry count 2*floor((n-1)/4),
           strictly positive doubly stochastic perturbations, and 25x5
           channel-inclusion dictionary for W_5) (Theorem 6, Corollary 9).
  Suite 4: Closed-form unimodular (det = 1) family G_n = I_n + C_n + E_{n-1,n-1}
           for even n = 4, 6, 8, 10, 12 (exact G_n^{-1}, exact integer P_n,
           strictly negative coordinate at (k+2) mod n for every column, exact
           extrema) AND unified doubly stochastic circulant family
           W_n^(a) = a*I_n + (1-a)*C_n across all n = 4..12 and rational a in
           {2/3, 3/5, 3/4} (Theorems 7 and 8).
  Suite 5: Exact sharpness theorem for n <= 3 constructively verified over Q on
           12,000 random full-column-rank nonnegative matrices (2,000 with n=2,
           10,000 with n=3 across m=3..8), plus unique-column n=3 boundary
           witness and exact BSC/BEC channel controls (Theorem 3, Corollary 4).
  Suite 6: Exact impact on Theorem 7, Appendix H (Lemmas 2 & 3), and Algorithm 2:
           (a) universal-column failure on G_4 and W_5 (Proposition 10);
           (b) unconditional exact-rational proof verification of Lemmas 2 & 3
               via minimum-residual peeling k* = argmin(y_k^2 / P_{kk}) across
               structured witnesses and 1,000 random matrices (500 nonnegative
               + 500 signed) (Theorem 11);
           (c) exact Algorithm 2 execution on G_4, W_5, G_dict, and exact 3x3
               boundary witness for the t = s termination defect plus its fix
               (Remark 3).
"""

from __future__ import annotations

from fractions import Fraction
import random
import sys
import time


# ---------------------------------------------------------------------------
# Exact rational linear algebra primitives (pure stdlib + fractions.Fraction)
# ---------------------------------------------------------------------------

def frac_mat(rows) -> list[list[Fraction]]:
    return [[Fraction(x) for x in row] for row in rows]


def mat_t(A: list[list[Fraction]]) -> list[list[Fraction]]:
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, n = len(A), len(B), len(B[0])
    assert len(A[0]) == k
    BT = mat_t(B)
    return [
        [sum((A[i][r] * BT[j][r] for r in range(k)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def mat_vec(A: list[list[Fraction]], x: list[Fraction]) -> list[Fraction]:
    return [sum((row[j] * x[j] for j in range(len(x))), Fraction(0)) for row in A]


def dot_q(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def mat_det(A: list[list[Fraction]]) -> Fraction:
    """Exact determinant over Q via Gaussian elimination."""
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if M[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        pv = M[c][c]
        det *= pv
        for r in range(c + 1, n):
            if M[r][c] != 0:
                fac = M[r][c] / pv
                for j in range(c + 1, n):
                    M[r][j] -= fac * M[c][j]
    return det


def mat_inv(A: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact matrix inverse over Q via Gauss-Jordan elimination."""
    n = len(A)
    aug = [
        [Fraction(A[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if aug[r][c] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix")
        if piv != c:
            aug[c], aug[piv] = aug[piv], aug[c]
        inv_pv = Fraction(1) / aug[c][c]
        aug[c] = [v * inv_pv for v in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [aug[r][j] - fac * aug[c][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def solve_q(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    """Exact linear solve A x = b over Q."""
    n = len(A)
    aug = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if aug[r][c] != 0), None)
        if piv is None:
            raise ValueError("Singular system")
        if piv != c:
            aug[c], aug[piv] = aug[piv], aug[c]
        inv_pv = Fraction(1) / aug[c][c]
        row_c = [v * inv_pv for v in aug[c]]
        aug[c] = row_c
        for r in range(n):
            if r != c and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [aug[r][j] - fac * row_c[j] for j in range(n + 1)]
    return [aug[i][n] for i in range(n)]


def exact_ls(G: list[list[Fraction]], h: list[Fraction]) -> list[Fraction]:
    """Exact unconstrained least-squares solution argmin_x ||h - G x||_2^2 over Q."""
    GT = mat_t(G)
    GtG = mat_mul(GT, G)
    Gth = mat_vec(GT, h)
    return solve_q(GtG, Gth)


def exact_col_projection(G: list[list[Fraction]], k: int) -> tuple[list[Fraction], Fraction]:
    """Return (x_hat^{(k)}, residual_norm_sq) for column k projected onto G_{-k}."""
    m, n = len(G), len(G[0])
    Gk = [[G[i][j] for j in range(n) if j != k] for i in range(m)]
    gk = [G[i][k] for i in range(m)]
    xh = exact_ls(Gk, gk)
    proj = mat_vec(Gk, xh)
    res = [gk[i] - proj[i] for i in range(m)]
    return xh, dot_q(res, res)


def is_identity(M: list[list[Fraction]]) -> bool:
    n = len(M)
    return all(M[i][j] == (1 if i == j else 0) for i in range(n) for j in range(n))


def channel_inclusion_dict_circulant(W: list[list[Fraction]]) -> list[list[Fraction]]:
    """
    Build the n^2 x n channel-inclusion dictionary submatrix
    G_dict = [vec(W), vec(W C_n), ..., vec(W C_n^{n-1})],
    where vec stacks columns of an n x n row-stochastic matrix (matching
    Section V of Zhang and Tepedelenlioglu, arXiv:1302.1484v1).
    """
    n = len(W)
    cols = []
    for shift in range(n):
        # Right-multiplication by C_n^shift cyclically permutes columns
        M = [[W[r][(c - shift) % n] for c in range(n)] for r in range(n)]
        vec = [M[r][c] for c in range(n) for r in range(n)]
        cols.append(vec)
    return [[cols[j][i] for j in range(n)] for i in range(n * n)]


# ---------------------------------------------------------------------------
# Suite 1: Schur-complement / block-inverse & scaling identities (Lemma 1)
# ---------------------------------------------------------------------------

def suite_1_schur_and_scaling() -> int:
    rng = random.Random(202601)
    checks = 0
    for n in range(2, 7):
        for m in [n, n + 2]:
            for _ in range(5):
                while True:
                    G = frac_mat([[rng.randint(0, 5) for _ in range(n)] for _ in range(m)])
                    A = mat_mul(mat_t(G), G)
                    if mat_det(A) != 0:
                        break
                P = mat_inv(A)
                # Dual basis U = G P has U^T G = I_n and U^T U = P
                U = mat_mul(G, P)
                assert is_identity(mat_mul(mat_t(U), G))
                UtU = mat_mul(mat_t(U), U)
                assert all(UtU[i][j] == P[i][j] for i in range(n) for j in range(n))

                # Verify (x_hat^{(k)})_j == -P_{jk}/P_{kk} and ||r_k||_2^2 == 1/P_{kk}
                for k in range(n):
                    assert P[k][k] > 0
                    xh, res_sq = exact_col_projection(G, k)
                    others = [j for j in range(n) if j != k]
                    for idx, j in enumerate(others):
                        assert xh[idx] == -P[j][k] / P[k][k]
                    assert res_sq == Fraction(1) / P[k][k]

                # Positive column scaling D = diag(d_1, ..., d_n)
                d = [Fraction(rng.randint(1, 7), rng.randint(1, 5)) for _ in range(n)]
                GD = [[G[i][j] * d[j] for j in range(n)] for i in range(m)]
                PD = mat_inv(mat_mul(mat_t(GD), GD))
                for i in range(n):
                    for j in range(n):
                        assert PD[i][j] == P[i][j] / (d[i] * d[j])
                for k in range(n):
                    xh_orig, _ = exact_col_projection(G, k)
                    xh_scaled, _ = exact_col_projection(GD, k)
                    others = [j for j in range(n) if j != k]
                    for idx, j in enumerate(others):
                        assert xh_scaled[idx] == (d[k] / d[j]) * xh_orig[idx]
                checks += 1
    print(f"[PASS] Suite 1 (Lemma 2): Schur-complement, dual-cone Gram, and column-scaling identities certified on {checks}/{checks} exact rational matrices (n=2..6)")
    return checks


# ---------------------------------------------------------------------------
# Suite 2: Minimal 4x4 counterexamples (Theorem 3)
# ---------------------------------------------------------------------------

def suite_2_minimal_4x4() -> dict:
    G4 = frac_mat([
        [1, 0, 0, 1],
        [1, 1, 0, 0],
        [0, 1, 1, 0],
        [0, 0, 1, 2],
    ])
    assert mat_det(G4) == 1
    A4 = mat_mul(mat_t(G4), G4)
    expected_A4 = frac_mat([
        [2, 1, 0, 1],
        [1, 2, 1, 0],
        [0, 1, 2, 2],
        [1, 0, 2, 5],
    ])
    assert A4 == expected_A4
    P4 = mat_inv(A4)
    expected_P4 = frac_mat([
        [7, -8, 9, -5],
        [-8, 10, -11, 6],
        [9, -11, 13, -7],
        [-5, 6, -7, 4],
    ])
    assert P4 == expected_P4

    expected_xhats = [
        [Fraction(8, 7), Fraction(-9, 7), Fraction(5, 7)],
        [Fraction(4, 5), Fraction(11, 10), Fraction(-3, 5)],
        [Fraction(-9, 13), Fraction(11, 13), Fraction(7, 13)],
        [Fraction(5, 4), Fraction(-3, 2), Fraction(7, 4)],
    ]
    expected_mins = [Fraction(-9, 7), Fraction(-3, 5), Fraction(-9, 13), Fraction(-3, 2)]
    for k in range(4):
        xh, res_sq = exact_col_projection(G4, k)
        assert xh == expected_xhats[k]
        assert min(xh) == expected_mins[k] < 0
        assert res_sq == Fraction(1) / P4[k][k]

    # Strictly positive integer witness G4_pos = 100*G4 + J4
    G4_pos = [[100 * G4[i][j] + Fraction(1) for j in range(4)] for i in range(4)]
    assert all(G4_pos[i][j] > 0 for i in range(4) for j in range(4))
    assert mat_det(G4_pos) > 0
    pos_mins = []
    for k in range(4):
        xh, _ = exact_col_projection(G4_pos, k)
        assert min(xh) < 0
        pos_mins.append(min(xh))

    # Column-stochastic DMC witness W4 = G4 * diag(1/2, 1/2, 1/2, 1/3)
    col_sums = [sum(G4[i][j] for i in range(4)) for j in range(4)]
    assert col_sums == [2, 2, 2, 3]
    W4 = [[G4[i][j] / col_sums[j] for j in range(4)] for i in range(4)]
    assert all(sum(W4[i][j] for i in range(4)) == 1 for j in range(4))
    w4_mins = []
    for k in range(4):
        xh, _ = exact_col_projection(W4, k)
        assert min(xh) < 0
        w4_mins.append(min(xh))
    assert w4_mins == [Fraction(-9, 7), Fraction(-9, 10), Fraction(-9, 13), Fraction(-1, 1)]

    # Strictly positive column-stochastic witness W4_pos
    cs_pos = [sum(G4_pos[i][j] for i in range(4)) for j in range(4)]
    W4_pos = [[G4_pos[i][j] / cs_pos[j] for j in range(4)] for i in range(4)]
    assert all(W4_pos[i][j] > 0 for i in range(4) for j in range(4))
    assert all(sum(W4_pos[i][j] for i in range(4)) == 1 for j in range(4))
    for k in range(4):
        xh, _ = exact_col_projection(W4_pos, k)
        assert min(xh) < 0

    # Doubly stochastic symmetric circulant 4x4 witness W4_circ = (2/3) I_4 + (1/3) C_4
    a = Fraction(2, 3)
    W4_circ = [
        [a if i == j else (1 - a if i == (j + 1) % 4 else Fraction(0)) for j in range(4)]
        for i in range(4)
    ]
    assert all(sum(W4_circ[i]) == 1 for i in range(4))
    assert all(sum(W4_circ[i][j] for i in range(4)) == 1 for j in range(4))
    P4_circ = mat_inv(mat_mul(mat_t(W4_circ), W4_circ))
    expected_P4_circ = [
        [Fraction(17, 5), Fraction(-2, 1), Fraction(8, 5), Fraction(-2, 1)],
        [Fraction(-2, 1), Fraction(17, 5), Fraction(-2, 1), Fraction(8, 5)],
        [Fraction(8, 5), Fraction(-2, 1), Fraction(17, 5), Fraction(-2, 1)],
        [Fraction(-2, 1), Fraction(8, 5), Fraction(-2, 1), Fraction(17, 5)],
    ]
    assert P4_circ == expected_P4_circ
    for k in range(4):
        xh, _ = exact_col_projection(W4_circ, k)
        assert min(xh) == Fraction(-8, 17) < 0

    # Strictly positive doubly stochastic symmetric circulant 4x4 witness
    W4_circ_pos = [
        [Fraction(99, 100) * W4_circ[i][j] + Fraction(1, 400) for j in range(4)]
        for i in range(4)
    ]
    assert all(W4_circ_pos[i][j] > 0 for i in range(4) for j in range(4))
    assert all(sum(W4_circ_pos[i]) == 1 for i in range(4))
    assert all(sum(W4_circ_pos[i][j] for i in range(4)) == 1 for j in range(4))
    circ_pos_mins = []
    for k in range(4):
        xh, _ = exact_col_projection(W4_circ_pos, k)
        assert min(xh) < 0
        circ_pos_mins.append(min(xh))

    # Genuine 16x4 Shannon channel-inclusion dictionary G_dict(W4_circ)
    G_dict4 = channel_inclusion_dict_circulant(W4_circ)
    A_dict4 = mat_mul(mat_t(G_dict4), G_dict4)
    AW4 = mat_mul(mat_t(W4_circ), W4_circ)
    assert all(A_dict4[i][j] == 4 * AW4[i][j] for i in range(4) for j in range(4))
    for k in range(4):
        xh, _ = exact_col_projection(G_dict4, k)
        assert min(xh) == Fraction(-8, 17) < 0

    print("[PASS] Suite 2 (Theorem 5): Minimal 4x4 witnesses certified over Q "
          "(G_4 det=1, 100*G_4+J_4, W_4, W_4^+, doubly stochastic circulant W_4^(2/3), "
          "strictly positive doubly stochastic circulant, & 16x4 channel-inclusion dictionary)")
    return {
        "G4_pos_mins": pos_mins,
        "W4_mins": w4_mins,
        "W4_circ_pos_min": circ_pos_mins[0],
    }


# ---------------------------------------------------------------------------
# Suite 3: Closed-form doubly stochastic circulant family for odd n = 5..15
# ---------------------------------------------------------------------------

def suite_3_odd_circulant() -> int:
    odd_ns = [5, 7, 9, 11, 13, 15]
    for n in odd_ns:
        Gn = [[Fraction(1 if (i == j or i == (j + 1) % n) else 0) for j in range(n)] for i in range(n)]
        Wn = [[Gn[i][j] / 2 for j in range(n)] for i in range(n)]
        # Verify doubly stochastic & det(G_n) = 2
        assert all(sum(Wn[i]) == 1 for i in range(n))
        assert all(sum(Wn[i][j] for i in range(n)) == 1 for j in range(n))
        assert mat_det(Gn) == 2

        # Exact closed-form inverse G_n^{-1}_{i, j} = (1/2) * (-1)^{(i-j) mod n}
        Ginv = [[Fraction((-1) ** ((i - j) % n), 2) for j in range(n)] for i in range(n)]
        assert is_identity(mat_mul(Gn, Ginv))

        # Exact closed-form Gram inverse P_{i, j} = (1/4) * (-1)^d * (n - 2d), d = (i-j) mod n
        P = [[Fraction(((-1) ** ((i - j) % n)) * (n - 2 * ((i - j) % n)), 4) for j in range(n)] for i in range(n)]
        # Symmetry check
        assert all(P[i][j] == P[j][i] for i in range(n) for j in range(n))
        A = mat_mul(mat_t(Gn), Gn)
        assert is_identity(mat_mul(A, P))

        # Exact projection coordinates on every column
        expected_neg_count = 2 * ((n - 1) // 4)
        for k in range(n):
            coords = {j: -P[j][k] / P[k][k] for j in range(n) if j != k}
            j2 = (k + 2) % n
            assert coords[j2] == Fraction(-(n - 4), n) < 0
            neg_count = sum(1 for v in coords.values() if v < 0)
            assert neg_count == expected_neg_count
            assert min(coords.values()) == Fraction(-(n - 4), n)

        # Direct least-squares cross-check for n = 5, 7, 9
        if n <= 9:
            xh0, res0 = exact_col_projection(Wn, 0)
            expected0 = [Fraction(((-1) ** (d + 1)) * (n - 2 * d), n) for d in range(1, n)]
            assert xh0 == expected0
            assert res0 == Fraction(1, n)
            # Strictly positive doubly stochastic perturbation (99/100) W_n + (1/(100n)) J_n
            Wn_pos = [[Fraction(99, 100) * Wn[i][j] + Fraction(1, 100 * n) for j in range(n)] for i in range(n)]
            assert all(Wn_pos[i][j] > 0 for i in range(n) for j in range(n))
            assert all(sum(Wn_pos[i]) == 1 for i in range(n))
            assert all(sum(Wn_pos[i][j] for i in range(n)) == 1 for j in range(n))
            xh_pos, _ = exact_col_projection(Wn_pos, 0)
            assert min(xh_pos) < 0

    # Channel-inclusion 25x5 dictionary realization for W_5
    W5 = [[Fraction(1 if (i == j or i == (j + 1) % 5) else 0, 2) for j in range(5)] for i in range(5)]
    G_dict5 = channel_inclusion_dict_circulant(W5)
    A_dict5 = mat_mul(mat_t(G_dict5), G_dict5)
    AW5 = mat_mul(mat_t(W5), W5)
    assert all(A_dict5[i][j] == 5 * AW5[i][j] for i in range(5) for j in range(5))
    for k in range(5):
        xh, _ = exact_col_projection(G_dict5, k)
        assert min(xh) == Fraction(-1, 5) < 0

    print(f"[PASS] Suite 3 (Theorem 6, Cor. 9): Closed-form doubly stochastic circulant W_n = (I_n+C_n)/2 certified over Q for all {len(odd_ns)} odd sizes n={odd_ns} + 25x5 channel-inclusion dictionary")
    return len(odd_ns)


# ---------------------------------------------------------------------------
# Suite 4: Closed-form even-n unimodular family & unified W_n^(a) (Theorem 4(b,c))
# ---------------------------------------------------------------------------

def suite_4_even_unimodular_and_unified_circulant() -> tuple[int, int]:
    even_ns = [4, 6, 8, 10, 12]
    for n in even_ns:
        Gn = [[Fraction(1 if (i == j or i == (j + 1) % n) else 0) for j in range(n)] for i in range(n)]
        Gn[n - 1][n - 1] = Fraction(2)
        assert mat_det(Gn) == 1

        # Exact closed-form inverse G_n^{-1}_{i,j} = (-1)^{i+j} * (2 if j<=i<=n-2 else 1)
        Ginv = [
            [Fraction(((-1) ** (i + j)) * (2 if (j <= i <= n - 2) else 1)) for j in range(n)]
            for i in range(n)
        ]
        assert is_identity(mat_mul(Gn, Ginv))

        # Exact closed-form integer Gram inverse P_n
        Pn = [[Fraction(0) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for k in range(n):
                a_idx, b_idx = (i, k) if i <= k else (k, i)
                if b_idx <= n - 2:
                    mag = n + 3 + 2 * a_idx + b_idx
                elif a_idx <= n - 2 and b_idx == n - 1:
                    mag = n + 1 + a_idx
                else:
                    mag = n
                Pn[i][k] = Fraction(((-1) ** (i + k)) * mag)
        An = mat_mul(mat_t(Gn), Gn)
        assert is_identity(mat_mul(An, Pn))

        # Every column k has exactly n/2 - 1 strictly negative projection coordinates, including (k+2) mod n
        col_mins = []
        for k in range(n):
            j2 = (k + 2) % n
            assert j2 != k
            assert Pn[j2][k] > 0
            assert -Pn[j2][k] / Pn[k][k] < 0
            neg_cnt = sum(1 for i in range(n) if i != k and -Pn[i][k] / Pn[k][k] < 0)
            assert neg_cnt == n // 2 - 1
            col_mins.append(min(-Pn[i][k] / Pn[k][k] for i in range(n) if i != k))
        assert max(col_mins) == Fraction(-(2 * n - 5), 2 * n - 3)
        assert min(col_mins) == Fraction(-(2 * n - 2), n)

        # Direct least-squares check on column-stochastic normalization for n = 4, 6, 8
        if n <= 8:
            cs = [sum(Gn[i][j] for i in range(n)) for j in range(n)]
            Wn = [[Gn[i][j] / cs[j] for j in range(n)] for i in range(n)]
            assert all(sum(Wn[i][j] for i in range(n)) == 1 for j in range(n))
            for k in range(n):
                xh, _ = exact_col_projection(Wn, k)
                assert min(xh) < 0

    # Unified doubly stochastic circulant family W_n^(a) = a*I_n + (1-a)*C_n for ALL n = 4..12
    unified_checks = 0
    for n in range(4, 13):
        for a in [Fraction(2, 3), Fraction(3, 5), Fraction(3, 4)]:
            r = (1 - a) / a
            W = [[a if i == j else (1 - a if i == (j + 1) % n else Fraction(0)) for j in range(n)] for i in range(n)]
            assert all(sum(W[i]) == 1 for i in range(n))
            assert all(sum(W[i][j] for i in range(n)) == 1 for j in range(n))
            denom = 1 - (-r) ** n
            Winv = [[((-r) ** ((i - j) % n)) / (a * denom) for j in range(n)] for i in range(n)]
            assert is_identity(mat_mul(W, Winv))

            P_closed = [[Fraction(0) for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    d = (i - j) % n
                    s1 = ((-1) ** d) * (r ** d) * (1 - r ** (2 * (n - d))) / (1 - r ** 2)
                    s2 = ((-1) ** (n - d)) * (r ** (n - d)) * (1 - r ** (2 * d)) / (1 - r ** 2)
                    P_closed[i][j] = (s1 + s2) / ((a ** 2) * (denom ** 2))
            assert is_identity(mat_mul(mat_mul(mat_t(W), W), P_closed))
            for k in range(n):
                j2 = (k + 2) % n
                assert P_closed[j2][k] > 0
                assert -P_closed[j2][k] / P_closed[k][k] < 0
            unified_checks += 1

    print(f"[PASS] Suite 4 (Theorems 7-8): Unimodular det=1 family certified over Q for all {len(even_ns)} even sizes n={even_ns}, "
          f"and unified doubly stochastic circulant W_n^(a) certified across {unified_checks}/{unified_checks} (n, a) pairs (n=4..12)")
    return len(even_ns), unified_checks


# ---------------------------------------------------------------------------
# Suite 5: Exact sharpness theorem for n <= 3 (>= 10,000 exact Q checks)
# ---------------------------------------------------------------------------

def suite_5_sharpness_n_le_3() -> tuple[int, int]:
    rng = random.Random(202605)

    # 5a. n = 2: 2,000 exact rational full-column-rank nonnegative matrices (m = 2..8)
    n2_passed = 0
    while n2_passed < 2000:
        m = 2 + (n2_passed % 7)
        mode = n2_passed % 4
        if mode == 0:
            G = [[Fraction(rng.randint(0, 3)) for _ in range(2)] for _ in range(m)]
        elif mode == 1:
            G = [[Fraction(rng.randint(0, 50), rng.randint(1, 20)) for _ in range(2)] for _ in range(m)]
        elif mode == 2:
            # Sparse with zeros
            G = [[Fraction(0 if rng.random() < 0.45 else rng.randint(1, 9)) for _ in range(2)] for _ in range(m)]
        else:
            # Wide dynamic range
            G = [[Fraction(10 ** rng.randint(0, 3) * rng.randint(0, 9), 10 ** rng.randint(0, 2)) for _ in range(2)] for _ in range(m)]
        a00 = sum(G[i][0] * G[i][0] for i in range(m))
        a11 = sum(G[i][1] * G[i][1] for i in range(m))
        a01 = sum(G[i][0] * G[i][1] for i in range(m))
        if a00 * a11 - a01 * a01 == 0:
            continue
        # Both columns satisfy x_hat >= 0!
        x0 = a01 / a11
        x1 = a01 / a00
        assert x0 >= 0 and x1 >= 0
        n2_passed += 1

    # 5b. n = 3: 10,000 exact rational full-column-rank nonnegative matrices (m = 3..8)
    n3_passed = 0
    while n3_passed < 10000:
        m = 3 + (n3_passed % 6)
        mode = n3_passed % 4
        if mode == 0:
            # Small integer / sparse 0-3
            G = [[Fraction(rng.randint(0, 3)) for _ in range(3)] for _ in range(m)]
        elif mode == 1:
            # Sparse nonnegative with 45% zeros
            G = [[Fraction(0 if rng.random() < 0.45 else rng.randint(1, 7)) for _ in range(3)] for _ in range(m)]
        elif mode == 2:
            # Rational fractions
            G = [[Fraction(rng.randint(0, 25), rng.randint(1, 15)) for _ in range(3)] for _ in range(m)]
        else:
            # Wide dynamic range / near-collinear nonnegative stress test
            base = [Fraction(rng.randint(1, 5)) for _ in range(m)]
            G = [
                [
                    base[i] + Fraction(rng.randint(0, 2), 10 ** rng.randint(0, 2))
                    for _ in range(3)
                ]
                for i in range(m)
            ]

        # Compute exact 3x3 Gram matrix A = G^T G
        A00 = sum(G[i][0] * G[i][0] for i in range(m))
        A11 = sum(G[i][1] * G[i][1] for i in range(m))
        A22 = sum(G[i][2] * G[i][2] for i in range(m))
        if A00 == 0 or A11 == 0 or A22 == 0:
            continue
        A01 = sum(G[i][0] * G[i][1] for i in range(m))
        A02 = sum(G[i][0] * G[i][2] for i in range(m))
        A12 = sum(G[i][1] * G[i][2] for i in range(m))
        detA = (
            A00 * (A11 * A22 - A12 * A12)
            - A01 * (A01 * A22 - A12 * A02)
            + A02 * (A01 * A12 - A11 * A02)
        )
        if detA == 0:
            continue
        assert detA > 0

        # Constructive witness from Theorem 2: pick column k* opposite the pair
        # with minimum squared normalized inner product a_{ij}^2 = A_{ij}^2 / (A_{ii} A_{jj})
        # (monotone equivalent to a_{ij} since A_{ij} >= 0, requiring zero square roots!).
        c01 = (A01 * A01) / (A00 * A11)
        c02 = (A02 * A02) / (A00 * A22)
        c12 = (A12 * A12) / (A11 * A22)
        if c01 <= c02 and c01 <= c12:
            # k* = 2: solve 2x2 normal equations on cols (0, 1)
            d2 = A00 * A11 - A01 * A01
            x0 = (A11 * A02 - A01 * A12) / d2
            x1 = (A00 * A12 - A01 * A02) / d2
            assert x0 >= 0 and x1 >= 0
        elif c02 <= c01 and c02 <= c12:
            # k* = 1: solve 2x2 normal equations on cols (0, 2)
            d1 = A00 * A22 - A02 * A02
            x0 = (A22 * A01 - A02 * A12) / d1
            x2 = (A00 * A12 - A02 * A01) / d1
            assert x0 >= 0 and x2 >= 0
        else:
            # k* = 0: solve 2x2 normal equations on cols (1, 2)
            d0 = A11 * A22 - A12 * A12
            x1 = (A22 * A01 - A12 * A02) / d0
            x2 = (A11 * A02 - A12 * A01) / d0
            assert x1 >= 0 and x2 >= 0
        n3_passed += 1

    # 5c. Exact boundary n=3 witness where columns 1 & 2 BOTH fail and ONLY column 3 works
    G3_uniq = frac_mat([
        [1, 0, 1],
        [0, 1, 1],
        [0, 0, 1],
    ])
    xh_0, _ = exact_col_projection(G3_uniq, 0)
    xh_1, _ = exact_col_projection(G3_uniq, 1)
    xh_2, _ = exact_col_projection(G3_uniq, 2)
    assert xh_0 == [Fraction(-1, 2), Fraction(1, 2)] and min(xh_0) < 0
    assert xh_1 == [Fraction(-1, 2), Fraction(1, 2)] and min(xh_1) < 0
    assert xh_2 == [Fraction(1, 1), Fraction(1, 1)] and min(xh_2) > 0

    # 5d. Exact BSC(p) and BEC(eps) DMC controls
    for p in [Fraction(1, 4), Fraction(1, 5), Fraction(1, 3)]:
        W_bsc = [[1 - p, p], [p, 1 - p]]
        xh_bsc, _ = exact_col_projection(W_bsc, 0)
        assert xh_bsc == [(2 * p * (1 - p)) / (p * p + (1 - p) * (1 - p))] and xh_bsc[0] > 0
    for eps in [Fraction(1, 5), Fraction(1, 3), Fraction(1, 2)]:
        W_bec = [[1 - eps, Fraction(0)], [eps, eps], [Fraction(0), 1 - eps]]
        xh_bec, _ = exact_col_projection(W_bec, 0)
        assert xh_bec == [(eps * eps) / ((1 - eps) ** 2 + eps * eps)] and xh_bec[0] > 0

    print(f"[PASS] Suite 5 (Theorem 3, Cor. 4): Sharpness Theorem (n <= 3) constructively verified over Q on "
          f"{n2_passed:,} (n=2) + {n3_passed:,} (n=3) = {n2_passed + n3_passed:,} exact rational matrices "
          f"(0 failures) + unique-column n=3 witness + BSC/BEC controls")
    return n2_passed, n3_passed


# ---------------------------------------------------------------------------
# Suite 6: Impact on Theorem 7, Appendix H (Lemmas 2 & 3), and Algorithm 2
# ---------------------------------------------------------------------------

def run_algorithm2_exact(
    A: list[list[Fraction]],
    h: list[Fraction],
    s: int,
    fix_t_eq_s_boundary: bool = False,
) -> tuple[int, list[int], list[Fraction], list[Fraction]]:
    """
    Exact rational implementation of Algorithm 2 (arXiv:1302.1484v1, pp. 14-15).
    Uses exact zero tolerance (||r||_inf == 0) in place of floating-point eps.
    When fix_t_eq_s_boundary=False, executes the published pseudocode verbatim.
    When fix_t_eq_s_boundary=True, rejects an s-column selection with nonzero
    residual at t == s so that Algorithm 2 continues searching / backtracks.
    """
    p, q = len(A), len(A[0])
    r_hist: list[list[Fraction] | None] = [None] * (s + 2)
    r_hist[0] = list(h)
    Lambda = [-1] * (s + 1)  # 1-indexed
    P_mat = [[Fraction(0)] * q for _ in range(s + 1)]  # 1-indexed rows
    g_hist: list[list[Fraction]] = [[] for _ in range(s + 1)]
    t = 1

    def inf_norm(v: list[Fraction]) -> Fraction:
        return max((abs(x) for x in v), default=Fraction(0))

    steps = 0
    max_steps = 50000
    while 1 <= t <= s and inf_norm(r_hist[t - 1]) > 0:
        steps += 1
        assert steps < max_steps, "Step limit exceeded in Algorithm 2"
        row_t = P_mat[t]
        if max(row_t) <= 0 and min(row_t) < 0:
            P_mat[t] = [Fraction(0)] * q
            t -= 1
        else:
            if all(v == 0 for v in row_t):
                # [P]_{(t,:)} = r_{t-1}^T A
                P_mat[t] = [
                    sum((r_hist[t - 1][i] * A[i][j] for i in range(p)), Fraction(0))
                    for j in range(q)
                ]
            gt = [Fraction(-1)] * t
            accepted = False
            while (not accepted) and max(P_mat[t]) > 0:
                # Pick largest inner product (deterministic tie-break: smallest index)
                lam = max(range(q), key=lambda j: P_mat[t][j])
                Lambda[t] = lam
                sel_cols = [Lambda[u] for u in range(1, t + 1)]
                # Check linear independence before solving LS
                Asel = [[A[i][c] for c in sel_cols] for i in range(p)]
                GtG = mat_mul(mat_t(Asel), Asel)
                if mat_det(GtG) != 0:
                    gt = solve_q(GtG, mat_vec(mat_t(Asel), h))
                    if min(gt) >= 0:
                        proj = mat_vec(Asel, gt)
                        rt_cand = [h[i] - proj[i] for i in range(p)]
                        if fix_t_eq_s_boundary and t == s and inf_norm(rt_cand) > 0:
                            accepted = False
                        else:
                            accepted = True
                            r_hist[t] = rt_cand
                            g_hist[t] = gt
                P_mat[t][lam] = Fraction(-1)
            if not accepted:
                P_mat[t] = [Fraction(0)] * q
                t -= 1
            else:
                t += 1

    if t >= 1 and inf_norm(r_hist[t - 1]) == 0:
        s1 = t - 1
        return 1, [Lambda[u] for u in range(1, s1 + 1)], g_hist[s1], r_hist[s1]
    return 0, [], [], r_hist[t - 1] if t >= 1 else list(h)


def verify_unconditional_peeling_chain(G: list[list[Fraction]], y: list[Fraction]) -> list[int]:
    """
    Constructively certify Theorem 5(b) (unconditional proof of Appendix H
    Lemmas 2 & 3 without Conjecture 1 and without G >= 0) by iteratively
    deleting k* in argmin_k (y_k^2 / P_{kk}).
    Returns the forward column ordering (len = n).
    """
    m, n = len(G), len(G[0])
    assert len(y) == n and all(v >= 0 for v in y)
    strictly_pos = all(v > 0 for v in y)
    h = mat_vec(G, y)
    active = list(range(n))
    cur_y = list(y)
    removed = []

    while len(active) > 1:
        subG = [[G[i][c] for c in active] for i in range(m)]
        P = mat_inv(mat_mul(mat_t(subG), subG))
        # Choose k* minimizing exact squared residual y_k^2 / P_{kk}
        best_idx = min(range(len(active)), key=lambda idx: (cur_y[idx] ** 2) / P[idx][idx])
        expected_res_sq = (cur_y[best_idx] ** 2) / P[best_idx][best_idx]
        removed.append(active[best_idx])
        active = [c for idx, c in enumerate(active) if idx != best_idx]
        subG_next = [[G[i][c] for c in active] for i in range(m)]
        x_next = exact_ls(subG_next, h)
        # Verify exact residual norm squared matches y_{k*}^2 / P_{k*,k*}
        sub_proj = mat_vec(subG_next, x_next)
        # Residual relative to previous projection subG * cur_y
        prev_proj = mat_vec(subG, cur_y)
        diff = [prev_proj[i] - sub_proj[i] for i in range(m)]
        assert dot_q(diff, diff) == expected_res_sq
        if strictly_pos:
            assert all(v > 0 for v in x_next)
        else:
            assert all(v >= 0 for v in x_next)
        cur_y = x_next

    removed.append(active[0])
    order = list(reversed(removed))

    # Forward verification: every prefix has nonnegative (strictly positive if y > 0) LS
    # AND strictly positive inner product with residual r_{t-1}
    r_prev = list(h)
    for t in range(1, n + 1):
        subG = [[G[i][c] for c in order[:t]] for i in range(m)]
        gt = exact_ls(subG, h)
        if strictly_pos:
            assert all(v > 0 for v in gt)
        else:
            assert all(v >= 0 for v in gt)
        col_t = [G[i][order[t - 1]] for i in range(m)]
        ip = dot_q(r_prev, col_t)
        if strictly_pos:
            assert ip > 0
        proj = mat_vec(subG, gt)
        r_prev = [h[i] - proj[i] for i in range(m)]
    assert all(v == 0 for v in r_prev)
    return order


def suite_6_theorem7_appendix_h() -> int:
    # 6a. Failure of universal-column step in Appendix H on G_4 and W_5
    G4 = frac_mat([
        [1, 0, 0, 1],
        [1, 1, 0, 0],
        [0, 1, 1, 0],
        [0, 0, 1, 2],
    ])
    for k in range(4):
        y = [Fraction(10 if j == k else 1) for j in range(4)]
        h = mat_vec(G4, y)
        Gk = [[G4[i][j] for j in range(4) if j != k] for i in range(4)]
        xh_h = exact_ls(Gk, h)
        xh_col, _ = exact_col_projection(G4, k)
        others = [j for j in range(4) if j != k]
        for idx, j in enumerate(others):
            assert xh_h[idx] == y[j] + y[k] * xh_col[idx]
        assert min(xh_h) < 0

    W5 = [[Fraction(1 if (i == j or i == (j + 1) % 5) else 0, 2) for j in range(5)] for i in range(5)]
    for k in range(5):
        y = [Fraction(10 if j == k else 1) for j in range(5)]
        h = mat_vec(W5, y)
        Wk = [[W5[i][j] for j in range(5) if j != k] for i in range(5)]
        xh_h = exact_ls(Wk, h)
        assert min(xh_h) == Fraction(-1, 1) < 0  # 1 + 10*(-1/5) = -1 < 0

    # 6b. Unconditional rescue of Lemmas 2 & 3 on structured counterexamples + 1,000 random matrices
    structured_cases = 0
    for y in [
        [Fraction(1), Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(10), Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(10), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(10), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(1), Fraction(10)],
        [Fraction(3, 17), Fraction(5, 17), Fraction(2, 17), Fraction(7, 17)],
        [Fraction(0), Fraction(2, 5), Fraction(1, 5), Fraction(2, 5)],
    ]:
        verify_unconditional_peeling_chain(G4, y)
        structured_cases += 1

    # Also on W_4^(2/3), G_dict(W_4^(2/3)), W_5, G_6, W_7
    a = Fraction(2, 3)
    W4_circ = [[a if i == j else (1 - a if i == (j + 1) % 4 else Fraction(0)) for j in range(4)] for i in range(4)]
    G_dict4 = channel_inclusion_dict_circulant(W4_circ)
    verify_unconditional_peeling_chain(W4_circ, [Fraction(1, 10), Fraction(2, 10), Fraction(3, 10), Fraction(4, 10)])
    verify_unconditional_peeling_chain(G_dict4, [Fraction(1, 10), Fraction(2, 10), Fraction(3, 10), Fraction(4, 10)])
    verify_unconditional_peeling_chain(W5, [Fraction(1, 15), Fraction(2, 15), Fraction(3, 15), Fraction(4, 15), Fraction(5, 15)])
    G6 = [[Fraction(1 if (i == j or i == (j + 1) % 6) else 0) for j in range(6)] for i in range(6)]
    G6[5][5] = Fraction(2)
    verify_unconditional_peeling_chain(G6, [Fraction(k + 1, 21) for k in range(6)])
    W7 = [[Fraction(1 if (i == j or i == (j + 1) % 7) else 0, 2) for j in range(7)] for i in range(7)]
    verify_unconditional_peeling_chain(W7, [Fraction(k + 1, 28) for k in range(7)])
    structured_cases += 5

    rng = random.Random(202606)
    random_peel_nonneg = 0
    random_peel_signed = 0
    while random_peel_nonneg < 500:
        n = 4 + (random_peel_nonneg % 3)  # n in {4, 5, 6}
        m = n + (random_peel_nonneg % 2)
        G = frac_mat([[rng.randint(0, 4) for _ in range(n)] for _ in range(m)])
        if mat_det(mat_mul(mat_t(G), G)) == 0:
            continue
        y = [Fraction(rng.randint(1, 9)) for _ in range(n)]
        verify_unconditional_peeling_chain(G, y)
        random_peel_nonneg += 1

    while random_peel_signed < 500:
        n = 4 + (random_peel_signed % 3)  # n in {4, 5, 6}
        m = n + (random_peel_signed % 2)
        G = frac_mat([[rng.randint(-4, 4) for _ in range(n)] for _ in range(m)])
        if mat_det(mat_mul(mat_t(G), G)) == 0:
            continue
        y = [Fraction(rng.randint(1, 9)) for _ in range(n)]
        verify_unconditional_peeling_chain(G, y)
        random_peel_signed += 1

    # 6c. Exact Algorithm 2 execution on G_4, W_5, G_dict(W_4^(2/3)) AND t=s boundary witness
    y4 = [Fraction(3, 17), Fraction(5, 17), Fraction(2, 17), Fraction(7, 17)]
    f4, lam4, g4_out, r4 = run_algorithm2_exact(G4, mat_vec(G4, y4), s=4)
    assert f4 == 1 and all(v == 0 for v in r4)
    rec4 = [Fraction(0)] * 4
    for col_idx, val in zip(lam4, g4_out):
        rec4[col_idx] = val
    assert rec4 == y4

    y5 = [Fraction(1, 15), Fraction(2, 15), Fraction(3, 15), Fraction(4, 15), Fraction(5, 15)]
    f5, lam5, g5_out, r5 = run_algorithm2_exact(W5, mat_vec(W5, y5), s=5)
    assert f5 == 1 and all(v == 0 for v in r5)
    rec5 = [Fraction(0)] * 5
    for col_idx, val in zip(lam5, g5_out):
        rec5[col_idx] = val
    assert rec5 == y5

    yd = [Fraction(1, 10), Fraction(2, 10), Fraction(3, 10), Fraction(4, 10)]
    fd, lamd, gd_out, rd = run_algorithm2_exact(G_dict4, mat_vec(G_dict4, yd), s=4)
    assert fd == 1 and all(v == 0 for v in rd)
    recd = [Fraction(0)] * 4
    for col_idx, val in zip(lamd, gd_out):
        recd[col_idx] = val
    assert recd == yd

    # Exact 3x3 boundary defect witness for Algorithm 2 at t = s = 2
    A_bug = frac_mat([
        [2, 1, 0],
        [2, 0, 1],
        [1, 0, 0],
    ])
    h_bug = [Fraction(1), Fraction(1), Fraction(0)]
    f_verbatim, _, _, r_verbatim = run_algorithm2_exact(A_bug, h_bug, s=2, fix_t_eq_s_boundary=False)
    assert f_verbatim == 0
    assert r_verbatim == [Fraction(0), Fraction(1, 5), Fraction(-2, 5)]

    f_fixed, lam_fixed, g_fixed, r_fixed = run_algorithm2_exact(A_bug, h_bug, s=2, fix_t_eq_s_boundary=True)
    assert f_fixed == 1 and all(v == 0 for v in r_fixed)
    assert set(lam_fixed) == {1, 2} and all(v == 1 for v in g_fixed)

    total_peel = structured_cases + random_peel_nonneg + random_peel_signed
    print(f"[PASS] Suite 6 (Prop. 10, Thm. 11 / Appendix H): Universal-column failure certified on G_4 & W_5; "
          f"unconditional Lemmas 2 & 3 peeling chains certified over Q across {total_peel:,} cases "
          f"({structured_cases} structured + {random_peel_nonneg} random nonnegative + {random_peel_signed} random signed); "
          f"Algorithm 2 exact execution & t=s boundary witness/fix certified")
    return total_peel


def main() -> int:
    t0 = time.perf_counter()
    print("==========================================================================")
    print("Clean-Room Exact-Arithmetic Verification: Zhang-Tepedelenlioglu Conj. 1")
    print("==========================================================================")
    c1 = suite_1_schur_and_scaling()
    s2 = suite_2_minimal_4x4()
    c3 = suite_3_odd_circulant()
    c4_even, c4_unif = suite_4_even_unimodular_and_unified_circulant()
    n2_cnt, n3_cnt = suite_5_sharpness_n_le_3()
    c6 = suite_6_theorem7_appendix_h()
    elapsed = time.perf_counter() - t0
    print("--------------------------------------------------------------------------")
    print(f"Extra exact values for manuscript tables:")
    print(f"  G4_pos = 100*G_4 + J_4 min projections: {[f'{float(v):.6f}' for v in s2['G4_pos_mins']]}")
    print(f"  W_4 min projections: {[str(v) for v in s2['W4_mins']]}")
    print(f"  W_4_circ_pos min projection: {s2['W4_circ_pos_min']} (~ {float(s2['W4_circ_pos_min']):.6f})")
    print("--------------------------------------------------------------------------")
    print(f"ALL 6 SUITES PASSED (0 errors, pure stdlib + fractions.Fraction, {elapsed:.2f}s)")
    print(f"Summary counts: Suite1={c1}, Suite2=7 witnesses, Suite3={c3} odd n + dict, "
          f"Suite4={c4_even} even n + {c4_unif} unified (n,a), "
          f"Suite5={n2_cnt + n3_cnt:,} exact Q sharpness ({n2_cnt:,} n=2, {n3_cnt:,} n=3) + controls, "
          f"Suite6={c6:,} exact Q peeling chains + Algorithm 2 tests")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
