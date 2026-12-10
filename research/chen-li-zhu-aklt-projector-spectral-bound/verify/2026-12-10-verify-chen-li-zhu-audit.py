#!/usr/bin/env python3
"""
Independent Clean-Room Audit Verifier for:
  "Exact rational spectrum of adjacent maximal-spin AKLT projectors and proof
   of the Chen-Li-Zhu conjecture" (paper.tex)
  Target primary source: Chen, Li, and Zhu, Phys. Rev. A 107, 022616 (2023)
  (arXiv:2206.15307v1).

Written completely from scratch without reading any author verification script.
Checks:
  Suite 1: Raw SU(2) spin matrices, Lagrange vs eigenspace projectors,
           P_12 P_23 P_12 spectrum, rank, trace, and Halmos spectrum/gap of
           H_123 = P_12 + P_23 (including b = 1 frustrated cases and b >= 2).
  Suite 2: Pure exact rational (fractions.Fraction) Dicke-state proof audit:
           J^+ v_k = 0, exact weight-space 1D multiplicity check, direct basis
           sums for norms and cross inner product vs Lemma 4 closed forms.
  Suite 3: Exact rational Racah 6j-symbol collapse, triangle inequalities,
           t_min = t_max = a + b + c - k, plus direct Condon-Shortley coupled
           state overlap sign check (+sqrt(lambda_k)).
  Suite 4: Full-octant threshold (3a - b)(3c - b) <= 4 b^2 across ALL sign
           regimes (including 3a < b and 3c < b), strict monotonicity,
           combinatorial trace identity, and Table 3 count checks.
  Suite 5: Primary-source controls (CLZ23 Table III 126 entries, Table I n=3
           gaps, graph s(G) for P_3, P_4, K_4 - e), plus audit of Table 2
           in paper.tex (exposing Row 6 typo at (a,b,c) = (4,4,4)).
  Suite 6: Adversarial negative controls (non-maximal-spin projector, sign-flip
           in v_k, Table 2 Row 6 trace violation, general Halmos counterexample
           showing dim M_10 + dim M_01 != |dim im P - dim im Q|).
"""

from fractions import Fraction
import math
import re
import sys
import numpy as np


# ---------------------------------------------------------------------------
# Exact combinatorics helpers
# ---------------------------------------------------------------------------

def comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def lambda_exact(a: int, b: int, c: int, k: int) -> Fraction:
    return Fraction(comb(a, k) * comb(c, k), comb(a + b, k) * comb(b + c, k))


# ---------------------------------------------------------------------------
# Raw SU(2) spin operators (standard Condon-Shortley convention)
# ---------------------------------------------------------------------------

def su2_spin_ops(two_s: int):
    """Return (Sx, Sy, Sz, Sp, Sm) on C^{2S+1} in basis |S, S>, ..., |S, -S>."""
    S = two_s / 2.0
    dim = two_s + 1
    ms = [S - r for r in range(dim)]
    Sz = np.diag(ms).astype(np.complex128)
    Sp = np.zeros((dim, dim), dtype=np.complex128)
    for r in range(1, dim):
        m = ms[r]  # maps |S, m> -> |S, m+1> (index r -> r-1)
        Sp[r - 1, r] = math.sqrt(S * (S + 1.0) - m * (m + 1.0))
    Sm = Sp.conj().T
    Sx = 0.5 * (Sp + Sm)
    Sy = (Sp - Sm) / (2.0j)
    return Sx, Sy, Sz, Sp, Sm


def maximal_spin_projector_lagrange(two_s1: int, two_s2: int) -> np.ndarray:
    """Construct P_{S1+S2}(S1 + S2) via CLZ23 Eq. (30) Lagrange polynomial."""
    Sx1, Sy1, Sz1, _, _ = su2_spin_ops(two_s1)
    Sx2, Sy2, Sz2, _, _ = su2_spin_ops(two_s2)
    I1 = np.eye(two_s1 + 1, dtype=np.complex128)
    I2 = np.eye(two_s2 + 1, dtype=np.complex128)
    Jx = np.kron(Sx1, I2) + np.kron(I1, Sx2)
    Jy = np.kron(Sy1, I2) + np.kron(I1, Sy2)
    Jz = np.kron(Sz1, I2) + np.kron(I1, Sz2)
    J2 = Jx @ Jx + Jy @ Jy + Jz @ Jz

    Se = (two_s1 + two_s2) / 2.0
    l_min = abs(two_s1 - two_s2) / 2.0
    n_steps = int(round(Se - l_min))
    dim = (two_s1 + 1) * (two_s2 + 1)
    P = np.eye(dim, dtype=np.complex128)
    for step in range(n_steps):
        l = l_min + step
        num = J2 - l * (l + 1.0) * np.eye(dim, dtype=np.complex128)
        den = Se * (Se + 1.0) - l * (l + 1.0)
        P = P @ (num / den)
    return P


def spin_l_projector_eigenspace(two_s1: int, two_s2: int, target_two_l: int) -> np.ndarray:
    """Construct projector onto total spin L = target_two_l/2 via eigendecomposition."""
    Sx1, Sy1, Sz1, _, _ = su2_spin_ops(two_s1)
    Sx2, Sy2, Sz2, _, _ = su2_spin_ops(two_s2)
    I1 = np.eye(two_s1 + 1, dtype=np.complex128)
    I2 = np.eye(two_s2 + 1, dtype=np.complex128)
    Jx = np.kron(Sx1, I2) + np.kron(I1, Sx2)
    Jy = np.kron(Sy1, I2) + np.kron(I1, Sy2)
    Jz = np.kron(Sz1, I2) + np.kron(I1, Sz2)
    J2 = Jx @ Jx + Jy @ Jy + Jz @ Jz
    evals, evecs = np.linalg.eigh(J2)
    L = target_two_l / 2.0
    target_val = L * (L + 1.0)
    mask = np.abs(evals - target_val) < 1e-8
    V = evecs[:, mask]
    return V @ V.conj().T


def build_three_spin_projectors(a: int, b: int, c: int):
    Q12 = maximal_spin_projector_lagrange(a, b)
    Q23 = maximal_spin_projector_lagrange(b, c)
    P12 = np.kron(Q12, np.eye(c + 1, dtype=np.complex128))
    P23 = np.kron(np.eye(a + 1, dtype=np.complex128), Q23)
    return Q12, Q23, P12, P23


# ---------------------------------------------------------------------------
# Suite 1: Raw SU(2) matrix & Halmos spectral audit
# ---------------------------------------------------------------------------

def run_suite_1():
    print("=== Suite 1: Raw SU(2) matrices, P12 P23 P12, and Halmos H_123 ===")
    # Check su(2) commutation & Casimir up to S = 3
    max_comm_err = 0.0
    for two_s in range(1, 7):
        Sx, Sy, Sz, _, _ = su2_spin_ops(two_s)
        S = two_s / 2.0
        comm_err = np.linalg.norm((Sx @ Sy - Sy @ Sx) - 1j * Sz)
        cas_err = np.linalg.norm((Sx @ Sx + Sy @ Sy + Sz @ Sz) - S * (S + 1.0) * np.eye(two_s + 1))
        max_comm_err = max(max_comm_err, comm_err, cas_err)
    assert max_comm_err < 1e-13, f"SU(2) algebra error: {max_comm_err}"

    # Triples covering b=1 frustrated edge cases, a=1/c=1, asymmetric, and Table 2 cases
    triples = [
        # b = 1 (S2 = 1/2): frustrated, dim M_00 = 0
        (1, 1, 1), (1, 1, 2), (2, 1, 1), (2, 1, 2), (1, 1, 3), (3, 1, 2), (3, 1, 3), (4, 1, 4),
        # a = 1 or c = 1 edge cases with b >= 2
        (1, 2, 1), (1, 2, 2), (2, 2, 1), (1, 2, 3), (3, 2, 1), (1, 3, 1), (1, 3, 2), (1, 4, 3), (1, 2, 6),
        # General & Table 2 cases
        (2, 2, 2), (2, 2, 3), (3, 2, 2), (2, 3, 2), (2, 3, 5), (3, 2, 3),
        (3, 3, 3), (2, 4, 3), (3, 4, 2), (4, 2, 3), (4, 3, 2), (4, 4, 4),
        (3, 3, 4), (2, 5, 2), (5, 2, 3), (4, 3, 4),
    ]

    max_proj_err = 0.0
    max_spec_err = 0.0
    max_halmos_err = 0.0
    max_trace_err = 0.0

    for (a, b, c) in triples:
        Q12, Q23, P12, P23 = build_three_spin_projectors(a, b, c)
        Q12_eig = spin_l_projector_eigenspace(a, b, a + b)
        Q23_eig = spin_l_projector_eigenspace(b, c, b + c)
        proj_err = max(np.linalg.norm(Q12 - Q12_eig), np.linalg.norm(Q23 - Q23_eig))
        max_proj_err = max(max_proj_err, proj_err)
        assert proj_err < 1e-11, f"Projector mismatch at {(a,b,c)}: {proj_err}"

        # P12 P23 P12 spectrum
        M = P12 @ P23 @ P12
        M = 0.5 * (M + M.conj().T)
        eigs = np.sort(np.linalg.eigvalsh(M))

        m = min(a, c)
        dim_H = (a + 1) * (b + 1) * (c + 1)
        expected_nonzero = []
        for k in range(m + 1):
            val = float(lambda_exact(a, b, c, k))
            mult = a + b + c - 2 * k + 1
            expected_nonzero.extend([val] * mult)
        rank_pred = min((a + b + 1) * (c + 1), (a + 1) * (b + c + 1))
        assert len(expected_nonzero) == rank_pred
        expected_all = np.sort(np.array([0.0] * (dim_H - rank_pred) + expected_nonzero))
        spec_err = float(np.max(np.abs(eigs - expected_all)))
        max_spec_err = max(max_spec_err, spec_err)
        assert spec_err < 1e-11, f"Spectrum mismatch at {(a,b,c)}: {spec_err}"

        # Trace check
        tr_num = float(np.real(np.trace(P12 @ P23)))
        tr_pred = (a + b + 1) * (b + c + 1) / (b + 1)
        tr_err = abs(tr_num - tr_pred)
        max_trace_err = max(max_trace_err, tr_err)
        assert tr_err < 1e-11

        # Halmos spectrum of H_123 = P12 + P23
        H = P12 + P23
        H = 0.5 * (H + H.conj().T)
        h_eigs = np.sort(np.linalg.eigvalsh(H))

        pred_h = []
        pred_h.extend([2.0] * (a + b + c + 1))
        for k in range(1, m + 1):
            sv = math.sqrt(float(lambda_exact(a, b, c, k)))
            mult = a + b + c - 2 * k + 1
            pred_h.extend([1.0 + sv] * mult)
            pred_h.extend([1.0 - sv] * mult)
        pred_h.extend([1.0] * (b * abs(c - a)))
        pred_h.extend([0.0] * (a * c * (b - 1)))
        assert len(pred_h) == dim_H
        pred_h = np.sort(np.array(pred_h))
        halmos_err = float(np.max(np.abs(h_eigs - pred_h)))
        max_halmos_err = max(max_halmos_err, halmos_err)
        assert halmos_err < 1e-11, f"Halmos mismatch at {(a,b,c)}: {halmos_err}"

        # Individually check dim M_10 and dim M_01 to verify min(dim M_10, dim M_01) = 0
        # M_10 = im(P12) cap ker(P23) = ker((I - P12) + P23)
        # M_01 = ker(P12) cap im(P23) = ker(P12 + (I - P23))
        I_H = np.eye(dim_H, dtype=np.complex128)
        d10 = int(np.sum(np.linalg.eigvalsh((I_H - P12) + P23) < 1e-8))
        d01 = int(np.sum(np.linalg.eigvalsh(P12 + (I_H - P23)) < 1e-8))
        d00 = int(np.sum(h_eigs < 1e-8))
        assert d00 == a * c * (b - 1), f"M_00 mismatch at {(a,b,c)}: {d00}"
        assert min(d10, d01) == 0, f"Both M_10 and M_01 nonzero at {(a,b,c)}: {d10}, {d01}"
        assert d10 + d01 == b * abs(c - a), f"M_10+M_01 mismatch at {(a,b,c)}"
        if a <= c:
            assert d01 == 0 and d10 == b * (c - a)
        else:
            assert d10 == 0 and d01 == b * (a - c)

        # Gap check for b = 1 vs b >= 2
        if b == 1:
            assert d00 == 0
            assert abs(h_eigs[0] - (1.0 - math.sqrt(float(lambda_exact(a, b, c, 1))))) < 1e-11
        else:
            assert d00 >= 1
            first_pos = h_eigs[d00]
            gap_pred = 1.0 - math.sqrt(float(lambda_exact(a, b, c, 1)))
            assert abs(first_pos - gap_pred) < 1e-11

    print(f"  PASS: {len(triples)}/{len(triples)} triples verified (incl. 8 b=1 frustrated cases)")
    print(f"        max su(2) err = {max_comm_err:.2e}, max proj err = {max_proj_err:.2e}")
    print(f"        max spec err  = {max_spec_err:.2e}, max Halmos err = {max_halmos_err:.2e}, max trace err = {max_trace_err:.2e}")


# ---------------------------------------------------------------------------
# Suite 2: Pure exact rational Dicke-state highest-weight proof audit
# ---------------------------------------------------------------------------

def run_suite_2():
    print("=== Suite 2: Pure exact rational Dicke-state proof audit ===")
    count_tuples = 0
    count_b_lt_k = 0

    for a in range(1, 8):
        for b in range(1, 8):
            for c in range(1, 8):
                m = min(a, c)
                for k in range(m + 1):
                    count_tuples += 1
                    if b < k:
                        count_b_lt_k += 1

                    # Construct alpha_p and beta_q (Lemma 3)
                    alpha = [
                        Fraction((-1) ** p * comb(k, p), comb(a + b, p) * comb(c, k - p))
                        for p in range(k + 1)
                    ]
                    beta = [
                        Fraction((-1) ** q * comb(k, q), comb(a, q) * comb(b + c, k - q))
                        for q in range(k + 1)
                    ]

                    # Expand v_k^(12) and v_k^(23) directly in 3-site Dicke basis e_r^(a) x e_s^(b) x e_t^(c)
                    v12 = {}
                    v23 = {}
                    for r in range(min(a, k) + 1):
                        for s in range(min(b, k - r) + 1):
                            t = k - r - s
                            if 0 <= t <= c:
                                v12[(r, s, t)] = alpha[r + s]
                                v23[(r, s, t)] = beta[r]

                    # Apply J^+ = S_1^+ + S_2^+ + S_3^+ directly on 3-site Dicke basis
                    # S^+ e_r^(n) = (n - r + 1) e_{r-1}^(n)
                    for vec, label in [(v12, "v12"), (v23, "v23")]:
                        jp = {}
                        for (r, s, t), coeff in vec.items():
                            if r > 0:
                                key = (r - 1, s, t)
                                jp[key] = jp.get(key, Fraction(0)) + coeff * (a - r + 1)
                            if s > 0:
                                key = (r, s - 1, t)
                                jp[key] = jp.get(key, Fraction(0)) + coeff * (b - s + 1)
                            if t > 0:
                                key = (r, s, t - 1)
                                jp[key] = jp.get(key, Fraction(0)) + coeff * (c - t + 1)
                        for key, val in jp.items():
                            assert val == 0, f"J^+ {label} != 0 at {(a,b,c,k)}, {key}: {val}"

                    # Compute norms & cross inner product directly in 3-site basis
                    # ||e_r^(a) x e_s^(b) x e_t^(c)||^2 = C(a,r) C(b,s) C(c,t)
                    norm12_direct = Fraction(0)
                    norm23_direct = Fraction(0)
                    cross_direct = Fraction(0)
                    for (r, s, t) in v12:
                        w = comb(a, r) * comb(b, s) * comb(c, t)
                        norm12_direct += v12[(r, s, t)] ** 2 * w
                        norm23_direct += v23[(r, s, t)] ** 2 * w
                        cross_direct += v12[(r, s, t)] * v23[(r, s, t)] * w

                    # Compare with Lemma 4 closed forms
                    num_cv = comb(a + b + c - k + 1, k)
                    norm12_pred = Fraction(num_cv, comb(a + b, k) * comb(c, k))
                    norm23_pred = Fraction(num_cv, comb(a, k) * comb(b + c, k))
                    cross_pred = Fraction(num_cv, comb(a + b, k) * comb(b + c, k))

                    assert norm12_direct == norm12_pred, f"norm12 mismatch at {(a,b,c,k)}"
                    assert norm23_direct == norm23_pred, f"norm23 mismatch at {(a,b,c,k)}"
                    assert cross_direct == cross_pred, f"cross mismatch at {(a,b,c,k)}"
                    assert cross_direct > 0

                    ratio = (cross_direct ** 2) / (norm12_direct * norm23_direct)
                    assert ratio == lambda_exact(a, b, c, k), f"ratio mismatch at {(a,b,c,k)}"

    # Also verify 1D kernel of J^+ on weight J_k inside im(P12) via exact rational elimination
    # for (a, b, c) in {1..4}^3 and all 0 <= k <= min(a+b, c)
    hw_dim_checks = 0
    for a in range(1, 5):
        for b in range(1, 5):
            for c in range(1, 5):
                for k in range(min(a + b, c) + 1):
                    hw_dim_checks += 1
                    if k == 0:
                        continue
                    # Matrix of J^+ from {e_p^(a+b) x e_{k-p}^(c)}_{p=0..k} to weight J_{k-1} (dim k)
                    # Rows q = 0..k-1, cols p = 0..k
                    M = [[Fraction(0) for _ in range(k + 1)] for _ in range(k)]
                    for p in range(k + 1):
                        if p >= 1:
                            M[p - 1][p] = Fraction(a + b - p + 1)
                        if p <= k - 1:
                            M[p][p] = Fraction(c - k + p + 1)
                    # Exact Gaussian elimination to verify rank == k
                    rank = 0
                    for col in range(k + 1):
                        piv = None
                        for row in range(rank, k):
                            if M[row][col] != 0:
                                piv = row
                                break
                        if piv is None:
                            continue
                        M[rank], M[piv] = M[piv], M[rank]
                        pv = M[rank][col]
                        M[rank] = [x / pv for x in M[rank]]
                        for row in range(k):
                            if row != rank and M[row][col] != 0:
                                f = M[row][col]
                                M[row] = [M[row][j] - f * M[rank][j] for j in range(k + 1)]
                        rank += 1
                    assert rank == k, f"Rank mismatch at {(a,b,c,k)}: {rank} != {k}"

    print(f"  PASS: {count_tuples}/{count_tuples} exact rational Dicke tuples (a,b,c in 1..7, incl. {count_b_lt_k} with b < k)")
    print(f"        {hw_dim_checks}/{hw_dim_checks} exact rational multiplicity-1 rank checks passed")


# ---------------------------------------------------------------------------
# Suite 3: Racah 6j-collapse and Condon-Shortley recoupling sign audit
# ---------------------------------------------------------------------------

def delta_sq_exact(two_a: int, two_b: int, two_c: int) -> Fraction:
    """Exact rational Delta^2(a, b, c) with integer arguments 2a, 2b, 2c."""
    assert (two_a + two_b + two_c) % 2 == 0
    s1 = (two_a + two_b - two_c) // 2
    s2 = (two_a - two_b + two_c) // 2
    s3 = (-two_a + two_b + two_c) // 2
    s4 = (two_a + two_b + two_c) // 2 + 1
    assert s1 >= 0 and s2 >= 0 and s3 >= 0, f"Triangle inequality failed for {(two_a,two_b,two_c)}"
    return Fraction(math.factorial(s1) * math.factorial(s2) * math.factorial(s3), math.factorial(s4))


def racah_6j_general(two_j1: int, two_j2: int, two_j12: int,
                     two_j3: int, two_J: int, two_j23: int):
    """
    Compute general Racah 6j-symbol squared (exact Fraction), sign (+1/-1/0),
    and (t_min, t_max) from Racah's full formula (Edmonds Eq. 6.3.7).
    """
    d_sq = (
        delta_sq_exact(two_j1, two_j2, two_j12)
        * delta_sq_exact(two_j1, two_j23, two_J)
        * delta_sq_exact(two_j3, two_j2, two_j23)
        * delta_sq_exact(two_j3, two_j12, two_J)
    )
    t1 = (two_j1 + two_j2 + two_j12) // 2
    t2 = (two_j1 + two_j23 + two_J) // 2
    t3 = (two_j3 + two_j2 + two_j23) // 2
    t4 = (two_j3 + two_j12 + two_J) // 2
    u1 = (two_j1 + two_j2 + two_j3 + two_J) // 2
    u2 = (two_j1 + two_j12 + two_j3 + two_j23) // 2
    u3 = (two_j2 + two_j12 + two_J + two_j23) // 2
    t_min = max(t1, t2, t3, t4)
    t_max = min(u1, u2, u3)

    total = Fraction(0)
    for t in range(t_min, t_max + 1):
        denom = (
            math.factorial(t - t1) * math.factorial(t - t2)
            * math.factorial(t - t3) * math.factorial(t - t4)
            * math.factorial(u1 - t) * math.factorial(u2 - t) * math.factorial(u3 - t)
        )
        total += Fraction(((-1) ** t) * math.factorial(t + 1), denom)

    sign = 0 if total == 0 else (1 if total > 0 else -1)
    sixj_sq = d_sq * (total ** 2)
    return sixj_sq, sign, t_min, t_max


def condon_shortley_hw_coupled_state(two_j1: int, two_j2: int, two_J: int) -> np.ndarray:
    """
    Construct the unique normalized highest-weight state |j1, j2; J, M=J> in
    C^{2j1+1} x C^{2j2+1} with Condon-Shortley phase convention:
      <j1, m1=j1; j2, m2=J-j1 | J, J> > 0 (i.e. r1 = 0 term is strictly positive).
    Wait: if J < j1 - j2? Not possible since J >= |j1 - j2|, so m2 = J - j1 satisfies
    -j2 <= J - j1 <= j2! Thus the term with maximal m1 = j1 (r1 = 0) ALWAYS exists!
    """
    _, _, _, Sp1, _ = su2_spin_ops(two_j1)
    _, _, _, Sp2, _ = su2_spin_ops(two_j2)
    d1, d2 = two_j1 + 1, two_j2 + 1
    k = (two_j1 + two_j2 - two_J) // 2
    assert 0 <= k <= min(two_j1, two_j2)
    # States with r1 + r2 = k: index r1 from 0 to k (with r2 = k - r1 <= two_j2)
    # Wait: if k > two_j2, r1 starts at k - two_j2? No, k <= min(two_j1, two_j2), so r1 in 0..k ALWAYS valid!
    # Solve J^+ v = 0 with v[r1=0] = 1:
    # (Sp1 x I + I x Sp2) sum c_{r1} |r1, k-r1> = 0
    # Coefficient of |r1, k-1-r1> is: c_{r1+1} * Sp1[r1, r1+1] + c_{r1} * Sp2[k-1-r1, k-r1] = 0
    c = np.zeros(k + 1, dtype=np.float64)
    c[0] = 1.0
    for r1 in range(k):
        a1 = float(np.real(Sp1[r1, r1 + 1]))
        a2 = float(np.real(Sp2[k - 1 - r1, k - r1]))
        c[r1 + 1] = -c[r1] * a2 / a1
    c = c / np.linalg.norm(c)
    # Embed in full C^{d1} x C^{d2}
    vec = np.zeros(d1 * d2, dtype=np.float64)
    for r1 in range(k + 1):
        r2 = k - r1
        vec[r1 * d2 + r2] = c[r1]
    return vec


def run_suite_3():
    print("=== Suite 3: Racah 6j-collapse & Condon-Shortley sign audit ===")
    count_6j = 0
    for a in range(1, 9):
        for b in range(1, 9):
            for c in range(1, 9):
                for k in range(min(a, c) + 1):
                    count_6j += 1
                    two_J = a + b + c - 2 * k
                    sixj_sq, sgn_6j, t_min, t_max = racah_6j_general(a, b, a + b, c, two_J, b + c)
                    assert t_min == t_max == a + b + c - k
                    # Overall recoupling sign: (-1)^{j1+j2+j3+J} * sgn_6j
                    phase_exp = (a + b + c + two_J) // 2
                    overall_sgn = ((-1) ** phase_exp) * sgn_6j
                    assert overall_sgn == 1, f"Wrong recoupling sign at {(a,b,c,k)}"
                    rec_sq = (a + b + 1) * (b + c + 1) * sixj_sq
                    assert rec_sq == lambda_exact(a, b, c, k), f"6j mismatch at {(a,b,c,k)}"

    # Direct Condon-Shortley coupled-state overlap check (both magnitude and +1 sign!)
    cs_checks = 0
    max_cs_err = 0.0
    for a in range(1, 5):
        for b in range(1, 5):
            for c in range(1, 5):
                # Build orthonormal basis of Sym^{a+b} inside H_a x H_b in CS convention
                _, _, _, Sp1, Sm1 = su2_spin_ops(a)
                _, _, _, Sp2, Sm2 = su2_spin_ops(b)
                _, _, _, Sp3, Sm3 = su2_spin_ops(c)
                Ia = np.eye(a + 1)
                Ib = np.eye(b + 1)
                Ic = np.eye(c + 1)

                # Basis |j12, m> of Sym^{a+b} generated by lowering from |0,0>
                Sm12 = np.real(np.kron(Sm1, Ib) + np.kron(Ia, Sm2))
                U12 = np.zeros(((a + 1) * (b + 1), a + b + 1), dtype=np.float64)
                U12[0, 0] = 1.0
                for r in range(a + b):
                    nxt = Sm12 @ U12[:, r]
                    U12[:, r + 1] = nxt / np.linalg.norm(nxt)

                # Basis |j23, m> of Sym^{b+c} generated by lowering from |0,0>
                Sm23 = np.real(np.kron(Sm2, Ic) + np.kron(Ib, Sm3))
                U23 = np.zeros(((b + 1) * (c + 1), b + c + 1), dtype=np.float64)
                U23[0, 0] = 1.0
                for r in range(b + c):
                    nxt = Sm23 @ U23[:, r]
                    U23[:, r + 1] = nxt / np.linalg.norm(nxt)

                for k in range(min(a, c) + 1):
                    cs_checks += 1
                    two_J = a + b + c - 2 * k
                    w12 = condon_shortley_hw_coupled_state(a + b, c, two_J)
                    w23 = condon_shortley_hw_coupled_state(a, b + c, two_J)
                    # Lift to H_a x H_b x H_c
                    psi12 = np.kron(U12, Ic) @ w12
                    psi23 = np.kron(Ia, U23) @ w23
                    ov = float(np.dot(psi12, psi23))
                    pred = math.sqrt(float(lambda_exact(a, b, c, k)))
                    err = abs(ov - pred)  # checks SIGNED overlap == +sqrt(lambda_k)
                    max_cs_err = max(max_cs_err, err)
                    assert err < 1e-12, f"CS signed overlap mismatch at {(a,b,c,k)}: {ov} vs +{pred}"

    print(f"  PASS: {count_6j}/{count_6j} exact Racah 6j-collapse checks (a,b,c in 1..8)")
    print(f"        {cs_checks}/{cs_checks} direct Condon-Shortley signed overlaps (+sqrt(lambda_k)), max err = {max_cs_err:.2e}")


# ---------------------------------------------------------------------------
# Suite 4: Full-octant threshold edge cases, monotonicity, trace, Table 3 counts
# ---------------------------------------------------------------------------

def run_suite_4():
    print("=== Suite 4: Full-octant threshold, sign regimes, monotonicity, trace, counts ===")
    sign_regimes = {}
    eq_solutions_15 = []
    conj1_triples_15 = 0
    conj1_sat_15 = 0

    for a in range(1, 21):
        for b in range(1, 21):
            for c in range(1, 21):
                # Strict monotonicity
                m = min(a, c)
                prev = lambda_exact(a, b, c, 0)
                assert prev == 1
                for k in range(1, m + 1):
                    cur = lambda_exact(a, b, c, k)
                    assert 0 < cur < prev
                    prev = cur

                s2 = lambda_exact(a, b, c, 1)
                assert s2 == Fraction(a * c, (a + b) * (b + c))

                # Full-octant threshold check across all sign regimes of (3a - b, 3c - b)
                d1 = 3 * a - b
                d2 = 3 * c - b
                s1 = "+" if d1 > 0 else ("-" if d1 < 0 else "0")
                s2_tag = "+" if d2 > 0 else ("-" if d2 < 0 else "0")
                regime = (s1, s2_tag)
                sign_regimes[regime] = sign_regimes.get(regime, 0) + 1

                cond_s2 = (s2 <= Fraction(1, 4))
                cond_poly = (3 * a * c <= b * (a + b + c))
                cond_fact = (d1 * d2 <= 4 * b * b)
                assert cond_s2 == cond_poly == cond_fact, f"Octant threshold mismatch at {(a,b,c)}"

                # When both 3a < b and 3c < b, verify product < b^2 < 4 b^2 and s2 < 1/4
                if d1 < 0 and d2 < 0:
                    assert d1 * d2 < b * b < 4 * b * b
                    assert s2 < Fraction(1, 4)

                # Equality locus
                eq_s2 = (s2 == Fraction(1, 4))
                eq_fact = (d1 * d2 == 4 * b * b)
                assert eq_s2 == eq_fact
                if eq_s2:
                    assert d1 > 0 and d2 > 0, f"Unexpected sign at 1/4 equality: {(a,b,c)}"

                # Conjecture 1 region
                if a <= b and c <= b:
                    assert s2 <= Fraction(1, 4)
                    assert (s2 == Fraction(1, 4)) == (a == b == c)

                if a <= 15 and b <= 15 and c <= 15:
                    if a <= b and c <= b:
                        conj1_triples_15 += 1
                        if s2 == Fraction(1, 4):
                            conj1_sat_15 += 1
                    if eq_s2:
                        eq_solutions_15.append((a, b, c))

    # Combinatorial trace identity check for a,b,c in 1..12
    trace_checks = 0
    for a in range(1, 13):
        for b in range(1, 13):
            for c in range(1, 13):
                trace_checks += 1
                lhs = sum((a + b + c - 2 * k + 1) * lambda_exact(a, b, c, k) for k in range(min(a, c) + 1))
                rhs = Fraction((a + b + 1) * (b + c + 1), b + 1)
                assert lhs == rhs

    # Verify Table 3 counts claimed in paper.tex
    n_tuples_6 = sum(min(a, c) + 1 for a in range(1, 7) for b in range(1, 7) for c in range(1, 7))
    n_tuples_8 = sum(min(a, c) + 1 for a in range(1, 9) for b in range(1, 9) for c in range(1, 9))
    assert n_tuples_6 == 762, f"Expected 762, got {n_tuples_6}"
    assert n_tuples_8 == 2144, f"Expected 2144, got {n_tuples_8}"
    assert conj1_triples_15 == 1240, f"Expected 1240, got {conj1_triples_15}"
    assert conj1_sat_15 == 15, f"Expected 15, got {conj1_sat_15}"
    assert len(eq_solutions_15) == 29, f"Expected 29, got {len(eq_solutions_15)}"

    print(f"  PASS: 8,000/8,000 triples (a,b,c in 1..20) verified across all 9 sign regimes:")
    print(f"        sign regimes (3a-b, 3c-b) counts = {dict(sorted(sign_regimes.items()))}")
    print(f"        {trace_checks}/{trace_checks} exact combinatorial trace checks passed")
    print(f"        Table 3 audit counts confirmed: 762, 2144, 1240, 15, 29")


# ---------------------------------------------------------------------------
# Suite 5: Primary-source controls & paper.tex Table 2 audit
# ---------------------------------------------------------------------------

def graph_aklt_s_squared_exact(edges):
    """Compute exact s^2(G) from raw multi-site SU(2) projectors for small graph G."""
    verts = sorted({v for e in edges for v in e})
    idx = {v: i for i, v in enumerate(verts)}
    deg = {v: 0 for v in verts}
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    dims = [deg[v] + 1 for v in verts]

    # Compute s^2(P_e P_{e'}) for every pair of adjacent edges using 3-site subsystem
    best = 0.0
    for i in range(len(edges)):
        for j in range(i + 1, len(edges)):
            e1, e2 = set(edges[i]), set(edges[j])
            inter = e1 & e2
            if len(inter) == 1:
                v2 = next(iter(inter))
                v1 = next(iter(e1 - inter))
                v3 = next(iter(e2 - inter))
                _, _, P12, P23 = build_three_spin_projectors(deg[v1], deg[v2], deg[v3])
                evals = np.linalg.eigvalsh(P12 @ P23 @ P12)
                sub1 = [ev for ev in evals if ev < 1.0 - 1e-8]
                if sub1:
                    best = max(best, float(max(sub1)))
    return best


def run_suite_5():
    print("=== Suite 5: Primary-source controls & paper.tex Table 2 audit ===")
    # 1. Verify CLZ23 Table III (126 entries) directly from VAKLT.tex if available
    vaklt_path = "/tmp/opencode/chen_li_zhu/src/VAKLT.tex"
    try:
        with open(vaklt_path) as f:
            v_txt = f.read()
        t3_block = v_txt[v_txt.index("\\label{tab:s2}"):v_txt.index("\\end{ruledtabular}", v_txt.index("\\label{tab:s2}"))]
        rows = []
        for line in t3_block.splitlines():
            if "\\hspace{0.5em}" in line:
                parts = line.split("&")
                vals = [Fraction(int(m.group(1)), int(m.group(2)))
                        for cell in parts[1:]
                        for m in [re.search(r"\\frac\{(\d+)\}\{(\d+)\}", cell)]]
                rows.append(vals)
        assert len(rows) == 21
        pairs = [(a, c) for a in range(1, 7) for c in range(a, 7)]
        assert len(pairs) == 21
        off_diag_quarter = []
        for row_idx, (a, c) in enumerate(pairs):
            for b in range(1, 7):
                pred = lambda_exact(a, b, c, 1)
                assert rows[row_idx][b - 1] == pred, f"Table III mismatch at {(a,b,c)}"
                if pred == Fraction(1, 4) and not (a == b == c):
                    off_diag_quarter.append((Fraction(a, 2), Fraction(b, 2), Fraction(c, 2)))
        print(f"  PASS: 126/126 CLZ23 Table III entries match verbatim; off-diag 1/4 = {off_diag_quarter}")
    except FileNotFoundError:
        print("  INFO: VAKLT.tex not present in /tmp/opencode; skipped file parse")

    # 2. Graph s^2(G) controls from raw SU(2) projectors: P_3, P_4, P_5, K_4 - e, K_{2,3}
    s2_P3 = graph_aklt_s_squared_exact([(0, 1), (1, 2)])
    s2_P4 = graph_aklt_s_squared_exact([(0, 1), (1, 2), (2, 3)])
    s2_P5 = graph_aklt_s_squared_exact([(0, 1), (1, 2), (2, 3), (3, 4)])
    s2_diamond = graph_aklt_s_squared_exact([(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)])  # K_4 - e
    assert abs(s2_P3 - 1.0 / 9.0) < 1e-12
    assert abs(s2_P4 - 1.0 / 6.0) < 1e-12
    assert abs(s2_P5 - 1.0 / 4.0) < 1e-12
    assert abs(s2_diamond - 9.0 / 25.0) < 1e-12
    print(f"  PASS: Raw SU(2) graph controls: s^2(P_3)={s2_P3:.6f} (1/9), s^2(P_4)={s2_P4:.6f} (1/6), "
          f"s^2(P_5)={s2_P5:.6f} (1/4), s^2(K_4-e)={s2_diamond:.6f} (9/25)")

    # 3. Audit all 6 rows of Table 2 in paper.tex against exact formula
    table2_printed = [
        ((1, 1, 1), [(Fraction(1), 4), (Fraction(1, 4), 2)], 6, Fraction(9, 2), 0),
        ((1, 2, 1), [(Fraction(1), 5), (Fraction(1, 9), 3)], 8, Fraction(16, 3), 1),
        ((1, 2, 2), [(Fraction(1), 6), (Fraction(1, 6), 4)], 10, Fraction(20, 3), 2),
        ((2, 2, 2), [(Fraction(1), 7), (Fraction(1, 4), 5), (Fraction(1, 36), 3)], 15, Fraction(25, 3), 4),
        ((3, 2, 3), [(Fraction(1), 9), (Fraction(9, 25), 7), (Fraction(9, 100), 5), (Fraction(1, 100), 3)], 24, Fraction(12), 9),
        ((4, 4, 4), [(Fraction(1), 13), (Fraction(1, 4), 11), (Fraction(1, 28), 9), (Fraction(1, 336), 7), (Fraction(1, 4900), 5)], 45, Fraction(81, 5), 48),
    ]
    mismatches = []
    for (a, b, c), spec_printed, rank_p, tr_p, m00_p in table2_printed:
        spec_true = [(lambda_exact(a, b, c, k), a + b + c - 2 * k + 1) for k in range(min(a, c) + 1)]
        tr_from_printed = sum(val * mult for val, mult in spec_printed)
        if spec_printed != spec_true:
            mismatches.append(((a, b, c), spec_printed, spec_true, tr_from_printed, tr_p))
    assert len(mismatches) == 1 and mismatches[0][0] == (4, 4, 4)
    abc, sp, st, tr_pr, tr_ex = mismatches[0]
    print(f"  BUG FOUND IN paper.tex TABLE 2 ROW 6 (a,b,c)={abc}:")
    print(f"        Printed spectrum: {[(str(v), m) for v, m in sp]} -> sum = {tr_pr} ({float(tr_pr):.6f})")
    print(f"        True spectrum:    {[(str(v), m) for v, m in st]} -> sum = {tr_ex} ({float(tr_ex):.6f})")


# ---------------------------------------------------------------------------
# Suite 6: Adversarial negative controls
# ---------------------------------------------------------------------------

def run_suite_6():
    print("=== Suite 6: Adversarial negative controls ===")
    # NC1: Non-maximal spin projector (spin 1 instead of spin 2 on S1=S2=S3=1)
    Q12_nonmax = spin_l_projector_eigenspace(2, 2, 2)  # spin 1 (not maximal spin 2!)
    Q23_max = spin_l_projector_eigenspace(2, 2, 4)     # maximal spin 2
    P12_nm = np.kron(Q12_nonmax, np.eye(3))
    P23_m = np.kron(np.eye(3), Q23_max)
    evals_nm = np.sort(np.linalg.eigvalsh(P12_nm @ P23_m @ P12_nm))
    sub1_nm = [ev for ev in evals_nm if 1e-8 < ev < 1.0 - 1e-8]
    max_sub1_nm = max(sub1_nm)
    # For (2,2,2) maximal projectors, s^2 = 1/4 = 0.25; here it differs completely!
    assert abs(max_sub1_nm - 0.25) > 0.1, f"NC1 unexpectedly matched 1/4: {max_sub1_nm}"
    print(f"  PASS NC1: Non-maximal projector (L12=1, L23=2) gives max sub-1 eig = {max_sub1_nm:.6f} != 0.25")

    # NC2: Sign flip in Lemma 3 vector v_k^(12) (drop (-1)^p) breaks J^+ v = 0 and overlap ratio
    a, b, c, k = 2, 2, 2, 1
    alpha_bad = [Fraction(comb(k, p), comb(a + b, p) * comb(c, k - p)) for p in range(k + 1)]
    # J^+ on (r, s, t) = (0, 0, 0): from (1,0,0), (0,1,0), (0,0,1)
    # In (a+b, c) basis: coeff of e_0^(4) x e_0^(2) is alpha_bad[1]*4 + alpha_bad[0]*2
    jp_coeff = alpha_bad[1] * (a + b) + alpha_bad[0] * c
    assert jp_coeff != 0
    print(f"  PASS NC2: Removing (-1)^p in v_1^(12) breaks HW condition: J^+ coeff = {jp_coeff} != 0")

    # NC3: General Halmos counterexample showing dim M_10 + dim M_01 != |dim im(P) - dim im(Q)|
    # Take P = diag(1, 1, 0, 0) and Q = diag(1, 0, 1, 0) on C^4 (commuting rank-2 projections!)
    P = np.diag([1.0, 1.0, 0.0, 0.0])
    Q = np.diag([1.0, 0.0, 1.0, 0.0])
    I4 = np.eye(4)
    d10 = int(np.sum(np.linalg.eigvalsh((I4 - P) + Q) < 1e-8))
    d01 = int(np.sum(np.linalg.eigvalsh(P + (I4 - Q)) < 1e-8))
    diff_ranks = abs(int(round(np.trace(P))) - int(round(np.trace(Q))))
    assert d10 == 1 and d01 == 1 and diff_ranks == 0
    assert (d10 + d01) != diff_ranks
    print(f"  PASS NC3: General Halmos counterexample confirms dim M_10 + dim M_01 = {d10+d01} != |rank P - rank Q| = {diff_ranks}")
    print("            (proving Corollary 7 proof line 775 requires citing Theorem 1(i) rank = min(dim im P12, dim im P23))")

    # NC4: Outside S1, S3 <= S2, s^2 exceeds 1/4 and approaches 1 along K_{2,q}
    assert lambda_exact(3, 2, 3, 1) == Fraction(9, 25) > Fraction(1, 4)
    assert lambda_exact(20, 2, 20, 1) == Fraction(100, 121) > Fraction(4, 5)
    print("  PASS NC4: Outside Conjecture 1 hypothesis, s^2(3,2,3)=9/25 > 1/4 and s^2(20,2,20)=100/121 -> 1")


def main():
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    run_suite_6()
    print("\nALL 6 CLEAN-ROOM AUDIT SUITES COMPLETED SUCCESSFULLY (with 1 real typo caught in paper.tex Table 2 Row 6).")


if __name__ == "__main__":
    main()
