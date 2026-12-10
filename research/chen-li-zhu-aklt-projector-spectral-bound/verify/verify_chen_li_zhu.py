#!/usr/bin/env python3
"""Clean-room exact-arithmetic verification suite for the full spectrum of
P_{12} P_{23} P_{12} and the proof of Conjecture 1 of:

    Tianyi Chen, Yunting Li, and Huangjun Zhu,
    "Efficient verification of Affleck-Kennedy-Lieb-Tasaki states",
    Phys. Rev. A 107, 022616 (2023), arXiv:2206.15307v1
    (Sec. V.B, Conjecture 1, Eq. (80), p. 10; Table III, p. 11).

Uses only the Python standard library (math, fractions) and numpy for the
independent raw SU(2) matrix cross-checks. Exits with status 0 iff all checks pass.
"""

from __future__ import annotations

import math
from fractions import Fraction
import numpy as np


def spin_operators(two_s: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Raw SU(2) spin matrices (S_+, S_-, S_z) for spin S = two_s / 2
    in the orthonormal basis |S, S>, |S, S-1>, ..., |S, -S>."""
    d = two_s + 1
    s = two_s / 2.0
    ms = np.array([s - r for r in range(d)], dtype=float)
    Sz = np.diag(ms)
    Sp = np.zeros((d, d), dtype=float)
    for r in range(1, d):
        m = ms[r]
        Sp[r - 1, r] = math.sqrt(s * (s + 1.0) - m * (m + 1.0))
    Sm = Sp.T
    return Sp, Sm, Sz


def max_spin_projector_eigh(two_sa: int, two_sb: int) -> np.ndarray:
    """Maximal-spin projector P_{Sa+Sb}(S_a + S_b) via eigendecomposition of (S_a + S_b)^2."""
    Spa, Sma, Sza = spin_operators(two_sa)
    Spb, Smb, Szb = spin_operators(two_sb)
    Ia = np.eye(two_sa + 1)
    Ib = np.eye(two_sb + 1)
    Jp = np.kron(Spa, Ib) + np.kron(Ia, Spb)
    Jm = np.kron(Sma, Ib) + np.kron(Ia, Smb)
    Jz = np.kron(Sza, Ib) + np.kron(Ia, Szb)
    J2 = Jm @ Jp + Jz @ Jz + Jz
    smax = (two_sa + two_sb) / 2.0
    target = smax * (smax + 1.0)
    vals, vecs = np.linalg.eigh(J2)
    mask = np.abs(vals - target) < 1e-9
    assert int(np.sum(mask)) == two_sa + two_sb + 1
    V = vecs[:, mask]
    return V @ V.T


def max_spin_projector_poly(two_sa: int, two_sb: int) -> np.ndarray:
    """Maximal-spin projector via Chen-Li-Zhu Eq. (30) Lagrange polynomial in (S_a + S_b)^2."""
    Spa, Sma, Sza = spin_operators(two_sa)
    Spb, Smb, Szb = spin_operators(two_sb)
    Ia = np.eye(two_sa + 1)
    Ib = np.eye(two_sb + 1)
    Jp = np.kron(Spa, Ib) + np.kron(Ia, Spb)
    Jm = np.kron(Sma, Ib) + np.kron(Ia, Smb)
    Jz = np.kron(Sza, Ib) + np.kron(Ia, Szb)
    J2 = Jm @ Jp + Jz @ Jz + Jz
    dim = (two_sa + 1) * (two_sb + 1)
    I = np.eye(dim)
    se = (two_sa + two_sb) / 2.0
    l_min = abs(two_sa - two_sb) // 2
    l_max_minus_1 = (two_sa + two_sb) // 2 - 1
    # Handle half-integer l accurately using two_l = |two_sa - two_sb|, ..., two_sa + two_sb - 2 (step 2)
    P = I.copy()
    for two_l in range(abs(two_sa - two_sb), two_sa + two_sb, 2):
        l = two_l / 2.0
        P = P @ ((J2 - l * (l + 1.0) * I) / (se * (se + 1.0) - l * (l + 1.0)))
    return P


def lambda_closed(a: int, b: int, c: int, k: int) -> Fraction:
    """Exact closed-form rational eigenvalue lambda_k(a, b, c) = C(a,k) C(c,k) / (C(a+b,k) C(b+c,k))."""
    num = math.comb(a, k) * math.comb(c, k)
    den = math.comb(a + b, k) * math.comb(b + c, k)
    res = Fraction(num, den)
    # Cross-check against product form
    prod = Fraction(1)
    for j in range(k):
        prod *= Fraction((a - j) * (c - j), (a + b - j) * (b + c - j))
    assert res == prod
    return res


def test_1_raw_su2_matrices() -> dict[str, int | float]:
    """Test 1: Direct SU(2) matrix construction of P_{12}, P_{23}, P_{12} P_{23} P_{12}, and P_{12} + P_{23}."""
    triples = [(a, b, c) for a in range(1, 4) for b in range(1, 4) for c in range(1, 4)]
    triples += [(1, 4, 2), (2, 4, 3), (3, 4, 3), (4, 4, 4), (2, 5, 3), (4, 3, 5)]

    max_proj_err = 0.0
    max_spec_err = 0.0
    max_ham_err = 0.0
    max_tr_err = 0.0

    for a, b, c in triples:
        P12_eigh = max_spin_projector_eigh(a, b)
        P12_poly = max_spin_projector_poly(a, b)
        P23_eigh = max_spin_projector_eigh(b, c)
        P23_poly = max_spin_projector_poly(b, c)
        proj_err = max(
            float(np.max(np.abs(P12_eigh - P12_poly))),
            float(np.max(np.abs(P23_eigh - P23_poly))),
        )
        max_proj_err = max(max_proj_err, proj_err)
        assert proj_err < 1e-11, f"Projector poly mismatch at {(a, b, c)}: {proj_err}"

        P12 = np.kron(P12_eigh, np.eye(c + 1))
        P23 = np.kron(np.eye(a + 1), P23_eigh)
        M = P12 @ P23 @ P12
        eigs = np.linalg.eigvalsh(M)

        # Build full expected spectrum of P_{12} P_{23} P_{12} including 0-multiplicity
        dim_total = (a + 1) * (b + 1) * (c + 1)
        expected_nz: list[float] = []
        for k in range(min(a, c) + 1):
            val = float(lambda_closed(a, b, c, k))
            mult = a + b + c - 2 * k + 1
            expected_nz.extend([val] * mult)
        expected_rank = min((a + b + 1) * (c + 1), (a + 1) * (b + c + 1))
        assert len(expected_nz) == expected_rank
        expected_full = np.sort(np.array([0.0] * (dim_total - expected_rank) + expected_nz))
        err = float(np.max(np.abs(np.sort(eigs) - expected_full)))
        max_spec_err = max(max_spec_err, err)
        assert err < 1e-12, f"P12 P23 P12 spectrum mismatch at {(a, b, c)}: {err}"

        # Trace identity: Tr(P12 P23) = (a + b + 1)(b + c + 1) / (b + 1)
        tr_num = float(np.trace(M))
        tr_exact = float(Fraction((a + b + 1) * (b + c + 1), b + 1))
        tr_err = abs(tr_num - tr_exact)
        max_tr_err = max(max_tr_err, tr_err)
        assert tr_err < 1e-11, f"Trace mismatch at {(a, b, c)}: {tr_err}"

        # Two-bond Hamiltonian H_{123} = P_{12} + P_{23} via Halmos two-projection theorem
        H = P12 + P23
        h_eigs = np.sort(np.linalg.eigvalsh(H))
        h_exp: list[float] = []
        # Eigenvalue 2: k = 0 sector, mult = a + b + c + 1
        h_exp.extend([2.0] * (a + b + c + 1))
        # Eigenvalues 1 +/- sqrt(lambda_k): 1 <= k <= min(a, c), mult = a + b + c - 2k + 1 each
        for k in range(1, min(a, c) + 1):
            sk = math.sqrt(float(lambda_closed(a, b, c, k)))
            mult = a + b + c - 2 * k + 1
            h_exp.extend([1.0 + sk] * mult)
            h_exp.extend([1.0 - sk] * mult)
        # Eigenvalue 1: mult = b * |c - a|
        h_exp.extend([1.0] * (b * abs(c - a)))
        # Eigenvalue 0 (AKLT ground space): mult = a * c * (b - 1)
        gs_dim = a * c * (b - 1)
        h_exp.extend([0.0] * gs_dim)
        assert len(h_exp) == dim_total
        h_err = float(np.max(np.abs(h_eigs - np.sort(np.array(h_exp)))))
        max_ham_err = max(max_ham_err, h_err)
        assert h_err < 1e-12, f"P12 + P23 spectrum mismatch at {(a, b, c)}: {h_err}"

        if b >= 2:
            gap_num = float(h_eigs[gs_dim])
            gap_exact = 1.0 - math.sqrt(float(lambda_closed(a, b, c, 1)))
            assert abs(gap_num - gap_exact) < 1e-12

    print(
        f"[PASS] Test 1: Raw SU(2) matrices (P_e poly eq, full P12 P23 P12 spectrum, "
        f"trace, and P12+P23 Halmos spectrum) on {len(triples)}/{len(triples)} spin triples "
        f"(max_proj_err={max_proj_err:.2e}, max_spec_err={max_spec_err:.2e}, "
        f"max_ham_err={max_ham_err:.2e}, max_tr_err={max_tr_err:.2e})"
    )
    return {
        "triples": len(triples),
        "max_proj_err": max_proj_err,
        "max_spec_err": max_spec_err,
        "max_ham_err": max_ham_err,
        "max_tr_err": max_tr_err,
    }


def test_2_dicke_highest_weight_exact() -> int:
    """Test 2: Elementary Dicke-state highest-weight proof in exact rational arithmetic.
    Certifies J_+ v_k^{(12)} = 0, J_+ v_k^{(23)} = 0, exact Chu-Vandermonde closed-form
    norms ||v_k^{(12)}||^2 and ||v_k^{(23)}||^2, exact 3-factor Chu-Vandermonde overlap
    <v_k^{(12)} | v_k^{(23)}>, and exact squared normalized overlap == lambda_k(a, b, c)."""
    checked = 0
    for a in range(1, 7):
        for b in range(1, 7):
            for c in range(1, 7):
                for k in range(min(a, c) + 1):
                    v12: dict[tuple[int, int, int], Fraction] = {}
                    v23: dict[tuple[int, int, int], Fraction] = {}
                    for p in range(k + 1):
                        alpha_p = Fraction(
                            ((-1) ** p) * math.comb(k, p),
                            math.comb(a + b, p) * math.comb(c, k - p),
                        )
                        t = k - p
                        for r in range(max(0, p - b), min(a, p) + 1):
                            s = p - r
                            v12[(r, s, t)] = v12.get((r, s, t), Fraction(0)) + alpha_p

                    for q in range(k + 1):
                        beta_q = Fraction(
                            ((-1) ** q) * math.comb(k, q),
                            math.comb(a, q) * math.comb(b + c, k - q),
                        )
                        r = q
                        for s in range(max(0, (k - q) - c), min(b, k - q) + 1):
                            t = (k - q) - s
                            v23[(r, s, t)] = v23.get((r, s, t), Fraction(0)) + beta_q

                    # Certify J_+ v12 == 0 and J_+ v23 == 0 identically
                    for vec in (v12, v23):
                        jp: dict[tuple[int, int, int], Fraction] = {}
                        for (r, s, t), coeff in vec.items():
                            if r > 0:
                                jp[(r - 1, s, t)] = jp.get((r - 1, s, t), Fraction(0)) + coeff * (a - r + 1)
                            if s > 0:
                                jp[(r, s - 1, t)] = jp.get((r, s - 1, t), Fraction(0)) + coeff * (b - s + 1)
                            if t > 0:
                                jp[(r, s, t - 1)] = jp.get((r, s, t - 1), Fraction(0)) + coeff * (c - t + 1)
                        assert all(val == 0 for val in jp.values()), f"J_+ != 0 at {(a, b, c, k)}"

                    def ip(u: dict[tuple[int, int, int], Fraction], w: dict[tuple[int, int, int], Fraction]) -> Fraction:
                        tot = Fraction(0)
                        for (r, s, t), cu in u.items():
                            cw = w.get((r, s, t), Fraction(0))
                            if cw != 0:
                                tot += cu * cw * math.comb(a, r) * math.comb(b, s) * math.comb(c, t)
                        return tot

                    n12 = ip(v12, v12)
                    n23 = ip(v23, v23)
                    cross = ip(v12, v23)

                    common = math.comb(a + b + c - k + 1, k)
                    exp_n12 = Fraction(common, math.comb(a + b, k) * math.comb(c, k))
                    exp_n23 = Fraction(common, math.comb(a, k) * math.comb(b + c, k))
                    exp_cross = Fraction(common, math.comb(a + b, k) * math.comb(b + c, k))

                    assert n12 == exp_n12, f"||v12||^2 mismatch at {(a, b, c, k)}: {n12} != {exp_n12}"
                    assert n23 == exp_n23, f"||v23||^2 mismatch at {(a, b, c, k)}: {n23} != {exp_n23}"
                    assert cross == exp_cross, f"<v12|v23> mismatch at {(a, b, c, k)}: {cross} != {exp_cross}"
                    assert (cross * cross) / (n12 * n23) == lambda_closed(a, b, c, k)
                    checked += 1

    print(
        f"[PASS] Test 2: Exact rational Dicke highest-weight proof "
        f"(J_+ = 0, Chu-Vandermonde norms & overlap, squared ratio == lambda_k) "
        f"verified on {checked}/{checked} (a,b,c,k) tuples (0 errors)"
    )
    return checked


def test_3_racah_1term_collapse() -> int:
    """Test 3: Exact 1-term Racah 6j-symbol collapse in exact rational arithmetic."""
    def tri_sq(two_j1: int, two_j2: int, two_j3: int) -> Fraction:
        x = (two_j1 + two_j2 - two_j3) // 2
        y = (two_j1 - two_j2 + two_j3) // 2
        z = (-two_j1 + two_j2 + two_j3) // 2
        w = (two_j1 + two_j2 + two_j3) // 2 + 1
        return Fraction(math.factorial(x) * math.factorial(y) * math.factorial(z), math.factorial(w))

    checked = 0
    for a in range(1, 9):
        for b in range(1, 9):
            for c in range(1, 9):
                for k in range(min(a, c) + 1):
                    j1, j2, j3 = a, b, c
                    j12, j23 = a + b, b + c
                    J = a + b + c - 2 * k
                    t1 = (j1 + j2 + j12) // 2
                    t2 = (j1 + j23 + J) // 2
                    t3 = (j3 + j2 + j23) // 2
                    t4 = (j3 + j12 + J) // 2
                    u1 = (j1 + j2 + j3 + J) // 2
                    u2 = (j1 + j3 + j12 + j23) // 2
                    u3 = (j2 + J + j12 + j23) // 2
                    t_min = max(t1, t2, t3, t4)
                    t_max = min(u1, u2, u3)
                    assert t_min == t_max == a + b + c - k
                    t = t_min
                    # Verify phase (-1)^{j1 + j2 + j3 + J + t} == +1
                    assert ((j1 + j2 + j3 + J) // 2 + t) % 2 == 0
                    prod_tri = (
                        tri_sq(j1, j2, j12)
                        * tri_sq(j1, j23, J)
                        * tri_sq(j3, j2, j23)
                        * tri_sq(j3, j12, J)
                    )
                    denom = (
                        math.factorial(t - t1)
                        * math.factorial(t - t2)
                        * math.factorial(t - t3)
                        * math.factorial(t - t4)
                        * math.factorial(u1 - t)
                        * math.factorial(u2 - t)
                        * math.factorial(u3 - t)
                    )
                    val = (j12 + 1) * (j23 + 1) * prod_tri * Fraction(math.factorial(t + 1), denom) ** 2
                    assert val == lambda_closed(a, b, c, k)
                    checked += 1

    print(
        f"[PASS] Test 3: Exact 1-term Racah 6j collapse (t_min = t_max = a+b+c-k, positive phase) "
        f"verified on {checked}/{checked} (a,b,c,k) tuples (0 errors)"
    )
    return checked


def test_4_published_controls_and_trace() -> dict[str, int]:
    """Test 4: Published Table III (126/126 entries), Table I (n=3 gaps), graph s(G) controls,
    and exact combinatorial trace identity across 1,000 spin triples."""
    # Verbatim transcription from Table III (p. 11) of Chen, Li, and Zhu,
    # Phys. Rev. A 107, 022616 (2023) / arXiv:2206.15307v1.
    # Rows indexed by (2*S_1, 2*S_3); columns indexed by 2*S_2 in [1, 2, 3, 4, 5, 6].
    table_iii: dict[tuple[int, int], list[str]] = {
        (1, 1): ["1/4", "1/9", "1/16", "1/25", "1/36", "1/49"],
        (1, 2): ["1/3", "1/6", "1/10", "1/15", "1/21", "1/28"],
        (1, 3): ["3/8", "1/5", "1/8", "3/35", "1/16", "1/21"],
        (1, 4): ["2/5", "2/9", "1/7", "1/10", "2/27", "2/35"],
        (1, 5): ["5/12", "5/21", "5/32", "1/9", "1/12", "5/77"],
        (1, 6): ["3/7", "1/4", "1/6", "3/25", "1/11", "1/14"],
        (2, 2): ["4/9", "1/4", "4/25", "1/9", "4/49", "1/16"],
        (2, 3): ["1/2", "3/10", "1/5", "1/7", "3/28", "1/12"],
        (2, 4): ["8/15", "1/3", "8/35", "1/6", "8/63", "1/10"],
        (2, 5): ["5/9", "5/14", "1/4", "5/27", "1/7", "5/44"],
        (2, 6): ["4/7", "3/8", "4/15", "1/5", "12/77", "1/8"],
        (3, 3): ["9/16", "9/25", "1/4", "9/49", "9/64", "1/9"],
        (3, 4): ["3/5", "2/5", "2/7", "3/14", "1/6", "2/15"],
        (3, 5): ["5/8", "3/7", "5/16", "5/21", "3/16", "5/33"],
        (3, 6): ["9/14", "9/20", "1/3", "9/35", "9/44", "1/6"],
        (4, 4): ["16/25", "4/9", "16/49", "1/4", "16/81", "4/25"],
        (4, 5): ["2/3", "10/21", "5/14", "5/18", "2/9", "2/11"],
        (4, 6): ["24/35", "1/2", "8/21", "3/10", "8/33", "1/5"],
        (5, 5): ["25/36", "25/49", "25/64", "25/81", "1/4", "25/121"],
        (5, 6): ["5/7", "15/28", "5/12", "1/3", "3/11", "5/22"],
        (6, 6): ["36/49", "9/16", "4/9", "9/25", "36/121", "1/4"],
    }

    t3_count = 0
    off_diag_quarter: list[tuple[int, int, int]] = []
    for (a, c), row in table_iii.items():
        for idx, s_str in enumerate(row):
            b = idx + 1
            pred = lambda_closed(a, b, c, 1)
            pub = Fraction(s_str)
            assert pred == pub, f"Table III mismatch at {(a, b, c)}: {pred} != {pub}"
            if pred == Fraction(1, 4) and not (a == b == c):
                off_diag_quarter.append((a, b, c))
                assert (3 * a - b) * (3 * c - b) == 4 * b * b
            t3_count += 1
    assert t3_count == 126
    assert off_diag_quarter == [(1, 2, 6), (2, 3, 5)]

    # Exact trace identity across 1,000 triples (a, b, c in 1..10)
    trace_checked = 0
    for a in range(1, 11):
        for b in range(1, 11):
            for c in range(1, 11):
                lhs = sum(
                    Fraction(a + b + c - 2 * k + 1) * lambda_closed(a, b, c, k)
                    for k in range(min(a, c) + 1)
                )
                rhs = Fraction((a + b + 1) * (b + c + 1), b + 1)
                assert lhs == rhs, f"Trace identity failed at {(a, b, c)}: {lhs} != {rhs}"
                trace_checked += 1

    # Published Table I (n = 3) open-chain spectral gaps:
    # H_{1/2, 1/2}(3): (a,b,c)=(1,2,1) -> 1 - 1/3 = 2/3 = 0.6667 (Table I: 0.667)
    # H_{1/2, 1}(3):   (a,b,c)=(1,2,2) -> 1 - 1/sqrt(6) = 0.5918 (Table I: 0.592)
    # H_{1, 1}(3):     (a,b,c)=(2,2,2) -> 1 - 1/2 = 0.5000 (Table I: 0.500)
    assert round(1.0 - math.sqrt(float(lambda_closed(1, 2, 1, 1))), 3) == 0.667
    assert round(1.0 - math.sqrt(float(lambda_closed(1, 2, 2, 1))), 3) == 0.592
    assert round(1.0 - math.sqrt(float(lambda_closed(2, 2, 2, 1))), 3) == 0.500

    # Graph s^2(G) controls
    # Open chains P_3, P_4, P_5
    assert lambda_closed(1, 2, 1, 1) == Fraction(1, 9)   # P_3: s = 1/3
    assert lambda_closed(1, 2, 2, 1) == Fraction(1, 6)   # P_4: s = 1/sqrt(6)
    assert lambda_closed(2, 2, 2, 1) == Fraction(1, 4)   # P_5+: s = 1/2
    # Star K_{1,d} for d = 2..20: degrees (1, d, 1) => s^2 = 1 / (d + 1)^2
    for d in range(2, 21):
        assert lambda_closed(1, d, 1, 1) == Fraction(1, (d + 1) ** 2)
    # Diamond graph (K_4 - e, Graph No. 8 in Table IV of CLZ23): path degrees (3, 2, 3) => s^2 = 9/25 > 1/4
    assert lambda_closed(3, 2, 3, 1) == Fraction(9, 25) > Fraction(1, 4)

    print(
        f"[PASS] Test 4: All {t3_count}/{t3_count} Table III entries (incl. off-diagonal 1/4 locus "
        f"{off_diag_quarter}), {trace_checked}/{trace_checked} exact trace identities, "
        f"Table I n=3 gaps, and graph s(G) controls verified"
    )
    return {"table_iii": t3_count, "trace_checked": trace_checked}


def test_5_monotonicity_bound_and_octant() -> dict[str, int]:
    """Test 5: Strict monotonicity in k, Conjecture 1 sharp 1/4 bound & saturation,
    and full positive-octant 1/4 characterization across 3,375 triples."""
    triples_checked = 0
    conj_domain_count = 0
    eq_in_domain = 0
    eq_total = 0

    for a in range(1, 16):
        for b in range(1, 16):
            for c in range(1, 16):
                vals = [lambda_closed(a, b, c, k) for k in range(min(a, c) + 1)]
                assert vals[0] == 1
                for i in range(len(vals) - 1):
                    assert vals[i] > vals[i + 1] > 0
                s2 = vals[1]

                # Full-octant threshold characterization
                assert (s2 <= Fraction(1, 4)) == (3 * a * c <= b * (a + b + c))
                assert (s2 == Fraction(1, 4)) == ((3 * a - b) * (3 * c - b) == 4 * b * b)
                if s2 == Fraction(1, 4):
                    eq_total += 1

                # Conjecture 1 hypothesis: S_1, S_3 <= S_2 (a, c <= b)
                if a <= b and c <= b:
                    conj_domain_count += 1
                    assert s2 <= Fraction(1, 4)
                    if a == b == c:
                        assert s2 == Fraction(1, 4)
                        eq_in_domain += 1
                    else:
                        assert s2 < Fraction(1, 4)

                triples_checked += 1

    assert eq_in_domain == 15  # exactly a = b = c in 1..15
    print(
        f"[PASS] Test 5: Strict monotonicity + Conjecture 1 sharp 1/4 bound "
        f"({conj_domain_count} triples with S_1,S_3<=S_2, {eq_in_domain} saturated at S_1=S_2=S_3) "
        f"+ full-octant threshold ({eq_total} total 1/4 solutions) verified across "
        f"{triples_checked}/{triples_checked} triples"
    )
    return {
        "triples_checked": triples_checked,
        "conj_domain_count": conj_domain_count,
        "eq_in_domain": eq_in_domain,
        "eq_total": eq_total,
    }


def main() -> int:
    test_1_raw_su2_matrices()
    test_2_dicke_highest_weight_exact()
    test_3_racah_1term_collapse()
    test_4_published_controls_and_trace()
    test_5_monotonicity_bound_and_octant()
    print("\nALL 5 CLEAN-ROOM VERIFICATION SUITES PASSED (EXIT 0).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
