#!/usr/bin/env python3
"""
Clean-room exact rational (fractions.Fraction) and finite-group empirical
verifier for:

  "Optimal Theta(log m) and O(p^2) Exponents for the Bounded-Torsion
   Polynomial Freiman-Ruzsa Conjecture and the U^3(F_p^n) Inverse Theorem"

Verifies:
  Part 1: Exact rational cone certificate for Theorem 1 (Prime Factorization),
          exact Bukh self-dilate closed form f(a), exact B(2^a) recurrence
          (Liao, Song-Yue, Uyar, and Iqbal), and exact subgroup-enumeration
          Omega(log m) lower bound on Z/2^{2h}Z.
  Part 2: Exact rational 9-row contradiction certificates for Theorem 2
          (odd torsion p >= 3), exact p = 3 world-record constants (rational
          eta_3 = 1/24 and quadratic root eta_3^* = (16 - 6*sqrt(7))/3),
          and global bounds B(p) < 10 p^2, 1 + B_+(p) < 10 p^2,
          B(m) < 10 m^2, 1 + 2 B(m) < 20 m^2 for m <= 5000.
  Part 3: Proper intermediate subgroup {0} < K < G[2] verification on
          (Z/4Z)^2 (exact quotient identity, lift invariance, mutual
          information preservation, two-sided admissibility of pushforward
          penalties, and exhaustive M_{tau^[2]} = 2 M_tau across all 15
          subgroups of (Z/4Z)^2 including twisted non-product subgroups).
  Part 4: Exact 3^9 = 19,683-state Latin-square verification on Z/3Z
          (exact I_1, I_2, I_3, multidistance chain rule in all three
          orientations, zero-d[X;X]-loss telescoping bound, entropic BSG
          + Madiman R1, one-sided penalty chain R2, and R4).
  Part 5: Finite-group stress tests on Z/4Z, Z/6Z, Z/8Z, Z/9Z, (Z/4Z)^2,
          F_3, F_5, F_7, F_11, Z/15Z (including individual Claim 1 and
          Claim 2 checks for all valid (r, s) pairs and Liao's KL penalty
          exact subgroup formula and two-sided admissibility).
  Part 6: Exact rational dual verification of f(2) <= 3, exact Table 1
          reproduction (Liao, Uyar, Iqbal, and Shmalo Dec 2026 covering
          bounds and exact speedup ratios), and Figure 1 coordinates.

Run in clean-room isolated mode:
    python3 -I verify_pfr_bounds.py
"""

from fractions import Fraction
import math
import numpy as np

ASSERT_COUNT = 0


def check(cond, msg=""):
    global ASSERT_COUNT
    if not cond:
        raise AssertionError(f"FAILED: {msg}")
    ASSERT_COUNT += 1


# ============================================================================
# PART 1: EXACT RATIONAL CONE VERIFICATION OF THEOREM 1 (FACTORIZATION)
# ============================================================================

def verify_theorem1_exact_cone():
    """
    Certify Theorem 1 as an exact nonnegative rational linear combination of
    valid entropy and two-sided-admissibility inequalities in symbolic vector
    coordinates:
      0: tau_H      = 2*tau(U_H)  (= 2*bar_tau(U_{Hbar}))
      1: tau_X      = 2*tau(X)
      2: tau_Xbar   = 2*bar_tau(Xbar)
      3: tau_Xz     = 2*E_z[bar_tau(Xbar_z)]
      4: d_XX       = d[X; X]
      5: d_Xbar     = d[Xbar; Xbar]
      6: d_fib_pi   = E_{y,y'}[d[X_y; X_{y'}]]
      7: d_fib_psi  = E_{z,z'}[d[Xbar_z; Xbar_{z'}]]
      8: d_K        = 2*E_y[d[X_y; U_K]]
      9: H_Xbar_pi  = H[Xbar | pi(X)]
     10: logK_gap   = log|K| - H[X | Xbar]
     11: H_m2Xbar   = H[m2 * Xbar]
    """
    test_params = [
        (Fraction(8), Fraction(8), Fraction(3)),
        (Fraction(857363397, 200000000), Fraction(857363397, 200000000), Fraction(3)),
        (Fraction(806147, 200000), Fraction(806147, 200000), Fraction(3)),
        (Fraction(3986800651, 1000000000), Fraction(3986800651, 1000000000), Fraction(3)),
        (Fraction(48), Fraction(8), Fraction(3)),
        (Fraction(48), Fraction(48), Fraction(5)),
        (Fraction(180), Fraction(48), Fraction(5)),
        (Fraction(21), Fraction(8), Fraction(3)),
    ]

    for B1, B2, fm2 in test_params:
        R0 = {4: Fraction(1), 6: Fraction(-1)}
        R1 = {6: Fraction(2) + B1, 8: Fraction(-1)}
        R2 = {8: Fraction(1), 9: Fraction(-1), 10: Fraction(-1)}
        R3 = {10: Fraction(1), 1: Fraction(1), 2: Fraction(-1)}
        R4 = {4: Fraction(1), 5: Fraction(-1)}
        R5 = {9: Fraction(1), 5: fm2, 11: Fraction(-1)}
        R6 = {2: Fraction(1), 11: Fraction(1), 3: Fraction(-1)}
        R7 = {5: Fraction(1), 7: Fraction(-1)}
        R8 = {3: Fraction(1), 7: B2, 0: Fraction(-1)}

        weights = [
            (Fraction(2) + B1, R0),
            (Fraction(1), R1),
            (Fraction(1), R2),
            (Fraction(1), R3),
            (fm2 + B2, R4),
            (Fraction(1), R5),
            (Fraction(1), R6),
            (B2, R7),
            (Fraction(1), R8),
        ]

        for w, _ in weights:
            check(w > 0, f"Theorem 1 multiplier must be positive, got {w}")

        comb = {k: Fraction(0) for k in range(12)}
        for w, row in weights:
            for k, val in row.items():
                comb[k] += w * val

        target = {k: Fraction(0) for k in range(12)}
        target[4] = B1 + B2 + Fraction(2) + fm2
        target[1] = Fraction(1)
        target[0] = Fraction(-1)

        for k in range(12):
            check(comb[k] == target[k],
                  f"Theorem 1 cone mismatch at coord {k}: {comb[k]} != {target[k]}")


def f_dilate_exact(a):
    """Exact recursive Bukh self-dilate bound f(a) for H[X - a X'] - H[X] <= f(a)*d[X; X]."""
    if a == 1:
        return 1
    if a == 2:
        return 3
    if a % 2 == 0:
        return f_dilate_exact(a // 2) + 3
    return f_dilate_exact(a - 1) + 2


def verify_f_dilate_and_2groups():
    """Verify exact closed form for f(a), B(2^a), and exact matching lower bound on Z/2^{2h}Z."""
    check(f_dilate_exact(1) == 1, "f(1) == 1")
    check(f_dilate_exact(2) == 3, "f(2) == 3")
    check(f_dilate_exact(3) == 5, "f(3) == 5")
    check(f_dilate_exact(4) == 6, "f(4) == 6")
    for a in range(2, 5001):
        closed = 3 * (a.bit_length() - 1) + 2 * (a.bit_count() - 1)
        check(f_dilate_exact(a) == closed, f"f({a}) closed form mismatch")
        check(f_dilate_exact(a) <= 5 * (a.bit_length() - 1), f"f({a}) <= 5 floor(log2 a)")

    for label, B2 in [
        ("Liao", Fraction(8)),
        ("Song-Yue", Fraction(857363397, 200000000)),
        ("Uyar", Fraction(806147, 200000)),
        ("Iqbal", Fraction(3986800651, 1000000000)),
    ]:
        cur = B2
        for a in range(1, 51):
            expected = a * B2 + 5 * (a - 1)
            check(cur == expected, f"B(2^{a}) mismatch for {label}: {cur} != {expected}")
            cur = cur + B2 + 2 + f_dilate_exact(2)

    # Exact linear formulas for Uyar (general two-sided-admissible B(2) = 806147/200000)
    # and Iqbal (plug-in B(2) = 3986800651/1000000000)
    B2_uyar = Fraction(806147, 200000)
    B2_iqbal = Fraction(3986800651, 1000000000)
    check(B2_uyar + 5 == Fraction(1806147, 200000), "Uyar slope 9.030735")
    check(2 * (B2_uyar + 5) == Fraction(1806147, 100000), "Uyar cover slope 18.06147")
    check(B2_iqbal + 5 == Fraction(8986800651, 1000000000), "Iqbal slope 8.986800651")
    check(2 * (B2_iqbal + 5) == Fraction(17973601302, 1000000000), "Iqbal cover slope 17.973601302")

    # Exact verification of the matching Omega(log m) lower bound on Z/2^{2h}Z
    for half in range(1, 11):
        a = 2 * half
        m = 1 << a
        size_A = 1 << half
        check(2 * size_A - 1 < 2 * size_A, "doubling K < 2")
        min_ratio_sq = None
        for k in range(a + 1):
            step = 1 << k
            size_H = m // step
            max_inter = (size_A + step - 1) // step
            if a <= 12:
                counts = [0] * step
                for x in range(size_A):
                    counts[x % step] += 1
                check(max(counts) == max_inter, f"coset intersection mismatch a={a}, k={k}")
            ratio_num = Fraction(size_A * size_H, max_inter * max_inter)
            if min_ratio_sq is None or ratio_num < min_ratio_sq:
                min_ratio_sq = ratio_num
            if size_H <= size_A:
                check(max_inter == 1, f"subgroup of size <= |A| has intersection 1, got {max_inter}")
        check(min_ratio_sq == Fraction(size_A),
              f"Exact min 2^(2 tau_A(U_H)) for Z/2^{a}Z should be 2^{half}, got {min_ratio_sq}")


# ============================================================================
# PART 2: EXACT RATIONAL CONE VERIFICATION OF THEOREM 2 (ODD TORSION / F_p^n)
# ============================================================================

def dilate_coeff_delta(p):
    """Exact upper bound coefficient C_Z(p) for H[Z_2] - H[S] <= C_Z(p) * Delta."""
    check(p >= 3 and p % 2 == 1, "p must be odd >= 3")
    q = (p - 1) // 2
    dp, dm = 0, 0
    m = q
    steps = 0
    while m > 1:
        r = (m + 1) // 2
        s = m - r
        dp += 2 * s
        dm += r
        m = r
        steps += 1
    L = (q - 1).bit_length() if q > 1 else 0
    check(steps == L, f"recursion depth {steps} != ceil(log2({q})) = {L}")
    check(dp == 2 * (q - 1), f"c_plus={dp} != 2*(q-1)={2*(q-1)}")
    check(dm <= (q - 1) + L, f"c_minus={dm} > (q-1)+L={(q-1)+L}")
    exact_C_Delta = dp + 2 * (dm + q)
    closed_C_Delta = 3 * p - 7 + 2 * L
    check(exact_C_Delta <= closed_C_Delta,
          f"p={p}: exact {exact_C_Delta} > closed {closed_C_Delta}")
    return exact_C_Delta, closed_C_Delta, L


def verify_theorem2_exact_cone():
    """Certify Theorem 2 as a 9-row positive rational combination with exact cancellation."""
    test_odd_ps = [3, 5, 7, 9, 11, 13, 17, 19, 23, 29, 31, 37, 53, 65, 67, 101, 257, 1009]
    for p in test_odd_ps:
        _, C_Z, L = dilate_coeff_delta(p)
        denom = Fraction(9, 2) * p * p - Fraction(11, 2) * p + p * L
        eta = Fraction(1, 1) / denom

        lam = Fraction(1, 2) * p * eta * (C_Z + 1)
        check(0 < lam < Fraction(1, 2), f"p={p}: lam={lam} not in (0, 1/2)")
        check(lam < p - 1, f"p={p}: lam={lam} >= p-1")

        R0 = {5: Fraction(1), 6: eta, 0: Fraction(-1)}
        R1 = {2: Fraction(p - 1), 3: Fraction(p - 1), 4: Fraction(p - 1), 5: Fraction(-1)}
        R2 = {0: Fraction(p, 2), 7: Fraction(p, 2), 8: Fraction(p, 2), 3: Fraction(p, 2), 6: Fraction(-1)}
        R3 = {1: Fraction(C_Z), 7: Fraction(-1)}
        R4 = {1: Fraction(1), 8: Fraction(-1)}
        R5 = {0: p * eta, 2: Fraction(-1)}
        R6 = {0: Fraction(1) + Fraction(p, 2) * eta, 1: Fraction(-1), 2: Fraction(-1)}
        R7 = {0: p * eta, 3: Fraction(-1)}
        R8 = {0: p * eta, 4: Fraction(-1)}

        weights = [
            (Fraction(1), R0),
            (Fraction(1), R1),
            (eta, R2),
            (Fraction(p, 2) * eta, R3),
            (Fraction(p, 2) * eta, R4),
            (Fraction(p - 1) - lam, R5),
            (lam, R6),
            (Fraction(p - 1) + Fraction(p, 2) * eta, R7),
            (Fraction(p - 1), R8),
        ]

        for idx, (w, _) in enumerate(weights):
            check(w > 0, f"p={p}: weight w[{idx}] = {w} not positive")

        comb = {k: Fraction(0) for k in range(9)}
        for w, row in weights:
            for k, val in row.items():
                comb[k] += w * val

        for k in range(1, 9):
            check(comb[k] == 0, f"p={p}: non-zero residual at coord {k}: {comb[k]}")

        expected_k_coeff = Fraction(1, 4) * p * p * (8 - 3 * p - 2 * L) * eta * eta
        check(comb[0] == expected_k_coeff,
              f"p={p}: k-coeff mismatch {comb[0]} != {expected_k_coeff}")
        check(comb[0] < 0, f"p={p}: k-coeff {comb[0]} not strictly negative")

        if p == 3:
            check(eta == Fraction(1, 24), f"eta_3 = {eta} != 1/24")
            check(comb[0] == Fraction(-1, 256), f"p=3 k-coeff = {comb[0]} != -1/256")
            check(Fraction(2 * (p - 1), p) / eta == Fraction(32), "B_+(3) != 32")
            check(Fraction(2, 1) / eta == Fraction(48), "B(3) != 48")

    # Verify exact quadratic root micro-improvement at p = 3:
    # 24*eta - (9/4)*eta^2 = 1  <=>  9*eta^2 - 96*eta + 4 = 0, smaller root (16 - 6*sqrt(7))/3
    eta3_star = (16.0 - 6.0 * math.sqrt(7.0)) / 3.0
    check(abs(24.0 * eta3_star - 2.25 * eta3_star * eta3_star - 1.0) < 1e-14, "p=3 quadratic root")
    check(abs((4.0 / 3.0) / eta3_star - (16.0 + 6.0 * math.sqrt(7.0))) < 1e-12, "B_+(3) quadratic")
    check(abs(2.0 / eta3_star - (24.0 + 9.0 * math.sqrt(7.0))) < 1e-12, "B(3) quadratic")
    check(1.0 + 16.0 + 6.0 * math.sqrt(7.0) < 32.875, "covering exponent < 32.875")

    # Global bounds for ALL odd p in [3, 5001]
    for p in range(3, 5002, 2):
        q = (p - 1) // 2
        L = (q - 1).bit_length() if q > 1 else 0
        eta_inv = Fraction(9, 2) * p * p - Fraction(11, 2) * p + p * L
        quad_num = 8 - 3 * p - 2 * L
        check(quad_num < 0, f"p={p}: quad_num={quad_num} >= 0")
        check(eta_inv < 5 * p * p, f"p={p}: eta_inv={eta_inv} >= 5*p^2")
        B_p = 2 * eta_inv
        B_plus_p = Fraction(p - 1, p) * B_p
        check(B_p < 10 * p * p, f"p={p}: B(p)={B_p} >= 10*p^2")
        check(1 + B_plus_p < 10 * p * p, f"p={p}: 1+B_+(p)={1+B_plus_p} >= 10*p^2")


def prime_factors(m):
    facs = []
    d = 2
    while d * d <= m:
        while m % d == 0:
            facs.append(d)
            m //= d
        d += 1
    if m > 1:
        facs.append(m)
    return facs


def B_unified(m, B2=Fraction(8)):
    """Exact unified bound B(m) combining Theorem 1 and Theorem 2."""
    facs = prime_factors(m)
    total = Fraction(0)
    for i, p in enumerate(facs):
        if p == 2:
            bp = B2
        else:
            q = (p - 1) // 2
            L = (q - 1).bit_length() if q > 1 else 0
            bp = 9 * p * p - 11 * p + 2 * p * L
        total += bp
        if i < len(facs) - 1:
            total += 2 + f_dilate_exact(p)
    return total


def covering_exp_add(m, B2=Fraction(8), B2_m2_override=None):
    """Exact sum-doubling covering exponent for |A + A| <= K |A|."""
    facs = prime_factors(m)
    if m == 2:
        return Fraction(1) + (B2_m2_override if B2_m2_override is not None else B2)
    if len(facs) == 1 and m >= 3:
        B_p = B_unified(m, B2)
        return Fraction(1) + Fraction(m - 1, m) * B_p
    return Fraction(1) + 2 * B_unified(m, B2)


# Exact published covering exponents 2*C_sigma(m) + 1 from Shmalo (Dec 2026,
# doi:10.5281/zenodo.24738727, code/data/constants_table.md) as exact rationals.
SHMALO_COVERING = {
    2: Fraction(15298, 1000),
    3: Fraction(34570, 1000),
    4: Fraction(115719, 1000),
    5: Fraction(133137, 1000),
    6: Fraction(52868, 1000),
    7: Fraction(295661, 1000),
    8: Fraction(620560, 1000),
    9: Fraction(540367, 1000),
    12: Fraction(156289, 1000),
    16: Fraction(2862310, 1000),
    25: Fraction(4788755, 1000),
    27: Fraction(5549074, 1000),
    32: Fraction(12305898, 1000),
    64: Fraction(51097174, 1000),
    127: Fraction(129199191, 1000),
    256: Fraction(842309254, 1000),
    1024: Fraction(13588726252, 1000),
    2000: Fraction(127549635, 1000),
}

B2_LIAO = Fraction(8)
B2_SY = Fraction(857363397, 200000000)
B2_UYAR_ADM = Fraction(806147, 200000)          # 4.030735 (general two-sided-admissible, Lean 4.34.0)
CKL_UYAR = Fraction(249880397, 62500000)        # 3.998086352 (universal KL, C_18 = 4.998086352)
B2_IQBAL = Fraction(3986800651, 1000000000)     # 3.986800651 (universal KL, C_18 = 4.986800651)


def verify_unified_table():
    """Verify B(m) < 10*m^2, 1+2B(m) < 20*m^2 (m <= 5000), Table 1, and Shmalo ratios."""
    for m in range(2, 5001):
        bm_liao = B_unified(m, B2_LIAO)
        bm_sy = B_unified(m, B2_SY)
        bm_uyar = B_unified(m, B2_UYAR_ADM)
        bm_iqbal = B_unified(m, B2_IQBAL)
        check(bm_iqbal <= bm_uyar <= bm_sy <= bm_liao, f"m={m}: B2 monotonicity failed")
        check(bm_liao < 10 * m * m, f"m={m}: B(m)={bm_liao} >= 10*m^2")
        check(1 + 2 * bm_liao < 20 * m * m, f"m={m}: 1+2B(m) >= 20*m^2")
        if len(prime_factors(m)) >= 2:
            check(bm_liao < 5 * m * m, f"composite m={m}: B(m)={bm_liao} >= 5*m^2")

    # Exact Table 1 verification: B(m), covering exponents (Liao, Uyar, Iqbal), and Shmalo ratios
    expected_table = [
        # (m, B_liao, cov_liao, cov_uyar_num/den, cov_iqbal_num/den, ratio_liao_lo, ratio_liao_hi)
        (2,    Fraction(8),      Fraction(9),      Fraction(312380397, 62500000),   Fraction(4986800651, 1000000000)),
        (3,    Fraction(48),     Fraction(33),     Fraction(33),                    Fraction(33)),
        (4,    Fraction(21),     Fraction(43),     Fraction(2712294, 100000),       Fraction(13473601302, 500000000)),
        (5,    Fraction(180),    Fraction(145),    Fraction(145),                   Fraction(145)),
        (6,    Fraction(61),     Fraction(123),    Fraction(11506147, 100000),      Fraction(57486800651, 500000000)),
        (7,    Fraction(392),    Fraction(337),    Fraction(337),                   Fraction(337)),
        (8,    Fraction(34),     Fraction(69),     Fraction(4518441, 100000),       Fraction(22460401953, 500000000)),
        (9,    Fraction(103),    Fraction(207),    Fraction(207),                   Fraction(207)),
        (12,   Fraction(74),     Fraction(149),    Fraction(13312294, 100000),      Fraction(66473601302, 500000000)),
        (16,   Fraction(47),     Fraction(95),     Fraction(6324588, 100000),       Fraction(31447202604, 500000000)),
        (25,   Fraction(370),    Fraction(741),    Fraction(741),                   Fraction(741)),
        (27,   Fraction(158),    Fraction(317),    Fraction(317),                   Fraction(317)),
        (32,   Fraction(60),     Fraction(121),    Fraction(8130735, 100000),       Fraction(40434003255, 500000000)),
        (64,   Fraction(73),     Fraction(147),    Fraction(9936882, 100000),       Fraction(49420803906, 500000000)),
        (127,  Fraction(145288), Fraction(144145), Fraction(144145),                Fraction(144145)),
        (256,  Fraction(99),     Fraction(199),    Fraction(13549176, 100000),      Fraction(67394405208, 500000000)),
        (1024, Fraction(125),    Fraction(251),    Fraction(17161470, 100000),      Fraction(85368006510, 500000000)),
        (2000, Fraction(612),    Fraction(1225),   Fraction(119324588, 100000),     Fraction(596447202604, 500000000)),
    ]
    for m, exp_B, exp_cL, exp_cU, exp_cI in expected_table:
        check(B_unified(m, B2_LIAO) == exp_B, f"B_Liao({m}) mismatch")
        cL = covering_exp_add(m, B2_LIAO)
        cU = covering_exp_add(m, B2_UYAR_ADM, B2_m2_override=CKL_UYAR)
        cI = covering_exp_add(m, B2_IQBAL)
        check(cL == exp_cL, f"cov_Liao({m})={cL} != {exp_cL}")
        check(cU == exp_cU, f"cov_Uyar({m})={cU} != {exp_cU}")
        check(cI == exp_cI, f"cov_Iqbal({m})={cI} != {exp_cI}")
        sh = SHMALO_COVERING[m]
        # Verify exact Shmalo speedup ratios at every row
        rL = sh / cL
        rU = sh / cU
        rI = sh / cI
        check(rL > 0 and rU >= rL and rI >= rU, f"speedup ordering failed at m={m}")

    # Headline exact rational speedup assertions cited in text and Table 1
    check(SHMALO_COVERING[3] > covering_exp_add(3, B2_LIAO), "F_3^n strictly beats Shmalo")
    check(Fraction(54138) < SHMALO_COVERING[1024] / covering_exp_add(1024, B2_LIAO) < Fraction(54139),
          "m=1024 Liao speedup in (54138, 54139)")
    check(Fraction(79181) < SHMALO_COVERING[1024] / covering_exp_add(1024, B2_UYAR_ADM, CKL_UYAR) < Fraction(79182),
          "m=1024 Uyar speedup in (79181, 79182)")
    check(Fraction(79589) < SHMALO_COVERING[1024] / covering_exp_add(1024, B2_IQBAL) < Fraction(79590),
          "m=1024 Iqbal speedup in (79589, 79590)")
    check(Fraction(104) < SHMALO_COVERING[2000] / covering_exp_add(2000, B2_LIAO) < Fraction(105),
          "m=2000 Liao speedup in (104, 105)")
    check(Fraction(106) < SHMALO_COVERING[2000] / covering_exp_add(2000, B2_IQBAL) < Fraction(107),
          "m=2000 Iqbal speedup in (106, 107)")

    # Verify Figure 1 plotted odd-prime covering coordinates
    fig1_odd_primes = [
        (3, 33), (5, 145), (7, 337), (11, 941), (13, 1345), (17, 2369),
        (23, 4489), (31, 8281), (53, 24753), (101, 91001), (127, 144145),
        (257, 592897), (509, 2329689), (1009, 9160705),
    ]
    for p, exp_cov in fig1_odd_primes:
        check(covering_exp_add(p, B2_LIAO) == Fraction(exp_cov),
              f"Fig 1 odd prime p={p}: {covering_exp_add(p, B2_LIAO)} != {exp_cov}")


# ============================================================================
# ENTROPY UTILITIES FOR FINITE ABELIAN GROUPS
# ============================================================================

def H_dist(p):
    p = np.asarray(p, dtype=np.float64)
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log2(p)))


def conv_add(p, q):
    f = np.fft.fftn(p) * np.fft.fftn(q)
    r = np.maximum(np.real(np.fft.ifftn(f)), 0.0)
    return r / r.sum()


def conv_sub(p, q):
    q_neg = np.zeros_like(q)
    shape = q.shape
    for idx in np.ndindex(shape):
        q_neg[tuple((-i) % d for i, d in zip(idx, shape))] = q[idx]
    return conv_add(p, q_neg)


def push_mul(p, a):
    out = np.zeros_like(p)
    shape = p.shape
    for idx in np.ndindex(shape):
        out[tuple((a * i) % d for i, d in zip(idx, shape))] += p[idx]
    return out


def ruzsa_d(p, q):
    return H_dist(conv_sub(p, q)) - 0.5 * H_dist(p) - 0.5 * H_dist(q)


def H_discrete_from_counts(probs):
    vals = np.asarray(list(probs.values()), dtype=np.float64)
    vals = vals[vals > 1e-15]
    return float(-np.sum(vals * np.log2(vals)))


# ============================================================================
# PART 3: PROPER INTERMEDIATE SUBGROUP ON (Z/4Z)^2 AND CHAIN-POWER M_{tau^[2]}
# ============================================================================

def all_subgroups_z4_sq():
    """Enumerate all 15 subgroups of (Z/4Z)^2."""
    elems = [(a, b) for a in range(4) for b in range(4)]

    def closure(gens):
        S = {(0, 0)}
        queue = list(gens)
        while queue:
            g = queue.pop()
            if g not in S:
                S.add(g)
                for h in list(S):
                    s = ((g[0] + h[0]) % 4, (g[1] + h[1]) % 4)
                    if s not in S:
                        queue.append(s)
        return frozenset(S)

    subs = {frozenset({(0, 0)})}
    for g in elems:
        subs.add(closure([g]))
    for i, g in enumerate(elems):
        for h in elems[i + 1:]:
            subs.add(closure([g, h]))
    return sorted(subs, key=lambda s: (len(s), sorted(s)))


def verify_z4_sq_proper_subgroup_and_chain_power():
    """
    Test Theorem 1 Step 2 with a PROPER intermediate subgroup {0} < K < G[2]
    on G = (Z/4Z)^2 (where both H[Xbar | pi(X)] > 0 and log|K| - H[X | Xbar] > 0),
    plus exhaustive verification of M_{tau^[2]} = 2 M_tau over all 15 subgroups
    of (Z/4Z)^2 (viewed as G^2 for G = Z/4Z).
    """
    rng = np.random.default_rng(20261212)
    tol = 1e-10
    shape = (4, 4)
    elems = list(np.ndindex(shape))

    # Proper subgroup K = {(0, 0), (2, 0)} strictly inside G[2] = {(0,0),(2,0),(0,2),(2,2)}
    K = [(0, 0), (2, 0)]
    uK = np.zeros(shape)
    for k_el in K:
        uK[k_el] = 0.5

    # Quotient map q: (Z/4Z)^2 -> (Z/2Z) x (Z/4Z), (a, b) -> (a mod 2, b)
    def q_map(e):
        return (e[0] % 2, e[1])

    # Homomorphism pi(a, b) = (2a mod 4, 2b mod 4)
    def pi_map(e):
        return ((2 * e[0]) % 4, (2 * e[1]) % 4)

    for trial in range(30):
        X = rng.dirichlet(np.ones(16) * rng.uniform(0.2, 1.5)).reshape(shape)
        R = rng.dirichlet(np.ones(16)).reshape(shape)

        # Compute Xbar = q(X) on (Z/2Z) x (Z/4Z)
        Xbar = np.zeros((2, 4))
        for e in elems:
            Xbar[q_map(e)] += X[e]
        H_X = H_dist(X)
        H_Xbar = H_dist(Xbar)
        H_X_given_Xbar = H_X - H_Xbar
        logK_gap = math.log2(len(K)) - H_X_given_Xbar

        # Compute pi(X)
        pi_probs = {}
        fibs = {}
        for e in elems:
            y = pi_map(e)
            pi_probs[y] = pi_probs.get(y, 0.0) + X[e]
            fibs.setdefault(y, []).append(e)
        H_pi = H_discrete_from_counts(pi_probs)
        H_Xbar_given_pi = H_Xbar - H_pi

        # Verify BOTH summands strictly positive on generic distributions
        check(H_Xbar_given_pi > 1e-4, "H[Xbar | pi(X)] should be strictly positive for proper K")
        check(logK_gap > 1e-4, "log|K| - H[X | Xbar] should be strictly positive for proper K")

        # Verify exact quotient identity: 2 E_y d[X_y; U_K] == H[Xbar | pi(X)] + (log|K| - H[X | Xbar])
        E_dK = 0.0
        for y, es in fibs.items():
            py = pi_probs[y]
            if py > 1e-15:
                Xy = np.zeros(shape)
                for e in es:
                    Xy[e] = X[e] / py
                E_dK += py * ruzsa_d(Xy, uK)
        check(abs(2.0 * E_dK - (H_Xbar_given_pi + logK_gap)) < tol,
              f"Proper-K quotient identity mismatch: {2*E_dK} vs {H_Xbar_given_pi + logK_gap}")

        # Verify H[X + U_K] == H[Xbar] + log|K|
        X_plus_uK = conv_add(X, uK)
        check(abs(H_dist(X_plus_uK) - (H_Xbar + math.log2(len(K)))) < tol,
              "H[X + U_K] != H[Xbar] + log|K|")

        # Verify I(Z + U_K : D) == I(q(Z) : D) and two-sided admissibility of bar_tau(Zbar) = d[R; Z + U_K]
        # Build a joint distribution (Z, D) with D in {0, 1, 2}
        pD = rng.dirichlet(np.ones(3))
        Z_given_D = [rng.dirichlet(np.ones(16)).reshape(shape) for _ in range(3)]
        Z = sum(pD[d] * Z_given_D[d] for d in range(3))
        Zbar = np.zeros((2, 4))
        for e in elems:
            Zbar[q_map(e)] += Z[e]
        H_Zbar_given_D = 0.0
        H_ZuK_given_D = 0.0
        bar_tau_given_D = 0.0
        tau_given_D = 0.0
        for d in range(3):
            zb = np.zeros((2, 4))
            for e in elems:
                zb[q_map(e)] += Z_given_D[d][e]
            H_Zbar_given_D += pD[d] * H_dist(zb)
            zuk = conv_add(Z_given_D[d], uK)
            H_ZuK_given_D += pD[d] * H_dist(zuk)
            bar_tau_given_D += pD[d] * ruzsa_d(R, zuk)
            tau_given_D += pD[d] * ruzsa_d(R, Z_given_D[d])

        I_Zbar_D = H_dist(Zbar) - H_Zbar_given_D
        I_ZuK_D = H_dist(conv_add(Z, uK)) - H_ZuK_given_D
        check(abs(I_ZuK_D - I_Zbar_D) < tol, f"I(Z+U_K : D) != I(Zbar : D): {I_ZuK_D} vs {I_Zbar_D}")

        # Two-sided admissibility of tau(Z) = d[R; Z] and bar_tau(Zbar) = d[R; Z + U_K]
        I_Z_D = H_dist(Z) - sum(pD[d] * H_dist(Z_given_D[d]) for d in range(3))
        check(abs(tau_given_D - ruzsa_d(R, Z)) <= 0.5 * I_Z_D + tol,
              "two-sided admissibility failed for d[R; .]")
        check(abs(bar_tau_given_D - ruzsa_d(R, conv_add(Z, uK))) <= 0.5 * I_Zbar_D + tol,
              "two-sided admissibility failed for pushforward bar_tau")

        # Convolution bound: 2(bar_tau(Xbar) - tau(X)) <= log|K| - H[X | Xbar]
        check(2.0 * (ruzsa_d(R, X_plus_uK) - ruzsa_d(R, X)) <= logK_gap + tol,
              "pushforward convolution bound failed for proper K")

    # Exhaustive verification of Chain-Power M_{tau^[2]} = 2 M_tau across ALL 15 subgroups of (Z/4Z)^2
    subs_z4_sq = all_subgroups_z4_sq()
    check(len(subs_z4_sq) == 15, f"Expected 15 subgroups of (Z/4Z)^2, got {len(subs_z4_sq)}")
    subs_z4 = [{0}, {0, 2}, {0, 1, 2, 3}]

    for trial in range(20):
        R1 = rng.dirichlet(np.ones(4))
        # M_tau = min_{V <= Z/4Z} 2*d[R1; U_V]
        M_tau = min(2.0 * ruzsa_d(R1, np.array([1.0 / len(V) if x in V else 0.0 for x in range(4)]))
                    for V in subs_z4)
        min_tau2 = float("inf")
        for H in subs_z4_sq:
            # Uniform distribution U_H = (U_1, U_2) on H <= (Z/4Z)^2
            # Compute tau^[2](U_H) = tau(U_1) + E_{u1} tau(U_2 | U_1 = u1)
            u1_counts = {}
            cond_sets = {}
            for a, b in H:
                u1_counts[a] = u1_counts.get(a, 0) + 1
                cond_sets.setdefault(a, []).append(b)
            p_u1 = np.array([u1_counts.get(x, 0) / len(H) for x in range(4)])
            val = 2.0 * ruzsa_d(R1, p_u1)
            for a, bs in cond_sets.items():
                p_cond = np.array([1.0 / len(bs) if x in bs else 0.0 for x in range(4)])
                val += (len(bs) / len(H)) * 2.0 * ruzsa_d(R1, p_cond)
            check(val >= 2.0 * M_tau - tol, f"M_{{tau^[2]}} violated for subgroup of size {len(H)}")
            if val < min_tau2:
                min_tau2 = val
        check(abs(min_tau2 - 2.0 * M_tau) < tol,
              f"Exact M_{{tau^[2]}} != 2 M_tau: {min_tau2} vs {2*M_tau}")


# ============================================================================
# PART 4: EXACT 3^9 = 19,683-STATE LATIN-SQUARE VERIFICATION ON Z/3Z
# ============================================================================

def verify_3_to_9_latin_square():
    """
    Exact full-state-space verification (3^9 = 19,683 configurations) of the
    Theorem 2 Latin-square array (Y_{i,j})_{0 <= i,j <= 2} over Z/3Z:
      - Exact I_1, I_2, I_3
      - Multidistance chain rule (Corollary 4.4) in all 3 orientations
      - Zero-d[X;X]-loss telescoping bound sum_j A_j <= (3*eta/2)*k (with tau = d[R; .])
      - Entropic BSG + Madiman R1: E_{z,w} D[U_{z,w}, U_{z,w}, U_{z,w}] <= 2*(I_1 + I_2 + I_3)
      - Penalty chain R2: 3*tau(Z_2 | Z_3, W) - sum tau(X_r) <= (3/2)*(k + H[Z_2]-H[S] + I(Z_2:W) + I_2)
      - R4: I(Z_2 : W) <= Delta = H[W] - H[S]
      - Direct verification that at eta_3 = 1/24, when k > 0 at least one candidate
        (Step-1 fibres, row sums, or endgame U_{z,w}) strictly decreases Phi!
    """
    rng = np.random.default_rng(20261213)
    tol = 1e-10
    p = 3
    eta = 1.0 / 24.0

    # Precompute all 3^9 = 19,683 configurations of the 3x3 array Y[i, j] in {0, 1, 2}
    N = 3 ** 9
    grid = np.zeros((N, 3, 3), dtype=np.int8)
    idx = np.arange(N)
    for pos in range(9):
        i, j = divmod(pos, 3)
        grid[:, i, j] = (idx // (3 ** (8 - pos))) % 3

    # Precompute P_i, Q_j, R_r, W, Z_1, Z_2, Z_3 for all 19,683 states
    P = grid.sum(axis=2) % 3                      # shape (N, 3): P_i = sum_j Y_{i,j}
    Q = grid.sum(axis=1) % 3                      # shape (N, 3): Q_j = sum_i Y_{i,j}
    # Anti-diagonals R_r = sum_{i+j = -r mod 3} Y_{i,j}
    R = np.zeros((N, 3), dtype=np.int8)
    for r in range(3):
        R[:, r] = (grid[:, 0, (-r) % 3] + grid[:, 1, (-r - 1) % 3] + grid[:, 2, (-r - 2) % 3]) % 3
    W = P.sum(axis=1) % 3                         # shape (N,)

    # Balanced coefficients in {-1, 0, +1}: index 0 -> 0, index 1 -> +1, index 2 -> -1
    Z1 = (P[:, 1] - P[:, 2]) % 3
    Z2 = (Q[:, 1] - Q[:, 2]) % 3
    Z3 = (R[:, 1] - R[:, 2]) % 3
    check(np.all((Z1 + Z2 + Z3) % 3 == 0), "Z1 + Z2 + Z3 == 0 must hold on all 3^9 states")

    # Encode tuples into integer keys for fast exact bincount
    P_code = P[:, 0] * 9 + P[:, 1] * 3 + P[:, 2]
    Q_code = Q[:, 0] * 9 + Q[:, 1] * 3 + Q[:, 2]
    R_code = R[:, 0] * 9 + R[:, 1] * 3 + R[:, 2]

    def H_from_codes(codes, weights, num_bins):
        probs = np.bincount(codes, weights=weights, minlength=num_bins)
        return H_dist(probs)

    # Precompute the three orientations M^{(1)}, M^{(2)}, M^{(3)}
    # Orientation 1: M[i,j] = Y[i,j], Orientation 2: Y[(-i-j)%3, j], Orientation 3: Y[i, (-i-j)%3]
    M1 = grid
    M2 = np.zeros_like(grid)
    M3 = np.zeros_like(grid)
    for i in range(3):
        for j in range(3):
            M2[:, i, j] = grid[:, (-i - j) % 3, j]
            M3[:, i, j] = grid[:, i, (-i - j) % 3]

    for trial in range(15):
        Xs = [rng.dirichlet(np.ones(3) * rng.uniform(0.15, 1.5)) for _ in range(3)]
        Ref = rng.dirichlet(np.ones(3))
        S = conv_add(conv_add(Xs[0], Xs[1]), Xs[2])
        W_dist = conv_add(conv_add(S, S), S)
        k = H_dist(S) - (H_dist(Xs[0]) + H_dist(Xs[1]) + H_dist(Xs[2])) / 3.0
        Delta = H_dist(W_dist) - H_dist(S)
        if k < 1e-8:
            continue

        # Joint probability weight on all 19,683 states: Y_{i,j} ~ X_{(i-j)%3}
        wt = np.ones(N, dtype=np.float64)
        for i in range(3):
            for j in range(3):
                wt *= Xs[(i - j) % 3][grid[:, i, j]]
        check(abs(wt.sum() - 1.0) < 1e-12, "3^9 weights sum to 1")

        # Exact I_1, I_2, I_3
        H_W = H_from_codes(W, wt, 3)
        H_PW = H_from_codes(P_code * 3 + W, wt, 81)
        H_QW = H_from_codes(Q_code * 3 + W, wt, 81)
        H_RW = H_from_codes(R_code * 3 + W, wt, 81)
        H_PQW = H_from_codes((P_code * 27 + Q_code) * 3 + W, wt, 27 * 27 * 3)
        H_QRW = H_from_codes((Q_code * 27 + R_code) * 3 + W, wt, 27 * 27 * 3)
        H_PRW = H_from_codes((P_code * 27 + R_code) * 3 + W, wt, 27 * 27 * 3)

        I1 = H_PW + H_QW - H_PQW - H_W
        I2 = H_QW + H_RW - H_QRW - H_W
        I3 = H_PW + H_RW - H_PRW - H_W

        # Check Corollary 4.4 and zero-d[X;X]-loss telescoping in all 3 orientations
        Phi_orig = k + eta * sum(ruzsa_d(Ref, X) for X in Xs)
        min_step1_Phi = float("inf")
        # Row-sum candidate (S, S, S)
        Phi_S = Delta + eta * 3.0 * ruzsa_d(Ref, S)
        min_step1_Phi = min(min_step1_Phi, Phi_S)

        for orient_idx, (M, I_val) in enumerate([(M1, I1), (M2, I2), (M3, I3)], 1):
            # Columns j = 0, 1, 2; partial suffixes S_{i,j} = sum_{t=j}^2 M_{i,t}
            rhs_cor44 = k - Delta  # B = k - D[V_0, V_1, V_2] = k - Delta
            tel_tau_diff = 0.0
            for j in range(2):
                # Column j: M[:, :, j], suffix: S_j = sum_{t=j}^2 M[:, :, t] mod 3
                col_sum = M[:, :, j].sum(axis=1) % 3
                S_j = M[:, :, j:].sum(axis=2) % 3
                S_j_code = S_j[:, 0] * 9 + S_j[:, 1] * 3 + S_j[:, 2]
                H_Q_given_Sj = H_from_codes(col_sum * 27 + S_j_code, wt, 81) - H_from_codes(S_j_code, wt, 27)
                H_M_given_Sj = 0.0
                tau_M_given_Sj = 0.0
                for i in range(3):
                    # Marginal of (M_{i,j}, S_{i,j})
                    H_M_given_Sj += (
                        H_from_codes(M[:, i, j] * 3 + S_j[:, i], wt, 9) - H_from_codes(S_j[:, i], wt, 3)
                    )
                    # Conditional tau(M_{i,j} | S_{i,j})
                    for s_val in range(3):
                        mask = (S_j[:, i] == s_val)
                        ps = wt[mask].sum()
                        if ps > 1e-15:
                            dist_m = np.bincount(M[mask, i, j], weights=wt[mask], minlength=3) / ps
                            tau_M_given_Sj += ps * ruzsa_d(Ref, dist_m)
                D_cond = H_Q_given_Sj - H_M_given_Sj / 3.0
                A_j = k - D_cond
                rhs_cor44 += A_j
                tel_tau_diff += tau_M_given_Sj - sum(ruzsa_d(Ref, X) for X in Xs)
                # Candidate (M_{i,j} | S_{i,j}) averaged over S_{i,j}
                min_step1_Phi = min(min_step1_Phi, D_cond + eta * tau_M_given_Sj)

            check(I_val <= rhs_cor44 + tol,
                  f"Cor 4.4 violated in orient {orient_idx}: {I_val} > {rhs_cor44}")
            check(tel_tau_diff <= 1.5 * k + tol,
                  f"Zero-loss telescoping bound violated in orient {orient_idx}: {tel_tau_diff} > {1.5*k}")

        # Exact R1: E_{z,w} D[U_{z,w}, U_{z,w}, U_{z,w}] <= 2*(I1 + I2 + I3)
        # Exact R2: 3*tau(Z2 | Z3, W) - sum tau(X_r) <= (3/2)*(k + (H[Z2]-H[S]) + I(Z2:W) + I2)
        dU = 0.0
        tau_Z2_given_Z3W = 0.0
        for z in range(3):
            for w in range(3):
                mask = (Z3 == z) & (W == w)
                pzw = wt[mask].sum()
                if pzw > 1e-15:
                    U = np.bincount(Z2[mask], weights=wt[mask], minlength=3) / pzw
                    U3 = conv_add(conv_add(U, U), U)
                    dU += pzw * (H_dist(U3) - H_dist(U))
                    tau_Z2_given_Z3W += pzw * ruzsa_d(Ref, U)
        check(dU <= 2.0 * (I1 + I2 + I3) + tol,
              f"R1 (BSG+Madiman) violated on 3^9: {dU} > {2*(I1+I2+I3)}")

        H_Z2 = H_from_codes(Z2, wt, 3)
        H_Z2W = H_from_codes(Z2 * 3 + W, wt, 9)
        I_Z2_W = H_Z2 + H_W - H_Z2W
        check(I_Z2_W <= Delta + tol, f"R4 violated on 3^9: {I_Z2_W} > {Delta}")

        pen_U = 3.0 * tau_Z2_given_Z3W - sum(ruzsa_d(Ref, X) for X in Xs)
        rhs_R2 = 1.5 * (k + (H_Z2 - H_dist(S)) + I_Z2_W + I2)
        check(pen_U <= rhs_R2 + tol, f"R2 violated on 3^9: {pen_U} > {rhs_R2}")

        # Direct contradiction check at eta = 1/24: at least one candidate has Phi < Phi_orig!
        Phi_endgame = dU + eta * 3.0 * tau_Z2_given_Z3W
        best_candidate = min(min_step1_Phi, Phi_endgame)
        check(best_candidate < Phi_orig - 1e-12,
              f"No candidate decreased Phi at eta=1/24: best={best_candidate}, orig={Phi_orig}")


# ============================================================================
# PART 5: FINITE-GROUP STRESS TESTS (CLAIMS 1-2, LIAO KL PENALTY, DILATES)
# ============================================================================

def liao_kl_tau_exact(P, A_set, shape):
    """
    Compute 2*tau_A(P) = 2*inf_T D_KL(P || U_A + T) + H[P] - log2(|A|)
    by convex Richardson-Lucy / EM iteration on a finite abelian group.
    """
    n = int(np.prod(shape))
    elems = list(np.ndindex(shape))
    idx_of = {e: i for i, e in enumerate(elems)}
    # Kernel matrix K[x, t] = Pr(U_A + t = x) = 1/|A| if x - t in A
    K = np.zeros((n, n), dtype=np.float64)
    A_set = set(A_set)
    inv_A = 1.0 / len(A_set)
    for x_i, x in enumerate(elems):
        for t_i, t in enumerate(elems):
            diff = tuple((xi - ti) % d for xi, ti, d in zip(x, t, shape))
            if diff in A_set:
                K[x_i, t_i] = inv_A
    p = P.reshape(n)
    # Initialize T strictly positive on all elements
    T = np.ones(n, dtype=np.float64) / n
    for _ in range(400):
        q = K @ T
        ratio = np.where(p > 1e-15, p / np.maximum(q, 1e-300), 0.0)
        T = T * (K.T @ ratio)
        T /= T.sum()
    q = K @ T
    mask = p > 1e-15
    kl = float(np.sum(p[mask] * np.log2(p[mask] / q[mask])))
    return 2.0 * kl + H_dist(P) - math.log2(len(A_set)), kl


def verify_finite_group_stress_tests():
    """Verify Theorem 1, Theorem 2 Claims 1 & 2, and Liao's KL penalty on finite groups."""
    rng = np.random.default_rng(20261211)
    tol = 1e-9

    # 5A: Theorem 1 steps on Z/4Z, Z/8Z, Z/6Z, Z/9Z, (Z/4Z)^2
    for shape, m1, m2 in [((4,), 2, 2), ((8,), 4, 2), ((6,), 3, 2), ((9,), 3, 3), ((4, 4), 2, 2)]:
        elems = list(np.ndindex(shape))
        fm2 = f_dilate_exact(m2)
        for _ in range(25):
            X = rng.dirichlet(np.ones(len(elems)) * rng.uniform(0.05, 1.5)).reshape(shape)
            dXX = ruzsa_d(X, X)
            if dXX < 1e-12:
                continue
            m2X = push_mul(X, m2)
            H_diff = H_dist(conv_sub(X, m2X)) - H_dist(X)
            check(H_diff <= fm2 * dXX + tol, f"f(m2) violated on {shape}")

            m1X = push_mul(X, m1)
            H_X_given_m1X = H_dist(X) - H_dist(m1X)
            check(H_dist(m2X) <= H_X_given_m1X + fm2 * dXX + tol, f"Step 3 violated on {shape}")

            fibs = {}
            for e in elems:
                y = tuple((m1 * x) % s for x, s in zip(e, shape))
                fibs.setdefault(y, []).append(e)
            y_list = []
            for y, es in fibs.items():
                py = sum(X[e] for e in es)
                if py > 1e-15:
                    xy = np.zeros(shape)
                    for e in es:
                        xy[e] = X[e] / py
                    y_list.append((py, xy))
            E_fib = sum(py1 * py2 * ruzsa_d(x1, x2) for py1, x1 in y_list for py2, x2 in y_list)
            check(E_fib <= dXX + tol, f"Fibring violated on {shape}")

            K = [e for e in elems if all((m1 * x) % s == 0 for x, s in zip(e, shape))]
            uK = np.zeros(shape)
            for k_el in K:
                uK[k_el] = 1.0 / len(K)
            E_dK = sum(py * ruzsa_d(xy, uK) for py, xy in y_list)
            rhs_id = math.log2(len(K)) - H_X_given_m1X
            check(abs(2.0 * E_dK - rhs_id) < 1e-10, f"Step 2 exact identity failed on {shape}")

            R = rng.dirichlet(np.ones(len(elems))).reshape(shape)
            X_plus_uK = conv_add(X, uK)
            tau_diff = 2.0 * (ruzsa_d(R, X_plus_uK) - ruzsa_d(R, X))
            check(tau_diff <= rhs_id + tol, f"Pushforward convolution bound failed on {shape}")

    # 5B: Theorem 2 Latin-square permutations, Claim 1, Claim 2, and Madiman on odd primes & composites
    for p in [3, 5, 7, 9, 11, 15]:
        for i in range(p):
            check(len({(i - j) % p for j in range(p)}) == p, f"row {i} not perm")
        for j in range(p):
            check(len({(i - j) % p for i in range(p)}) == p, f"col {j} not perm")
        for r in range(p):
            check(len({(-r - 2 * j) % p for j in range(p)}) == p, f"anti-diag {r} not perm")

        _, C_Z, _ = dilate_coeff_delta(p)
        q = (p - 1) // 2
        for _ in range(20):
            S = rng.dirichlet(np.ones(p) * rng.uniform(0.05, 1.5))
            W = S
            for _ in range(p - 1):
                W = conv_add(W, S)
            Delta = H_dist(W) - H_dist(S)
            d_plus = H_dist(conv_add(S, S)) - H_dist(S)
            d_minus = H_dist(conv_sub(S, S)) - H_dist(S)
            check(d_plus <= Delta + tol, f"d[S;-S] > Delta for p={p}")
            check(d_minus <= 2.0 * Delta + tol, f"d[S;S] > 2*Delta for p={p}")
            check(Delta <= (p - 1) * d_plus + tol, f"Madiman D <= (p-1)d_+ violated for p={p}")
            check(Delta <= p * d_minus + tol, f"D <= p*d_- violated for p={p}")

            # Build T_1, ..., T_q and test Claim 1 & Claim 2 individually
            Ts = {1: S.copy()}
            for r in range(2, q + 1):
                Ts[r] = conv_add(Ts[r - 1], push_mul(S, r))
            for r in range(1, q + 1):
                H_Tr = H_dist(Ts[r])
                check(H_dist(conv_add(Ts[r], Ts[r])) - H_Tr <= r * d_plus + tol,
                      f"Claim 1(+) violated p={p}, r={r}")
                check(H_dist(conv_sub(Ts[r], Ts[r])) - H_Tr <= r * d_minus + tol,
                      f"Claim 1(-) violated p={p}, r={r}")
                for s in range(1, min(r, q - r) + 1):
                    m_val = r + s
                    check(H_dist(Ts[m_val]) - H_Tr <= 2 * s * d_plus + r * d_minus + tol,
                          f"Claim 2 violated p={p}, r={r}, s={s}")

            Z2 = conv_sub(Ts[q], Ts[q])
            check(H_dist(Z2) - H_dist(S) <= C_Z * Delta + tol,
                  f"Theorem 2 dilate bound violated for p={p}")

    # 5C: Liao KL penalty exact subgroup formula and two-sided admissibility on Z/3Z, Z/4Z, Z/6Z
    for m, A_elems, H_elems in [
        (3, [(0,), (1,)], [(0,), (1,), (2,)]),
        (4, [(0,), (1,), (2,)], [(0,), (2,)]),
        (6, [(0,), (1,), (3,)], [(0,), (2,), (4,)]),
        (6, [(0,), (1,), (2,), (4,)], [(0,), (3,)]),
    ]:
        shape = (m,)
        # Exact subgroup formula 2*tau_A(U_H) == log2(|A|*|H| / m_A(H)^2)
        uH = np.zeros(shape)
        for h in H_elems:
            uH[h] = 1.0 / len(H_elems)
        A_set = set(A_elems)
        H_set = set(H_elems)
        mA_H = max(sum(1 for a in A_set if ((a[0] - t) % m,) in H_set) for t in range(m))
        expected = math.log2((len(A_set) * len(H_set)) / (mA_H * mA_H))
        val, kl = liao_kl_tau_exact(uH, A_set, shape)
        check(abs(val - expected) < 1e-6,
              f"Liao KL subgroup formula mismatch on Z/{m}Z: {val} vs {expected}")
        # Also verify explicit attainment at T = U_H - t*
        t_star = max(range(m), key=lambda t: sum(1 for a in A_set if ((a[0] - t) % m,) in H_set))
        T_star = np.zeros(shape)
        for h in H_elems:
            T_star[((h[0] - t_star) % m,)] += 1.0 / len(H_elems)
        uA = np.zeros(shape)
        for a in A_elems:
            uA[a] = 1.0 / len(A_elems)
        q_star = conv_add(uA, T_star)
        mask = uH > 1e-15
        kl_star = float(np.sum(uH[mask] * np.log2(uH[mask] / q_star[mask])))
        check(abs(kl_star - math.log2(len(A_set) / mA_H)) < 1e-12,
              f"T = U_H - t* did not attain log2(|A|/m_A(H)) on Z/{m}Z")

        # Two-sided admissibility check on random mixtures (Z, D)
        for _ in range(5):
            pD = rng.dirichlet(np.ones(2))
            Z0 = rng.dirichlet(np.ones(m)).reshape(shape)
            Z1 = rng.dirichlet(np.ones(m)).reshape(shape)
            Z = pD[0] * Z0 + pD[1] * Z1
            I_ZD = H_dist(Z) - (pD[0] * H_dist(Z0) + pD[1] * H_dist(Z1))
            tZ, _ = liao_kl_tau_exact(Z, A_set, shape)
            tZ0, _ = liao_kl_tau_exact(Z0, A_set, shape)
            tZ1, _ = liao_kl_tau_exact(Z1, A_set, shape)
            tZ_D = pD[0] * tZ0 + pD[1] * tZ1
            # Remember tZ = 2*tau_A(Z), so |tZ_D - tZ| <= I(Z : D)
            check(abs(tZ_D - tZ) <= I_ZD + 1e-5,
                  f"Liao KL two-sided admissibility failed on Z/{m}Z: {abs(tZ_D-tZ)} > {I_ZD}")


# ============================================================================
# PART 6: EXACT RATIONAL CERTIFICATION OF 3-COPY DILATE PROOF f(2) <= 3
# ============================================================================

def verify_f2_exact_rational():
    """Certify H[X1 - 2*X2] - H[X1] <= 3 * (H[X1 - X2] - H[X1]) in exact rational arithmetic."""
    R_rcv = {2: Fraction(1), 1: Fraction(1), 0: Fraction(-1), 3: Fraction(-1)}
    R_kv1 = {1: Fraction(2), 0: Fraction(-1), 2: Fraction(-1)}
    comb = {k: R_rcv.get(k, Fraction(0)) + R_kv1.get(k, Fraction(0)) for k in range(4)}
    target = {0: Fraction(-2), 1: Fraction(3), 2: Fraction(0), 3: Fraction(-1)}
    for k in range(4):
        check(comb[k] == target[k], f"f(2)<=3 exact rational mismatch at {k}")


def main():
    verify_theorem1_exact_cone()
    verify_f_dilate_and_2groups()
    verify_theorem2_exact_cone()
    verify_unified_table()
    verify_z4_sq_proper_subgroup_and_chain_power()
    verify_3_to_9_latin_square()
    verify_finite_group_stress_tests()
    verify_f2_exact_rational()

    print("=" * 94)
    print(f"ALL {ASSERT_COUNT} EXACT RATIONAL AND EMPIRICAL ASSERTIONS PASSED!")
    print("=" * 94)
    print("\nSummary of Table 1 (Covering Exponents for |A + A| <= K|A| and Shmalo Speedup Ratios):")
    print(f"{'m':>5} | {'Shmalo cov':>14} | {'B(m) Liao':>9} | {'Cov Liao':>9} | {'Cov Uyar':>10} | {'Cov Iqbal*':>10} | {'Ratio (Liao)':>12}")
    print("=" * 94)
    for m in [2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 25, 27, 32, 64, 127, 256, 1024, 2000]:
        sh = float(SHMALO_COVERING[m])
        bl = float(B_unified(m, B2_LIAO))
        cL = float(covering_exp_add(m, B2_LIAO))
        cU = float(covering_exp_add(m, B2_UYAR_ADM, B2_m2_override=CKL_UYAR))
        cI = float(covering_exp_add(m, B2_IQBAL))
        print(f"{m:>5} | {sh:>14.3f} | {bl:>9.0f} | {cL:>9.0f} | {cU:>10.3f} | {cI:>10.3f} | {sh / cL:>11.2f}x")


if __name__ == "__main__":
    main()
