#!/usr/bin/env python3
"""
Standalone Exact-Arithmetic Verification Suite for:
"Exact Braid-Fusion Positivity Cone and TASEP Limit for the Multi-State
Asymmetric Simple Exclusion Process"
(Resolving Conjectures 1 and 2 of Chihiro Matsui, J. Stat. Phys. 158 (2015), 158-191,
DOI: 10.1007/s10955-014-1121-9, arXiv:1311.7473v3).

All algebraic identities, counterexamples, braid-fusion expansions, positivity cones,
and valuation bounds are certified over exact rational arithmetic (fractions.Fraction)
using only the Python 3 standard library.
"""

from __future__ import annotations

from fractions import Fraction
from math import comb


def sign_pow(k: int) -> Fraction:
    """Exact (-1)^k as a Fraction for any integer k (including negative k)."""
    return Fraction(-1) if (k & 1) else Fraction(1)


def qint(n: int, q: Fraction) -> Fraction:
    if n == 0:
        return Fraction(0)
    if q == 1:
        return Fraction(n)
    return (q**n - q**(-n)) / (q - q**(-1))


def qfact(n: int, q: Fraction) -> Fraction:
    res = Fraction(1)
    for i in range(1, n + 1):
        res *= qint(i, q)
    return res


def qbinom(n: int, k: int, q: Fraction) -> Fraction:
    if k < 0 or k > n:
        return Fraction(0)
    if q == 1:
        return Fraction(comb(n, k))
    return qfact(n, q) / (qfact(k, q) * qfact(n - k, q))


def e_2qubit(q: Fraction) -> list[list[Fraction]]:
    z = Fraction(0)
    one = Fraction(1)
    return [
        [z, z, z, z],
        [z, q**(-1), -one, z],
        [z, -one, q, z],
        [z, z, z, z],
    ]


def T_2qubit(q: Fraction) -> list[list[Fraction]]:
    E = e_2qubit(q)
    return [
        [(q**(-1) if i == j else Fraction(0)) - E[i][j] for j in range(4)]
        for i in range(4)
    ]


def apply_pair_op(
    vec: list[Fraction],
    nbits: int,
    p1: int,
    p2: int,
    mat2: list[list[Fraction]],
) -> list[Fraction]:
    """Apply a 4x4 operator mat2 to 0-indexed qubit slots (p1, p2) of a 2^nbits vector."""
    out = [Fraction(0)] * (1 << nbits)
    s1 = nbits - 1 - p1
    s2 = nbits - 1 - p2
    for mask, val in enumerate(vec):
        if val == 0:
            continue
        b1 = (mask >> s1) & 1
        b2 = (mask >> s2) & 1
        col = (b1 << 1) | b2
        base = mask & ~(1 << s1) & ~(1 << s2)
        for row in range(4):
            c = mat2[row][col]
            if c != 0:
                nb1 = (row >> 1) & 1
                nb2 = row & 1
                out[base | (nb1 << s1) | (nb2 << s2)] += val * c
    return out


def ket_unnorm_scaled(l: int, s: int, q: Fraction) -> list[Fraction]:
    """Vector sum_{1<=n1<...<ns<=l} q^{sum n_k} |n1...ns>> (omitting q^{-s(l+1)/2})."""
    v = [Fraction(0)] * (1 << l)
    for mask in range(1 << l):
        bits = [k + 1 for k in range(l) if (mask >> (l - 1 - k)) & 1]
        if len(bits) == s:
            v[mask] = q ** sum(bits)
    return v


def ket_norm_scaled(l: int, s: int, q: Fraction) -> list[Fraction]:
    inv = Fraction(1) / qbinom(l, s, q)
    return [x * inv for x in ket_unnorm_scaled(l, s, q)]


def e_closed(l: int, r: int, rL: int, sL: int, rR: int, sR: int, q: Fraction) -> Fraction:
    """Exact single-sum closed-form formula for <rL, sL | e_i^{(l; r)} | rR, sR>."""
    if rL + sL != rR + sR:
        return Fraction(0)
    if r == 0:
        return Fraction(1) if (rL == rR and sL == sR) else Fraction(0)
    tot = Fraction(0)
    for a in range(0, l - r + 1):
        uL = rL - a
        uR = rR - a
        b = rR + sR - r - a
        if 0 <= uL <= r and 0 <= uR <= r and 0 <= b <= l - r:
            exp = (rL + rR - r - 2 * a) * (l + 1) + r * (sR - rL)
            tot += (
                (q**exp)
                * qbinom(l - r, a, q)
                * qbinom(r, uL, q)
                * qbinom(r, uR, q)
                * qbinom(l - r, b, q)
            )
    return sign_pow(sL - sR) * tot / (qbinom(l, rR, q) * qbinom(l, sR, q))


def M_closed(l: int, r: int, rL: int, sL: int, rR: int, sR: int, q: Fraction) -> Fraction:
    """Exact closed-form formula for <rL, sL | M_{i,i+1}^{(l; r)} | rR, sR>."""
    if rL + sL != rR + sR:
        return Fraction(0)
    return -e_closed(l, r, rL, sL, rR, sR, q) * (q ** (l * (sL - sR)))


def build_fused_e_fullspace(l: int, r: int, q: Fraction) -> dict[tuple[int, int, int, int], Fraction]:
    """Direct 2^{2l}-dimensional evaluation of <rL, sL | D_r | rR, sR> using nested arches."""
    E = e_2qubit(q)
    mat: dict[tuple[int, int, int, int], Fraction] = {}
    kets = [ket_norm_scaled(l, s, q) for s in range(l + 1)]
    bras = [ket_unnorm_scaled(l, s, q) for s in range(l + 1)]
    for rR in range(l + 1):
        for sR in range(l + 1):
            vec = [a * b for a in kets[rR] for b in kets[sR]]
            for t in range(1, r + 1):
                vec = apply_pair_op(vec, 2 * l, l - t, l + t - 1, E)
            scale = q ** (-(rR + sR) * (l + 1))
            for rL in range(l + 1):
                sL = rR + sR - rL
                if not (0 <= sL <= l):
                    continue
                bL = bras[rL]
                bR = bras[sL]
                ip = sum(
                    bL[i] * bR[j] * vec[(i << l) | j]
                    for i in range(1 << l)
                    for j in range(1 << l)
                )
                mat[(rL, sL, rR, sR)] = ip * scale
    return mat


def braid_crossings_ket_order(l: int, m: int) -> list[tuple[int, int]]:
    """
    Order of 0-indexed adjacent pairs (p, p+1) applied sequentially to a ket
    for B_m = prod_{a=m-1..0} (T_{l-a+m-1} ... T_{l-a}).
    """
    ops: list[tuple[int, int]] = []
    for a in range(m):
        for b in range(m):
            p = (l - 1 - a) + b
            ops.append((p, p + 1))
    return ops


def extreme_ray_c(l: int, m: int, q: Fraction) -> list[Fraction]:
    """1-indexed array c^{(m)}_1, ..., c^{(m)}_l for 0 < q <= 1."""
    return [Fraction(0)] + [
        (q ** (-m * (m - i))) * qbinom(l - i, m - i, q) if i <= m else Fraction(0)
        for i in range(1, l + 1)
    ]


def test_1_diamond_and_symmetrizer() -> int:
    """Verify diamond TL word == nested arches, U_q(sl_2) commutation, and Jones-Wenzl Y^(l)."""
    checks = 0
    for q in [Fraction(1, 3), Fraction(2, 3), Fraction(1), Fraction(3, 2)]:
        E = e_2qubit(q)
        # 1a. Diamond word D_r == nested arches on ALL 2^{2r} basis states for r=1..4
        for r in range(1, 5):
            nbits = 2 * r
            dim = 1 << nbits
            diamond_pairs = []
            for d in list(range(r)) + list(range(r - 2, -1, -1)):
                for k in range(d + 1):
                    p = (r - 1 - d) + 2 * k
                    diamond_pairs.append((p, p + 1))
            assert len(diamond_pairs) == r * r
            nested_pairs = [(r - 1 - t, r + t) for t in range(r)]
            for j in range(dim):
                v1 = [Fraction(0)] * dim
                v2 = [Fraction(0)] * dim
                v1[j] = Fraction(1)
                v2[j] = Fraction(1)
                for p1, p2 in reversed(diamond_pairs):
                    v1 = apply_pair_op(v1, nbits, p1, p2, E)
                for p1, p2 in reversed(nested_pairs):
                    v2 = apply_pair_op(v2, nbits, p1, p2, E)
                assert v1 == v2
                checks += 1

        # 1b. Jones-Wenzl idempotent Y^(l) = sum_s |s>_norm <s| satisfies e_p Y^(l) = 0,
        #     Y^(l)^2 = Y^(l), and rank(Y^(l)) = l+1 for l=1..4
        for l in range(1, 5):
            dim = 1 << l
            Y = [[Fraction(0)] * dim for _ in range(dim)]
            for s in range(l + 1):
                kn = ket_norm_scaled(l, s, q)
                bu = ket_unnorm_scaled(l, s, q)
                sc = q ** (-s * (l + 1))
                for i in range(dim):
                    if kn[i] == 0:
                        continue
                    for j in range(dim):
                        if bu[j] != 0:
                            Y[i][j] += kn[i] * bu[j] * sc
            # Verify Y is symmetric, entrywise >= 0, idempotent, and killed by all e_p
            for i in range(dim):
                for j in range(dim):
                    assert Y[i][j] == Y[j][i] and Y[i][j] >= 0
            # Trace == l + 1
            assert sum(Y[i][i] for i in range(dim)) == Fraction(l + 1)
            # Check e_p Y = 0 on every column
            for col in range(dim):
                col_vec = [Y[row][col] for row in range(dim)]
                # Check Y * col_vec == col_vec (idempotence)
                y_col = [sum(Y[row][k] * col_vec[k] for k in range(dim)) for row in range(dim)]
                assert y_col == col_vec
                for p in range(l - 1):
                    ev = apply_pair_op(col_vec, l, p, p + 1, E)
                    assert all(x == 0 for x in ev)
                checks += 1

        # 1c. Verify [e, Delta(S+)] = 0, [e, Delta(S-)] = 0, [e, Delta(q^{2Sz})] = 0 on 2 qubits
        # Use rational representation scaled by q^{1/2}: q^{1/2} Delta(S+) has entries in Q(q)
        # Delta(S+) = S+ x q^{-Sz} + q^{Sz} x S+; multiply by q^{1/2}:
        # q^{1/2} q^{Sz} = diag(q, 1), q^{1/2} q^{-Sz} = diag(1, q)
        z = Fraction(0)
        one = Fraction(1)
        dSp = [
            [z, q, one, z],
            [z, z, z, q],
            [z, z, z, one],
            [z, z, z, z],
        ]
        # Wait: check (S+ x (q^{1/2} q^{-Sz})) |10> = |00> (weight 1), |11> -> |01> (weight q)
        # Check ((q^{1/2} q^{Sz}) x S+) |01> = q |00>, |11> -> 1 |10>.
        # Basis order: |00>=0, |01>=1, |10>=2, |11>=3.
        # Col 1 (|01>): q |00>. Col 2 (|10>): 1 |00>. Col 3 (|11>): q |01> + 1 |10>.
        dSm = [[dSp[j][i] for j in range(4)] for i in range(4)]
        dK2 = [
            [q**2, z, z, z],
            [z, one, z, z],
            [z, z, one, z],
            [z, z, z, q**(-2)],
        ]
        for X in (dSp, dSm, dK2):
            EX = [[sum(E[i][k] * X[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
            XE = [[sum(X[i][k] * E[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
            assert EX == XE
            checks += 1
    print(f"[PASS 1] Diamond==nested arches, Jones-Wenzl Y^(l), and U_q(sl_2) commutation: {checks}/{checks}")
    return checks


def test_2_closed_form_and_published_controls() -> int:
    """Verify exact closed-form formula vs fullspace, Matsui Eqs. (24)-(40), (116)-(118), Prop. 1."""
    checks = 0
    # 2a. Full 2^{2l}-space vs closed-form formula
    for q in [Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1), Fraction(3, 2)]:
        for l in [1, 2, 3]:
            for r in range(0, l + 1):
                Ef = build_fused_e_fullspace(l, r, q)
                for (rL, sL, rR, sR), val in Ef.items():
                    assert val == e_closed(l, r, rL, sL, rR, sR, q)
                    checks += 1

    # 2b. Published Eqs. (24), (26), (27), (30), (36) for l=2
    q = Fraction(2, 3)
    b2 = q + q**(-1)
    assert e_closed(2, 1, 0, 1, 0, 1, q) == q**(-2) / b2
    assert e_closed(2, 1, 0, 1, 1, 0, q) == -Fraction(1) / b2
    assert e_closed(2, 1, 0, 2, 1, 1, q) == -q / (b2**2)
    assert e_closed(2, 1, 1, 1, 0, 2, q) == -q
    assert e_closed(2, 1, 1, 1, 1, 1, q) == (q**2 - 1 + q**(-2)) / b2
    assert M_closed(2, 1, 1, 0, 0, 1, q) == q**(-2) / b2
    assert M_closed(2, 1, 0, 1, 1, 0, q) == q**2 / b2
    assert M_closed(2, 1, 0, 2, 1, 1, q) == q**3 / (b2**2)
    assert M_closed(2, 1, 2, 0, 1, 1, q) == q**(-3) / (b2**2)
    assert M_closed(2, 2, 0, 2, 1, 1, q) == q / b2
    assert M_closed(2, 2, 2, 0, 1, 1, q) == q**(-1) / b2
    assert M_closed(2, 2, 0, 2, 2, 0, q) == -(q**4)
    assert M_closed(2, 2, 2, 0, 0, 2, q) == -(q**(-4))
    assert M_closed(2, 2, 1, 1, 0, 2, q) == q**(-3) * b2
    assert M_closed(2, 2, 1, 1, 2, 0, q) == q**3 * b2
    # Eq. (36) at q = 1
    one = Fraction(1)
    assert M_closed(2, 1, 1, 0, 0, 1, one) == Fraction(1, 2)
    assert M_closed(2, 1, 1, 1, 0, 2, one) == one
    assert M_closed(2, 2, 1, 1, 0, 2, one) == Fraction(2)
    assert M_closed(2, 2, 2, 0, 0, 2, one) == Fraction(-1)
    assert M_closed(2, 1, 0, 2, 1, 1, one) == Fraction(1, 4)
    assert M_closed(2, 2, 0, 2, 1, 1, one) == Fraction(1, 2)
    checks += 21

    # 2c. Eqs. (116)-(117) and corrected (118) for r=1, l=1..5
    for q_t in [Fraction(1, 2), Fraction(2, 3), Fraction(3, 2)]:
        for l in range(1, 6):
            for r0 in range(l + 1):
                for s0 in range(l + 1):
                    v116 = (
                        (q_t ** (-r0 + s0 + l + 1)) * qint(r0, q_t) * qint(l - s0, q_t)
                        + (q_t ** (-r0 + s0 - l - 1)) * qint(l - r0, q_t) * qint(s0, q_t)
                    ) / (qint(l, q_t) ** 2)
                    assert e_closed(l, 1, r0, s0, r0, s0, q_t) == v116
                    checks += 1
                    if r0 < l and s0 > 0:
                        v117 = -(q_t ** (-r0 + s0 - 1)) * qint(l - r0, q_t) * qint(s0, q_t) / (qint(l, q_t) ** 2)
                        assert e_closed(l, 1, r0 + 1, s0 - 1, r0, s0, q_t) == v117
                        checks += 1
                    if r0 > 0 and s0 < l:
                        v118_corr = -(q_t ** (-r0 + s0 + 1)) * qint(r0, q_t) * qint(l - s0, q_t) / (qint(l, q_t) ** 2)
                        assert e_closed(l, 1, r0 - 1, s0 + 1, r0, s0, q_t) == v118_corr
                        checks += 1

    # 2d. Proposition 1 (zero column sums) across l = 1..6
    for q_t in [Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1), Fraction(3, 2)]:
        for l in range(1, 7):
            for r in range(1, l + 1):
                for rR in range(l + 1):
                    for sR in range(l + 1):
                        cs = sum(
                            M_closed(l, r, rL, rR + sR - rL, rR, sR, q_t)
                            for rL in range(l + 1)
                            if 0 <= rR + sR - rL <= l
                        )
                        assert cs == 0
                        checks += 1
    print(f"[PASS 2] Closed-form formula vs fullspace, Eqs. (24)-(36)/(116)-(118), & Prop. 1 column sums: {checks}/{checks}")
    return checks


def test_3_q_inversion_symmetry() -> int:
    """Verify exact site-swap symmetry M^{(l;r)}(rL,sL; rR,sR; q) == M^{(l;r)}(sL,rL; sR,rR; q^{-1})."""
    checks = 0
    for q in [Fraction(1, 3), Fraction(2, 5), Fraction(2, 3), Fraction(1), Fraction(3, 2)]:
        qi = q**(-1)
        for l in range(1, 7):
            for r in range(1, l + 1):
                for rR in range(l + 1):
                    for sR in range(l + 1):
                        for rL in range(l + 1):
                            sL = rR + sR - rL
                            if not (0 <= sL <= l):
                                continue
                            assert M_closed(l, r, rL, sL, rR, sR, q) == M_closed(l, r, sL, rL, sR, rR, qi)
                            checks += 1
    print(f"[PASS 3] Exact q <-> q^(-1) site-swap symmetry across l=1..6: {checks}/{checks}")
    return checks


def test_4_disproof_conjecture_1() -> int:
    """Certify exact boundary matrix element formula and geometric counterexample family to Conj. 1."""
    checks = 0
    # 4a. Exact boundary formula <0, i+s | M^{(l)} | i, s> for ALL (q, l, s, i)
    for q in [Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(4, 5), Fraction(1), Fraction(3, 2)]:
        for l in range(2, 7):
            for s in range(0, l):
                for i in range(1, l - s + 1):
                    pref = (q ** (i * (l + s))) * qbinom(l - i, s, q) / qbinom(l, s, q)
                    for r in range(1, l + 1):
                        actual = qbinom(l, r, q) * M_closed(l, r, 0, i + s, i, s, q)
                        k = r - i
                        if 0 <= k <= s:
                            expected = pref * sign_pow(i - 1) * (q ** (-(l - s + 1) * k)) * qbinom(s, k, q)
                        else:
                            expected = Fraction(0)
                        assert actual == expected
                        checks += 1

    # 4b. Geometric counterexample family btilde_r = (-1)^{r-1} gamma^{r-1} for gamma in (q^l, 1)
    ce_count = 0
    for q in [Fraction(1, 4), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(4, 5), Fraction(9, 10)]:
        for l in range(2, 7):
            for weight in [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)]:
                gamma = q**l + weight * (Fraction(1) - q**l)
                assert q**l < gamma < 1
                bt = [Fraction(0)] + [sign_pow(r - 1) * (gamma ** (r - 1)) for r in range(1, l + 1)]
                # Check ALL of Matsui's Eq. (34) hold strictly
                for r in range(1, l + 1):
                    assert sign_pow(r - 1) * bt[r] == gamma ** (r - 1) > 0
                # Check ALL of Matsui's Eq. (35) hold strictly AND equal the q-binomial product
                for s in range(1, l):
                    for i in range(1, l - s + 1):
                        lhs = sum(
                            (q ** ((s - 1) * k)) * qbinom(s, k, q) * bt[k + i] * sign_pow(i - 1)
                            for k in range(s + 1)
                        )
                        prod = gamma ** (i - 1)
                        for j in range(s):
                            prod *= Fraction(1) - (q ** (2 * j)) * gamma
                        assert lhs == prod and lhs > 0
                # Check ACTUAL off-diagonal entry <0, 2 | M^{(l)} | 1, 1> is STRICTLY NEGATIVE
                actual_02_11 = sum(
                    qbinom(l, r, q) * bt[r] * M_closed(l, r, 0, 2, 1, 1, q)
                    for r in range(1, l + 1)
                )
                exact_02_11 = (q ** (l + 1)) * qint(l - 1, q) / qint(l, q) * (Fraction(1) - (q ** (-l)) * gamma)
                assert actual_02_11 == exact_02_11 and actual_02_11 < 0
                # At l = 2, explicitly confirm contradiction with Matsui Prop. 2 Eq. (29)
                if l == 2:
                    beta = (qbinom(2, 2, q) * bt[2]) / (qbinom(2, 1, q) * bt[1])
                    assert beta == -gamma / (q + q**(-1)) < -(q**2) / (q + q**(-1))
                ce_count += 1
                checks += 1
    print(f"[PASS 4] Exact boundary formula & Conjecture 1 disproof ({ce_count} counterexamples): {checks}/{checks}")
    return checks


def test_5_triangular_inversion_and_intermediate_functionals() -> int:
    """Verify exact triangular q-binomial inversion and closed-form L_{s,i}(c^{(m)})."""
    checks = 0
    for q in [Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1), Fraction(3, 2)]:
        for l in range(1, 9):
            for m in range(1, l + 1):
                c_ray = extreme_ray_c(l, m, q)
                for s in range(0, l):
                    for i in range(1, l - s + 1):
                        val = sum(
                            sign_pow(k) * (q ** (-(l - s + 1) * k)) * qbinom(s, k, q) * c_ray[i + k]
                            for k in range(s + 1)
                        )
                        expected = (
                            (q ** (-(m - s) * (m - i))) * qbinom(l - i - s, m - i, q)
                            if (i <= m <= l - s)
                            else Fraction(0)
                        )
                        assert val == expected
                        # Special top-row case s = l - i gives Kronecker delta_{i, m}
                        if s == l - i:
                            assert val == (Fraction(1) if i == m else Fraction(0))
                        checks += 1
    print(f"[PASS 5] Exact triangular q-binomial inversion & closed-form L_{{s,i}}(c^(m)) (l=1..8): {checks}/{checks}")
    return checks


def test_6_hecke_braid_fusion_identity() -> int:
    """Verify Hecke braid relations, Single-Path Lemma, upper-triangular basis, and Braid-Fusion Identity."""
    checks = 0
    for q in [Fraction(1, 2), Fraction(2, 3), Fraction(3, 4), Fraction(1), Fraction(3, 2)]:
        T = T_2qubit(q)
        # 6a. Symmetry T^T = T (all q > 0), entrywise nonnegativity for 0 < q <= 1, and swap at q = 1
        for i in range(4):
            for j in range(4):
                assert T[i][j] == T[j][i]
                if q <= 1:
                    assert T[i][j] >= 0
        if q == 1:
            assert T == [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]
        # 6b. Braid relation T_1 T_2 T_1 == T_2 T_1 T_2 on (C^2)^{\otimes 3}
        for j in range(8):
            v1 = [Fraction(0)] * 8
            v2 = [Fraction(0)] * 8
            v1[j] = Fraction(1)
            v2[j] = Fraction(1)
            v1 = apply_pair_op(apply_pair_op(apply_pair_op(v1, 3, 0, 1, T), 3, 1, 2, T), 3, 0, 1, T)
            v2 = apply_pair_op(apply_pair_op(apply_pair_op(v2, 3, 1, 2, T), 3, 0, 1, T), 3, 1, 2, T)
            assert v1 == v2
            checks += 1

        # 6c. Single-Path Braid Action Lemma, upper-triangular <r,l-r|e^(l;k)|0,l>, and Braid-Fusion Identity
        for l in [1, 2, 3, 4]:
            if l == 4 and q != Fraction(2, 3):
                continue
            E_sym = {k: build_fused_e_fullspace(l, k, q) for k in range(0, l + 1)}
            # Verify upper-triangular formula <r, l-r | e^(l;k) | 0, l>
            for k in range(0, l + 1):
                for r in range(0, l + 1):
                    exp_val = (
                        sign_pow(r) * (q ** (r * (l - k + 1) - k)) * qbinom(k, r, q)
                        if r <= k
                        else Fraction(0)
                    )
                    assert E_sym[k][(r, l - r, 0, l)] == exp_val
                    checks += 1

            kets = [ket_norm_scaled(l, s, q) for s in range(l + 1)]
            bras = [ket_unnorm_scaled(l, s, q) for s in range(l + 1)]
            for m in range(1, l + 1):
                cross = braid_crossings_ket_order(l, m)
                assert len(cross) == m * m
                # Single-Path Braid Action Lemma on ket |0^l 1^l>
                ket0 = [Fraction(0)] * (1 << (2 * l))
                ket0[(1 << l) - 1] = Fraction(1)
                vec = ket0
                for p1, p2 in cross:
                    vec = apply_pair_op(vec, 2 * l, p1, p2, T)
                exp_mask = (((1 << m) - 1) << l) | ((1 << (l - m)) - 1)
                for idx, val in enumerate(vec):
                    assert val == (Fraction(1) if idx == exp_mask else Fraction(0))
                # Verify <r, l-r | B_m | 0, l> == delta_{r, m} * q^{m(l-m)}
                # Note: |0, l>_norm = |0^l 1^l> already includes its q^{-l(l+1)/2} factor,
                # while bras[r] and bras[l-r] omit q^{-r(l+1)/2} and q^{-(l-r)(l+1)/2}.
                scale0 = q ** (-(l * (l + 1)) // 2)
                for r in range(0, l + 1):
                    ip = sum(
                        bras[r][i] * bras[l - r][j] * vec[(i << l) | j]
                        for i in range(1 << l)
                        for j in range(1 << l)
                    ) * scale0
                    assert ip == (q ** (m * (l - m)) if r == m else Fraction(0))
                checks += 1

                # Full Exact Braid-Fusion Identity on ALL (rL, sL, rR, sR)
                for rR in range(l + 1):
                    for sR in range(l + 1):
                        v = [a * b for a in kets[rR] for b in kets[sR]]
                        for p1, p2 in cross:
                            v = apply_pair_op(v, 2 * l, p1, p2, T)
                        sc = q ** (-(rR + sR) * (l + 1))
                        for rL in range(l + 1):
                            sL = rR + sR - rL
                            if not (0 <= sL <= l):
                                continue
                            lhs = sum(
                                bras[rL][i] * bras[sL][j] * v[(i << l) | j]
                                for i in range(1 << l)
                                for j in range(1 << l)
                            ) * sc
                            rhs = sum(
                                sign_pow(k)
                                * (q ** (-m * (m - k)))
                                * qbinom(m, k, q)
                                * E_sym[k][(rL, sL, rR, sR)]
                                for k in range(0, m + 1)
                            )
                            assert lhs == rhs
                            checks += 1
    print(f"[PASS 6] Hecke braid relations, Single-Path Lemma, & Exact Braid-Fusion Identity: {checks}/{checks}")
    return checks


def test_7_simplicial_cone_and_q1_hypergeometric() -> int:
    """Certify extreme rays, strict interior, facet sharpness (q<1, q=1, q>1), and q=1 hypergeometric kernel."""
    checks = 0
    for q in [Fraction(1, 3), Fraction(2, 3), Fraction(1), Fraction(3, 2), Fraction(3)]:
        q_tilde = q if q <= 1 else q**(-1)
        for l in range(1, 7):
            # 7a. Extreme rays: off-diagonal >= 0, diagonal <= 0, strict positivity on |rL-rR| == m
            for m in range(1, l + 1):
                c_ray = extreme_ray_c(l, m, q_tilde)
                for rR in range(l + 1):
                    for sR in range(l + 1):
                        for rL in range(l + 1):
                            sL = rR + sR - rL
                            if not (0 <= sL <= l):
                                continue
                            val = sum(
                                qbinom(l, r, q) * sign_pow(r - 1) * c_ray[r] * M_closed(l, r, rL, sL, rR, sR, q)
                                for r in range(1, l + 1)
                            )
                            if rL == rR:
                                assert val <= 0
                            else:
                                assert val >= 0
                                if abs(rL - rR) == m:
                                    assert val > 0
                            checks += 1

            # 7b. Strict interior point (lambda_m = 1 for all m): ALL particle-conserving off-diag > 0
            c_int = [Fraction(0)] * (l + 1)
            for m in range(1, l + 1):
                ray = extreme_ray_c(l, m, q_tilde)
                for i in range(1, l + 1):
                    c_int[i] += ray[i]
            for rR in range(l + 1):
                for sR in range(l + 1):
                    for rL in range(l + 1):
                        sL = rR + sR - rL
                        if not (0 <= sL <= l):
                            continue
                        val = sum(
                            qbinom(l, r, q) * sign_pow(r - 1) * c_int[r] * M_closed(l, r, rL, sL, rR, sR, q)
                            for r in range(1, l + 1)
                        )
                        if rL != rR:
                            assert val > 0
                        elif (rR, sR) not in ((0, 0), (l, l)):
                            assert val < 0
                        else:
                            assert val == 0
                        checks += 1

            # 7c. Facet sharpness: flipping any single lambda_{i0} = -1/10 violates off-diagonal >= 0
            for i0 in range(1, l + 1):
                c_bad = list(c_int)
                ray0 = extreme_ray_c(l, i0, q_tilde)
                for i in range(1, l + 1):
                    c_bad[i] -= Fraction(11, 10) * ray0[i]  # sets lambda_{i0} = -1/10
                if q <= 1:
                    rL, sL, rR, sR = 0, l, i0, l - i0
                else:
                    rL, sL, rR, sR = l, 0, l - i0, i0
                val_bad = sum(
                    qbinom(l, r, q) * sign_pow(r - 1) * c_bad[r] * M_closed(l, r, rL, sL, rR, sR, q)
                    for r in range(1, l + 1)
                )
                assert val_bad < 0
                checks += 1

    # 7d. At q = 1, verify exact hypergeometric m-slot block-swap transition rates for l=1..5
    one = Fraction(1)
    for l in range(1, 6):
        for m in range(1, l + 1):
            c_ray = extreme_ray_c(l, m, one)
            for rR in range(l + 1):
                for sR in range(l + 1):
                    for rL in range(l + 1):
                        sL = rR + sR - rL
                        if not (0 <= sL <= l) or rL == rR:
                            continue
                        val = sum(
                            Fraction(comb(l, r)) * sign_pow(r - 1) * c_ray[r] * M_closed(l, r, rL, sL, rR, sR, one)
                            for r in range(1, l + 1)
                        )
                        # Hypergeometric probability of swapping j particles out of site i and k into site i
                        # with k - j = rL - rR, multiplied by comb(l, m)
                        prob = Fraction(0)
                        for j in range(0, m + 1):
                            k = j + (rL - rR)
                            if 0 <= k <= m and 0 <= rR - j <= l - m and 0 <= sR - k <= l - m:
                                p_left = Fraction(comb(m, j) * comb(l - m, rR - j), comb(l, rR))
                                p_right = Fraction(comb(m, k) * comb(l - m, sR - k), comb(l, sR))
                                prob += p_left * p_right
                        assert val == Fraction(comb(l, m)) * prob
                        checks += 1
    print(f"[PASS 7] Simplicial cone (q<1, q=1, q>1), strict interior, facet sharpness, & q=1 hypergeometric: {checks}/{checks}")
    return checks


def test_8_conjecture_2_tasep_limit() -> int:
    """Certify exact q->0 valuation identity, TASEP limit rates, O(q^2) convergence, and monotone simplex."""
    checks = 0
    # 8a. Exact valuation identity V(r, a) = uR*(2*(l-rR) + uR + 2*b + 1) + (r-uL)*(r-uL-1)
    for l in range(1, 7):
        for r in range(1, l + 1):
            for rR in range(l + 1):
                for sR in range(l + 1):
                    for rL in range(l + 1):
                        sL = rR + sR - rL
                        if not (0 <= sL <= l):
                            continue
                        val_pref = r * l - r * (l - r) + l * (sL - sR) + rR * (l - rR) + sR * (l - sR)
                        for a in range(0, l - r + 1):
                            uL = rL - a
                            uR = rR - a
                            b = rR + sR - r - a
                            if 0 <= uL <= r and 0 <= uR <= r and 0 <= b <= l - r:
                                exp_a = (rL + rR - r - 2 * a) * (l + 1) + r * (sR - rL)
                                val_bin = -a * (l - r - a) - uL * (r - uL) - uR * (r - uR) - b * (l - r - b)
                                tot_val = val_pref + exp_a + val_bin
                                formula_val = uR * (2 * (l - rR) + uR + 2 * b + 1) + (r - uL) * (r - uL - 1)
                                assert tot_val == formula_val
                                assert tot_val >= 0 and (tot_val % 2 == 0)
                                assert (tot_val == 0) == (uR == 0 and (r - uL) in (0, 1))
                                checks += 1

    # 8b. Exact O(q^2) convergence at q = 10^{-3} and q = 10^{-4} (all off-diag and diag entries, l=2..5)
    max_err_e3 = Fraction(0)
    max_err_e4 = Fraction(0)
    for l in range(2, 6):
        a_mag = [Fraction(0)] + [Fraction(l + 2 - r, l + 2) for r in range(1, l + 1)]
        bhat = [Fraction(0)] + [sign_pow(r - 1) * a_mag[r] for r in range(1, l + 1)]
        for q_small, is_e3 in [(Fraction(1, 1000), True), (Fraction(1, 10000), False)]:
            for rR in range(l + 1):
                for sR in range(l + 1):
                    cap = min(sR, l - rR)
                    for rL in range(l + 1):
                        sL = rR + sR - rL
                        if not (0 <= sL <= l):
                            continue
                        val = sum(
                            (q_small ** (r * l)) * qbinom(l, r, q_small) * bhat[r] * M_closed(l, r, rL, sL, rR, sR, q_small)
                            for r in range(1, l + 1)
                        )
                        if rL > rR:
                            x = rL - rR
                            lim = a_mag[x] - (a_mag[x + 1] if x < cap else Fraction(0))
                        elif rL < rR:
                            lim = Fraction(0)
                        else:
                            lim = -a_mag[1] if cap >= 1 else Fraction(0)
                        err = abs(val - lim)
                        if is_e3:
                            if err > max_err_e3:
                                max_err_e3 = err
                            assert err < Fraction(1, 10000)
                        else:
                            if err > max_err_e4:
                                max_err_e4 = err
                            assert err < Fraction(1, 1000000)
                        checks += 1

        # 8c. Mirror q -> +infty rightward TASEP limit at q_big = 1000
        q_big = Fraction(1000)
        for rR in range(l + 1):
            for sR in range(l + 1):
                capR = min(rR, l - sR)
                for rL in range(l + 1):
                    sL = rR + sR - rL
                    if not (0 <= sL <= l):
                        continue
                    valR = sum(
                        (q_big ** (-r * l)) * qbinom(l, r, q_big) * bhat[r] * M_closed(l, r, rL, sL, rR, sR, q_big)
                        for r in range(1, l + 1)
                    )
                    if rL < rR:
                        x = rR - rL
                        limR = a_mag[x] - (a_mag[x + 1] if x < capR else Fraction(0))
                    elif rL > rR:
                        limR = Fraction(0)
                    else:
                        limR = -a_mag[1] if capR >= 1 else Fraction(0)
                    assert abs(valR - limR) < Fraction(1, 10000)
                    checks += 1

        # 8d. Facet convergence q^{-i*l} L_{l-i, i}(c) -> a_i - 1_{i<l} a_{i+1}
        q_small = Fraction(1, 1000)
        c_vec = [Fraction(0)] + [(q_small ** (r * l)) * a_mag[r] for r in range(1, l + 1)]
        for i in range(1, l + 1):
            s = l - i
            L_val = sum(
                sign_pow(k) * (q_small ** (-(i + 1) * k)) * qbinom(s, k, q_small) * c_vec[i + k]
                for k in range(s + 1)
            )
            scaled = (q_small ** (-i * l)) * L_val
            lim_f = a_mag[i] - (a_mag[i + 1] if i < l else Fraction(0))
            assert abs(scaled - lim_f) < Fraction(1, 10000)
            checks += 1

        # 8e. Extreme-ray TASEP convergence: q^{m*l} M(c^{(m)}) -> batch-hopping TASEP min(m, s, l-r)
        for m in range(1, l + 1):
            ray = extreme_ray_c(l, m, q_small)
            for rR in range(l + 1):
                for sR in range(l + 1):
                    cap = min(sR, l - rR)
                    jump = min(m, cap)
                    for rL in range(l + 1):
                        sL = rR + sR - rL
                        if not (0 <= sL <= l) or rL == rR:
                            continue
                        val_ray = (q_small ** (m * l)) * sum(
                            qbinom(l, r, q_small) * sign_pow(r - 1) * ray[r] * M_closed(l, r, rL, sL, rR, sR, q_small)
                            for r in range(1, l + 1)
                        )
                        lim_ray = Fraction(1) if (jump >= 1 and rL == rR + jump) else Fraction(0)
                        assert abs(val_ray - lim_ray) < Fraction(1, 10000)
                        checks += 1

        # 8f. Refutation of Matsui Conj. 2 sign parity and independent controllability
        # (i) Matsui's stated sign parity (-1)^r btilde_r > 0 gives negative (0,1)->(1,0) rate
        b_wrong_sign = [Fraction(0)] + [sign_pow(r) * Fraction(1, r + 1) for r in range(1, l + 1)]
        val_ws = sum(
            (q_small ** (r * l)) * qbinom(l, r, q_small) * b_wrong_sign[r] * M_closed(l, r, 1, 0, 0, 1, q_small)
            for r in range(1, l + 1)
        )
        assert val_ws < Fraction(-2, 5)  # converges to -1/2 < 0
        # (ii) Unnormalized non-monotone a_1 = 1/3 < a_2 = 1/2 gives negative (0,2)->(1,1) rate
        a_bad1 = [Fraction(0), Fraction(1, 3), Fraction(1, 2)] + [Fraction(1, 10**k) for k in range(1, l - 1)]
        b_bad1 = [Fraction(0)] + [sign_pow(r - 1) * a_bad1[r] for r in range(1, l + 1)]
        val_b1 = sum(
            (q_small ** (r * l)) * qbinom(l, r, q_small) * b_bad1[r] * M_closed(l, r, 1, 1, 0, 2, q_small)
            for r in range(1, l + 1)
        )
        assert val_b1 < Fraction(-1, 7)  # converges to -1/6 < 0
        checks += 2
        # (iii) Even with normalized a_1 = 1, for l >= 3, a_2 = 1/3 < a_3 = 1/2 gives negative (0,3)->(2,1) rate
        if l >= 3:
            a_bad2 = [Fraction(0), Fraction(1), Fraction(1, 3), Fraction(1, 2)] + [Fraction(1, 10**k) for k in range(1, l - 2)]
            b_bad2 = [Fraction(0)] + [sign_pow(r - 1) * a_bad2[r] for r in range(1, l + 1)]
            val_b2 = sum(
                (q_small ** (r * l)) * qbinom(l, r, q_small) * b_bad2[r] * M_closed(l, r, 2, 1, 0, 3, q_small)
                for r in range(1, l + 1)
            )
            assert val_b2 < Fraction(-1, 7)  # converges to a_2 - a_3 = -1/6 < 0
            checks += 1

    # Confirm exact O(q^2) scaling: ratio max_err(1e-3) / max_err(1e-4) is ~100
    ratio_exact = max_err_e3 / max_err_e4
    assert Fraction(90) < ratio_exact < Fraction(110)
    print(
        f"[PASS 8] Conjecture 2 exact valuation, TASEP limits (q->0 & q->inf), batch rays, "
        f"& controllability refutation: {checks}/{checks} "
        f"(max_err@1e-3={float(max_err_e3):.2e}, @1e-4={float(max_err_e4):.2e}, ratio={float(ratio_exact):.2f})"
    )
    return checks


def main() -> None:
    print("=== EXACT RATIONAL VERIFICATION: MATSUI (J. STAT. PHYS. 2015) CONJECTURES 1 & 2 ===")
    total = 0
    total += test_1_diamond_and_symmetrizer()
    total += test_2_closed_form_and_published_controls()
    total += test_3_q_inversion_symmetry()
    total += test_4_disproof_conjecture_1()
    total += test_5_triangular_inversion_and_intermediate_functionals()
    total += test_6_hecke_braid_fusion_identity()
    total += test_7_simplicial_cone_and_q1_hypergeometric()
    total += test_8_conjecture_2_tasep_limit()
    print(f"ALL VERIFICATION SUITES PASSED 100% ({total}/{total} exact checks, 0 failures).")


if __name__ == "__main__":
    main()
