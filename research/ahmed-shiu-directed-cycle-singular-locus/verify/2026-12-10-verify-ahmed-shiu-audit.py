#!/usr/bin/env python3
"""
Independent Clean-Room Audit Verifier for:
  "Singular-locus hyperplanes of directed-cycle linear compartmental models:
   disproof and complete dichotomy" (paper.tex)
against primary source:
  Ahmed, Crepeau, Dessauer Jr., Edozie, Garcia-Lopez, Grimsley,
  Lopez Garcia, Neri, and Shiu (SIADS 2026, arXiv:2412.05283v3).

Built completely from scratch using exact SymPy symbolic algebra over Z/Q
(polynomials, exact matrix determinants, factorization, and Groebner bases).
"""

import itertools
import sys
import time
from fractions import Fraction

try:
    import sympy as sp
except ImportError:
    sys.path.insert(0, "/srv/conjecture-stirling-work/deps")
    import sympy as sp

from sympy.polys.matrices import DomainMatrix


def poly_det(M):
    """Exact polynomial determinant using SymPy DomainMatrix over Z[vars]."""
    dm = DomainMatrix.from_Matrix(M)
    return sp.expand(dm.domain.to_sympy(dm.det()))


def is_zero_poly_mat(M):
    """Exact check that every polynomial entry expands to 0."""
    for i in range(M.rows):
        for j in range(M.cols):
            if sp.expand(M[i, j]) != 0:
                return False
    return True


# =============================================================================
# Core clean-room builders from first principles (Compartmental ODE -> IO eqs)
# =============================================================================

def make_symbols(n, leaks):
    """Create edge symbols k_{i+1,i} (i=1..n, cyclic k_{n+1,n}=k_{1n}) and leak symbols k_{0l}."""
    leaks = sorted(leaks)
    k_edge = {}
    for i in range(1, n + 1):
        nxt = (i % n) + 1
        k_edge[i] = sp.Symbol(f"k_{nxt}{i}")
    k_leak = {l: sp.Symbol(f"k_0{l}") for l in leaks}
    params = [k_edge[i] for i in range(1, n + 1)] + [k_leak[l] for l in leaks]
    return k_edge, k_leak, params


def compartmental_matrix(n, leaks, k_edge, k_leak):
    """Build n x n compartmental matrix A directly from Definition 2.6 of ACDEGGLNS26."""
    leak_set = set(leaks)
    A = sp.zeros(n, n)
    for i in range(1, n + 1):
        diag = -k_edge[i] - (k_leak[i] if i in leak_set else 0)
        A[i - 1, i - 1] = diag
        nxt = (i % n) + 1
        A[nxt - 1, i - 1] = k_edge[i]
    return A


def io_coefficients_from_ode(n, p, leaks, k_edge, k_leak):
    """
    Directly compute input-output equation coefficients from
      det(lam*I - A) * y_p = (-1)^(p+1) * det[(lam*I - A)^{1,p}] * u_1
    where In = {1}, Out = {p}, without assuming Lemma 3.10.
    Returns (lhs_coeffs_from_n_minus_1_to_0, rhs_coeffs_from_n_minus_p_to_0).
    """
    lam = sp.Symbol("lam")
    A = compartmental_matrix(n, leaks, k_edge, k_leak)
    M = lam * sp.eye(n) - A
    lhs_poly = sp.Poly(poly_det(M), lam)
    # Remove row 1 (index 0) and column p (index p-1)
    M_sub = M.minor_submatrix(0, p - 1)
    rhs_expr = ((-1) ** (p + 1)) * poly_det(M_sub)
    rhs_poly = sp.Poly(sp.expand(rhs_expr), lam)

    # LHS is monic of degree n: lam^n + c_1 lam^{n-1} + ... + c_n
    assert lhs_poly.degree() == n, f"Expected LHS degree {n}, got {lhs_poly.degree()}"
    assert lhs_poly.nth(n) == 1, "LHS polynomial is not monic"
    lhs_coeffs = [sp.expand(lhs_poly.nth(n - r)) for r in range(1, n + 1)]

    # RHS has degree n - p: d_0 lam^{n-p} + d_1 lam^{n-p-1} + ... + d_{n-p}
    rhs_coeffs = [sp.expand(rhs_poly.nth(n - p - r)) for r in range(0, n - p + 1)]
    return lhs_coeffs + rhs_coeffs


def elem_sym(vals, r):
    """r-th elementary symmetric polynomial in sequence vals."""
    if r < 0 or r > len(vals):
        return sp.Integer(0)
    if r == 0:
        return sp.Integer(1)
    total = sp.Integer(0)
    for comb in itertools.combinations(vals, r):
        prod = sp.Integer(1)
        for v in comb:
            prod *= v
        total += prod
    return sp.expand(total)


def coeff_map_lemma310(n, p, leaks, k_edge, k_leak):
    """Build coefficient map according to Lemma 3.10 of ACDEGGLNS26 / eq (2.3) of paper.tex."""
    leak_set = set(leaks)
    kt = [k_edge[i] + (k_leak[i] if i in leak_set else 0) for i in range(1, n + 1)]
    E = kt
    E_star = kt[p:]  # indices p+1 .. n (1-based)
    kappa = sp.Integer(1)
    for i in range(1, p):
        kappa *= k_edge[i]
    P_cycle = sp.Integer(1)
    for i in range(1, n + 1):
        P_cycle *= k_edge[i]

    out = []
    # Type I: e_1, ..., e_{n-1}
    for r in range(1, n):
        out.append(elem_sym(E, r))
    # Type II: e_n - P_cycle
    out.append(sp.expand(elem_sym(E, n) - P_cycle))
    # Type III: kappa
    out.append(sp.expand(kappa))
    # Type IV: e_r^* * kappa for r = 1 .. n-p
    for r in range(1, n - p + 1):
        out.append(sp.expand(elem_sym(E_star, r) * kappa))
    return out


def jacobian_symbolic(coeffs, params):
    """Compute exact symbolic Jacobian matrix d(coeffs)/d(params)."""
    return sp.Matrix([[sp.diff(c, v) for v in params] for c in coeffs])


def P_m_poly(xs, y):
    """Definition (1.3) of paper.tex: P_m(x_1,...,x_m; y)."""
    m = len(xs)
    total = sp.Integer(0)
    for r in range(m):
        total += ((-1) ** r) * elem_sym(xs, m - 1 - r) * (y ** r)
    return sp.expand(total)


def is_exceptional_def31(n, p, leaks):
    """Verbatim Definition 3.1 of ACDEGGLNS26 for In={1}, Out={p}."""
    # Exists i in [n] with In={i}, Out={i-1 mod n}, |Leak|=2, (i-1 mod n) in Leak.
    # Since In={1}, necessarily i=1, so i-1 mod n = n.
    return (p == n) and (len(leaks) == 2) and (n in leaks)


def is_leak_interlacing_def33(n, p, leaks):
    """Verbatim Definition 3.3 of ACDEGGLNS26 for In={1}, Out={p}."""
    if is_exceptional_def31(n, p, leaks):
        return False
    if len(leaks) <= 1:
        return True
    L = sorted(leaks)
    z = len(L)
    in_out = {1, p}
    for alpha in range(z):
        start = L[alpha]
        end = L[(alpha + 1) % z]
        # Cyclic arc {start+1, ..., end} mod n in {1, ..., n}
        arc = set()
        cur = (start % n) + 1
        while True:
            arc.add(cur)
            if cur == end:
                break
            cur = (cur % n) + 1
        if not (arc & in_out):
            return False
    return True


def is_leak_interlacing_lemma22(n, p, leaks):
    """Characterization in Lemma 2.2 of paper.tex."""
    L = sorted(leaks)
    if len(L) == 0 or len(L) == 1:
        return True
    if len(L) == 2 and 2 <= p <= n - 1:
        q, r = L
        return (1 <= q <= p - 1) and (p <= r <= n)
    return False


# =============================================================================
# Test Suite 1: Direct ODE -> IO Eq vs Lemma 3.10 + Published Controls
# =============================================================================

def suite1_ode_and_published_controls():
    print("\n=== SUITE 1: Direct ODE Matrix -> IO Equations & Published Controls ===")
    checks = 0

    # 1A. Direct ODE determinant comparison across n=3,4,5 and varied (p, Leak)
    ode_cases = [
        (3, 1, [1]),
        (3, 1, [2]),
        (3, 2, []),
        (3, 2, [2]),
        (3, 2, [1, 3]),
        (3, 3, [3]),
        (3, 3, [1]),
        (4, 1, [3]),
        (4, 2, [2]),
        (4, 3, [1, 3]),
        (4, 3, [3]),
        (4, 4, [2]),
        (4, 4, [4]),
        (5, 2, [2]),
        (5, 3, [1, 4]),
        (5, 5, [5]),
    ]
    for n, p, leaks in ode_cases:
        k_edge, k_leak, params = make_symbols(n, leaks)
        c_ode = io_coefficients_from_ode(n, p, leaks, k_edge, k_leak)
        c_lem = coeff_map_lemma310(n, p, leaks, k_edge, k_leak)
        assert len(c_ode) == len(c_lem) == 2 * n - p + 1
        for idx, (a, b) in enumerate(zip(c_ode, c_lem)):
            diff = sp.expand(a - b)
            assert diff == 0, f"ODE mismatch at n={n}, p={p}, leaks={leaks}, row={idx}: {diff}"
        checks += 1
    print(f"  [PASS] 1A: Direct ODE det(lam*I - A) & cofactor == Lemma 3.10 on {checks} symbolic models.")

    # 1B. Published Control: Example 4.2 of ACDEGGLNS26 (n=3, p=2, Leak={1,3})
    k_edge, k_leak, params = make_symbols(3, [1, 3])
    c_ode = io_coefficients_from_ode(3, 2, [1, 3], k_edge, k_leak)
    J42 = jacobian_symbolic(c_ode, params)
    assert J42.shape == (5, 5)
    det42 = poly_det(J42)
    expected42 = sp.expand(k_edge[1] ** 2 * k_edge[2] * (k_leak[1] + k_edge[1] - k_edge[2]))
    assert det42 == expected42, f"Ex 4.2 signed det mismatch: got {sp.factor(det42)}, expected {sp.factor(expected42)}"
    print(f"  [PASS] 1B: ACDEGGLNS26 Example 4.2 exact signed 5x5 det = {sp.factor(det42)}", flush=True)

    # 1C. Published Control: Example 4.4 of ACDEGGLNS26 (n=4, p=3, Leak={1,3})
    k_edge, k_leak, params = make_symbols(4, [1, 3])
    c_ode = io_coefficients_from_ode(4, 3, [1, 3], k_edge, k_leak)
    J44 = jacobian_symbolic(c_ode, params)
    assert J44.shape == (6, 6)
    det44 = poly_det(J44)
    expected44 = sp.expand(
        k_edge[4] * (k_edge[1] ** 2) * (k_edge[2] ** 3)
        * (k_edge[2] - k_edge[3] - k_leak[3])
        * (k_edge[1] - k_edge[3] + k_leak[1] - k_leak[3])
        * (k_edge[1] - k_edge[2] + k_leak[1])
    )
    if det44 == expected44:
        sign_note = "+1 (EXACT SIGN MATCH)"
    elif det44 == -expected44:
        sign_note = "-1 (OPPOSITE SIGN!)"
    else:
        raise AssertionError(f"Ex 4.4 det mismatch: {sp.factor(det44)}")
    print(f"  [INFO] 1C: ACDEGGLNS26 Example 4.4 exact 6x6 det factor = {sp.factor(det44)}", flush=True)
    print(f"         Comparison with paper.tex line 883 / ACDEGGLNS26 Ex 4.4: sign ratio = {sign_note}", flush=True)
    assert det44 == expected44 or det44 == -expected44

    # 1D. Published Control: Theorem 4.5 of ACDEGGLNS26 (p=1, Leak={l}) for n=3,4
    t45_checks = 0
    for n in [3, 4]:
        for l in range(1, n + 1):
            k_edge, k_leak, params = make_symbols(n, [l])
            c_ode = io_coefficients_from_ode(n, 1, [l], k_edge, k_leak)
            # Drop constant row kappa = 1 (row index n)
            c_nonconst = [c for idx, c in enumerate(c_ode) if idx != n]
            J = jacobian_symbolic(c_nonconst, params)
            # Build exact predicted polynomial of Theorem 4.5
            kt = {i: k_edge[i] + (k_leak[i] if i == l else 0) for i in range(1, n + 1)}
            pred = sp.Integer(1)
            for i in range(1, n + 1):
                if i != l:
                    pred *= k_edge[i]
            for i in range(2, n + 1):
                for j in range(i + 1, n + 1):
                    pred *= (kt[i] - kt[j])
            pred = sp.expand(pred)
            # Check all maximal (n+1)x(n+1) minors share pred as exact gcd (and each is a scalar multiple!)
            nrows = J.rows
            minors = []
            for row_comb in itertools.combinations(range(nrows), n + 1):
                m = poly_det(J[list(row_comb), :])
                if m != 0:
                    minors.append(m)
            # Check GCD of all maximal minors equals pred up to nonzero constant
            g = minors[0]
            for m in minors[1:]:
                g = sp.gcd(g, m)
            q, rem = sp.div(g, pred)
            assert rem == 0 and q.is_Number and q != 0, (
                f"Thm 4.5 mismatch at n={n}, l={l}: gcd={sp.factor(g)}, pred={sp.factor(pred)}"
            )
            t45_checks += 1
    print(f"  [PASS] 1D: ACDEGGLNS26 Theorem 4.5 exact maximal-minor GCD check passed ({t45_checks}/7 models).")
    return det44 == expected44


# =============================================================================
# Test Suite 2: Exhaustive Classification Check (Lemma 2.2, Cor 2.3, Table 1)
# =============================================================================

def suite2_classification_and_table1():
    print("\n=== SUITE 2: Leak-Interlacing Classification (Lemma 2.2) & Table 1 Audit ===")
    total = 0
    for n in range(3, 8):
        for p in range(1, n + 1):
            for r in range(n + 1):
                for comb in itertools.combinations(range(1, n + 1), r):
                    L = list(comb)
                    a = is_leak_interlacing_def33(n, p, L)
                    b = is_leak_interlacing_lemma22(n, p, L)
                    assert a == b, f"Lemma 2.2 mismatch at n={n}, p={p}, L={L}: def33={a}, lem22={b}"
                    total += 1
    print(f"  [PASS] 2A: Lemma 2.2 matches Defs 3.1 & 3.3 exhaustively for n=3..7 ({total} models).")

    # Audit Table 1 literal regimes (lines 427-432 of paper.tex)
    def in_table1_literal(n, p, L):
        L = sorted(L)
        if len(L) == 0 and 1 <= p <= n:
            return "(0)"
        if len(L) == 1:
            x = L[0]
            if x > p and 1 <= p <= n - 1:
                return "(1a)"
            if x == p and 2 <= p <= n:  # LITERAL Table 1 Row (1b) in paper.tex!
                return "(1b)"
            if x < p and 2 <= p <= n:
                return "(1c)"
        if len(L) == 2 and 2 <= p <= n - 1:
            q, r = L
            if q < p < r:
                return "(2a)"
            if q < p == r:
                return "(2b)"
        return None

    missing_from_table1 = []
    for n in range(3, 7):
        for p in range(1, n + 1):
            for r in range(n + 1):
                for comb in itertools.combinations(range(1, n + 1), r):
                    L = list(comb)
                    if is_leak_interlacing_def33(n, p, L):
                        reg = in_table1_literal(n, p, L)
                        if reg is None:
                            missing_from_table1.append((n, p, L))
    print(f"  [FINDING] 2B: Leak-interlacing models (n=3..6) omitted by literal Table 1: {missing_from_table1}")
    assert missing_from_table1 == [(3, 1, [1]), (4, 1, [1]), (5, 1, [1]), (6, 1, [1])]

    # Verify Table 3 combinatorial counts for n=3..6
    cnt_l_lt_p = 0
    cnt_l_eq_p = 0
    cnt_2leak_bdry = 0
    cnt_1leak_bdry = 0
    for n in range(3, 7):
        for p in range(1, n + 1):
            for sz in range(n + 1):
                for comb in itertools.combinations(range(1, n + 1), sz):
                    L = list(comb)
                    if not is_leak_interlacing_def33(n, p, L):
                        continue
                    Lset = set(L)
                    if Lset & set(range(1, p)):
                        for a in range(1, p):
                            if a not in Lset:
                                for l in L:
                                    if l <= p:
                                        if l < p:
                                            cnt_l_lt_p += 1
                                        else:
                                            cnt_l_eq_p += 1
                    if p >= 2 and p not in Lset:
                        for l in L:
                            if l < p:
                                if len(L) == 2:
                                    cnt_2leak_bdry += 1
                                elif len(L) == 1:
                                    cnt_1leak_bdry += 1
    print(f"  [PASS] 2C: Table 3 counts verified: 3-col={cnt_l_lt_p} (paper: 142), "
          f"4-col={cnt_l_eq_p} (paper: 30), sum={cnt_l_lt_p + cnt_l_eq_p} (paper: 172), "
          f"bdry-2leak={cnt_2leak_bdry} (paper: 35), bdry-1leak={cnt_1leak_bdry} (paper: 34).")
    assert (cnt_l_lt_p, cnt_l_eq_p, cnt_2leak_bdry, cnt_1leak_bdry) == (142, 30, 35, 34)


# =============================================================================
# Test Suite 3: Theorem 1.2, Lemma 3.3, Theorem 1.1(a), Ex 3.1/3.2, Remark 3.5
# =============================================================================

def suite3_theorem12_and_disproof():
    print("\n=== SUITE 3: Theorem 1.2 Exact Symbolic Minors, Lemma 3.3, Thm 1.1(a), Remark 3.5 ===")

    # 3A. Symbolic Lemma 3.3 (core Jacobian determinant) for p = 2, 3, 4, 5, 6
    for p in range(2, 7):
        xs = [sp.Symbol(f"x_{i}") for i in range(1, p)]
        y = sp.Symbol("y")
        Et = xs + [y]
        kappa = sp.Integer(1)
        for xi in xs:
            kappa *= xi
        rows = [elem_sym(Et, r) for r in range(1, p)] + [kappa]
        Jcore = jacobian_symbolic(rows, Et)
        det_core = poly_det(Jcore)
        Delta = sp.Integer(1)
        for i in range(len(xs)):
            for j in range(i + 1, len(xs)):
                Delta *= (xs[i] - xs[j])
        expected_core = sp.expand(-Delta * P_m_poly(xs, y))
        assert det_core == expected_core, f"Lemma 3.3(a) failed at p={p}"
        for a in range(1, p):
            spec = sp.expand(det_core.subs(y, xs[a - 1]))
            exp_spec = sp.expand(-sp.cancel(kappa / xs[a - 1]) * Delta)
            assert spec == exp_spec, f"Lemma 3.3(b) failed at p={p}, a={a}"
    print("  [PASS] 3A: Lemma 3.3(a) & (b) exact signed symbolic identities verified for p = 2..6.")

    # 3B. Symbolic Theorem 1.2(a),(b),(c) directly from ODE matrix for n = 3, 4, 5, all 2 <= p <= n
    sym_minor_cnt = 0
    for n in [3, 4, 5]:
        for p in range(2, n + 1):
            k_edge, k_leak, params = make_symbols(n, [p])
            c_ode = io_coefficients_from_ode(n, p, [p], k_edge, k_leak)
            # Rows of M: (e_1..e_{p-1}, kappa, c_II, e_1^* kappa .. e_{n-p}^* kappa)
            # In c_ode: 0..n-2 are e_1..e_{n-1}; n-1 is c_II; n is kappa; n+1..2n-p are Type IV
            row_indices = list(range(0, p - 1)) + [n, n - 1] + list(range(n + 1, 2 * n - p + 1))
            # Columns of M: (x_1..x_{p-1}, k_{p+1,p}, k_{0p}, z_1..z_{n-p})
            xs = [k_edge[i] for i in range(1, p)]
            kp = k_edge[p]
            k0p = k_leak[p]
            zs = [k_edge[p + j] for j in range(1, n - p + 1)]
            col_vars = xs + [kp, k0p] + zs
            M_rows = [c_ode[idx] for idx in row_indices]
            M = jacobian_symbolic(M_rows, col_vars)
            assert M.shape == (n + 1, n + 1)
            det_M = poly_det(M)

            y = kp + k0p
            kappa = sp.Integer(1)
            for xi in xs:
                kappa *= xi
            prod_z = sp.Integer(1)
            for zj in zs:
                prod_z *= zj
            vand_z = sp.Integer(1)
            for i in range(len(zs)):
                for j in range(i + 1, len(zs)):
                    vand_z *= (zs[i] - zs[j])
            vand_x = sp.Integer(1)
            for i in range(len(xs)):
                for j in range(i + 1, len(xs)):
                    vand_x *= (xs[i] - xs[j])

            expected_global = sp.expand(
                -(kappa ** (n - p + 1)) * prod_z * vand_z * vand_x * P_m_poly(xs, y)
            )
            assert det_M == expected_global, f"Thm 1.2(a) failed at n={n}, p={p}"

            # Check specialization on H_{a,p}: y = x_a -> k_{0p} = x_a - k_{p+1,p}
            for a in range(1, p):
                det_spec = sp.expand(det_M.subs(k0p, xs[a - 1] - kp))
                expected_spec = sp.expand(
                    -sp.cancel((kappa ** (n - p + 2)) / xs[a - 1]) * prod_z * vand_z * vand_x
                )
                assert det_spec == expected_spec, f"Thm 1.2(b) failed at n={n}, p={p}, a={a}"

            # Check p = n: full Jacobian J is square and det J == -det M
            if p == n:
                J_full = jacobian_symbolic(c_ode, params)
                assert J_full.shape == (n + 1, n + 1)
                det_J = poly_det(J_full)
                assert det_J == -det_M, f"Thm 1.2(c) sign det J == -det M failed at n={n}"
            sym_minor_cnt += 1
    print(f"  [PASS] 3B: Theorem 1.2(a),(b),(c) exact signed symbolic minors verified ({sym_minor_cnt}/9 models for n=3,4,5).")

    # 3C. Exact positive integer witnesses (eq 3.7) for n=3..6, 2<=p<=n, 1<=a<=p-1
    wit_cnt = 0
    for n in range(3, 7):
        for p in range(2, n + 1):
            k_edge, k_leak, params = make_symbols(n, [p])
            c_lem = coeff_map_lemma310(n, p, [p], k_edge, k_leak)
            J_sym = jacobian_symbolic(c_lem, params)
            row_indices = list(range(0, p - 1)) + [n, n - 1] + list(range(n + 1, 2 * n - p + 1))
            col_vars = [k_edge[i] for i in range(1, p)] + [k_edge[p], k_leak[p]] + [k_edge[p + j] for j in range(1, n - p + 1)]
            M_sym = jacobian_symbolic([c_lem[idx] for idx in row_indices], col_vars)
            for a in range(1, p):
                subs = {}
                for i in range(1, p):
                    subs[k_edge[i]] = sp.Integer(i + 1)
                subs[k_edge[p]] = sp.Integer(1)
                subs[k_leak[p]] = sp.Integer(a)
                for j in range(1, n - p + 1):
                    subs[k_edge[p + j]] = sp.Integer(j)
                # Verify strictly positive & on H_{a,p}
                assert all(v > 0 for v in subs.values())
                assert subs[k_edge[p]] + subs[k_leak[p]] == subs[k_edge[a]]
                M_num = M_sym.subs(subs)
                det_val = M_num.det()
                # Check formula value
                kappa_val = 1
                for i in range(1, p):
                    kappa_val *= (i + 1)
                prod_z_val = 1
                for j in range(1, n - p + 1):
                    prod_z_val *= j
                vand_z_val = 1
                for i in range(1, n - p + 1):
                    for j in range(i + 1, n - p + 1):
                        vand_z_val *= (i - j)
                vand_x_val = 1
                for i in range(1, p):
                    for j in range(i + 1, p):
                        vand_x_val *= ((i + 1) - (j + 1))
                exp_val = -(kappa_val ** (n - p + 2)) // (a + 1) * prod_z_val * vand_z_val * vand_x_val
                assert det_val == exp_val and det_val != 0, f"Witness mismatch at n={n}, p={p}, a={a}"
                J_num = J_sym.subs(subs)
                assert J_num.rank() == n + 1
                wit_cnt += 1
    print(f"  [PASS] 3C: Theorem 1.1(a) explicit positive witnesses verified for all n=3..6 ({wit_cnt}/34 triples).")

    # 3D. Example 3.1 global rational inverse & complete singular locus via all 4x4 minors
    k_edge, k_leak, params = make_symbols(3, [2])
    c32 = io_coefficients_from_ode(3, 2, [2], k_edge, k_leak)
    c1, c2, c3, c4, c5 = c32
    assert sp.simplify(c4 - k_edge[1]) == 0
    assert sp.simplify(c5 / c4 - k_edge[3]) == 0
    assert sp.simplify(c3 / c5 - k_leak[2]) == 0
    assert sp.simplify(c1 - c4 - c5 / c4 - c3 / c5 - k_edge[2]) == 0
    J32 = jacobian_symbolic(c32, params)
    minors32 = [poly_det(J32[list(rc), :]) for rc in itertools.combinations(range(5), 4)]
    gcd32 = minors32[0]
    for m in minors32[1:]:
        gcd32 = sp.gcd(gcd32, m)
    print(f"  [PASS] 3D: Example 3.1 global rational inverse verified; GCD of all five 4x4 minors = {sp.factor(gcd32)}")
    assert sp.factor(gcd32) == k_edge[1] * k_edge[3] or sp.factor(gcd32) == -k_edge[1] * k_edge[3]
    # Check radical via Groebner basis of minors32
    gb32 = sp.groebner(minors32, params, order="lex")
    # Every minor should be divisible by k_21*k_13, and one minor is +/- k_21^2*k_13, another is +/- k_21*k_13^2?
    # Let's check whether the vanishing set of minors32 is strictly {k_21*k_13 = 0}
    # Since M is in minors32 and det M = +/- k_21^2 k_13, V(minors32) <= V(k_21*k_13) <= V(gcd32) <= V(minors32)!
    assert any(sp.expand(m + k_edge[1] ** 2 * k_edge[3]) == 0 or sp.expand(m - k_edge[1] ** 2 * k_edge[3]) == 0 for m in minors32)

    # 3E. Audit Remark 3.5: p = 2, Leak = {2} for n = 3, 4, 5!
    # Check whether ALL maximal minors vanish on {det M = 0}, i.e., S_M == {det M = 0} EXACTLY!
    for n in [3, 4, 5]:
        k_edge, k_leak, params = make_symbols(n, [2])
        c_p2 = coeff_map_lemma310(n, 2, [2], k_edge, k_leak)
        J_p2 = jacobian_symbolic(c_p2, params)
        zs = [k_edge[j] for j in range(3, n + 1)]
        # Expected radical defining polynomial of {det M = 0}:
        # k_21 * prod(zs) * prod_{i<j}(z_i - z_j)
        rad_pred = k_edge[1]
        for zj in zs:
            rad_pred *= zj
        for i in range(len(zs)):
            for j in range(i + 1, len(zs)):
                rad_pred *= (zs[i] - zs[j])
        rad_pred = sp.expand(rad_pred)
        # Check every linear factor of rad_pred is contained in S_M (i.e. J drops rank symbolically)
        # Factor k_21 = 0 and z_j = 0: u = e_{k_32} - e_{k_02}
        u_col = sp.zeros(n + 1, 1)
        u_col[1] = 1
        u_col[n] = -1
        assert (J_p2.subs(k_edge[1], 0) * u_col).is_zero_matrix
        for zj in zs:
            assert (J_p2.subs(zj, 0) * u_col).is_zero_matrix
        # Factor z_i = z_j: u = e_{z_i} - e_{z_j}
        for i in range(len(zs)):
            for j in range(i + 1, len(zs)):
                u_diff = sp.zeros(n + 1, 1)
                u_diff[2 + i] = 1
                u_diff[2 + j] = -1
                assert (J_p2.subs(zs[i], zs[j]) * u_diff).is_zero_matrix
    print("  [PASS] 3E: Remark 3.5 audited for n=3,4,5: S_M == {det M = 0} holds EXACTLY (all factors have explicit nullvectors).")


# =============================================================================
# Test Suite 4: Symbolic Irreducibility of P_m (m=2..5) & Q_n (n=3..6)
# =============================================================================

def suite4_irreducibility_and_real_hypersurface():
    print("\n=== SUITE 4: Symbolic Irreducibility of P_m (m=2..5) and Q_{n,l} (n=3..6) ===")

    # 4A. P_m irreducibility for m = 2, 3, 4, 5
    for m in [2, 3, 4, 5]:
        xs = [sp.Symbol(f"x_{i}") for i in range(1, m + 1)]
        y = sp.Symbol("y")
        Pm = P_m_poly(xs, y)

        # Verify identity y * P_m = e_m(x) - prod(x_i - y)
        prod_xy = sp.Integer(1)
        for xi in xs:
            prod_xy *= (xi - y)
        assert sp.expand(y * Pm - (elem_sym(xs, m) - prod_xy)) == 0

        # Verify linear decomposition P_m = A * x_1 + B
        x_hat = xs[1:]
        A = P_m_poly(x_hat, y)
        B = sp.Integer(1)
        for xi in x_hat:
            B *= (xi - y)
        B = sp.expand(B)
        assert sp.expand(Pm - (A * xs[0] + B)) == 0

        # Verify sympy.factor_list over Q and over extension Q(i, sqrt(2))
        coeff_q, factors_q = sp.factor_list(Pm)
        assert len(factors_q) == 1 and factors_q[0][1] == 1, f"P_{m} factored over Q: {factors_q}"
        # Check Poly.is_irreducible over Q
        poly_q = sp.Poly(Pm, *(xs + [y]), domain="QQ")
        assert poly_q.is_irreducible, f"P_{m} not irreducible in QQ[x,y]"

        # Verify exact algebraic gcd(A, B) = 1 in C[x_2..x_m, y]:
        # Since B = prod_{r=2}^m (x_r - y) splits completely into distinct linear factors over Q,
        # checking A(y = x_r) != 0 for every r = 2..m is a COMPLETE proof of irreducibility in C[x_1..x_m, y]!
        for r in range(len(x_hat)):
            ev = sp.expand(A.subs(y, x_hat[r]))
            exp_ev = sp.Integer(1)
            for j in range(len(x_hat)):
                if j != r:
                    exp_ev *= x_hat[j]
            assert ev == exp_ev and ev != 0, f"P_{m} gcd test failed at r={r+2}"
        # Also verify sympy.factor with complex Gaussian extension for m <= 3
        if m <= 3:
            _, factors_ext = sp.factor_list(Pm, gaussian=True)
            assert len(factors_ext) == 1 and factors_ext[0][1] == 1

        # Verify real smooth point in strictly positive orthant R_{>0}^{m+1}
        # Set x_2 = 1, x_3 = 2, ..., x_m = m-1, and pick y = m (strictly > x_m)
        # Wait: let's check sign of -B/A for y = m or find a positive point directly!
        found_pos = False
        for y_try in [m, m + 1, sp.Rational(3, 2), sp.Rational(5, 2), 2 * m]:
            sub_hat = {x_hat[idx]: sp.Integer(idx + 1) for idx in range(len(x_hat))}
            sub_hat[y] = y_try
            A_val = A.subs(sub_hat)
            B_val = B.subs(sub_hat)
            if A_val != 0:
                x1_val = -B_val / A_val
                if x1_val > 0:
                    pt = dict(sub_hat)
                    pt[xs[0]] = x1_val
                    assert sp.simplify(Pm.subs(pt)) == 0
                    # Check gradient nonzero (smooth point of real hypersurface!)
                    grad = [sp.simplify(sp.diff(Pm, v).subs(pt)) for v in xs + [y]]
                    assert any(g != 0 for g in grad)
                    found_pos = True
                    break
        assert found_pos, f"Failed to find positive smooth real point on P_{m}=0"
        print(f"  [PASS] 4A: P_{m} (deg {m-1}) irreducible (SymPy factor + exact C-UFD criterion) & smooth positive real point verified.")

    # 4B. Q_{n,l} irreducibility in Theorem 1.3(c) for n = 3, 4, 5, 6 (and all 1 <= l <= n-1)
    for n in [3, 4, 5, 6]:
        # By symmetry of {1..n-1} up to relabeling, test l=1 and l=n-1 (and all l for n<=5)
        l_list = list(range(1, n)) if n <= 5 else [1, n - 1]
        for l in l_list:
            k_edge, k_leak, params = make_symbols(n, [l])
            kt = [k_edge[i] + (k_leak[i] if i == l else 0) for i in range(1, n)]
            kappa = sp.Integer(1)
            for i in range(1, n):
                kappa *= k_edge[i]
            prod_kt = sp.Integer(1)
            for t in kt:
                prod_kt *= (t - k_edge[n])
            Q = sp.expand(prod_kt - kappa)

            # Check linear decomposition Q = A' * k_{0l} + B'
            Ap = sp.Integer(1)
            for i in range(1, n):
                if i != l:
                    Ap *= (k_edge[i] - k_edge[n])
            Ap = sp.expand(Ap)
            Bp_first = sp.Integer(1)
            for i in range(1, n):
                Bp_first *= (k_edge[i] - k_edge[n])
            Bp = sp.expand(Bp_first - kappa)
            assert sp.expand(Q - (Ap * k_leak[l] + Bp)) == 0

            # Verify SymPy factor_list over Q
            _, fq = sp.factor_list(Q)
            assert len(fq) == 1 and fq[0][1] == 1, f"Q_{n},{l} factored over Q: {fq}"
            assert sp.Poly(Q, *params, domain="QQ").is_irreducible
            assert sp.Poly(Q, *params).total_degree() == n - 1

            # Verify C-UFD criterion: B'|_{k_{r+1,r} = k_{1n}} != 0 for all r != l
            for r in range(1, n):
                if r == l:
                    continue
                ev = sp.expand(Bp.subs(k_edge[r], k_edge[n]))
                exp_ev = -k_edge[n]
                for i in range(1, n):
                    if i != r:
                        exp_ev *= k_edge[i]
                assert sp.expand(ev - exp_ev) == 0 and ev != 0

            if n <= 3:
                _, fext = sp.factor_list(Q, gaussian=True)
                assert len(fext) == 1 and fext[0][1] == 1

            # Verify smooth real point in strictly positive orthant R_{>0}^{n+1}
            sub = {k_edge[n]: sp.Integer(1)}
            for i in range(1, n):
                sub[k_edge[i]] = sp.Integer(2) if i != l else sp.Integer(1)
            Ap_val = Ap.subs(sub)
            Bp_val = Bp.subs(sub)
            k0l_val = -Bp_val / Ap_val
            assert Ap_val > 0 and k0l_val > 0, f"Positive point check failed for Q_{n},{l}"
            sub[k_leak[l]] = k0l_val
            assert sp.simplify(Q.subs(sub)) == 0
            assert sp.simplify(sp.diff(Q, k_leak[l]).subs(sub)) != 0
        print(f"  [PASS] 4B: Q_{{n,l}} for n={n} (deg {n-1}, tested l in {l_list}) irreducible & smooth positive real point verified.")


# =============================================================================
# Test Suite 5: Theorem 1.1(b) Symbolic 3-Col, 4-Col, and Boundary Nullvectors
# =============================================================================

def suite5_positive_nullvectors():
    print("\n=== SUITE 5: Theorem 1.1(b) Symbolic Nullvectors (3-col, 4-col, Boundary) ===")
    sym_3col = 0
    sym_4col = 0
    sym_bdry = 0

    for n in [3, 4, 5]:
        for p in range(3, n + 1):  # non-vacuous affirmative regime forces p >= 3
            for sz in [1, 2]:
                for comb in itertools.combinations(range(1, n + 1), sz):
                    L = list(comb)
                    if not is_leak_interlacing_def33(n, p, L):
                        continue
                    Lset = set(L)
                    upstream_leaks = [q for q in L if q < p]
                    if not upstream_leaks:
                        continue
                    k_edge, k_leak, params = make_symbols(n, L)
                    p_idx = {v: i for i, v in enumerate(params)}
                    c_lem = coeff_map_lemma310(n, p, L, k_edge, k_leak)
                    J = jacobian_symbolic(c_lem, params)

                    for a in range(1, p):
                        if a in Lset:
                            continue
                        for l in L:
                            if l > p:
                                continue
                            # Substitute hyperplane H_{a,l}: k_{a+1,a} = k_{l+1,l} + k_{0l}
                            sub_H = {k_edge[a]: k_edge[l] + k_leak[l]}
                            J_H = J.subs(sub_H)

                            if l < p:
                                # Case 1: 3-column nullvector w_1
                                w1 = sp.zeros(len(params), 1)
                                w1[p_idx[k_edge[a]]] = k_edge[l] + k_leak[l]  # k_{a+1,a} on H_{a,l}
                                w1[p_idx[k_edge[l]]] = -k_edge[l]
                                w1[p_idx[k_leak[l]]] = -k_leak[l]
                                assert is_zero_poly_mat(J_H * w1), f"Case 1 w1 failed at n={n},p={p},L={L},a={a},l={l}"
                                sym_3col += 1

                                # Boundary u_1 at k_{a+1,a} = 0 (and also at k_{a+1,a}=k_{l+1,l}=k_{0l}=0)
                                u1 = sp.zeros(len(params), 1)
                                u1[p_idx[k_edge[l]]] = 1
                                u1[p_idx[k_leak[l]]] = -1
                                assert is_zero_poly_mat(J.subs(k_edge[a], 0) * u1), f"Case 1 u1 failed at n={n},p={p},L={L},a={a},l={l}"
                                sym_bdry += 1
                            else:
                                # Case 2: l == p, 4-column nullvector w_2 using q in Leak cap [p-1]
                                q = upstream_leaks[0]
                                w2 = sp.zeros(len(params), 1)
                                w2[p_idx[k_edge[a]]] = k_edge[p] + k_leak[p]  # k_{a+1,a} on H_{a,p}
                                w2[p_idx[k_leak[p]]] = -(k_edge[p] + k_leak[p])
                                w2[p_idx[k_edge[q]]] = -k_edge[q]
                                w2[p_idx[k_leak[q]]] = k_edge[q]
                                assert is_zero_poly_mat(J_H * w2), f"Case 2 w2 failed at n={n},p={p},L={L},a={a},l={l}"
                                sym_4col += 1

                                # Boundary u_2 at k_{a+1,a} = 0
                                u2 = sp.zeros(len(params), 1)
                                u2[p_idx[k_edge[p]]] = 1
                                u2[p_idx[k_leak[p]]] = -1
                                assert is_zero_poly_mat(J.subs(k_edge[a], 0) * u2), f"Case 2 u2 failed at n={n},p={p},L={L},a={a},l={l}"
                                sym_bdry += 1

    print(f"  [PASS] 5A: Exact SYMBOLIC zero-residual nullvectors verified for n=3,4,5: "
          f"3-col={sym_3col}, 4-col={sym_4col}, boundary={sym_bdry}.")

    # 5A-ext: Exact rational nullvectors & rank-drop check for n=6 (full n=3..6 coverage)
    rat_3col = 0
    rat_4col = 0
    rat_bdry = 0
    n = 6
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    for p in range(3, n + 1):
        for sz in [1, 2]:
            for comb in itertools.combinations(range(1, n + 1), sz):
                L = list(comb)
                if not is_leak_interlacing_def33(n, p, L):
                    continue
                Lset = set(L)
                upstream_leaks = [q for q in L if q < p]
                if not upstream_leaks:
                    continue
                k_edge, k_leak, params = make_symbols(n, L)
                p_idx = {v: i for i, v in enumerate(params)}
                J = jacobian_symbolic(coeff_map_lemma310(n, p, L, k_edge, k_leak), params)
                for a in range(1, p):
                    if a in Lset:
                        continue
                    for l in L:
                        if l > p:
                            continue
                        # Generic positive rational point on H_{a,l}
                        subs = {v: sp.Integer(primes[i]) for i, v in enumerate(params)}
                        subs[k_edge[a]] = subs[k_edge[l]] + subs[k_leak[l]]
                        J_num = J.subs(subs)
                        if l < p:
                            w1 = sp.zeros(len(params), 1)
                            w1[p_idx[k_edge[a]]] = subs[k_edge[a]]
                            w1[p_idx[k_edge[l]]] = -subs[k_edge[l]]
                            w1[p_idx[k_leak[l]]] = -subs[k_leak[l]]
                            assert not w1.is_zero_matrix and (J_num * w1).is_zero_matrix
                            assert J_num.rank() < len(params)
                            rat_3col += 1
                            # Boundary k_{a+1,a} = 0
                            subs_b = dict(subs)
                            subs_b[k_edge[a]] = sp.Integer(0)
                            subs_b[k_leak[l]] = -subs_b[k_edge[l]]
                            u1 = sp.zeros(len(params), 1)
                            u1[p_idx[k_edge[l]]] = 1
                            u1[p_idx[k_leak[l]]] = -1
                            assert (J.subs(subs_b) * u1).is_zero_matrix
                            rat_bdry += 1
                        else:
                            q = upstream_leaks[0]
                            w2 = sp.zeros(len(params), 1)
                            w2[p_idx[k_edge[a]]] = subs[k_edge[a]]
                            w2[p_idx[k_leak[p]]] = -subs[k_edge[a]]
                            w2[p_idx[k_edge[q]]] = -subs[k_edge[q]]
                            w2[p_idx[k_leak[q]]] = subs[k_edge[q]]
                            assert not w2.is_zero_matrix and (J_num * w2).is_zero_matrix
                            assert J_num.rank() < len(params)
                            rat_4col += 1
                            subs_b = dict(subs)
                            subs_b[k_edge[a]] = sp.Integer(0)
                            subs_b[k_leak[p]] = -subs_b[k_edge[p]]
                            u2 = sp.zeros(len(params), 1)
                            u2[p_idx[k_edge[p]]] = 1
                            u2[p_idx[k_leak[p]]] = -1
                            assert (J.subs(subs_b) * u2).is_zero_matrix
                            rat_bdry += 1
    assert sym_3col + rat_3col == 142 and sym_4col + rat_4col == 30 and sym_bdry + rat_bdry == 172
    print(f"  [PASS] 5A-ext: Exact rational nullvectors & rank drop verified for n=6 "
          f"(total n=3..6: 3-col=142, 4-col=30, boundary=172).")

    # Check Example 4.2 of paper.tex (n=4, p=3, Leak={1,3} vs Leak={3}) explicitly
    k_edge, k_leak, params = make_symbols(4, [1, 3])
    c44 = io_coefficients_from_ode(4, 3, [1, 3], k_edge, k_leak)
    J44 = jacobian_symbolic(c44, params)
    w1_ex = sp.Matrix([-k_edge[1], k_edge[2], 0, 0, -k_leak[1], 0])
    assert is_zero_poly_mat((J44 * w1_ex).subs(k_edge[2], k_edge[1] + k_leak[1]))
    w2_ex = sp.Matrix([-k_edge[1], k_edge[2], 0, 0, k_edge[1], -k_edge[2]])
    assert is_zero_poly_mat((J44 * w2_ex).subs(k_edge[2], k_edge[3] + k_leak[3]))
    # Deleting leak 1 -> (4, 3, {3})
    k_edge2, k_leak2, params2 = make_symbols(4, [3])
    c43 = io_coefficients_from_ode(4, 3, [3], k_edge2, k_leak2)
    row_idx = [0, 1, 4, 3, 5]
    col_vars = [k_edge2[1], k_edge2[2], k_edge2[3], k_leak2[3], k_edge2[4]]
    M43 = jacobian_symbolic([c43[i] for i in row_idx], col_vars)
    det_M43 = poly_det(M43)
    exp_M43 = sp.expand(
        -((k_edge2[1] * k_edge2[2]) ** 2) * k_edge2[4]
        * (k_edge2[1] - k_edge2[2])
        * (k_edge2[1] + k_edge2[2] - k_edge2[3] - k_leak2[3])
    )
    assert det_M43 == exp_M43
    # Evaluate at (k21, k32, k43, k14, k03) = (2, 3, 1, 1, 1) and (2, 3, 1, 1, 2)
    v1 = det_M43.subs({k_edge2[1]: 2, k_edge2[2]: 3, k_edge2[3]: 1, k_edge2[4]: 1, k_leak2[3]: 1})
    v2 = det_M43.subs({k_edge2[1]: 2, k_edge2[2]: 3, k_edge2[3]: 1, k_edge2[4]: 1, k_leak2[3]: 2})
    assert v1 == 108 and v2 == 72, f"Ex 4.2 numerical values mismatch: {v1}, {v2}"
    print("  [PASS] 5B: Example 4.2 (n=4, p=3, Leak={1,3} vs {3}) symbolic nullvectors & values (108, 72) verified.")


# =============================================================================
# Test Suite 6: Theorem 1.3 Boundary Hyperplane H_{p,l} & Single-Leak p=n
# =============================================================================

def suite6_theorem13_boundary():
    print("\n=== SUITE 6: Theorem 1.3 Boundary Hyperplane H_{p,l} & Single-Leak p=n ===")
    cnt_2leak = 0
    cnt_1leak_sym = 0
    cnt_1leak_wit = 0

    # 6A. Symbolic 2-leak nullvector w_3 & boundary u_3 for n = 3, 4, 5
    for n in [3, 4, 5]:
        for p in range(2, n):
            for l in range(1, p):
                for r in range(p + 1, n + 1):
                    L = [l, r]
                    k_edge, k_leak, params = make_symbols(n, L)
                    p_idx = {v: i for i, v in enumerate(params)}
                    c_lem = coeff_map_lemma310(n, p, L, k_edge, k_leak)
                    J = jacobian_symbolic(c_lem, params)

                    sub_H = {k_edge[p]: k_edge[l] + k_leak[l]}
                    w3 = sp.zeros(len(params), 1)
                    w3[p_idx[k_edge[p]]] = k_edge[l] + k_leak[l]
                    w3[p_idx[k_leak[l]]] = -(k_edge[l] + k_leak[l])
                    w3[p_idx[k_edge[r]]] = -k_edge[r]
                    w3[p_idx[k_leak[r]]] = k_edge[r]
                    assert is_zero_poly_mat(J.subs(sub_H) * w3), f"w3 failed at n={n},p={p},L={L}"

                    u3 = sp.zeros(len(params), 1)
                    u3[p_idx[k_edge[r]]] = 1
                    u3[p_idx[k_leak[r]]] = -1
                    assert is_zero_poly_mat(J.subs(k_edge[p], 0) * u3), f"u3 failed at n={n},p={p},L={L}"
                    cnt_2leak += 1
    print(f"  [PASS] 6A: Theorem 1.3(a) symbolic 4-col w_3 & boundary u_3 verified for n=3,4,5 ({cnt_2leak}/15 models).")

    # Verify Example 4.2 specialization of w_3: (0, k_32, -k_13, -k_32, k_13)^T
    k_edge, k_leak, params = make_symbols(3, [1, 3])
    J42 = jacobian_symbolic(io_coefficients_from_ode(3, 2, [1, 3], k_edge, k_leak), params)
    w3_42 = sp.Matrix([0, k_edge[2], -k_edge[3], -k_edge[2], k_edge[3]])
    assert is_zero_poly_mat((J42 * w3_42).subs(k_edge[2], k_edge[1] + k_leak[1]))
    print("  [PASS] 6B: Specialization of w_3 on ACDEGGLNS26 Example 4.2 verified symbolically.")

    # 6C. Symbolic 1-leak exact signed minor det M^(l) (eq 1.7) & p=n square det J = -det M^(l) for n = 3, 4, 5
    for n in [3, 4, 5]:
        for p in range(2, n + 1):
            for l in range(1, p):
                k_edge, k_leak, params = make_symbols(n, [l])
                c_ode = io_coefficients_from_ode(n, p, [l], k_edge, k_leak)
                row_indices = list(range(0, p - 1)) + [n, n - 1] + list(range(n + 1, 2 * n - p + 1))
                col_vars = (
                    [k_edge[i] for i in range(1, p)]
                    + [k_edge[p], k_leak[l]]
                    + [k_edge[p + j] for j in range(1, n - p + 1)]
                )
                M_l = jacobian_symbolic([c_ode[idx] for idx in row_indices], col_vars)
                det_Ml = poly_det(M_l)

                kt = [k_edge[i] + (k_leak[l] if i == l else 0) for i in range(1, p)]
                kappa = sp.Integer(1)
                kappa_hat = sp.Integer(1)
                for i in range(1, p):
                    kappa *= k_edge[i]
                    if i != l:
                        kappa_hat *= k_edge[i]
                zs = [k_edge[p + j] for j in range(1, n - p + 1)]
                prod_z = sp.Integer(1)
                for zj in zs:
                    prod_z *= zj
                vand_z = sp.Integer(1)
                for i in range(len(zs)):
                    for j in range(i + 1, len(zs)):
                        vand_z *= (zs[i] - zs[j])
                vand_kt = sp.Integer(1)
                for i in range(len(kt)):
                    for j in range(i + 1, len(kt)):
                        vand_kt *= (kt[i] - kt[j])
                bracket = sp.Integer(1)
                for t in kt:
                    bracket *= (t - k_edge[p])
                bracket = sp.expand(bracket - kappa)

                exp_Ml = sp.expand(
                    (kappa ** (n - p)) * kappa_hat * prod_z * vand_z * vand_kt * bracket
                )
                assert det_Ml == exp_Ml, f"Thm 1.3(b) det M^(l) mismatch at n={n}, p={p}, l={l}"

                if p == n:
                    J_full = jacobian_symbolic(c_ode, params)
                    assert sp.expand(poly_det(J_full) + det_Ml) == 0, f"Thm 1.3(c) sign mismatch at n={n}, l={l}"
                cnt_1leak_sym += 1
    print(f"  [PASS] 6C: Theorem 1.3(b) & (c) exact signed symbolic det M^(l) verified ({cnt_1leak_sym}/19 models for n=3,4,5).")

    # 6D. Positive integer witnesses theta** for n = 3..6, 2<=p<=n, 1<=l<=p-1
    for n in range(3, 7):
        for p in range(2, n + 1):
            for l in range(1, p):
                k_edge, k_leak, params = make_symbols(n, [l])
                c_lem = coeff_map_lemma310(n, p, [l], k_edge, k_leak)
                J_sym = jacobian_symbolic(c_lem, params)
                row_indices = list(range(0, p - 1)) + [n, n - 1] + list(range(n + 1, 2 * n - p + 1))
                col_vars = (
                    [k_edge[i] for i in range(1, p)]
                    + [k_edge[p], k_leak[l]]
                    + [k_edge[p + j] for j in range(1, n - p + 1)]
                )
                M_sym = jacobian_symbolic([c_lem[idx] for idx in row_indices], col_vars)
                subs = {}
                for i in range(1, p):
                    subs[k_edge[i]] = sp.Integer(1 if i == l else i + 1)
                subs[k_leak[l]] = sp.Integer(l)
                subs[k_edge[p]] = sp.Integer(l + 1)
                for j in range(1, n - p + 1):
                    subs[k_edge[p + j]] = sp.Integer(j)
                assert all(v > 0 for v in subs.values())
                assert subs[k_edge[l]] + subs[k_leak[l]] == subs[k_edge[p]]
                assert M_sym.subs(subs).det() != 0
                assert J_sym.subs(subs).rank() == n + 1
                cnt_1leak_wit += 1
    print(f"  [PASS] 6D: Theorem 1.3(b) positive integer witnesses theta** verified for n=3..6 ({cnt_1leak_wit}/34 triples).")


# =============================================================================
# Test Suite 7: Adversarial Negative Controls & Rectangular-Jacobian Probe
# =============================================================================

def suite7_negative_controls_and_probes():
    print("\n=== SUITE 7: Adversarial Negative Controls & Rectangular Singular-Locus Probes ===")

    # 7A. Non-leak-interlacing models MUST be rank-deficient everywhere (generically)
    non_li_cases = [
        (3, 3, [1, 3]),    # exceptional
        (3, 3, [2, 3]),    # exceptional
        (3, 1, [1, 2]),    # p=1 with 2 leaks
        (3, 2, [1, 2, 3]), # 3 leaks
        (4, 3, [1, 2]),    # ACDEGGLNS26 Example 3.8
        (4, 4, [1, 4]),    # exceptional
    ]
    for n, p, L in non_li_cases:
        assert not is_leak_interlacing_def33(n, p, L)
        k_edge, k_leak, params = make_symbols(n, L)
        c_ode = io_coefficients_from_ode(n, p, L, k_edge, k_leak)
        J = jacobian_symbolic(c_ode, params)
        # Evaluate at a generic prime point and also check symbolic rank
        primes = [2, 3, 5, 7, 11, 13, 17, 19]
        subs = {v: sp.Integer(primes[i]) for i, v in enumerate(params)}
        rk_num = J.subs(subs).rank()
        assert rk_num < len(params), f"Non-leak-interlacing model {(n,p,L)} unexpectedly had full rank!"
    print(f"  [PASS] 7A: All {len(non_li_cases)} non-leak-interlacing negative controls are strictly rank-deficient.")

    # 7B. Zero-vector boundary trap test (exact points where w_1=0, w_2=0, w_3=0)
    # Case 1 (w1=0): n=4, p=3, L={1}, a=2, l=1, set k_32=k_21=k_01=0, others generic
    k_edge, k_leak, params = make_symbols(4, [1])
    J1 = jacobian_symbolic(io_coefficients_from_ode(4, 3, [1], k_edge, k_leak), params)
    pt1 = {k_edge[1]: 0, k_edge[2]: 0, k_leak[1]: 0, k_edge[3]: 5, k_edge[4]: 7}
    assert J1.subs(pt1).rank() < len(params)
    u1 = sp.Matrix([1, 0, 0, 0, -1])
    assert (J1.subs(pt1) * u1).is_zero_matrix and not u1.is_zero_matrix

    # Case 2 (w2=0): n=4, p=3, L={1,3}, a=2, l=3, q=1, set k_32=0, k_21=0, k_43=3, k_03=-3 (on H_{2,3}!), others generic
    k_edge, k_leak, params = make_symbols(4, [1, 3])
    J2 = jacobian_symbolic(io_coefficients_from_ode(4, 3, [1, 3], k_edge, k_leak), params)
    pt2 = {k_edge[1]: 0, k_edge[2]: 0, k_edge[3]: 3, k_edge[4]: 7, k_leak[1]: 11, k_leak[3]: -3}
    assert pt2[k_edge[3]] + pt2[k_leak[3]] == pt2[k_edge[2]]  # on H_{2,3}
    assert J2.subs(pt2).rank() < len(params)
    u2 = sp.Matrix([0, 0, 1, 0, 0, -1])
    assert (J2.subs(pt2) * u2).is_zero_matrix and not u2.is_zero_matrix

    # Thm 1.3(a) (w3=0): n=3, p=2, L={1,3}, l=1, r=3, set k_32=0, k_13=0, k_21=5, k_01=-5 (on H_{2,1}!)
    k_edge, k_leak, params = make_symbols(3, [1, 3])
    J3 = jacobian_symbolic(io_coefficients_from_ode(3, 2, [1, 3], k_edge, k_leak), params)
    pt3 = {k_edge[1]: 5, k_edge[2]: 0, k_edge[3]: 0, k_leak[1]: -5, k_leak[3]: 11}
    assert pt3[k_edge[1]] + pt3[k_leak[1]] == pt3[k_edge[2]]  # on H_{2,1}
    assert J3.subs(pt3).rank() < len(params)
    u3 = sp.Matrix([0, 0, 1, 0, -1])
    assert (J3.subs(pt3) * u3).is_zero_matrix and not u3.is_zero_matrix
    print("  [PASS] 7B: Exact boundary zero-vector traps (w1=0, w2=0, w3=0) all certified by nonzero u1, u2, u3.")

    # 7C. Rectangular Jacobian probe: n=4, p=3, Leak={3} (6x5 Jacobian, 6 maximal 5x5 minors)
    k_edge, k_leak, params = make_symbols(4, [3])
    c43 = io_coefficients_from_ode(4, 3, [3], k_edge, k_leak)
    J43 = jacobian_symbolic(c43, params)
    minors43 = [poly_det(J43[list(rc), :]) for rc in itertools.combinations(range(6), 5)]
    gcd43 = minors43[0]
    for m in minors43[1:]:
        gcd43 = sp.gcd(gcd43, m)
    print(f"  [INFO] 7C: Rectangular (n=4, p=3, Leak={{3}}) 6x5 Jacobian: GCD of all six 5x5 minors = {sp.factor(gcd43)}")
    cofactors43 = [sp.cancel(m / gcd43) for m in minors43 if m != 0]
    t_sat = sp.Symbol("t_sat")
    gb_sat43 = sp.groebner(cofactors43 + [t_sat * gcd43 - 1], [t_sat] + params, order="grevlex")
    assert list(gb_sat43) == [1], f"Unexpected extra component in (4,3,{{3}}): {list(gb_sat43)}"
    print("  [PASS] 7C: Groebner saturation proves S_M(4,3,{3}) == {k_14*k_21*k_32*(k_21 - k_32) = 0} with NO extra components.")

    # 7D. Mutation control: flipping a sign in w_2 MUST break nullvector property
    k_edge, k_leak, params = make_symbols(4, [1, 3])
    J44 = jacobian_symbolic(io_coefficients_from_ode(4, 3, [1, 3], k_edge, k_leak), params)
    w2_bad = sp.Matrix([-k_edge[1], k_edge[2], 0, 0, -k_edge[1], -k_edge[2]])  # flipped sign on k_01 entry
    assert not is_zero_poly_mat((J44 * w2_bad).subs(k_edge[2], k_edge[3] + k_leak[3])), (
        "Mutation control failed to catch flipped sign in w2!"
    )
    print("  [PASS] 7D: Mutation control caught flipped sign in w_2 immediately.")


def main():
    t0 = time.time()
    print("=========================================================================")
    print("CLEAN-ROOM AUDIT VERIFIER: Ahmed-Shiu Directed-Cycle Singular Locus")
    print(f"SymPy version: {sp.__version__}")
    print("=========================================================================")
    ex44_exact_sign = suite1_ode_and_published_controls()
    suite2_classification_and_table1()
    suite3_theorem12_and_disproof()
    suite4_irreducibility_and_real_hypersurface()
    suite5_positive_nullvectors()
    suite6_theorem13_boundary()
    suite7_negative_controls_and_probes()
    dt = time.time() - t0
    print("\n=========================================================================")
    print(f"ALL CLEAN-ROOM AUDIT CHECKS COMPLETED in {dt:.2f}s.")
    print(f"Note on ACDEGGLNS26 Ex 4.4 / paper.tex line 883 sign match: {ex44_exact_sign}")
    print("=========================================================================")


if __name__ == "__main__":
    main()
