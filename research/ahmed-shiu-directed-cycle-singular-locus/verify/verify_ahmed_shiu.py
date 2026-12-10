#!/usr/bin/env python3
"""
Clean-Room Exact-Arithmetic Verification Suite for Conjecture 4.6 of
Ahmed, Crepeau, Dessauer, Edozie, Garcia-Lopez, Grimsley, Lopez Garcia, Neri, and Shiu,
"Identifiability of Directed-Cycle and Catenary Linear Compartmental Models",
SIAM J. Appl. Dyn. Syst. 25(1) (2026), 304-350, DOI: 10.1137/25M1728636, arXiv:2412.05283v3.

Pure Python standard library (fractions.Fraction, itertools); exact arithmetic over Q.

Tests performed:
  1. End-to-end ODE compartmental-matrix check of Lemma 3.10 + published controls
     (Examples 4.2 and 4.4, and Theorem 4.5 for n = 3, 4).
  2. Complete disproof of Conjecture 4.6 for Leak = {p} across all n = 3..6, 2 <= p <= n:
     - Explicit global rational inverse and full singular locus for (n, p) = (3, 2);
     - Exact square 4x4 determinant for (n, p) = (3, 3);
     - Exact signed global (n+1)x(n+1) minor formula for all 14 pairs (n, p);
     - Exact signed Vandermonde core determinant, full minor, and full Jacobian rank n+1
       at explicit strictly positive integer witnesses on H_{a,p} for all 34 triples (n, p, a).
  3. Complete positive theorem for all leak-interlacing models with Leak cap [p-1] != empty
     (n = 3..6):
     - Exhaustive verification of the 3-case leak-interlacing classification lemma;
     - Exact zero-residual polynomial 3-column (l < p) and 4-column (l = p) Jacobian
       nullvectors and rank drop across all 172 triples (142 three-column + 30 four-column),
       plus exact constant boundary nullvectors at k_{a+1,a} = 0 on all 172 cases.
  4. Boundary hyperplane H_{p,l} = {k_{l+1,l} + k_{0l} = k_{p+1,p}} (a = p not in Leak,
     l in Leak cap [p-1], explaining Example 4.2):
     - Exact 4-column nullvectors and boundary nullvectors for all 2-leak models Leak = {l, r}
       with l < p < r (n = 3..6);
     - Exact signed global (n+1)x(n+1) minor formula and strictly positive integer full-rank
       witnesses on H_{p,l} for all 1-leak models Leak = {l} with l < p (n = 3..6).
"""

from fractions import Fraction
import itertools


# ---------------------------------------------------------------------------
# Univariate polynomial arithmetic over Q (for direct compartmental-matrix check)
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    m = max(len(a), len(b))
    out = [Fraction(0)] * m
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += b[i]
    return poly_trim(out)


def poly_sub(a, b):
    m = max(len(a), len(b))
    out = [Fraction(0)] * m
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] -= b[i]
    return poly_trim(out)


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca != 0:
            for j, cb in enumerate(b):
                if cb != 0:
                    out[i + j] += ca * cb
    return poly_trim(out)


def poly_det(mat):
    """Exact determinant of a small matrix of univariate polynomials over Q via Laplace expansion."""
    m = len(mat)
    if m == 0:
        return [Fraction(1)]
    if m == 1:
        return poly_trim(mat[0][0])
    acc = [Fraction(0)]
    for col in range(m):
        entry = mat[0][col]
        if len(entry) == 1 and entry[0] == 0:
            continue
        sub = [row[:col] + row[col + 1:] for row in mat[1:]]
        term = poly_mul(entry, poly_det(sub))
        if col % 2 == 0:
            acc = poly_add(acc, term)
        else:
            acc = poly_sub(acc, term)
    return acc


def io_equation_from_matrix(n, p, leaks, ks, k0s):
    """
    Directly form the n x n compartmental matrix A for the directed-cycle model
    (G, {1}, {p}, leaks) and compute the input-output equation polynomials:
      LHS(d) = det(d I - A),
      RHS(d) = (-1)^{p+1} det((d I - A)^{1, p}),
    returning (lhs_coeffs_from_deg_n_minus_1_down_to_0, rhs_coeffs_from_deg_n_minus_p_down_to_0).
    """
    leak_map = {l: k0s[idx] for idx, l in enumerate(leaks)}
    # Entry (i, j) of (d I - A), 0-indexed:
    # diagonal (i, i): d + k_{i+2, i+1} + (k_{0, i+1} if i+1 in leaks else 0)
    # subdiagonal (i+1 mod n, i): -k_{i+2, i+1}
    mat = [[[Fraction(0)] for _ in range(n)] for _ in range(n)]
    for i in range(n):
        diag_const = ks[i] + leak_map.get(i + 1, Fraction(0))
        mat[i][i] = [diag_const, Fraction(1)]  # diag_const + 1 * d
        nxt = (i + 1) % n
        mat[nxt][i] = [-ks[i]]

    lhs = poly_det(mat)
    assert len(lhs) == n + 1 and lhs[n] == 1  # monic of degree n

    # Submatrix removing row 1 (index 0) and column p (index p-1)
    sub = [row[:p - 1] + row[p:] for row in mat[1:]]
    rhs_raw = poly_det(sub)
    if (p + 1) % 2 == 1:
        rhs = [(-c) for c in rhs_raw]
    else:
        rhs = rhs_raw
    rhs = poly_trim(rhs)

    # Extract coefficients in Lemma 3.10 order:
    # LHS coefficients of d^{n-1}, d^{n-2}, ..., d^0
    lhs_coeffs = [lhs[n - 1 - r] for r in range(n)]
    # RHS coefficients of d^{n-p}, d^{n-p-1}, ..., d^0
    rhs_padded = rhs + [Fraction(0)] * max(0, (n - p + 1) - len(rhs))
    rhs_coeffs = [rhs_padded[n - p - r] for r in range(n - p + 1)]
    return lhs_coeffs + rhs_coeffs


# ---------------------------------------------------------------------------
# Elementary symmetric polynomials, Lemma 3.10 coefficient map, and Jacobian
# ---------------------------------------------------------------------------

def elem_sym_polys(vals):
    """Exact elementary symmetric polynomials e_1, ..., e_m over Q."""
    m = len(vals)
    e = [Fraction(1)] + [Fraction(0)] * m
    for v in vals:
        for j in range(m, 0, -1):
            e[j] += v * e[j - 1]
    return e[1:]


def coeff_map_lemma310(n, p, leaks, ks, k0s):
    """
    Evaluate the Lemma 3.10 coefficient map c: Q^{n+z} -> Q^{2n-p+1}
    for an n-compartment directed-cycle model with In={1}, Out={p}, Leak=leaks.
    Includes the Type III entry kappa = 1 when p == 1 to match Proposition 2.11 / Lemma 3.10.
    """
    leak_map = {l: k0s[idx] for idx, l in enumerate(leaks)}
    L = [ks[i] + leak_map.get(i + 1, Fraction(0)) for i in range(n)]
    es = elem_sym_polys(L)
    prod_k = Fraction(1)
    for v in ks:
        prod_k *= v
    kappa = Fraction(1)
    for i in range(p - 1):
        kappa *= ks[i]
    Estar = L[p:]
    es_star = elem_sym_polys(Estar) if Estar else []

    out = []
    # Type I: e_1, ..., e_{n-1}
    out.extend(es[:n - 1])
    # Type II: e_n - prod_{i=1}^n k_{i+1,i}
    out.append(es[n - 1] - prod_k)
    # Type III: kappa
    out.append(kappa)
    # Type IV: e_1^* kappa, ..., e_{n-p}^* kappa
    for val in es_star:
        out.append(val * kappa)
    return out


def exact_jacobian(n, p, leaks, ks, k0s, include_const_kappa=False):
    """
    Exact rational Jacobian J = dc of the Lemma 3.10 coefficient map for
    In = {1}, Out = {p}, Leak = leaks.
    Column order: k_{21}, k_{32}, ..., k_{1n} (indices 0..n-1), then k_{0,l} for l in leaks.
    Row order: Type I (n-1 rows), Type II (1 row), Type III (1 row if p >= 2 or include_const_kappa),
               Type IV (n-p rows).
    """
    z = len(leaks)
    leak_map = {l: k0s[idx] for idx, l in enumerate(leaks)}
    L = [ks[i] + leak_map.get(i + 1, Fraction(0)) for i in range(n)]

    def sym_deriv_rows(vals):
        m = len(vals)
        rows = [[Fraction(0)] * m for _ in range(m)]
        for idx in range(m):
            others = vals[:idx] + vals[idx + 1:]
            es = [Fraction(1)] + elem_sym_polys(others)
            for r in range(m):
                rows[r][idx] = es[r]
        return rows

    E_derivs = sym_deriv_rows(L)
    J = []

    # Type I: e_1, ..., e_{n-1}
    for r in range(n - 1):
        row = [Fraction(0)] * (n + z)
        for i in range(n):
            row[i] = E_derivs[r][i]
        for idx_l, l in enumerate(leaks):
            row[n + idx_l] = E_derivs[r][l - 1]
        J.append(row)

    # Type II: e_n - prod_{i=1}^n k_{i+1,i}
    # Compute prod_{j != i} ks[j] directly so zero entries ks[i] = 0 work without division!
    row_ii = [Fraction(0)] * (n + z)
    for i in range(n):
        prod_excl = Fraction(1)
        for j in range(n):
            if j != i:
                prod_excl *= ks[j]
        row_ii[i] = E_derivs[n - 1][i] - prod_excl
    for idx_l, l in enumerate(leaks):
        row_ii[n + idx_l] = E_derivs[n - 1][l - 1]
    J.append(row_ii)

    # Type III: kappa = prod_{i=1}^{p-1} k_{i+1,i}
    if p >= 2 or include_const_kappa:
        row_iii = [Fraction(0)] * (n + z)
        for i in range(p - 1):
            kappa_excl = Fraction(1)
            for j in range(p - 1):
                if j != i:
                    kappa_excl *= ks[j]
            row_iii[i] = kappa_excl
        J.append(row_iii)

    # Type IV: e_1^* kappa, ..., e_{n-p}^* kappa
    kappa = Fraction(1)
    for i in range(p - 1):
        kappa *= ks[i]
    Estar = L[p:]
    if Estar:
        es_star = elem_sym_polys(Estar)
        Estar_derivs = sym_deriv_rows(Estar)
        for r in range(n - p):
            row = [Fraction(0)] * (n + z)
            for i in range(p - 1):
                kappa_excl = Fraction(1)
                for j in range(p - 1):
                    if j != i:
                        kappa_excl *= ks[j]
                row[i] = kappa_excl * es_star[r]
            for i in range(p, n):
                row[i] = kappa * Estar_derivs[r][i - p]
            for idx_l, l in enumerate(leaks):
                if l > p:
                    row[n + idx_l] = kappa * Estar_derivs[r][l - 1 - p]
            J.append(row)

    return J


def exact_det(mat):
    """Exact Gaussian elimination determinant over Q."""
    m = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    sign = 1
    det = Fraction(1)
    for c in range(m):
        piv = next((r for r in range(c, m) if A[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            sign = -sign
        pv = A[c][c]
        det *= pv
        for r in range(c + 1, m):
            if A[r][c] != 0:
                fac = A[r][c] / pv
                for j in range(c + 1, m):
                    A[r][j] -= fac * A[c][j]
    return det * sign


def exact_rank(mat):
    """Exact row-reduced echelon rank over Q."""
    A = [[Fraction(x) for x in row] for row in mat]
    nr, nc = len(A), len(A[0])
    rk = 0
    for c in range(nc):
        piv = next((r for r in range(rk, nr) if A[r][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = Fraction(1) / A[rk][c]
        A[rk] = [x * inv for x in A[rk]]
        for r in range(nr):
            if r != rk and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][j] - fac * A[rk][j] for j in range(nc)]
        rk += 1
    return rk


def mat_vec_mul(J, v):
    return [sum(row[j] * v[j] for j in range(len(v))) for row in J]


def is_leak_interlacing_def33(n, p, leaks):
    """Direct implementation of Definitions 3.1 and 3.3 of Ahmed et al. for In={1}, Out={p}."""
    z = len(leaks)
    # Definition 3.1: exceptional iff In={1}, Out={n}, |Leak|=2, and n in Leak
    if p == n and z == 2 and n in leaks:
        return False
    if z <= 1:
        return True
    ls = sorted(leaks)
    in_out = {1, p}
    for idx in range(z):
        start = ls[idx]
        end = ls[(idx + 1) % z]
        # Circular arc {start+1, ..., end} mod n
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


def is_leak_interlacing_lemma(n, p, leaks):
    """Three-case classification lemma for 1-input 1-output directed-cycle models."""
    z = len(leaks)
    if z <= 1:
        return True
    if z == 2 and 2 <= p <= n - 1:
        q, r = sorted(leaks)
        return (1 <= q <= p - 1) and (p <= r <= n)
    return False


# ---------------------------------------------------------------------------
# Test 1: Direct ODE check of Lemma 3.10 + Published Controls
# ---------------------------------------------------------------------------

def test_published_controls():
    # 1a. Verify Lemma 3.10 directly against det(d I - A) and (-1)^{p+1} det((d I - A)^{1,p})
    ode_checks = 0
    for n, p, leaks, ks, k0s in [
        (3, 2, [1, 3], [Fraction(2), Fraction(5), Fraction(7)], [Fraction(11), Fraction(13)]),
        (3, 2, [2], [Fraction(2), Fraction(1), Fraction(1)], [Fraction(1)]),
        (3, 3, [3], [Fraction(2), Fraction(3), Fraction(1)], [Fraction(1)]),
        (4, 3, [1, 3], [Fraction(2), Fraction(3), Fraction(5), Fraction(7)], [Fraction(11), Fraction(13)]),
        (4, 1, [2], [Fraction(3), Fraction(5), Fraction(7), Fraction(11)], [Fraction(13)]),
        (5, 3, [3], [Fraction(2), Fraction(3), Fraction(5), Fraction(7), Fraction(11)], [Fraction(17)]),
    ]:
        from_ode = io_equation_from_matrix(n, p, leaks, ks, k0s)
        from_lem = coeff_map_lemma310(n, p, leaks, ks, k0s)
        assert from_ode == from_lem, f"ODE/Lemma 3.10 mismatch at ({n},{p},{leaks}): {from_ode} vs {from_lem}"
        ode_checks += 1

    # 1b. Example 4.2 (n=3, In={1}, Out={2}, Leak={1,3})
    # Published exact 5x5 determinant: k21^2 * k32 * (k01 + k21 - k32)
    ex42_checks = 0
    for ks, k0s in [
        ([Fraction(2), Fraction(5), Fraction(7)], [Fraction(11), Fraction(13)]),
        ([Fraction(3), Fraction(4), Fraction(17)], [Fraction(5), Fraction(19)]),
        ([Fraction(7), Fraction(2), Fraction(9)], [Fraction(13), Fraction(4)]),
    ]:
        J = exact_jacobian(3, 2, [1, 3], ks, k0s)
        assert len(J) == 5 and len(J[0]) == 5
        d = exact_det(J)
        pub = (ks[0] ** 2) * ks[1] * (k0s[0] + ks[0] - ks[1])
        assert d == pub and d != 0, f"Example 4.2 mismatch: {d} vs {pub}"
        ex42_checks += 1

    # 1c. Example 4.4 (n=4, In={1}, Out={3}, Leak={1,3})
    # Published exact 6x6 determinant:
    #   k14 * k21^2 * k32^3 * (k32 - k43 - k03) * (k21 - k43 + k01 - k03) * (k21 - k32 + k01)
    ex44_checks = 0
    for ks, k0s in [
        ([Fraction(2), Fraction(3), Fraction(5), Fraction(7)], [Fraction(11), Fraction(13)]),
        ([Fraction(5), Fraction(7), Fraction(11), Fraction(13)], [Fraction(17), Fraction(23)]),
        ([Fraction(3), Fraction(11), Fraction(2), Fraction(17)], [Fraction(5), Fraction(19)]),
    ]:
        J = exact_jacobian(4, 3, [1, 3], ks, k0s)
        assert len(J) == 6 and len(J[0]) == 6
        d = exact_det(J)
        k21, k32, k43, k14 = ks
        k01, k03 = k0s
        pub = k14 * (k21 ** 2) * (k32 ** 3) * (k32 - k43 - k03) * (k21 - k43 + k01 - k03) * (k21 - k32 + k01)
        assert d == pub and d != 0, f"Example 4.4 mismatch: {d} vs {pub}"
        ex44_checks += 1

    # 1d. Theorem 4.5 (In = Out = {1}, Leak = {l}) for n = 3, 4 and all l in [n]
    thm45_checks = 0
    for n in (3, 4):
        for l in range(1, n + 1):
            ks_gen = [Fraction(10 + 7 * i) for i in range(n)]
            k0_gen = [Fraction(53)]
            assert exact_rank(exact_jacobian(n, 1, [l], ks_gen, k0_gen)) == n + 1
            thm45_checks += 1
            # Coordinate hyperplanes k_{i+1,i} = 0 for i != l
            for i in range(1, n + 1):
                if i == l:
                    continue
                ks_c = list(ks_gen)
                ks_c[i - 1] = Fraction(0)
                assert exact_rank(exact_jacobian(n, 1, [l], ks_c, k0_gen)) < n + 1
                thm45_checks += 1
            # Difference hyperplanes tilde_k_i = tilde_k_j for 2 <= i < j <= n
            for i in range(2, n + 1):
                for j in range(i + 1, n + 1):
                    ks_d = list(ks_gen)
                    k0_d = list(k0_gen)
                    # Make tilde_k_j == tilde_k_i
                    tk_i = ks_d[i - 1] + (k0_d[0] if i == l else Fraction(0))
                    if j == l:
                        k0_d[0] = tk_i - ks_d[j - 1]
                    else:
                        ks_d[j - 1] = tk_i
                    assert exact_rank(exact_jacobian(n, 1, [l], ks_d, k0_d)) < n + 1
                    thm45_checks += 1

    print(
        f"[PASS] Test 1: Direct ODE Lemma 3.10 checks ({ode_checks}/{ode_checks}) + published controls "
        f"(Ex 4.2: {ex42_checks}/{ex42_checks}, Ex 4.4: {ex44_checks}/{ex44_checks}, Thm 4.5: {thm45_checks}/{thm45_checks})"
    )
    return ode_checks, ex42_checks, ex44_checks, thm45_checks


# ---------------------------------------------------------------------------
# Test 2: Complete Disproof Family Leak = {p} (n = 3..6, 2 <= p <= n)
# ---------------------------------------------------------------------------

def test_disproof_leak_eq_p():
    # 2a. Minimal counterexample (n=3, p=2, Leak={2}): global rational inverse + exact singular locus
    inv_checks = 0
    for ks, k0s in [
        ([Fraction(2), Fraction(1), Fraction(1)], [Fraction(1)]),     # minimal positive integer witness on H_{1,2}
        ([Fraction(5), Fraction(2), Fraction(7)], [Fraction(3)]),     # on H_{1,2}
        ([Fraction(11), Fraction(4), Fraction(13)], [Fraction(7)]),   # on H_{1,2}
        ([Fraction(3), Fraction(5), Fraction(17)], [Fraction(19)]),   # generic off H_{1,2}
    ]:
        c = coeff_map_lemma310(3, 2, [2], ks, k0s)
        c1, c2, c3, c4, c5 = c
        k21_rec = c4
        k13_rec = c5 / c4
        k02_rec = c3 / c5
        k32_rec = c1 - k21_rec - k13_rec - k02_rec
        assert [k21_rec, k32_rec, k13_rec] == ks and [k02_rec] == k0s
        J = exact_jacobian(3, 2, [2], ks, k0s)
        # Rows (e_1, kappa, c_II, e_1^* kappa) = indices (0, 3, 2, 4), cols (k21, k32, k02, k13) = (0, 1, 3, 2)
        M = [[J[r][col] for col in (0, 1, 3, 2)] for r in (0, 3, 2, 4)]
        assert exact_det(M) == -(ks[0] ** 2) * ks[2]
        assert exact_rank(J) == 4
        inv_checks += 1
    # Confirm coordinate hyperplanes {k21=0} and {k13=0} lie in singular locus
    assert exact_rank(exact_jacobian(3, 2, [2], [Fraction(0), Fraction(2), Fraction(7)], [Fraction(3)])) == 3
    assert exact_rank(exact_jacobian(3, 2, [2], [Fraction(5), Fraction(2), Fraction(0)], [Fraction(3)])) == 3

    # 2b. Square 4x4 counterexample (n=3, p=3, Leak={3})
    sq33_checks = 0
    for ks, k0s in [
        ([Fraction(2), Fraction(3), Fraction(1)], [Fraction(1)]),     # minimal positive integer witness on H_{1,3}
        ([Fraction(2), Fraction(3), Fraction(1)], [Fraction(2)]),     # minimal positive integer witness on H_{2,3}
        ([Fraction(5), Fraction(11), Fraction(2)], [Fraction(3)]),    # on H_{1,3}
        ([Fraction(5), Fraction(11), Fraction(4)], [Fraction(7)]),    # on H_{2,3}
        ([Fraction(3), Fraction(7), Fraction(13)], [Fraction(19)]),   # generic
    ]:
        J = exact_jacobian(3, 3, [3], ks, k0s)
        assert len(J) == 4 and len(J[0]) == 4
        M = [[J[r][col] for col in (0, 1, 2, 3)] for r in (0, 1, 3, 2)]
        k21, k32, k13 = ks
        k03 = k0s[0]
        formula = -k21 * k32 * (k21 - k32) * (k21 + k32 - k13 - k03)
        assert exact_det(M) == formula and formula != 0
        assert exact_rank(J) == 4
        sq33_checks += 1

    # 2c. Exact signed global (n+1)x(n+1) minor formula for ALL 14 pairs (n, p), n=3..6, 2<=p<=n
    #     AND exact signed Vandermonde core + full minor + full rank on H_{a,p} at canonical
    #     strictly positive integer witnesses for ALL 34 triples (n, p, a).
    global_pair_checks = 0
    disproof_triple_checks = 0
    square_p_eq_n_checks = 0

    for n in range(3, 7):
        for p in range(2, n + 1):
            row_indices = list(range(p - 1)) + [n, n - 1] + list(range(n + 1, 2 * n - p + 1))
            col_indices = list(range(p - 1)) + [p - 1, n] + list(range(p, n))

            # Generic off-hyperplane point
            xs = [Fraction(3 + 5 * i) for i in range(p - 1)]
            k_p1p = Fraction(41)
            k0p = Fraction(53)
            zs = [Fraction(7 + 11 * j) for j in range(n - p)]
            ks = xs + [k_p1p] + zs
            J_gen = exact_jacobian(n, p, [p], ks, [k0p])
            M_gen = [[J_gen[r][c] for c in col_indices] for r in row_indices]
            assert len(M_gen) == n + 1 and len(M_gen[0]) == n + 1
            dM_gen = exact_det(M_gen)

            y = k_p1p + k0p
            kappa = Fraction(1)
            for v in xs:
                kappa *= v
            prod_z = Fraction(1)
            for v in zs:
                prod_z *= v
            vand_x = Fraction(1)
            for i in range(p - 1):
                for j in range(i + 1, p - 1):
                    vand_x *= (xs[i] - xs[j])
            vand_z = Fraction(1)
            for i in range(n - p):
                for j in range(i + 1, n - p):
                    vand_z *= (zs[i] - zs[j])
            es_x = [Fraction(1)] + elem_sym_polys(xs)
            P_y = sum(((-1) ** m) * es_x[p - 2 - m] * (y ** m) for m in range(p - 1))
            pred_gen = -(kappa ** (n - p + 1)) * prod_z * vand_z * vand_x * P_y
            assert dM_gen == pred_gen and dM_gen != 0
            global_pair_checks += 1
            if p == n:
                assert len(J_gen) == n + 1 and len(J_gen[0]) == n + 1
                square_p_eq_n_checks += 1

            # Canonical strictly positive integer witness on H_{a,p} for every a in [p-1]:
            # x_i = i + 1 (i = 1..p-1), k_{p+1,p} = 1, k_{0p} = a, z_j = j (j = 1..n-p)
            for a in range(1, p):
                xs_w = [Fraction(i + 2) for i in range(p - 1)]
                k_p1p_w = Fraction(1)
                k0p_w = Fraction(a)
                zs_w = [Fraction(j + 1) for j in range(n - p)]
                assert all(v > 0 for v in xs_w + [k_p1p_w, k0p_w] + zs_w)
                assert k_p1p_w + k0p_w == xs_w[a - 1]

                ks_w = xs_w + [k_p1p_w] + zs_w
                Jw = exact_jacobian(n, p, [p], ks_w, [k0p_w])
                assert exact_rank(Jw) == n + 1

                # Direct p x p Vandermonde core determinant check on y = x_a
                y_w = k_p1p_w + k0p_w
                vals_core = xs_w + [y_w]
                core = []
                for r in range(p - 1):
                    row = []
                    for idx in range(p):
                        others = vals_core[:idx] + vals_core[idx + 1:]
                        es_o = [Fraction(1)] + elem_sym_polys(others)
                        row.append(es_o[r])
                    core.append(row)
                kappa_w = Fraction(1)
                for v in xs_w:
                    kappa_w *= v
                core.append([kappa_w / v for v in xs_w] + [Fraction(0)])
                det_core = exact_det(core)

                vand_xw = Fraction(1)
                for i in range(p - 1):
                    for j in range(i + 1, p - 1):
                        vand_xw *= (xs_w[i] - xs_w[j])
                pred_core = -(kappa_w / xs_w[a - 1]) * vand_xw
                assert det_core == pred_core and det_core != 0

                # Full (n+1)x(n+1) signed minor check on H_{a,p}
                Mw = [[Jw[r][c] for c in col_indices] for r in row_indices]
                prod_zw = Fraction(1)
                for v in zs_w:
                    prod_zw *= v
                vand_zw = Fraction(1)
                for i in range(n - p):
                    for j in range(i + 1, n - p):
                        vand_zw *= (zs_w[i] - zs_w[j])
                pred_minor = -(kappa_w ** (n - p + 2)) / xs_w[a - 1] * prod_zw * vand_xw * vand_zw
                assert exact_det(Mw) == pred_minor and pred_minor != 0

                disproof_triple_checks += 1

    print(
        f"[PASS] Test 2: Complete disproof for Leak={{p}} (n=3..6): "
        f"(3,2) global inverse {inv_checks}/{inv_checks}, (3,3) square det {sq33_checks}/{sq33_checks}, "
        f"global signed minor {global_pair_checks}/{global_pair_checks} (incl. {square_p_eq_n_checks} square p=n), "
        f"H_{{a,p}} Vandermonde core + full minor + full rank {disproof_triple_checks}/{disproof_triple_checks}"
    )
    return inv_checks, sq33_checks, global_pair_checks, disproof_triple_checks


# ---------------------------------------------------------------------------
# Test 3: Complete Positive Theorem for Leak cap [p-1] != empty (n = 3..6)
# ---------------------------------------------------------------------------

def test_positive_theorem():
    # 3a. Exhaustively verify the 3-case leak-interlacing classification lemma across all subsets
    class_checks = 0
    for n in range(3, 7):
        for p in range(1, n + 1):
            for sz in range(0, n + 1):
                for comb in itertools.combinations(range(1, n + 1), sz):
                    leaks = list(comb)
                    assert is_leak_interlacing_def33(n, p, leaks) == is_leak_interlacing_lemma(n, p, leaks)
                    class_checks += 1

    # 3b. Verify exact polynomial 3-column (l < p) and 4-column (l = p) Jacobian nullvectors
    #     PLUS exact boundary nullvectors at k_{a+1,a} = 0 across ALL leak-interlacing models
    #     with Leak cap [p-1] != empty for n = 3..6.
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    verified_3col = 0
    verified_4col = 0
    verified_boundary = 0

    for n in range(3, 7):
        for p in range(2, n + 1):
            all_leaks = (
                [[l] for l in range(1, n + 1)]
                + [list(pair) for pair in itertools.combinations(range(1, n + 1), 2)]
            )
            for leaks in all_leaks:
                if not is_leak_interlacing_def33(n, p, leaks):
                    continue
                leaks_before_p = [l for l in leaks if l < p]
                leaks_up_to_p = [l for l in leaks if l <= p]
                if not leaks_before_p:
                    continue
                z = len(leaks)
                for a in range(1, p):
                    if a in leaks:
                        continue
                    for l in leaks_up_to_p:
                        l_pos = leaks.index(l)
                        # Generic strictly positive point on H_{a,l}
                        ks = [Fraction(primes[i] * 3 + 1) for i in range(n)]
                        k0s = [Fraction(primes[n + idx] + 2) for idx in range(z)]
                        ks[a - 1] = ks[l - 1] + k0s[l_pos]
                        assert ks[a - 1] == ks[l - 1] + k0s[l_pos] and all(x > 0 for x in ks + k0s)

                        J = exact_jacobian(n, p, leaks, ks, k0s)
                        w = [Fraction(0)] * (n + z)
                        if l < p:
                            # Polynomial 3-column nullvector:
                            # w_1 = k_{a+1,a} e_{k_{a+1,a}} - k_{l+1,l} e_{k_{l+1,l}} - k_{0l} e_{k_{0l}}
                            w[a - 1] = ks[a - 1]
                            w[l - 1] = -ks[l - 1]
                            w[n + l_pos] = -k0s[l_pos]
                            verified_3col += 1
                        else:
                            # Polynomial 4-column nullvector using upstream leak q in Leak cap [p-1]:
                            # w_2 = k_{a+1,a}(e_{k_{a+1,a}} - e_{k_{0p}}) - k_{q+1,q}(e_{k_{q+1,q}} - e_{k_{0q}})
                            q = leaks_before_p[0]
                            q_pos = leaks.index(q)
                            w[a - 1] = ks[a - 1]
                            w[n + l_pos] = -ks[a - 1]
                            w[q - 1] = -ks[q - 1]
                            w[n + q_pos] = ks[q - 1]
                            verified_4col += 1

                        assert any(x != 0 for x in w)
                        res = mat_vec_mul(J, w)
                        assert all(x == 0 for x in res), f"Nonzero residual at ({n},{p},{leaks},{a},{l})"
                        assert exact_rank(J) < n + z

                        # Boundary check at k_{a+1,a} = 0 on H_{a,l} (so k_{0l} = -k_{l+1,l})
                        ks_b = list(ks)
                        k0s_b = list(k0s)
                        ks_b[a - 1] = Fraction(0)
                        k0s_b[l_pos] = -ks_b[l - 1]
                        assert ks_b[l - 1] + k0s_b[l_pos] == ks_b[a - 1]
                        J_b = exact_jacobian(n, p, leaks, ks_b, k0s_b)
                        u = [Fraction(0)] * (n + z)
                        u[l - 1] = Fraction(1)
                        u[n + l_pos] = Fraction(-1)
                        assert all(x == 0 for x in mat_vec_mul(J_b, u))
                        assert exact_rank(J_b) < n + z
                        verified_boundary += 1

    print(
        f"[PASS] Test 3: Classification lemma ({class_checks}/{class_checks} subsets) + "
        f"positive theorem nullvectors ({verified_3col} 3-column + {verified_4col} 4-column = "
        f"{verified_3col + verified_4col} total, plus {verified_boundary}/{verified_boundary} boundary k_{{a+1,a}}=0 checks)"
    )
    return class_checks, verified_3col, verified_4col, verified_boundary


# ---------------------------------------------------------------------------
# Test 4: Boundary Hyperplane a = p not in Leak, l in Leak cap [p-1]
# ---------------------------------------------------------------------------

def test_boundary_a_eq_p():
    two_leak_checks = 0
    one_leak_global_checks = 0
    one_leak_witness_checks = 0

    for n in range(3, 7):
        for p in range(2, n + 1):
            all_leaks = (
                [[l] for l in range(1, n + 1)]
                + [list(pair) for pair in itertools.combinations(range(1, n + 1), 2)]
            )
            for leaks in all_leaks:
                if not is_leak_interlacing_def33(n, p, leaks):
                    continue
                if p in leaks:
                    continue
                leaks_before_p = [l for l in leaks if l < p]
                if not leaks_before_p:
                    continue
                z = len(leaks)
                l = leaks_before_p[0]
                l_pos = leaks.index(l)

                if z == 2:
                    # Leak = {l, r} with 1 <= l <= p-1 < r <= n: H_{p,l} subset S_M via 4-column nullvector!
                    r = [x for x in leaks if x > p][0]
                    r_pos = leaks.index(r)
                    ks = [Fraction(20 + 7 * i) for i in range(n)]
                    k0s = [Fraction(50 + 11 * idx) for idx in range(z)]
                    ks[p - 1] = ks[l - 1] + k0s[l_pos]
                    J = exact_jacobian(n, p, leaks, ks, k0s)
                    # w_3 = k_{p+1,p}(e_{k_{p+1,p}} - e_{k_{0l}}) - k_{r+1,r}(e_{k_{r+1,r}} - e_{k_{0r}})
                    w = [Fraction(0)] * (n + z)
                    w[p - 1] = ks[p - 1]
                    w[n + l_pos] = -ks[p - 1]
                    w[r - 1] = -ks[r - 1]
                    w[n + r_pos] = ks[r - 1]
                    assert any(x != 0 for x in w)
                    assert all(x == 0 for x in mat_vec_mul(J, w))
                    assert exact_rank(J) < n + z

                    # Boundary k_{p+1,p} = 0 on H_{p,l}
                    ks_b = list(ks)
                    k0s_b = list(k0s)
                    ks_b[p - 1] = Fraction(0)
                    k0s_b[l_pos] = -ks_b[l - 1]
                    J_b = exact_jacobian(n, p, leaks, ks_b, k0s_b)
                    u = [Fraction(0)] * (n + z)
                    u[r - 1] = Fraction(1)
                    u[n + r_pos] = Fraction(-1)
                    assert all(x == 0 for x in mat_vec_mul(J_b, u))
                    assert exact_rank(J_b) < n + z
                    two_leak_checks += 1
                else:
                    # Leak = {l} with 1 <= l <= p-1: H_{p,l} NOT subset S_M!
                    row_indices = list(range(p - 1)) + [n, n - 1] + list(range(n + 1, 2 * n - p + 1))
                    col_indices = list(range(p - 1)) + [p - 1, n] + list(range(p, n))

                    # Global signed formula check for det M^{(l)}
                    ks_g = [Fraction(5 + 7 * i) for i in range(n)]
                    k0_g = [Fraction(43)]
                    J_g = exact_jacobian(n, p, [l], ks_g, k0_g)
                    M_g = [[J_g[row][col] for col in col_indices] for row in row_indices]
                    xs_g = [ks_g[i] + (k0_g[0] if (i + 1) == l else Fraction(0)) for i in range(p - 1)]
                    y_g = ks_g[p - 1]
                    zs_g = ks_g[p:]
                    kappa_g = Fraction(1)
                    for i in range(p - 1):
                        kappa_g *= ks_g[i]
                    kappa_hat_g = kappa_g / ks_g[l - 1]
                    prod_zg = Fraction(1)
                    for v in zs_g:
                        prod_zg *= v
                    vand_xg = Fraction(1)
                    for i in range(p - 1):
                        for j in range(i + 1, p - 1):
                            vand_xg *= (xs_g[i] - xs_g[j])
                    vand_zg = Fraction(1)
                    for i in range(n - p):
                        for j in range(i + 1, n - p):
                            vand_zg *= (zs_g[i] - zs_g[j])
                    prod_xy_g = Fraction(1)
                    for v in xs_g:
                        prod_xy_g *= (v - y_g)
                    pred_g = (kappa_g ** (n - p)) * kappa_hat_g * prod_zg * vand_zg * vand_xg * (prod_xy_g - kappa_g)
                    assert exact_det(M_g) == pred_g and pred_g != 0
                    one_leak_global_checks += 1

                    # Explicit strictly positive integer witness on H_{p,l} = {k_{l+1,l} + k_{0l} = k_{p+1,p}}:
                    # x_i = i + 1 for i != l, k_{l+1,l} = 1, k_{0l} = l, so tilde_k_l = l + 1 = y = k_{p+1,p}; z_j = j.
                    ks_w = [Fraction(i + 2) for i in range(p - 1)]
                    ks_w[l - 1] = Fraction(1)
                    k0_w = [Fraction(l)]
                    y_w = Fraction(l + 1)
                    zs_w = [Fraction(j + 1) for j in range(n - p)]
                    ks_w = ks_w + [y_w] + zs_w
                    assert all(v > 0 for v in ks_w + k0_w)
                    assert ks_w[l - 1] + k0_w[0] == ks_w[p - 1]
                    J_w = exact_jacobian(n, p, [l], ks_w, k0_w)
                    M_w = [[J_w[row][col] for col in col_indices] for row in row_indices]
                    xs_w = [Fraction(i + 2) for i in range(p - 1)]
                    kappa_w = Fraction(1)
                    for i in range(p - 1):
                        kappa_w *= ks_w[i]
                    kappa_hat_w = kappa_w / ks_w[l - 1]
                    prod_zw = Fraction(1)
                    for v in zs_w:
                        prod_zw *= v
                    vand_xw = Fraction(1)
                    for i in range(p - 1):
                        for j in range(i + 1, p - 1):
                            vand_xw *= (xs_w[i] - xs_w[j])
                    vand_zw = Fraction(1)
                    for i in range(n - p):
                        for j in range(i + 1, n - p):
                            vand_zw *= (zs_w[i] - zs_w[j])
                    pred_w = -(kappa_w ** (n - p + 1)) * kappa_hat_w * prod_zw * vand_zw * vand_xw
                    assert exact_det(M_w) == pred_w and pred_w != 0
                    assert exact_rank(J_w) == n + 1
                    one_leak_witness_checks += 1

    print(
        f"[PASS] Test 4: Boundary hyperplane H_{{p,l}} (a=p not in Leak, l<p, n=3..6): "
        f"2-leak 4-column nullvectors {two_leak_checks}/{two_leak_checks}, "
        f"1-leak global signed minor {one_leak_global_checks}/{one_leak_global_checks}, "
        f"1-leak positive-integer full-rank witnesses {one_leak_witness_checks}/{one_leak_witness_checks}"
    )
    return two_leak_checks, one_leak_global_checks, one_leak_witness_checks


if __name__ == "__main__":
    t1 = test_published_controls()
    t2 = test_disproof_leak_eq_p()
    t3 = test_positive_theorem()
    t4 = test_boundary_a_eq_p()
    print("\nALL 4 CLEAN-ROOM VERIFICATION SUITES PASSED OVER EXACT RATIONAL ARITHMETIC (EXIT 0).")
