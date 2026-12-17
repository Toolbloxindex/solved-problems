#!/usr/bin/env python3
"""
Exact pure-stdlib verifier for all algebraic identities, orthant inclusions,
characteristic polynomials, transversality derivatives, and Hopf Lyapunov
coefficients in "Structural Linear and Global Stability of Complex-Balanced
Equilibria in Generalized Mass-Action Systems".

Constraints enforced:
- Pure Python standard library only (fractions, itertools).
- Zero floating-point numbers or operations.
- Zero ast.Div operators (all rational division via exact Fraction arithmetic).
- Zero assert statements (explicit RuntimeError checks; normal and -O identical).
- Zero em dashes (U+2014 or triple hyphens).
"""

from fractions import Fraction
from itertools import combinations, permutations, product


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def frac_div(a, b):
    fa = Fraction(a)
    fb = Fraction(b)
    if fb == 0:
        raise ZeroDivisionError("Exact rational division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def mat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    return [
        [sum((A[i][t] * B[t][j] for t in range(k)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_neg(A):
    return [[-x for x in row] for row in A]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def det2(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def det3(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def submat(M, rows, cols):
    return [[M[i][j] for j in cols] for i in rows]


def cycle_laplacian(num_verts, cyc):
    A = [[Fraction(0) for _ in range(num_verts)] for _ in range(num_verts)]
    r = len(cyc)
    for idx in range(r):
        u = cyc[idx]
        w = cyc[(idx + 1) % r]
        A[u][u] = A[u][u] - Fraction(1)
        A[w][u] = A[w][u] + Fraction(1)
    return A


def sign_of(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


def sign_vec(v):
    return tuple(sign_of(x) for x in v)


def sign_le(a, b):
    return all(x == 0 or x == y for x, y in zip(a, b))


def enumerate_elementary_cycles(num_verts, edges):
    adj = {v: [] for v in range(num_verts)}
    for u, w in edges:
        adj[u].append(w)
    cycles = []
    for start in range(num_verts):
        stack = [(start, [start])]
        while stack:
            cur, path = stack.pop()
            for nxt in adj[cur]:
                if nxt == start:
                    cycles.append(tuple(path))
                elif nxt > start and nxt not in path:
                    stack.append((nxt, path + [nxt]))
    return sorted(cycles)


def check_1_lemma02_and_thm22():
    # Verify Lemma 0.2 (Symmetric-plus-Area identity) and Theorem 2.2 (Comonotone Cut-Crossing)
    # on datasets WITH ties in y and y_tilde, across all 2-, 3-, and 4-cycles.
    datasets = [
        ([Fraction(0), Fraction(2), Fraction(5), Fraction(9)],
         [Fraction(1), Fraction(3), Fraction(3), Fraction(10)]),
        ([Fraction(0), Fraction(2), Fraction(2), Fraction(7)],
         [Fraction(1), Fraction(1), Fraction(4), Fraction(9)]),
        ([Fraction(3), Fraction(3), Fraction(3), Fraction(8)],
         [Fraction(0), Fraction(2), Fraction(5), Fraction(5)]),
    ]
    total_cycles = 0
    for y_vals, yt_vals in datasets:
        # Confirm comonotonicity and joint sorted order
        for i in range(4):
            for j in range(4):
                require((y_vals[j] - y_vals[i]) * (yt_vals[j] - yt_vals[i]) >= 0, "Dataset not comonotone")
        for r in [2, 3, 4]:
            for verts in combinations(range(4), r):
                v0 = verts[0]
                for perm in permutations(verts[1:]):
                    cyc = [v0] + list(perm)
                    total_cycles += 1
                    lhs = sum(
                        (y_vals[cyc[k]] - y_vals[cyc[(k + 1) % r]]) * yt_vals[cyc[k]]
                        for k in range(r)
                    )
                    sym_part = Fraction(1, 2) * sum(
                        (y_vals[cyc[(k + 1) % r]] - y_vals[cyc[k]])
                        * (yt_vals[cyc[(k + 1) % r]] - yt_vals[cyc[k]])
                        for k in range(r)
                    )
                    area_part = Fraction(1, 2) * sum(
                        y_vals[cyc[k]] * yt_vals[cyc[(k + 1) % r]]
                        - y_vals[cyc[(k + 1) % r]] * yt_vals[cyc[k]]
                        for k in range(r)
                    )
                    require(lhs == sym_part + area_part, "Lemma 0.2 identity mismatch")
                    cut_sum = Fraction(0)
                    for cut in range(3):
                        d_r = yt_vals[cut + 1] - yt_vals[cut]
                        cross = Fraction(0)
                        for k in range(r):
                            u = cyc[k]
                            w = cyc[(k + 1) % r]
                            if u <= cut and w > cut:
                                cross = cross + y_vals[w]
                            elif u > cut and w <= cut:
                                cross = cross - y_vals[w]
                        require(cross >= 0, "Cut crossing term must be nonnegative")
                        cut_sum = cut_sum + d_r * cross
                    require(lhs == cut_sum and lhs >= 0, "Theorem 2.2 cut-crossing mismatch")
    print(f"CHECK 1 PASS: Lemma 0.2 and Theorem 2.2 verified across {total_cycles} directed 2-, 3-, and 4-cycles (with ties).")


def check_2_prop14_delta1_separator():
    # Proposition 1.4: Explicit delta = 1, 4-complex, 5-reaction planar GMAS
    # Edges: 0->1, 1->2, 2->0, 2->3, 3->1 (0-indexed vertices 0,1,2,3)
    edges = [(0, 1), (1, 2), (2, 0), (2, 3), (3, 1)]
    found_cycles = enumerate_elementary_cycles(4, edges)
    require(found_cycles == [(0, 1, 2), (1, 2, 3)], "Graph must have exactly 2 elementary cycles")

    I_E = [[Fraction(0) for _ in range(5)] for _ in range(4)]
    I_Es = [[Fraction(0) for _ in range(5)] for _ in range(4)]
    for e_idx, (u, w) in enumerate(edges):
        I_E[u][e_idx] = Fraction(-1)
        I_E[w][e_idx] = Fraction(1)
        I_Es[u][e_idx] = Fraction(1)

    Y = [
        [Fraction(0), Fraction(3), Fraction(1), Fraction(3)],
        [Fraction(3), Fraction(0), Fraction(0), Fraction(4)],
    ]
    Yt = [
        [Fraction(1), Fraction(4), Fraction(3), Fraction(0)],
        [Fraction(3), Fraction(0), Fraction(0), Fraction(1)],
    ]

    Y_IE = mat_mul(Y, I_E)
    Yt_IE = mat_mul(Yt, I_E)
    require(det2(submat(Y_IE, [0, 1], [0, 1])) != 0, "Y I_E must have rank 2")
    require(det2(submat(Yt_IE, [0, 1], [0, 1])) != 0, "Yt I_E must have rank 2")

    A_c1 = cycle_laplacian(4, [0, 1, 2])
    A_c2 = cycle_laplacian(4, [1, 2, 3])
    M1 = mat_neg(mat_mul(mat_mul(Y, A_c1), mat_T(Yt)))
    M2 = mat_neg(mat_mul(mat_mul(Y, A_c2), mat_T(Yt)))
    M12 = mat_add(M1, M2)

    require(M1 == [[Fraction(8), Fraction(-9)], [Fraction(-6), Fraction(9)]], "M1 mismatch")
    require(M2 == [[Fraction(2), Fraction(0)], [Fraction(-12), Fraction(4)]], "M2 mismatch")
    require(M12 == [[Fraction(10), Fraction(-9)], [Fraction(-18), Fraction(13)]], "M1+M2 mismatch")

    d1 = det2(M1)
    d2 = det2(M2)
    d12 = det2(M12)
    beta12 = d12 - d1 - d2
    require(d1 == 18 and d2 == 8 and d12 == -32 and beta12 == -58, "Determinants mismatch")
    require(M1[0][0] > 0 and M1[1][1] > 0 and d1 > 0, "-M_C1 must be strict P-matrix")
    require(M2[0][0] > 0 and M2[1][1] > 0 and d2 > 0, "-M_C2 must be strict P-matrix")
    require(beta12 < 0 and beta12 * beta12 > 4 * d1 * d2, "Pairwise copositivity must fail")

    k_vec = [Fraction(1), Fraction(2), Fraction(1), Fraction(1), Fraction(1)]
    diag_k = [[k_vec[i] if i == j else Fraction(0) for j in range(5)] for i in range(5)]
    A_k = mat_mul(mat_mul(I_E, diag_k), mat_T(I_Es))
    ones = [[Fraction(1)] for _ in range(4)]
    Ak_ones = mat_mul(A_k, ones)
    require(all(row[0] == 0 for row in Ak_ones), "x*=(1,1) must be CBE")
    neg_J = mat_neg(mat_mul(mat_mul(Y, A_k), mat_T(Yt)))
    require(neg_J == M12 and det2(neg_J) == -32, "Exact saddle Jacobian mismatch")
    print("CHECK 2 PASS: Proposition 1.4 (delta=1, 4 complexes, exactly 2 cycles) verified.")


def check_3_thm1_example26_mr2024():
    # Apply Theorem 1 directly to Muller-Regensburger Example 26 (n=4, s=2)
    Y = [
        [Fraction(1), Fraction(0), Fraction(1), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(1)],
    ]
    Yt = [
        [Fraction(1), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(1)],
    ]
    A_full = cycle_laplacian(4, [0, 1, 2, 3])
    A_23 = cycle_laplacian(4, [1, 2])
    neg_M = [
        mat_neg(mat_mul(mat_mul(Y, A_full), mat_T(Yt))),
        mat_neg(mat_mul(mat_mul(Y, A_23), mat_T(Yt))),
    ]
    pos_diag = False
    for M in neg_M:
        for i in range(4):
            require(M[i][i] >= 0, "Ex 26 diagonal must be >= 0")
            if M[i][i] > 0:
                pos_diag = True
    require(pos_diag, "Ex 26 must have positive diagonal entry")

    Q_tot = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    for i, j in combinations(range(4), 2):
        P0 = submat(neg_M[0], [i, j], [i, j])
        P1 = submat(neg_M[1], [i, j], [i, j])
        d0 = det2(P0)
        d1 = det2(P1)
        b01 = det2(mat_add(P0, P1)) - d0 - d1
        require(d0 >= 0 and d1 >= 0, "Ex 26 cycle 2-minor must be >= 0")
        require(b01 >= 0 or b01 * b01 <= 4 * d0 * d1, "Ex 26 pairwise 2-minor failed")
        Q_tot[0][0] = Q_tot[0][0] + d0
        Q_tot[1][1] = Q_tot[1][1] + d1
        Q_tot[0][1] = Q_tot[0][1] + frac_div(b01, 2)
        Q_tot[1][0] = Q_tot[1][0] + frac_div(b01, 2)
    require(Q_tot[0][0] > 0 and Q_tot[0][1] >= 0 and Q_tot[1][1] >= 0, "Ex 26 Q_tot positive")
    print("CHECK 3 PASS: Theorem 1 certifies MR2024 Example 26 (n=4, s=2) without sign-symmetry.")


def exact_orthant_signs_2d(M_rows, s1, s2, closed):
    ts = [Fraction(0), Fraction(1)]
    for r0, r1 in M_rows:
        a = r0 * Fraction(s1)
        b = r1 * Fraction(s2)
        if a != b:
            t = frac_div(a, a - b)
            if t > 0 and t < 1:
                ts.append(t)
    ts = sorted(set(ts))
    signs = set()
    for idx in range(len(ts) - 1):
        tmid = frac_div(ts[idx] + ts[idx + 1], 2)
        z0 = (Fraction(1) - tmid) * Fraction(s1)
        z1 = tmid * Fraction(s2)
        signs.add(sign_vec([r0 * z0 + r1 * z1 for r0, r1 in M_rows]))
    for t in ts[1:-1]:
        z0 = (Fraction(1) - t) * Fraction(s1)
        z1 = t * Fraction(s2)
        signs.add(sign_vec([r0 * z0 + r1 * z1 for r0, r1 in M_rows]))
    if closed:
        signs.add(tuple(0 for _ in M_rows))
        signs.add(sign_vec([r0 * Fraction(s1) for r0, _ in M_rows]))
        signs.add(sign_vec([r1 * Fraction(s2) for _, r1 in M_rows]))
    return signs


def exact_prop14_2d(Y, Yt):
    I_Om = [
        [Fraction(-1), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(-1)],
        [Fraction(0), Fraction(1), Fraction(1)],
    ]
    M_rows = mat_T(mat_mul(Y, I_Om))
    Mt_rows = mat_T(mat_mul(Yt, I_Om))
    if det2([M_rows[0], M_rows[1]]) == 0 or det2([Mt_rows[0], Mt_rows[1]]) == 0:
        return False
    for z0, z1 in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
        sig_t = sign_vec([r0 * z0 + r1 * z1 for r0, r1 in Mt_rows])
        sig_y = sign_vec([r0 * z0 + r1 * z1 for r0, r1 in M_rows])
        if not any(x != 0 for x in sig_y):
            return False
        if not (sign_le(sig_t, sig_y) or sign_le(sig_y, sig_t)):
            return False
    for s1, s2 in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
        T_tilde = exact_orthant_signs_2d(Mt_rows, s1, s2, False)
        T_bar = [t for t in exact_orthant_signs_2d(M_rows, s1, s2, True) if any(x != 0 for x in t)]
        for sig in T_tilde:
            if not any(sign_le(sig, t) or sign_le(t, sig) for t in T_bar):
                return False
    return True


def check_4_thm23_prop14_equivalence_and_hierarchy():
    I_Om = [
        [Fraction(-1), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(-1)],
        [Fraction(0), Fraction(1), Fraction(1)],
    ]
    I_E = [
        [Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(-1)],
        [Fraction(0), Fraction(1)],
    ]
    tested = 0
    matched_true = 0
    coords = [-1, 0, 1, 2]
    Y_samples = [
        [[0, 1, 0], [0, 0, 1]],
        [[0, 1, 2], [0, 2, 1]],
        [[0, 1, -1], [0, 1, 2]],
        [[0, 2, 1], [0, 0, 1]],
    ]
    for Y_int in Y_samples:
        Y = [[Fraction(x) for x in row] for row in Y_int]
        detY = det2(mat_mul(Y, I_E))
        require(detY != 0, "Sample Y must have full rank")
        for a1, a2, b1, b2 in product(coords, repeat=4):
            Yt = [[Fraction(0), Fraction(a1), Fraction(b1)], [Fraction(0), Fraction(a2), Fraction(b2)]]
            detYt = det2(mat_mul(Yt, I_E))
            if detYt == 0:
                continue
            tested += 1
            p14 = exact_prop14_2d(Y, Yt)
            cond = (detY * detYt > 0)
            for i in range(2):
                sy = sign_vec(mat_mul([Y[i]], I_Om)[0])
                st = sign_vec(mat_mul([Yt[i]], I_Om)[0])
                if not (any(x != 0 for x in sy) and any(x != 0 for x in st) and (sign_le(st, sy) or sign_le(sy, st))):
                    cond = False
            require(p14 == cond, "Theorem 2.3 equivalence failed on integer grid")
            if p14:
                matched_true += 1
    require(tested == 760 and matched_true > 30, "Grid count mismatch")

    A_123 = cycle_laplacian(3, [0, 1, 2])
    A_132 = cycle_laplacian(3, [0, 2, 1])
    A_12 = cycle_laplacian(3, [0, 1])
    A_23 = cycle_laplacian(3, [1, 2])
    A_13 = cycle_laplacian(3, [0, 2])
    all_cycles = [A_123, A_132, A_12, A_23, A_13]

    # Witness Level 1 \ Level 2
    Y_w1 = [[Fraction(0), Fraction(1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)]]
    Yt_w1 = [[Fraction(0), Fraction(0), Fraction(1)], [Fraction(0), Fraction(1), Fraction(0)]]
    require(det2(mat_mul(Y_w1, I_E)) * det2(mat_mul(Yt_w1, I_E)) == -1, "W1 orientation mismatch")

    # Witness Level 2 \ Level 3 (also Theorem 4.2 at eps = 1)
    Y_w2 = [[Fraction(0), Fraction(1), Fraction(2)], [Fraction(0), Fraction(2), Fraction(1)]]
    Yt_w2 = [[Fraction(1), Fraction(2), Fraction(2)], [Fraction(3), Fraction(6), Fraction(1)]]
    M_w2 = mat_neg(mat_mul(mat_mul(Y_w2, A_123), mat_T(Yt_w2)))
    require(M_w2 == [[Fraction(1), Fraction(-7)], [Fraction(2), Fraction(1)]] and det2(M_w2) == 15, "W2 M_123 mismatch")
    M_w2_13 = mat_neg(mat_mul(mat_mul(Y_w2, A_13), mat_T(Yt_w2)))
    require(M_w2_13[1][1] == -2, "W2 must fail comonotonicity on 1<->3")
    require(not exact_prop14_2d(Y_w2, Yt_w2), "W2 must fail Prop 14")

    # Witness Level 3 \ Level 4: Example 18 at (alpha, beta) = (1, 1/2)
    Y_w3 = [[Fraction(0), Fraction(1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)]]
    Yt_w3 = [[Fraction(1), Fraction(1), Fraction(0)], [Fraction(0), Fraction(1, 2), Fraction(1)]]
    require(det2(mat_mul(Y_w3, I_E)) * det2(mat_mul(Yt_w3, I_E)) == Fraction(1, 2), "W3 orientation mismatch")
    for A_c in all_cycles:
        Mc = mat_neg(mat_mul(mat_mul(Y_w3, A_c), mat_T(Yt_w3)))
        require(Mc[0][0] >= 0 and Mc[1][1] >= 0, "W3 all cycles must have nonneg diag")
    M_w3_123 = mat_neg(mat_mul(mat_mul(Y_w3, A_123), mat_T(Yt_w3)))
    require(M_w3_123 == [[Fraction(0), Fraction(1, 2)], [Fraction(-1), Fraction(1, 2)]], "W3 M_123 mismatch")
    require(not exact_prop14_2d(Y_w3, Yt_w3), "W3 must fail Prop 14")

    print(
        f"CHECK 4 PASS: Theorem 2.3 equivalence verified on {tested} integer triangles "
        f"({matched_true} True, {tested - matched_true} False, 0 discrepancies) + 4-level hierarchy."
    )


def poly_mul_dict(p, q):
    out = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            key = tuple(a + b for a, b in zip(m1, m2))
            val = out.get(key, Fraction(0)) + c1 * c2
            if val == 0:
                out.pop(key, None)
            else:
                out[key] = val
    return out


def poly_add_dict(p, q, sign=1):
    out = dict(p)
    for m, c in q.items():
        val = out.get(m, Fraction(0)) + sign * c
        if val == 0:
            out.pop(m, None)
        else:
            out[m] = val
    return out


def check_5_thm31_rank3_cascade():
    # Exact symbolic verification of the 9-variable polynomial identity in Theorem 3.1:
    # M_1 M_{23} + M_2 M_{13} + M_3 M_{12} - M_{123}
    #   = 2 a_11 a_22 a_33 - a_12 a_23 a_31 - a_13 a_32 a_21
    # Represent a_ij as monomials in 9 indeterminates (i*3 + j).
    def var(i, j):
        e = [0] * 9
        e[3 * i + j] = 1
        return {tuple(e): Fraction(1)}

    a = [[var(i, j) for j in range(3)] for i in range(3)]
    m12 = poly_add_dict(poly_mul_dict(a[0][0], a[1][1]), poly_mul_dict(a[0][1], a[1][0]), -1)
    m13 = poly_add_dict(poly_mul_dict(a[0][0], a[2][2]), poly_mul_dict(a[0][2], a[2][0]), -1)
    m23 = poly_add_dict(poly_mul_dict(a[1][1], a[2][2]), poly_mul_dict(a[1][2], a[2][1]), -1)
    det_t1 = poly_mul_dict(a[0][0], m23)
    det_t2 = poly_mul_dict(a[0][1], poly_add_dict(poly_mul_dict(a[1][0], a[2][2]), poly_mul_dict(a[1][2], a[2][0]), -1))
    det_t3 = poly_mul_dict(a[0][2], poly_add_dict(poly_mul_dict(a[1][0], a[2][1]), poly_mul_dict(a[1][1], a[2][0]), -1))
    m123 = poly_add_dict(poly_add_dict(det_t1, det_t2, -1), det_t3, 1)

    lhs = poly_add_dict(
        poly_add_dict(
            poly_add_dict(poly_mul_dict(a[0][0], m23), poly_mul_dict(a[1][1], m13), 1),
            poly_mul_dict(a[2][2], m12),
            1,
        ),
        m123,
        -1,
    )
    diag3 = poly_mul_dict(poly_mul_dict(a[0][0], a[1][1]), a[2][2])
    cyc1 = poly_mul_dict(poly_mul_dict(a[0][1], a[1][2]), a[2][0])
    cyc2 = poly_mul_dict(poly_mul_dict(a[0][2], a[2][1]), a[1][0])
    rhs = poly_add_dict(poly_add_dict(poly_add_dict(diag3, diag3, 1), cyc1, -1), cyc2, -1)
    require(lhs == rhs, "Symbolic 9-variable identity in Theorem 3.1 failed")

    # Verify Example 3.1 (n=4, s=3 conserved-species predator-prey cascade)
    for l1, l2, l3 in [(1, 1, 1), (1, 7, 3), (5, 2, 11), (13, 17, 19)]:
        L1, L2, L3 = Fraction(l1), Fraction(l2), Fraction(l3)
        A = [
            [L1, L1, Fraction(0), Fraction(0)],
            [-L2, L2, L2, Fraction(0)],
            [Fraction(0), -L3, L3, -L3],
            [Fraction(0), L3, -L3, L3],
        ]
        require(A[0][1] * A[1][0] < 0 and A[1][2] * A[2][1] < 0, "Ex 3.1 must fail sign-symmetry")
        for i in range(4):
            require(A[i][i] > 0, "Ex 3.1 1-minor > 0")
        for i, j in combinations(range(4), 2):
            require(det2(submat(A, [i, j], [i, j])) >= 0, "Ex 3.1 2-minor >= 0")
        d123 = det3(submat(A, [0, 1, 2], [0, 1, 2]))
        d124 = det3(submat(A, [0, 1, 3], [0, 1, 3]))
        d134 = det3(submat(A, [0, 2, 3], [0, 2, 3]))
        d234 = det3(submat(A, [1, 2, 3], [1, 2, 3]))
        require(d123 == 3 * L1 * L2 * L3 and d124 == 2 * L1 * L2 * L3 and d134 == 0 and d234 == 0, "Ex 3.1 3-minors mismatch")
        for i, j, k in combinations(range(4), 3):
            cyc_prod = A[i][j] * A[j][k] * A[k][i] + A[i][k] * A[k][j] * A[j][i]
            expected_cyc = -L2 * L3 * L3 if (i, j, k) == (1, 2, 3) else Fraction(0)
            require(cyc_prod == expected_cyc and cyc_prod <= 0, "Ex 3.1 3-cycle sum mismatch")
            gamma_ijk = cyc_prod - 2 * A[i][i] * A[j][j] * A[k][k]
            require(gamma_ijk < 0, "Ex 3.1 Gamma_ijk must be strictly negative")
    print("CHECK 5 PASS: Theorem 3.1 symbolic 9-variable identity and R^4 rank-3 cascade verified.")


class Qz:
    """Exact arithmetic in Q(zeta), zeta = (1 + i*sqrt(3))/2, zeta^2 = zeta - 1."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        return Qz(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Qz(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return Qz(-self.a, -self.b)

    def __mul__(self, o):
        return Qz(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a + self.b * o.b)

    def conj(self):
        return Qz(self.a + self.b, -self.b)

    def norm2(self):
        return self.a * self.a + self.a * self.b + self.b * self.b

    def inv(self):
        n2 = self.norm2()
        c = self.conj()
        return Qz(frac_div(c.a, n2), frac_div(c.b, n2))

    def re(self):
        return self.a + self.b * Fraction(1, 2)


def solve3_qz(M, rhs):
    ZERO = Qz(0, 0)
    A = [[M[i][j] for j in range(3)] + [rhs[i]] for i in range(3)]
    for col in range(3):
        piv = None
        for r in range(col, 3):
            if A[r][col].norm2() != 0:
                piv = r
                break
        require(piv is not None, "Singular 3x3 system over Q(zeta)")
        A[col], A[piv] = A[piv], A[col]
        invp = A[col][col].inv()
        for j in range(col, 4):
            A[col][j] = A[col][j] * invp
        for r in range(3):
            if r != col and A[r][col].norm2() != 0:
                f = A[r][col]
                for j in range(col, 4):
                    A[r][j] = A[r][j] - f * A[col][j]
    x = [A[i][3] for i in range(3)]
    for i in range(3):
        val = sum((M[i][j] * x[j] for j in range(3)), ZERO)
        require((val - rhs[i]).norm2() == 0, "Linear solve verification failed")
    return x


def check_6_thm32_rank3_prop14_hopf():
    # Verify Theorem 3.2: 3-component delta=delta_tilde=0 polynomial GMAS
    # Check P-matrix principal minors, direct characteristic polynomial det(mu I + M(gamma)),
    # transversality d/dgamma Re(mu_pm) = +1/2, order-2 sign-symmetry failure, and sample
    # checks across all 26 nonzero open orthants for multiple gamma values.
    for g in [Fraction(1), Fraction(2), Fraction(7, 2), Fraction(4)]:
        M = [
            [Fraction(1), -g, Fraction(0)],
            [Fraction(0), Fraction(1), -g],
            [g, Fraction(0), Fraction(1)],
        ]
        for i in range(3):
            require(M[i][i] == 1, "M(gamma) 1-minor mismatch")
        for i, j in combinations(range(3), 2):
            require(det2(submat(M, [i, j], [i, j])) == 1, "M(gamma) 2-minor mismatch")
        require(det3(M) == 1 + g * g * g, "M(gamma) 3-minor mismatch")

        # Direct characteristic polynomial det(mu I + M(g)) = (mu + 1 + g)(mu^2 + (2 - g) mu + 1 - g + g^2)
        # Matching at 4 distinct mu values proves exact degree-3 polynomial identity!
        for mu in [Fraction(-5), Fraction(0), Fraction(1), Fraction(3)]:
            char_mat = [[(mu if i == j else Fraction(0)) + M[i][j] for j in range(3)] for i in range(3)]
            lhs = det3(char_mat)
            rhs = (mu + 1 + g) * (mu * mu + (2 - g) * mu + 1 - g + g * g)
            require(lhs == rhs, "Direct det(mu I + M(gamma)) factorization failed")
        # From quadratic mu^2 + (2 - g) mu + (1 - g + g^2), Re(mu_pm) = (g - 2)/2, so d/dg Re = 1/2.
        # At g = 4: quadratic is mu^2 - 2 mu + 13 = (mu - 1)^2 + 12, roots 1 +/- 2i sqrt(3).
        if g == 4:
            require(2 - g == -2 and 1 - g + g * g == 13, "gamma=4 roots mismatch")

        m12_23 = det2(submat(M, [0, 1], [1, 2]))
        m23_12 = det2(submat(M, [1, 2], [0, 1]))
        require(m12_23 == g * g and m23_12 == -g and m12_23 * m23_12 < 0, "Order-2 sign-symmetry failure check")

        for sig in product([-1, 0, 1], repeat=3):
            if sig == (0, 0, 0):
                continue
            z = [Fraction(s) for s in sig]
            Mz = [sum(M[i][j] * z[j] for j in range(3)) for i in range(3)]
            require(any(z[i] * Mz[i] > 0 for i in range(3)), "Fiedler-Ptak orthant sample failed")

    # Exact Q(zeta) verification of Kuznetsov's 3D first Lyapunov coefficient at gamma = 2
    ZERO = Qz(0, 0)
    ONE = Qz(1, 0)
    Z = Qz(0, 1)
    ISQRT3 = Qz(-1, 2)
    require((ISQRT3 * ISQRT3 - Qz(-3, 0)).norm2() == 0, "(i*sqrt(3))^2 must be -3")

    A_exp = [[0, 2, 0], [0, 0, 2], [0, 0, 0]]
    B_exp = [[1, 0, 0], [0, 1, 0], [2, 0, 1]]
    J_int = [[-1, 2, 0], [0, -1, 2], [-2, 0, -1]]
    J_qz = [[Qz(J_int[i][j]) for j in range(3)] for i in range(3)]

    def mv_int(mat, v):
        return [sum((Qz(mat[i][j]) * v[j] for j in range(3)), ZERO) for i in range(3)]

    def B_form(x, y):
        ax = mv_int(A_exp, x)
        ay = mv_int(A_exp, y)
        bx = mv_int(B_exp, x)
        by = mv_int(B_exp, y)
        return [ax[i] * ay[i] - bx[i] * by[i] for i in range(3)]

    def C_form(x, y, w):
        ax = mv_int(A_exp, x)
        ay = mv_int(A_exp, y)
        aw = mv_int(A_exp, w)
        bx = mv_int(B_exp, x)
        by = mv_int(B_exp, y)
        bw = mv_int(B_exp, w)
        return [ax[i] * ay[i] * aw[i] - bx[i] * by[i] * bw[i] for i in range(3)]

    def vdot(p, v):
        return sum((p[i].conj() * v[i] for i in range(3)), ZERO)

    q = [ONE, Z, Z * Z]
    qb = [x.conj() for x in q]
    p = [Qz(Fraction(1, 3), 0), Qz(0, Fraction(1, 3)), -Z.conj() * Qz(Fraction(1, 3), 0)]

    Jq = mv_int(J_int, q)
    for i in range(3):
        require((Jq[i] - ISQRT3 * q[i]).norm2() == 0, "Right eigenvector J q = i sqrt(3) q failed")
    Jtpb = mv_int([[J_int[j][i] for j in range(3)] for i in range(3)], [x.conj() for x in p])
    for i in range(3):
        require((Jtpb[i] - ISQRT3 * p[i].conj()).norm2() == 0, "Left eigenvector J^T p_bar = i sqrt(3) p_bar failed")
    require((vdot(p, q) - ONE).norm2() == 0, "Normalization <p, q> = 1 failed")

    M2w = [[(Qz(2, 0) * ISQRT3 if i == j else ZERO) - J_qz[i][j] for j in range(3)] for i in range(3)]
    t1 = vdot(p, C_form(q, q, qb))
    v_J = solve3_qz(J_qz, B_form(q, qb))
    t2 = Qz(-2, 0) * vdot(p, B_form(q, v_J))
    v_2w = solve3_qz(M2w, B_form(q, q))
    t3 = vdot(p, B_form(qb, v_2w))
    tot = t1 + t2 + t3
    re_tot = tot.re()
    l1_coeff_sqrt3 = re_tot * Fraction(1, 6)
    require(re_tot == Fraction(-6, 7), "Re(tot) must be -6/7")
    require(l1_coeff_sqrt3 == Fraction(-1, 7), "l1 must be -sqrt(3)/7")
    print("CHECK 6 PASS: Theorem 3.2 P-matrix, direct det(mu I+M), transversality +1/2, and Q(zeta) l1 = (-1/7)*sqrt(3) verified.")


def check_7_thm42_planar_subcritical_hopf():
    Y = [
        [Fraction(0), Fraction(1), Fraction(2)],
        [Fraction(0), Fraction(2), Fraction(1)],
    ]
    A_123 = cycle_laplacian(3, [0, 1, 2])
    I_E = [
        [Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(-1)],
        [Fraction(0), Fraction(1)],
    ]
    require(det2(mat_mul(Y, I_E)) == -3, "Y I_E det must be -3")

    for eps in [Fraction(0), Fraction(1, 100), Fraction(1, 10), Fraction(1, 2), Fraction(1), Fraction(3, 2)]:
        Yt_e = [
            [Fraction(1), Fraction(3) - eps, Fraction(2)],
            [Fraction(3), Fraction(5) + eps, Fraction(1)],
        ]
        for row in Yt_e:
            for val in row:
                require(val > 0, "Yt(eps) entries must be strictly positive")
        require(det2(mat_mul(Yt_e, I_E)) == -6 + eps, "Yt(eps) I_E det mismatch")
        neg_M = mat_neg(mat_mul(mat_mul(Y, A_123), mat_T(Yt_e)))
        expected = [[eps, Fraction(-6) - eps], [Fraction(3) - eps, eps]]
        require(neg_M == expected, "-M_123(eps) mismatch")
        d = det2(neg_M)
        tr_J = -(neg_M[0][0] + neg_M[1][1])
        require(d == Fraction(18) - 3 * eps and d > 0, "det(-M_123(eps)) mismatch")
        # Trace of J(eps) is -2*eps, so Re(lambda_pm(eps)) = -eps and d/deps Re = -1
        require(tr_J == -2 * eps, "Trace of J(eps) must equal -2*eps")
        require(not exact_prop14_2d(Y, Yt_e), "Theorem 4.2 network must fail Prop 14")

    # Exact Q(sqrt(2)) first Lyapunov coefficient at eps = 0 for both shifts (0,0) and (1,3)
    for p, q in [(0, 0), (1, 3)]:
        coeffs = [(Fraction(1), Fraction(2)), (Fraction(1), Fraction(-1)), (Fraction(-2), Fraction(-1))]
        exps = [
            (Fraction(p), Fraction(q)),
            (Fraction(p + 2), Fraction(q + 2)),
            (Fraction(p + 1), Fraction(q - 2)),
        ]
        df = {}
        dg = {}
        for m in range(4):
            for n in range(4 - m):
                df[(m, n)] = sum(
                    coeffs[j][0] * ((exps[j][0] - Fraction(1)) ** m) * (exps[j][1] ** n)
                    for j in range(3)
                )
                dg[(m, n)] = sum(
                    coeffs[j][1] * (exps[j][0] ** m) * ((exps[j][1] - Fraction(1)) ** n)
                    for j in range(3)
                )
        require(
            df[(1, 0)] == 0 and df[(0, 1)] == 6 and dg[(1, 0)] == -3 and dg[(0, 1)] == 0,
            "Linearization J(0) mismatch",
        )
        sum1 = df[(3, 0)] + df[(1, 2)] * Fraction(1, 2) + dg[(2, 1)] + dg[(0, 3)] * Fraction(1, 2)
        t_Fxy = -df[(1, 1)] * Fraction(1, 2) * (df[(2, 0)] + df[(0, 2)] * Fraction(1, 2))
        t_Gxy = dg[(1, 1)] * (-dg[(2, 0)] - dg[(0, 2)] * Fraction(1, 2))
        t_FG_xx = -df[(2, 0)] * dg[(2, 0)]
        t_FG_yy = -(df[(0, 2)] * Fraction(1, 2)) * (dg[(0, 2)] * Fraction(1, 2))
        sum2_coeff_s = t_Fxy - t_Gxy - t_FG_xx + t_FG_yy
        l1_coeff_sqrt2 = sum1 * Fraction(1, 96) + sum2_coeff_s * Fraction(1, 288)
        if (p, q) == (1, 3):
            require(sum1 == -26 and sum2_coeff_s == 90, "Shifted (1,3) Hopf intermediates mismatch")
        require(l1_coeff_sqrt2 == Fraction(1, 24), "Exact l1(0) must equal (+1/24)*sqrt(2)")
        # Canonical Hopf amplitude coefficient a = omega * l1(0) = (3*sqrt(2))*(sqrt(2)/24) = 1/4
        omega_l1 = Fraction(3) * Fraction(2) * l1_coeff_sqrt2
        require(omega_l1 == Fraction(1, 4), "Canonical normal-form cubic coefficient omega*l1(0) must equal 1/4")
    print("CHECK 7 PASS: Theorem 4.2 universal P-matrix, transversality -1, l1(0) = (+1/24)*sqrt(2), and omega*l1(0) = 1/4 verified.")


def main():
    check_1_lemma02_and_thm22()
    check_2_prop14_delta1_separator()
    check_3_thm1_example26_mr2024()
    check_4_thm23_prop14_equivalence_and_hierarchy()
    check_5_thm31_rank3_cascade()
    check_6_thm32_rank3_prop14_hopf()
    check_7_thm42_planar_subcritical_hopf()
    print("ALL 7 EXACT VERIFICATION SUITES PASSED WITH ZERO ERRORS.")


if __name__ == "__main__":
    main()
