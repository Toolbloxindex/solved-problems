"""Exact integer/rational verification of all finite claims in PROOF.md.

Zero floats, zero ast.Div (/), zero assert statements, pure Python stdlib only.
"""

from fractions import Fraction
from itertools import product
import math


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k_len = len(B)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for k in range(k_len):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(m):
                    oi[j] += aik * Bk[j]
    return out


def mat_add(A, B, scale_a=1, scale_b=1):
    n = len(A)
    m = len(A[0])
    return [[scale_a * A[i][j] + scale_b * B[i][j] for j in range(m)] for i in range(n)]


def mat_eye(n, val=1):
    return [[val if i == j else 0 for j in range(n)] for i in range(n)]


def mat_is_zero(A):
    for row in A:
        for x in row:
            if x != 0:
                return False
    return True


def krawtchouk(n, d, j):
    tot = 0
    lo = max(0, d - (n - j))
    hi = min(d, j)
    for r in range(lo, hi + 1):
        term = math.comb(j, r) * math.comb(n - j, d - r)
        if r % 2 == 1:
            tot -= term
        else:
            tot += term
    return tot


def verify_even_half_cube_direct(n, d):
    verts = []
    for bits in product((-1, 1), repeat=n):
        prod_val = 1
        for b in bits:
            prod_val *= b
        if prod_val == 1:
            verts.append(bits)
    N = len(verts)
    check(N == (1 << (n - 1)), f"V_{n}^+ size mismatch")

    # Build A_d (distance-d adjacency) and scaled fitting matrix M = 2d * F
    A_d = [[0] * N for _ in range(N)]
    M = [[0] * N for _ in range(N)]
    deg_target = math.comb(n, d)
    for i in range(N):
        xi = verts[i]
        deg = 0
        for j in range(N):
            xj = verts[j]
            dot = sum(xi[t] * xj[t] for t in range(n))
            dist = (n - dot) // 2
            if dist == d:
                A_d[i][j] = 1
                deg += 1
            M[i][j] = dot - (n - 2 * d)
        check(deg == deg_target, f"H_{n},{d} degree mismatch")
        check(M[i][i] == 2 * d, f"F diag mismatch on H_{n},{d}")
    # Check F fits H_{n,d} (zero on non-edges, i.e., where A_d == 1)
    for i in range(N):
        for j in range(N):
            if A_d[i][j] == 1:
                check(M[i][j] == 0, f"F non-edge nonzero on H_{n},{d}")

    # Check exact eigenvalues of M = 2d*F on chi_empty and chi_{t}
    ones = [1] * N
    for i in range(N):
        val = sum(M[i][j] * ones[j] for j in range(N))
        check(val == -(n - 2 * d) * N, f"F eig on chi_empty failed for ({n},{d})")
    for t in range(n):
        chi = [verts[j][t] for j in range(N)]
        check(sum(chi) == 0, f"chi_{t} not orthogonal to 1 on V_{n}^+")
        for i in range(N):
            val = sum(M[i][j] * chi[j] for j in range(N))
            check(val == N * chi[i], f"F eig on chi_{t} failed for ({n},{d})")
    # Check rank via Tr(M) and Tr(M^2)
    tr_M = sum(M[i][i] for i in range(N))
    tr_M2 = sum(M[i][j] * M[j][i] for i in range(N) for j in range(N))
    check(tr_M == 2 * d * N, "Tr(2d F) mismatch")
    exp_tr_M2 = (n - 2 * d) * (n - 2 * d) * N * N + n * N * N
    check(tr_M2 == exp_tr_M2, "Tr((2d F)^2) mismatch: extra nonzero eigenvalues exist")

    # Check A_d trace identity
    tr_Ad2 = sum(A_d[i][j] * A_d[j][i] for i in range(N) for j in range(N))
    check(tr_Ad2 == N * deg_target, "Tr(A_d^2) mismatch")
    print(f"  [OK] Direct matrix verification on H_{{{n},{d}}} (N={N}, deg_bar={deg_target})")


def verify_karamata_and_polynomial():
    A = sorted([Fraction(k, 10) for k in range(1, 11)] * 2, reverse=True)
    B = sorted(
        [Fraction(0, 1), Fraction(1, 2), Fraction(1, 1)]
        + [Fraction(b, 8) for b in range(1, 9)]
        + [Fraction(c, 9) for c in range(1, 10)],
        reverse=True,
    )
    check(len(A) == 20 and len(B) == 20, "Karamata lengths != 20")
    check(sum(A) == Fraction(11, 1) and sum(B) == Fraction(11, 1), "Karamata sums != 11")
    sA = Fraction(0, 1)
    sB = Fraction(0, 1)
    min_strict_gap = None
    for idx in range(20):
        k = idx + 1
        sA += A[idx]
        sB += B[idx]
        diff = sB - sA
        if k in (1, 2, 20):
            check(diff == Fraction(0, 1), f"Prefix k={k} not zero")
        else:
            check(diff > Fraction(0, 1), f"Prefix k={k} not strictly positive")
            if min_strict_gap is None or diff < min_strict_gap:
                min_strict_gap = diff
    check(min_strict_gap == Fraction(4, 45), f"Unexpected min gap {min_strict_gap}")

    # Independent polynomial positivity check for b_{m+1}/b_m - L > 0 (all m >= 1)
    def pmul(p, q):
        res = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                res[i + j] += a * b
        return res

    num = [(1 << 6) * (9 ** 9)]
    for _ in range(2):
        for k in range(1, 11):
            num = pmul(num, [k, 10])
    den = [5 ** 20]
    den = pmul(den, [0, 1])
    den = pmul(den, [1, 2])
    den = pmul(den, [2, 2])
    for b in range(1, 9):
        den = pmul(den, [b, 8])
    for c in range(1, 10):
        den = pmul(den, [c, 9])
    check(len(num) == 21 and len(den) == 21, "Polynomial degree mismatch")
    diff = [num[i] - den[i] for i in range(21)]
    check(diff[20] == 0 and diff[19] == 0, "Top two coeffs should cancel")
    for i in range(19):
        check(diff[i] > 0, f"Poly coeff m^{i} not strictly positive")

    L = Fraction(5 ** 20, (1 << 16) * (9 ** 9))
    check(L > Fraction(15, 4), "L > 15/4 failed")
    # Verify alpha = (log2 L)/20 > 0.09546 (i.e. L^100000 > 2^190920 => L^2500 > 2^4773)
    check((5 ** 20) ** 2500 > ((1 << 16) * (9 ** 9)) ** 2500 * (1 << 4773), "alpha > 0.09546 failed")
    print(f"  [OK] Karamata majorization B > A (min strict gap = {min_strict_gap}), poly positivity (19/19 coeffs > 0), L = {L.numerator}/{L.denominator} > 15/4, alpha > 0.09546")
    return L


def verify_hamming_family(L):
    # 1. Exact integer witness H_{16, 6}
    k16 = [krawtchouk(16, 6, j) for j in range(9)]
    lam_min_16 = min(k16)
    check(lam_min_16 == -286, f"K_6(j;16) min expected -286, got {lam_min_16}")
    check(math.comb(16, 6) == 8008, "C(16,6) != 8008")
    check(8008 % 286 == 0 and 1 + (8008 // 286) == 29, "theta(H_{16,6}) != 29")
    # O_1(H_{16,6}) <= (16 + sqrt(4))^2 / 12 = 18^2 / 12 = 27
    check(18 * 18 == 27 * 12 and 27 < 29, "O_1(H_{16,6}) <= 27 < 29 failed")
    print("  [OK] H_{16,6} (N=32768): theta = 29 > 27 >= O_1(H_{16,6})")

    # 2. Family G_m = H_{10m, 2m} for m = 1..12
    b1 = Fraction(225, 512)
    for m in range(1, 13):
        n = 10 * m
        d = 2 * m
        vals = [krawtchouk(n, d, j) for j in range(5 * m + 1)]
        # Verify Gershgorin bound: K_{2m}(j; 10m) > 0 for all 0 <= j < m
        for j in range(m):
            check(vals[j] > 0, f"Gershgorin bound violated at m={m}, j={j}")
        # Verify exact trace identity on V_{10m}^+
        lhs = sum(math.comb(n, j) * vals[j] * vals[j] for j in range(5 * m))
        mid = math.comb(n, 5 * m) * vals[5 * m] * vals[5 * m]
        check(2 * lhs + mid == (1 << n) * math.comb(n, d), f"Trace identity failed at m={m}")

        lam_max = vals[0]
        lam_min = min(vals)
        check(lam_min < 0, f"lam_min >= 0 at m={m}")
        theta_ex = Fraction(1, 1) + Fraction(lam_max, -lam_min)

        bm = Fraction(m * math.comb(n, d) * math.comb(n, m), 1 << n)
        if m == 1:
            check(bm == b1, "b_1 != 225/512")
        # Verify Karamata lower bound bm >= b1 * L^{m-1}
        km_lb = b1 * (L ** (m - 1))
        check(bm >= km_lb, f"b_{m} < b_1 L^(m-1)")
        # Verify (theta - 1)^2 >= bm / m
        check((theta_ex - Fraction(1, 1)) ** 2 >= bm * Fraction(1, m), f"Trace LB failed at m={m}")

        # Verify strict separation O_1(G_m) < theta(G_m) for m >= 3:
        # O_1 <= (10m + sqrt(6m))^2 / (4m) < theta  <=>  20m sqrt(6m) < 4m theta - 100m^2 - 6m
        if m >= 3:
            rhs = Fraction(4 * m, 1) * theta_ex - Fraction(100 * m * m + 6 * m, 1)
            check(rhs > Fraction(0, 1) and rhs * rhs > Fraction(400 * m * m * 6 * m, 1), f"O_1 < theta failed at m={m}")

        # Verify O_2(G_4) < theta(G_4) at m = 4 (p = 2, n = 40, d = 8):
        # O_2 <= (40 + 24^{2/3})^3 / 16^2. Use rational r = 42/5 with r^3 = 74088/125 > 576 = 24^2.
        if m == 4:
            r2 = Fraction(42, 5)
            check(r2 ** 3 > Fraction(24 * 24, 1), "r2 cube check failed")
            o2_ub = (Fraction(40, 1) + r2) ** 3 * Fraction(1, 256)
            check(o2_ub < theta_ex, "O_2(G_4) < theta(G_4) failed")
            print(f"  [OK] G_4 = H_{{40,8}}: O_2 <= {o2_ub.numerator}//{o2_ub.denominator} < theta = {theta_ex.numerator}//{theta_ex.denominator}")

        # Verify O_3(G_5) < theta(G_5) at m = 5 (p = 3, n = 50, d = 10):
        # O_3 <= (50 + 30^{3/4})^4 / 20^3. Use rational r = 129/10 with r^4 = 276922881/10000 > 27000 = 30^3.
        if m == 5:
            r3 = Fraction(129, 10)
            check(r3 ** 4 > Fraction(30 ** 3, 1), "r3 fourth-power check failed")
            o3_ub = (Fraction(50, 1) + r3) ** 4 * Fraction(1, 8000)
            check(o3_ub < theta_ex, "O_3(G_5) < theta(G_5) failed")
            print(f"  [OK] G_5 = H_{{50,10}}: O_3 <= {o3_ub.numerator}//{o3_ub.denominator} < theta = {theta_ex.numerator}//{theta_ex.denominator}")

    print("  [OK] Family G_m = H_{10m, 2m} (m=1..12): exact Krawtchouk spectra, trace identities, Karamata bounds, and O_1 < theta (m>=3) verified")


def verify_qminus53_and_g109():
    # Build Q^-(5, 3) explicitly over F_3: Q(x) = x0*x1 + x2*x3 + x4^2 + x5^2 = 0
    pts = []
    for v in product((0, 1, 2), repeat=6):
        first = 0
        for x in v:
            if x != 0:
                first = x
                break
        if first != 1:
            continue
        if (v[0] * v[1] + v[2] * v[3] + v[4] * v[4] + v[5] * v[5]) % 3 == 0:
            pts.append(v)
    n = len(pts)
    check(n == 112, f"Q^-(5,3) size {n} != 112")

    A = [[0] * n for _ in range(n)]
    for i in range(n):
        u = pts[i]
        for j in range(i + 1, n):
            v = pts[j]
            b = (u[0] * v[1] + u[1] * v[0] + u[2] * v[3] + u[3] * v[2] + 2 * u[4] * v[4] + 2 * u[5] * v[5]) % 3
            if b == 0:
                A[i][j] = 1
                A[j][i] = 1

    # Verify SRG(112, 30, 2, 10) via exact matrix equation A^2 = 30 I + 2 A + 10(J - I - A) = 20 I - 8 A + 10 J
    A2 = mat_mul(A, A)
    for i in range(n):
        check(sum(A[i]) == 30, "Q^-(5,3) not 30-regular")
        for j in range(n):
            exp = 30 if i == j else (2 if A[i][j] == 1 else 10)
            check(A2[i][j] == exp, f"SRG(112,30,2,10) failed at ({i},{j})")

    # Verify W = 3*I + A_bar has minimal polynomial W*(W - 12*I)*(W - 84*I) = 0 (proving W >= 0!)
    W = [[3 if i == j else (0 if A[i][j] == 1 else 1) for j in range(n)] for i in range(n)]
    W_m12 = mat_add(W, mat_eye(n), 1, -12)
    W_m84 = mat_add(W, mat_eye(n), 1, -84)
    poly_W = mat_mul(W, mat_mul(W_m12, W_m84))
    check(mat_is_zero(poly_W), "W*(W-12I)*(W-84I) != 0")

    # Find an explicit triangle T = {t0, t1, t2} in Q^-(5, 3)
    nbrs0 = [j for j in range(n) if A[0][j] == 1]
    tri = None
    for idx_a in range(len(nbrs0)):
        u = nbrs0[idx_a]
        for idx_b in range(idx_a + 1, len(nbrs0)):
            v = nbrs0[idx_b]
            if A[u][v] == 1:
                tri = (0, u, v)
                break
        if tri is not None:
            break
    check(tri is not None, "No triangle found in Q^-(5,3)")
    t0, t1, t2 = tri
    check(A[t0][t1] == 1 and A[t0][t2] == 1 and A[t1][t2] == 1, "Triangle invalid")

    keep = [i for i in range(n) if i not in tri]
    check(len(keep) == 109, "G_109 vertex count != 109")
    # Compute exact sum of entries of W_{109} = 3 * (I + (1/3) A_bar)_{109}
    sum_W109 = sum(W[i][j] for i in keep for j in keep)
    check(sum_W109 == 3 * 2971, f"sum(W_109) = {sum_W109} != 8913")

    # Verify exact integer inequality (95 + 3*sqrt(21))/4 < 2971/109
    # <=> 327 * sqrt(21) < 4*2971 - 109*95 = 1529
    lhs_sq = (3 * 109) * (3 * 109) * 21
    rhs_lin = 4 * 2971 - 109 * 95
    check(rhs_lin == 1529 and lhs_sq == 2245509 and rhs_lin * rhs_lin == 2337841, "Arithmetic check mismatch")
    check(lhs_sq < rhs_lin * rhs_lin, "G_109 separation inequality failed")
    print(f"  [OK] Q^-(5,3) (SRG(112,30,2,10)) & G_109 = Q^-(5,3) - {tri}: W>=0 verified, theta(G_109) >= 2971/109 > (95+3*sqrt(21))/4 >= O(G_109) (2245509 < 2337841)")


def verify_schlafli_p_third():
    # Build Q^-(5, 2) = Schlafli complement SRG(27, 10, 1, 5)
    pts = []
    for v in product((0, 1), repeat=6):
        if not any(v):
            continue
        if (v[0] * v[1] + v[2] * v[3] + v[4] * v[4] + v[4] * v[5] + v[5] * v[5]) % 2 == 0:
            pts.append(v)
    n = len(pts)
    check(n == 27, f"Q^-(5,2) size {n} != 27")
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        u = pts[i]
        for j in range(i + 1, n):
            v = pts[j]
            b = (u[0] * v[1] + u[1] * v[0] + u[2] * v[3] + u[3] * v[2] + u[4] * v[5] + u[5] * v[4]) % 2
            if b == 0:
                A[i][j] = 1
                A[j][i] = 1
    A2 = mat_mul(A, A)
    for i in range(n):
        check(sum(A[i]) == 10, "Q^-(5,2) not 10-regular")
        for j in range(n):
            exp = 10 if i == j else (1 if A[i][j] == 1 else 5)
            check(A2[i][j] == exp, f"SRG(27,10,1,5) failed at ({i},{j})")

    # Verify F = I - A has minimal polynomial F*(F + 9I)*(F - 6I) = 0 and mults (1 for -9, 6 for 6, 20 for 0)
    F = mat_add(mat_eye(n), A, 1, -1)
    poly_F = mat_mul(F, mat_mul(mat_add(F, mat_eye(n), 1, 9), mat_add(F, mat_eye(n), 1, -6)))
    check(mat_is_zero(poly_F), "F*(F+9I)*(F-6I) != 0 on Q^-(5,2)")
    F2 = mat_mul(F, F)
    tr1 = sum(F[i][i] for i in range(n))
    tr2 = sum(F2[i][i] for i in range(n))
    check(tr1 == 27 and tr2 == 297, "Traces of F on Q^-(5,2) mismatch")
    # Check unique multiplicities: -9*m_neg + 6*m_pos = 27 and 81*m_neg + 36*m_pos = 297 => m_neg = 1, m_pos = 6
    check(-9 * 1 + 6 * 6 == 27 and 81 * 1 + 36 * 6 == 297, "Multiplicity check failed")

    # Verify (sqrt(3) + 6 * 6^{1/4})^4 < 27^3 = 19683 in exact rational arithmetic (p = 1/3):
    # Choose a = 7/4 (> sqrt(3), since 49 > 48) and b = 8/5 (> 6^{1/4}, since 4096 > 3750)
    a = Fraction(7, 4)
    b = Fraction(8, 5)
    check(a ** 2 > Fraction(3, 1), "a^2 > 3 failed")
    check(b ** 4 > Fraction(6, 1), "b^4 > 6 failed")
    ub_pow4 = (a + Fraction(6, 1) * b) ** 4
    check(ub_pow4 < Fraction(27 ** 3, 1), "O_{1/3}(Q^-(5,2)) < 9 failed")
    print("  [OK] Q^-(5,2) = Schlafli complement (27 vertices): SRG(27,10,1,5) and O_{1/3} < 9 = theta verified")


def verify_superdense_coding():
    for k in (2, 3, 4):
        d = k * k
        # P = k * |Phi><Phi| has entries P[(a*k + b), (c*k + e)] = 1 if a==b and c==e else 0
        P = [[1 if (i // k == i % k and j // k == j % k) else 0 for j in range(d)] for i in range(d)]
        # 1. Verify P^2 = k * P (so X = P/k is an exact orthogonal projection, -I <= X <= I)
        P2 = mat_mul(P, P)
        for i in range(d):
            for j in range(d):
                check(P2[i][j] == k * P[i][j], f"P^2 != kP for k={k}")
        # 2. Verify partial trace Tr_2[(I_k otimes k I_k) (P/k)] = Tr_2(P) = I_k
        for a in range(k):
            for c in range(k):
                val = sum(P[a * k + b][c * k + b] for b in range(k))
                check(val == (1 if a == c else 0), f"Partial trace != I_k for k={k}")
        # 3. Verify P (Y otimes I_k) P = 0 for all k^2 - 1 basis elements of (C I_k)^perp
        basis = []
        for r in range(k):
            for s in range(k):
                if r != s:
                    Y = [[1 if (i == r and j == s) else 0 for j in range(k)] for i in range(k)]
                    basis.append(Y)
        for r in range(1, k):
            Y = [[0] * k for _ in range(k)]
            Y[0][0] = -1
            Y[r][r] = 1
            basis.append(Y)
        check(len(basis) == k * k - 1, "Traceless basis count mismatch")
        for Y in basis:
            YI = [[Y[i // k][j // k] if (i % k == j % k) else 0 for j in range(d)] for i in range(d)]
            prod_mat = mat_mul(P, mat_mul(YI, P))
            check(mat_is_zero(prod_mat), f"P(Y otimes I)P != 0 for k={k}")
    print("  [OK] Noncommutative superdense coding witness O(C I_k) <= k^2 verified for k = 2, 3, 4")


def verify_no_smaller_srg_bose_mesner():
    # Exhaustively verify that no feasible SRG parameter set with v <= 111 achieves O_1(I + cA) < theta
    # for c in {-1/r, -1/s, -1/k}, in pure integer arithmetic!
    checked = 0
    for v in range(5, 112):
        for k in range(2, v - 2):
            for mu in range(1, k):
                num = mu * (v - k - 1)
                if num % k != 0:
                    continue
                lam = k - 1 - (num // k)
                if lam < 0 or lam >= k:
                    continue
                disc = (lam - mu) * (lam - mu) + 4 * (k - mu)
                sq = math.isqrt(disc)
                if sq * sq != disc:
                    continue
                if ((lam - mu) + sq) % 2 != 0:
                    continue
                r = ((lam - mu) + sq) // 2
                s = ((lam - mu) - sq) // 2
                if r <= 0 or s >= 0:
                    continue
                if (-k - (v - 1) * s) % (r - s) != 0:
                    continue
                f = (-k - (v - 1) * s) // (r - s)
                g = v - 1 - f
                if f <= 0 or g <= 0:
                    continue
                # Krein and absolute bounds
                if (r + 1) * (k + r + 2 * r * s) > (k + r) * (s + 1) * (s + 1):
                    continue
                if (s + 1) * (k + s + 2 * r * s) > (k + s) * (r + 1) * (r + 1):
                    continue
                if 2 * v > f * (f + 3) or 2 * v > g * (g + 3):
                    continue
                checked += 1
                # theta = Fraction(-v * s, k - s)
                # For F = I - A/c_eig, O_1 <= (1/v) * (m1*sqrt(q1) + m2*sqrt(q2))^2
                # We check exact inequality: (m1*sqrt(q1) + m2*sqrt(q2))^2 >= v * theta
                # <=> m1^2*q1 + m2^2*q2 + 2*m1*m2*sqrt(q1*q2) >= v * theta
                # <=> Either m1^2*q1 + m2^2*q2 >= v*theta, OR (v*theta - m1^2*q1 - m2^2*q2)^2 <= 4*m1^2*m2^2*q1*q2
                theta_v = Fraction(-v * v * s, k - s)
                candidates = [
                    (1, Fraction(k - r, r), g, Fraction(r - s, r)),          # I - A/r
                    (1, Fraction(k - s, -s), f, Fraction(r - s, -s)),        # I - A/s
                    (f, Fraction(k - r, k), g, Fraction(k - s, k)),          # I - A/k
                ]
                for m1, q1, m2, q2 in candidates:
                    base = Fraction(m1 * m1, 1) * q1 + Fraction(m2 * m2, 1) * q2
                    if base < theta_v:
                        gap = theta_v - base
                        cross_sq = Fraction(4 * m1 * m1 * m2 * m2, 1) * q1 * q2
                        check(gap * gap <= cross_sq, f"Found separating SRG <= 111: ({v},{k},{lam},{mu})")
    print(f"  [OK] Exhaustive SRG scan (v <= 111): {checked} feasible parameter sets checked; 0 separate via Bose-Mesner I+cA")


def main():
    print("=== Exact Verification of EA-Shannon O_p Paper ===")
    verify_even_half_cube_direct(6, 2)
    verify_even_half_cube_direct(8, 2)
    L = verify_karamata_and_polynomial()
    verify_hamming_family(L)
    verify_qminus53_and_g109()
    verify_schlafli_p_third()
    verify_superdense_coding()
    verify_no_smaller_srg_bose_mesner()
    print("PASS")


if __name__ == "__main__":
    main()
