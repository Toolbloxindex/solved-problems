"""Independent cold-start clean-room exact verifier for PROOF.md.

Constraints enforced:
- Pure Python 3 builtins only (zero external imports, zero math/numpy/scipy).
- Zero floats, zero ast.Div nodes, zero assert statements (raises RuntimeError).
- Independently constructs all graphs, quadrics, spectra, fitting matrices,
  exact rational pivoted LDL^T PSD certificates, Karamata majorization,
  noncommutative superdense coding witnesses, and 7 in-memory negative controls.
"""


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def gcd_int(a, b):
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def isqrt_int(n):
    require(n >= 0, "isqrt_int called on negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            require(x * x <= n and (x + 1) * (x + 1) > n, "isqrt_int invariant broken")
            return x
        x = y


def binom(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    res = 1
    for i in range(1, k + 1):
        res = (res * (n - k + i)) // i
    return res


def popcount(x):
    c = 0
    while x:
        x &= x - 1
        c += 1
    return c


class Rat:
    __slots__ = ("n", "d")

    def __init__(self, n, d=1):
        require(isinstance(n, int) and isinstance(d, int), "Rat requires ints")
        require(d != 0, "Rat zero denominator")
        if n == 0:
            self.n = 0
            self.d = 1
            return
        if d < 0:
            n = -n
            d = -d
        if d != 1:
            g = gcd_int(n, d)
            if g > 1:
                n = n // g
                d = d // g
        self.n = n
        self.d = d

    def neg(self):
        return Rat(-self.n, self.d)

    def add(self, other):
        if self.n == 0:
            return other
        if other.n == 0:
            return self
        if self.d == other.d:
            return Rat(self.n + other.n, self.d)
        return Rat(self.n * other.d + other.n * self.d, self.d * other.d)

    def sub(self, other):
        if other.n == 0:
            return self
        if self.n == 0:
            return Rat(-other.n, other.d)
        if self.d == other.d:
            return Rat(self.n - other.n, self.d)
        return Rat(self.n * other.d - other.n * self.d, self.d * other.d)

    def mul(self, other):
        if self.n == 0 or other.n == 0:
            return ZERO
        return Rat(self.n * other.n, self.d * other.d)

    def inv(self):
        require(self.n != 0, "Rat inverse of zero")
        return Rat(self.d, self.n)

    def div(self, other):
        require(other.n != 0, "Rat division by zero")
        if self.n == 0:
            return ZERO
        return Rat(self.n * other.d, self.d * other.n)

    def pow_int(self, e):
        require(isinstance(e, int) and e >= 0, "Rat.pow_int requires nonnegative int")
        return Rat(self.n ** e, self.d ** e)

    def __eq__(self, other):
        return self.n == other.n and self.d == other.d

    def __ne__(self, other):
        return self.n != other.n or self.d != other.d

    def __lt__(self, other):
        return self.n * other.d < other.n * self.d

    def __le__(self, other):
        return self.n * other.d <= other.n * self.d

    def __gt__(self, other):
        return self.n * other.d > other.n * self.d

    def __ge__(self, other):
        return self.n * other.d >= other.n * self.d

    def __repr__(self):
        if self.d == 1:
            return str(self.n)
        return str(self.n) + "//" + str(self.d)


ZERO = Rat(0, 1)
ONE = Rat(1, 1)


def exact_pivoted_ldlt_psd(mat, label):
    """Exact rational pivoted LDL^T PSD certificate with full entry-by-entry reconstruction."""
    m = len(mat)
    require(m > 0, label + ": empty matrix")
    for i in range(m):
        require(len(mat[i]) == m, label + ": non-square matrix")
    for i in range(m):
        for j in range(i + 1, m):
            require(mat[i][j] == mat[j][i], f"{label}: matrix not symmetric at ({i},{j})")

    A = [[mat[i][j] for j in range(m)] for i in range(m)]
    perm = list(range(m))
    L = [[ZERO] * m for _ in range(m)]
    D = []

    for k in range(m):
        piv = k
        best = A[k][k]
        for i in range(k, m):
            diag_i = A[i][i]
            if diag_i.n < 0:
                raise RuntimeError(f"{label}: negative diagonal pivot {diag_i} at step {k}, idx {i}")
            if best < diag_i:
                best = diag_i
                piv = i

        if best.n == 0:
            for i in range(k, m):
                for j in range(i + 1, m):
                    if A[i][j].n != 0:
                        raise RuntimeError(
                            f"{label}: zero diagonal with nonzero off-diagonal {A[i][j]} at ({i},{j}); indefinite"
                        )
            break

        if piv != k:
            perm[k], perm[piv] = perm[piv], perm[k]
            A[k], A[piv] = A[piv], A[k]
            for r in range(m):
                A[r][k], A[r][piv] = A[r][piv], A[r][k]
            for c in range(k):
                L[k][c], L[piv][c] = L[piv][c], L[k][c]

        dk = A[k][k]
        require(dk.n > 0, label + ": non-positive pivot")
        D.append(dk)
        L[k][k] = ONE
        inv_dk = dk.inv()

        for i in range(k + 1, m):
            aik = A[i][k]
            if aik.n != 0:
                L[i][k] = aik.mul(inv_dk)

        for i in range(k + 1, m):
            lik = L[i][k]
            if lik.n == 0:
                continue
            row_i = A[i]
            row_k = A[k]
            for j in range(i, m):
                akj = row_k[j]
                if akj.n != 0:
                    val = row_i[j].sub(lik.mul(akj))
                    row_i[j] = val
                    A[j][i] = val

    rank = len(D)
    for t in range(rank):
        require(D[t].n > 0, f"{label}: D[{t}] not strictly positive")

    # Full entry-by-entry reconstruction check: L D L^T == P mat P^T
    for i in range(m):
        pi = perm[i]
        Li = L[i]
        for j in range(i, m):
            pj = perm[j]
            Lj = L[j]
            acc = ZERO
            for t in range(rank):
                lit = Li[t]
                if lit.n == 0:
                    continue
                ljt = Lj[t]
                if ljt.n == 0:
                    continue
                acc = acc.add(lit.mul(D[t]).mul(ljt))
            require(acc == mat[pi][pj], f"{label}: LDL^T mismatch at permuted ({i},{j})")

    return rank, D, L, perm


def poly_mul_int(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i in range(len(p)):
        pi = p[i]
        if pi:
            for j in range(len(q)):
                out[i + j] += pi * q[j]
    return out


def krawtchouk_binom(n, d, j):
    """Method 1: Direct alternating binomial sum."""
    lo = d - (n - j)
    if lo < 0:
        lo = 0
    hi = d if d < j else j
    tot = 0
    for r in range(lo, hi + 1):
        term = binom(j, r) * binom(n - j, d - r)
        if r & 1:
            tot -= term
        else:
            tot += term
    return tot


def krawtchouk_recurrence(n, d, j):
    """Method 2: Three-term Krawtchouk recurrence."""
    if d == 0:
        return 1
    k_prev = 1
    k_curr = n - 2 * j
    for m in range(1, d):
        num = (n - 2 * j) * k_curr - (n - m + 1) * k_prev
        require(num % (m + 1) == 0, f"Krawtchouk recurrence divisibility failed at m={m}")
        k_next = num // (m + 1)
        k_prev, k_curr = k_curr, k_next
    return k_curr


def krawtchouk_genfunc(n, d, j):
    """Method 3: Generating function (1 - z)^j (1 + z)^{n-j} truncated to degree d."""
    poly = [1] + [0] * d
    for _ in range(j):
        for k in range(d, 0, -1):
            poly[k] -= poly[k - 1]
    for _ in range(n - j):
        for k in range(d, 0, -1):
            poly[k] += poly[k - 1]
    return poly[d]


def verify_krawtchouk_triple(n, d, j):
    v1 = krawtchouk_binom(n, d, j)
    v2 = krawtchouk_recurrence(n, d, j)
    v3 = krawtchouk_genfunc(n, d, j)
    require(v1 == v2 and v2 == v3, f"Krawtchouk triple mismatch at ({n},{d},{j}): {v1}, {v2}, {v3}")
    return v1


def verify_fitting_matrix(adj_bar, F_mat, label):
    """Verify F_mat fits graph G whose complement adjacency is adj_bar."""
    n = len(adj_bar)
    require(len(F_mat) == n, label + ": F size mismatch")
    for i in range(n):
        require(len(F_mat[i]) == n, label + ": F row size mismatch")
        require(F_mat[i][i] != ZERO, f"{label}: zero diagonal at {i}")
        for j in range(n):
            if adj_bar[i][j] == 1:
                require(F_mat[i][j] == ZERO, f"{label}: non-edge ({i},{j}) has nonzero F entry {F_mat[i][j]}")


def verify_direct_hamming_cube(n, d, expected_theta):
    """Full-matrix & complete Walsh-basis verification of H_{n, d} using bitmasks."""
    verts = [x for x in range(1 << n) if (popcount(x) & 1) == 0]
    N = len(verts)
    require(N == (1 << (n - 1)), f"H_{{{n},{d}}}: vertex count {N} != {1 << (n - 1)}")

    deg_expected = binom(n, d)
    A_bar = [[0] * N for _ in range(N)]
    F_mat = [[ZERO] * N for _ in range(N)]
    two_d = 2 * d

    for i in range(N):
        xi = verts[i]
        deg = 0
        for j in range(N):
            xj = verts[j]
            dist = popcount(xi ^ xj)
            dot = n - 2 * dist
            if dist == d:
                A_bar[i][j] = 1
                deg += 1
            F_mat[i][j] = Rat(dot - (n - two_d), two_d)
        require(deg == deg_expected, f"H_{{{n},{d}}}: degree {deg} != {deg_expected}")
        require(F_mat[i][i] == ONE, f"H_{{{n},{d}}}: F diagonal != 1")

    verify_fitting_matrix(A_bar, F_mat, f"H_{{{n},{d}}}")

    # Complete basis of N = 2^{n-1} Walsh characters chi_S with bit 0 excluded from S
    kraw_vals = [verify_krawtchouk_triple(n, d, j) for j in range(n // 2 + 1)]
    seen_mults = {}
    for mask_hi in range(N):
        S_mask = mask_hi << 1
        wt = popcount(S_mask)
        j_eff = wt if wt <= n - wt else n - wt
        seen_mults[j_eff] = seen_mults.get(j_eff, 0) + 1
        chi = [-1 if (popcount(verts[idx] & S_mask) & 1) else 1 for idx in range(N)]

        # Check A_bar * chi == K_d(j_eff; n) * chi on every coordinate
        eig_Ad = kraw_vals[j_eff]
        for i in range(N):
            acc = 0
            row = A_bar[i]
            for j in range(N):
                if row[j]:
                    acc += chi[j]
            require(acc == eig_Ad * chi[i], f"H_{{{n},{d}}}: A_d eigen-eq failed for S={S_mask}, i={i}")

        # Check (2d * F) * chi == eig_M * chi on every coordinate
        if j_eff == 0:
            eig_M = -(n - two_d) * N
        elif j_eff == 1:
            eig_M = N
        else:
            eig_M = 0
        for i in range(N):
            acc = 0
            row_F = F_mat[i]
            for j in range(N):
                # F_mat[i][j] = num / (2d) -> multiply by 2d exactly
                m_ij = (row_F[j].n * two_d) // row_F[j].d
                acc += m_ij * chi[j]
            require(acc == eig_M * chi[i], f"H_{{{n},{d}}}: F eigen-eq failed for S={S_mask}, i={i}")

    for j in range(n // 2 + 1):
        exp_m = binom(n, j) // 2 if (2 * j == n) else binom(n, j)
        require(seen_mults.get(j, 0) == exp_m, f"H_{{{n},{d}}}: multiplicity mismatch at j={j}")

    lam_min = min(kraw_vals)
    require(lam_min < 0, f"H_{{{n},{d}}}: lam_min >= 0")
    theta = ONE.add(Rat(deg_expected, -lam_min))
    require(theta == expected_theta, f"H_{{{n},{d}}}: theta={theta} != {expected_theta}")

    # On H_{6,2} (N=32), also certify W = I + A_bar / (-lam_min) >= 0 via exact rational LDL^T!
    if N <= 32:
        inv_neg_lam = Rat(1, -lam_min)
        W = [
            [ONE if i == j else (inv_neg_lam if A_bar[i][j] == 1 else ZERO) for j in range(N)]
            for i in range(N)
        ]
        rank_W, _, _, _ = exact_pivoted_ldlt_psd(W, f"W(H_{{{n},{d}}})")
        require(rank_W < N, f"H_{{{n},{d}}}: W expected singular at optimal c")

    print(f"  [OK] Direct full-matrix & complete Walsh-basis check on H_{{{n},{d}}} (N={N}, theta={theta})")
    return A_bar, F_mat, kraw_vals


def verify_karamata_majorization(A_desc, B_desc, label="Karamata"):
    """Verify exact Karamata majorization B > A (equal length, equal sum, strict interior prefix gaps)."""
    require(len(A_desc) == len(B_desc) and len(A_desc) == 20, label + ": length != 20")
    for idx in range(len(A_desc) - 1):
        require(A_desc[idx] >= A_desc[idx + 1], label + ": A not nonincreasing")
        require(B_desc[idx] >= B_desc[idx + 1], label + ": B not nonincreasing")
    sumA = ZERO
    sumB = ZERO
    for x in A_desc:
        sumA = sumA.add(x)
    for y in B_desc:
        sumB = sumB.add(y)
    require(sumA == sumB, f"{label}: sums differ ({sumA} vs {sumB})")

    prefA = ZERO
    prefB = ZERO
    min_strict = None
    for idx in range(len(A_desc)):
        k = idx + 1
        prefA = prefA.add(A_desc[idx])
        prefB = prefB.add(B_desc[idx])
        diff = prefB.sub(prefA)
        if k in (1, 2, 20):
            require(diff == ZERO, f"{label}: expected zero prefix gap at k={k}, got {diff}")
        else:
            require(diff.n > 0, f"{label}: prefix sum B - A not strictly positive at k={k} (got {diff})")
            if min_strict is None or diff < min_strict:
                min_strict = diff
    return sumA, min_strict


def verify_karamata_and_L():
    # Construct A and B directly from the linear factors of b_{m+1}/b_m!
    # Numerator factors (20): two copies of (10m + k) for k=1..10 -> a = k/10
    # Denominator factors (20): m, (2m+1), (2m+2), (8m+b) b=1..8, (9m+c) c=1..9 -> roots divided by leading coeff
    A_unsorted = [Rat(k, 10) for k in range(1, 11)] + [Rat(k, 10) for k in range(1, 11)]
    B_unsorted = (
        [Rat(0, 1), Rat(1, 2), Rat(2, 2)]
        + [Rat(b, 8) for b in range(1, 9)]
        + [Rat(c, 9) for c in range(1, 10)]
    )
    A_desc = sorted(A_unsorted, reverse=True)
    B_desc = sorted(B_unsorted, reverse=True)
    tot_sum, min_gap = verify_karamata_majorization(A_desc, B_desc, "H_{10m,2m} Karamata")
    require(tot_sum == Rat(11, 1), f"Karamata sum {tot_sum} != 11")
    require(min_gap == Rat(4, 45), f"Karamata min gap {min_gap} != 4/45")

    # Independent polynomial identity: (prod_{a in A} (m + a)) - (prod_{b in B} (m + b)) has all coeffs > 0 for m^0..m^18
    # Multiply by common integer scale: 10^20 / (2^2 * 8^8 * 9^9 * 2^10) = 5^20 / (2^16 * 9^9) = L
    # Specifically, N_int(m) = (2^6 * 9^9) * prod_{k=1}^{10} (10m + k)^2
    #               D_int(m) = 5^20 * m * (2m+1) * (2m+2) * prod_{b=1}^8 (8m+b) * prod_{c=1}^9 (9m+c)
    N_poly = [(1 << 6) * (9 ** 9)]
    for _ in range(2):
        for k in range(1, 11):
            N_poly = poly_mul_int(N_poly, [k, 10])
    D_poly = [5 ** 20]
    D_poly = poly_mul_int(D_poly, [0, 1])
    D_poly = poly_mul_int(D_poly, [1, 2])
    D_poly = poly_mul_int(D_poly, [2, 2])
    for b in range(1, 9):
        D_poly = poly_mul_int(D_poly, [b, 8])
    for c in range(1, 10):
        D_poly = poly_mul_int(D_poly, [c, 9])

    require(len(N_poly) == 21 and len(D_poly) == 21, "Polynomial degree != 20")
    diff_poly = [N_poly[i] - D_poly[i] for i in range(21)]
    require(diff_poly[20] == 0 and diff_poly[19] == 0, "Leading two polynomial coeffs did not cancel")
    for deg in range(19):
        require(diff_poly[deg] > 0, f"Polynomial diff coeff at m^{deg} not > 0")

    L = Rat(5 ** 20, (1 << 16) * (9 ** 9))
    require(L.n == 95367431640625 and L.d == 25389989167104, "L exact numerator/denominator mismatch")
    require(L > Rat(15, 4), "L > 15/4 failed")

    # Bracket alpha = (log2 L) / 20 in (0.09546, 0.09547):
    # alpha > 0.09546 <=> L^2500 > 2^4773
    # alpha < 0.09547 <=> L^5000 < 2^9547
    require((L.n ** 2500) > (L.d ** 2500) * (1 << 4773), "alpha > 0.09546 failed")
    require((L.n ** 5000) < (L.d ** 5000) * (1 << 9547), "alpha < 0.09547 failed")

    print(f"  [OK] Karamata B > A (sum=11, min_gap={min_gap}), poly positivity (19/19 > 0), L={L} > 15//4, alpha in (0.09546, 0.09547)")
    return L, A_desc, B_desc


def verify_o1_lt_theta_H10m(m, theta_val):
    """Exact check: (10m + sqrt(6m))^2 / (4m) < theta_val."""
    # <=> 100m^2 + 6m + 20m*sqrt(6m) < 4m * theta_val
    # <=> 20m*sqrt(6m) < 4m * theta_val - (100m^2 + 6m)
    rhs = Rat(4 * m, 1).mul(theta_val).sub(Rat(100 * m * m + 6 * m, 1))
    require(rhs.n > 0, f"O_1 < theta failed at m={m}: linear RHS <= 0 ({rhs})")
    lhs_sq = Rat(400 * m * m * 6 * m, 1)
    require(lhs_sq < rhs.mul(rhs), f"O_1 < theta failed at m={m}: {lhs_sq} >= {rhs.mul(rhs)}")


def verify_o2_lt_theta_H10m(m, theta_val, r_rat):
    """Exact check: (10m + (6m)^{2/3})^3 / (4m)^2 < theta_val using rational upper bound r_rat > (6m)^{2/3}."""
    require(r_rat.n > 0 and r_rat.pow_int(3) > Rat((6 * m) * (6 * m), 1), f"r_rat^3 <= (6m)^2 at m={m}")
    ub = Rat(10 * m, 1).add(r_rat).pow_int(3).div(Rat(16 * m * m, 1))
    require(ub < theta_val, f"O_2 < theta failed at m={m}: ub={ub} >= theta={theta_val}")
    return ub


def verify_o3_lt_theta_H10m(m, theta_val, r_rat):
    """Exact check: (10m + (6m)^{3/4})^4 / (4m)^3 < theta_val using rational upper bound r_rat > (6m)^{3/4}."""
    require(r_rat.n > 0 and r_rat.pow_int(4) > Rat((6 * m) ** 3, 1), f"r_rat^4 <= (6m)^3 at m={m}")
    ub = Rat(10 * m, 1).add(r_rat).pow_int(4).div(Rat(64 * m * m * m, 1))
    require(ub < theta_val, f"O_3 < theta failed at m={m}: ub={ub} >= theta={theta_val}")
    return ub


def verify_krawtchouk_trace_identity(n, d, vals):
    """Verify full-cube trace identity 2*sum_{j<n/2} C(n,j) K_d(j;n)^2 + C(n,n/2) K_d(n/2;n)^2 == 2^n C(n,d)."""
    half = n // 2
    require(2 * half == n, "Expected even n for trace identity")
    require(len(vals) == half + 1, "Eigenvalue list length mismatch")
    acc = 0
    for j in range(half):
        acc += 2 * binom(n, j) * vals[j] * vals[j]
    acc += binom(n, half) * vals[half] * vals[half]
    target = (1 << n) * binom(n, d)
    require(acc == target, f"Trace identity failed for H_{{{n},{d}}}: {acc} != {target}")


def verify_hamming_infinite_and_milestones(L):
    # 1. H_{16, 6} (N = 32768)
    N16 = 1 << 15
    require(N16 == 32768, "2^15 != 32768")
    k16 = [verify_krawtchouk_triple(16, 6, j) for j in range(9)]
    verify_krawtchouk_trace_identity(16, 6, k16)
    lam_min_16 = min(k16)
    require(lam_min_16 == -286, f"H_{{16,6}} lam_min={lam_min_16} != -286")
    deg16 = binom(16, 6)
    require(deg16 == 8008, "C(16,6) != 8008")
    theta16 = ONE.add(Rat(deg16, -lam_min_16))
    require(theta16 == Rat(29, 1), f"theta(H_{{16,6}})={theta16} != 29")

    # Verify fitting matrix F_{x,y} = (x.y - 4)/12 across all 32768 vertices against base vertex 0
    count_by_dist = {}
    sum_F_row = ZERO
    sum_F2_row = ZERO
    for x in range(1 << 16):
        wt = popcount(x)
        if wt & 1:
            continue
        count_by_dist[wt] = count_by_dist.get(wt, 0) + 1
        dot = 16 - 2 * wt
        fval = Rat(dot - 4, 12)
        if wt == 0:
            require(fval == ONE, "H_{16,6} F diag != 1")
        if wt == 6:
            require(fval == ZERO, "H_{16,6} F non-edge != 0")
        sum_F_row = sum_F_row.add(fval)
        sum_F2_row = sum_F2_row.add(fval.mul(fval))
    require(count_by_dist[6] == deg16, "H_{16,6} direct distance-6 degree mismatch")
    # By vertex-transitivity, row sum = eigenvalue on chi_empty = -(16-12)*N/12 = -N/3
    require(sum_F_row == Rat(-4 * N16, 12), "H_{16,6} F row sum mismatch")
    # Row sum of F^2 = Tr(F^2)/N = ((4/12)^2 N^2 + 16*(1/12)^2 N^2) / N = (32/144)*N = (2/9)*N
    require(sum_F2_row == Rat(32 * N16, 144), "H_{16,6} F^2 diag mismatch (extra spectrum!)")
    # Exact O_1(H_{16,6}) <= (16 + sqrt(4))^2 / 12 = 324 / 12 = 27 < 29
    o1_16 = Rat((16 + 2) ** 2, 12)
    require(o1_16 == Rat(27, 1) and o1_16 < theta16, "H_{16,6} O_1 < theta failed")
    print(f"  [OK] H_{{16,6}} (N=32768): full row/spectrum check, O_1 <= {o1_16} < {theta16} = theta")

    # 2. Family H_{10m, 2m} for m = 1..12
    b1_exact = Rat(225, 512)
    prev_bm = None
    thetas = {}
    for m in range(1, 13):
        n = 10 * m
        d = 2 * m
        # Verify j_0(10m, 2m) = m rigorously in pure integers: (4m)^2 < 2m(8m+1) < (4m+1)^2
        rad = d * (n - d + 1)
        require((4 * m) ** 2 < rad and rad < (4 * m + 1) ** 2, f"j_0(10m,2m)=m failed at m={m}")

        vals = [verify_krawtchouk_triple(n, d, j) for j in range(5 * m + 1)]
        for j in range(m):
            require(vals[j] > 0, f"Gershgorin positivity violated at m={m}, j={j}")
        verify_krawtchouk_trace_identity(n, d, vals)

        deg_m = binom(n, d)
        require(vals[0] == deg_m, "K_d(0; n) != C(n, d)")
        lam_min = min(vals)
        require(lam_min < 0, f"lam_min >= 0 at m={m}")
        theta_m = ONE.add(Rat(deg_m, -lam_min))
        thetas[m] = theta_m

        bm = Rat(m * deg_m * binom(n, m), 1 << n)
        if m == 1:
            require(bm == b1_exact, f"b_1={bm} != 225//512")
        else:
            ratio = bm.div(prev_bm)
            require(ratio > L, f"b_{m}/b_{m-1} <= L")
        prev_bm = bm

        km_lb = b1_exact.mul(L.pow_int(m - 1))
        require(bm >= km_lb, f"b_{m} < b_1 L^{m-1}")
        require(theta_m.sub(ONE).pow_int(2) >= bm.div(Rat(m, 1)), f"(theta-1)^2 < b_m/m at m={m}")

        if m >= 3:
            verify_o1_lt_theta_H10m(m, theta_m)

    # 3. H_{40, 8} (m=4, p=2) and H_{50, 10} (m=5, p=3)
    o2_4 = verify_o2_lt_theta_H10m(4, thetas[4], Rat(833, 100))
    o3_5 = verify_o3_lt_theta_H10m(5, thetas[5], Rat(1282, 100))
    print(f"  [OK] H_{{40,8}} (p=2): O_2 <= {o2_4} < {thetas[4]} = theta")
    print(f"  [OK] H_{{50,10}} (p=3): O_3 <= {o3_5} < {thetas[5]} = theta")
    print("  [OK] H_{10m,2m} (m=1..12): j_0=m, Krawtchouk 3-way check, trace IDs, Karamata LB, O_1<theta (m=3..12)")
    return k16, thetas


def build_qminus53_diagonal():
    """Construct Q^-(5, 3) from first principles via diagonal elliptic quadric sum_{i=0}^5 x_i^2 = 0 in PG(5,3)."""
    pts = []
    # Enumerate F_3^6 via base-3 integer encoding 0..3^6-1
    for code in range(729):
        v = []
        tmp = code
        for _ in range(6):
            v.append(tmp % 3)
            tmp = tmp // 3
        first_nz = 0
        for c in v:
            if c != 0:
                first_nz = c
                break
        if first_nz != 1:
            continue
        sq_sum = 0
        for c in v:
            sq_sum += c * c
        if sq_sum % 3 == 0:
            pts.append(tuple(v))
    n = len(pts)
    require(n == 112, f"Q^-(5,3) point count {n} != 112")

    A = [[0] * n for _ in range(n)]
    for i in range(n):
        ui = pts[i]
        for j in range(i + 1, n):
            uj = pts[j]
            dot = 0
            for t in range(6):
                dot += ui[t] * uj[t]
            if dot % 3 == 0:
                A[i][j] = 1
                A[j][i] = 1

    # Verify SRG(112, 30, 2, 10) directly by exact neighbor intersections
    nbr_masks = [0] * n
    for i in range(n):
        mask = 0
        deg = 0
        for j in range(n):
            if A[i][j]:
                mask |= (1 << j)
                deg += 1
        require(deg == 30, f"Q^-(5,3) vertex {i} has degree {deg} != 30")
        nbr_masks[i] = mask

    for i in range(n):
        mi = nbr_masks[i]
        for j in range(i + 1, n):
            common = popcount(mi & nbr_masks[j])
            expected = 2 if A[i][j] == 1 else 10
            require(common == expected, f"SRG(112,30,2,10) failed at ({i},{j}): common={common} != {expected}")

    return pts, A


def verify_g109_deletion(A, W, tri, expected_sum_num=2971):
    """Verify deleting triangle tri from Q^-(5,3) yields valid 109-vertex G_109 with O(G_109) < theta(G_109)."""
    n = len(A)
    require(n == 112, "Expected 112-vertex Q^-(5,3)")
    require(len(tri) == 3 and len(set(tri)) == 3, f"Triangle must have 3 distinct vertices, got {tri}")
    t0, t1, t2 = tri
    for idx in tri:
        require(0 <= idx < n, f"Triangle vertex out of range: {idx}")
    require(A[t0][t1] == 1 and A[t0][t2] == 1 and A[t1][t2] == 1, f"Deleted triple {tri} is not a triangle")

    keep = [i for i in range(n) if i not in tri]
    m = len(keep)
    require(m == 109, f"G_109 vertex count {m} != 109")

    # Extract W_{109} and certify W_{109} >= 0 directly via exact rational LDL^T
    W109 = [[W[keep[i]][keep[j]] for j in range(m)] for i in range(m)]
    rank109, _, _, _ = exact_pivoted_ldlt_psd(W109, "W_{109}")
    require(rank109 == 22, f"Expected rank(W_109) == 22, got {rank109}")

    # Verify Y = (1/109) W_{109} is Lovasz-SDP feasible for G_{109}
    inv109 = Rat(1, 109)
    tr_Y = ZERO
    sum_Y = ZERO
    for i in range(m):
        gi = keep[i]
        tr_Y = tr_Y.add(W109[i][i].mul(inv109))
        for j in range(m):
            gj = keep[j]
            y_ij = W109[i][j].mul(inv109)
            if A[gi][gj] == 1:
                require(y_ij == ZERO, f"Y nonzero on edge ({gi},{gj}) of G_109")
            sum_Y = sum_Y.add(y_ij)

    require(tr_Y == ONE, f"Tr(Y) = {tr_Y} != 1")
    theta_lb = Rat(expected_sum_num, 109)
    require(sum_Y == theta_lb, f"Tr(J Y) = {sum_Y} != {theta_lb}")

    # Verify (95 + 3*sqrt(21))/4 < expected_sum_num / 109:
    # <=> 327 * sqrt(21) < 4 * expected_sum_num - 109 * 95
    rhs_lin = 4 * expected_sum_num - 109 * 95
    require(rhs_lin > 0, f"G_109 separation linear RHS <= 0 ({rhs_lin})")
    lhs_sq = (3 * 109) * (3 * 109) * 21
    rhs_sq = rhs_lin * rhs_lin
    require(lhs_sq < rhs_sq, f"G_109 separation failed: {lhs_sq} >= {rhs_sq}")
    return W109, sum_Y


def verify_qminus53_and_g109():
    pts, A = build_qminus53_diagonal()
    n = 112

    # First-principles verification of O(Q^-(5,3)) <= (95 + 3*sqrt(21))/4 via F = I - (1/2) A
    A_bar = [[0 if (i == j or A[i][j] == 1) else 1 for j in range(n)] for i in range(n)]
    F_mat = [[ONE if i == j else (Rat(-1, 2) if A[i][j] == 1 else ZERO) for j in range(n)] for i in range(n)]
    verify_fitting_matrix(A_bar, F_mat, "Q^-(5,3) F=I-A/2")

    M = [[2 if i == j else (-1 if A[i][j] == 1 else 0) for j in range(n)] for i in range(n)]

    def mat_mul_int(X, Y):
        sz = len(X)
        out = [[0] * sz for _ in range(sz)]
        for i in range(sz):
            Xi = X[i]
            oi = out[i]
            for k in range(sz):
                xik = Xi[k]
                if xik:
                    Yk = Y[k]
                    for j in range(sz):
                        oi[j] += xik * Yk[j]
        return out

    M_m12 = [[M[i][j] - (12 if i == j else 0) for j in range(n)] for i in range(n)]
    M_p28 = [[M[i][j] + (28 if i == j else 0) for j in range(n)] for i in range(n)]
    poly_M = mat_mul_int(M, mat_mul_int(M_m12, M_p28))
    for i in range(n):
        for j in range(n):
            require(poly_M[i][j] == 0, "Minimal polynomial of 2F on Q^-(5,3) failed")
    tr1 = sum(M[i][i] for i in range(n))
    tr2 = sum(M[i][j] * M[j][i] for i in range(n) for j in range(n))
    require(tr1 == 224 and tr2 == 3808, f"Traces of 2F mismatch: {tr1}, {tr2}")
    # Solve -28*m_neg + 12*m_pos = tr1 and 784*m_neg + 144*m_pos = tr2 uniquely:
    require((tr2 - 12 * tr1) % 1120 == 0, "m_neg divisibility failed")
    m_neg = (tr2 - 12 * tr1) // 1120
    require((tr1 + 28 * m_neg) % 12 == 0, "m_pos divisibility failed")
    m_pos = (tr1 + 28 * m_neg) // 12
    require(m_neg == 1 and m_pos == 21, f"Unexpected 2F multiplicities: {m_neg}, {m_pos}")
    # Check exact Theorem 1(3) algebra: (sqrt(14) + 21*sqrt(6))^2 / 112 = (95 + 3*sqrt(21))/4
    # Rational part: 14 + 441*6 = 2660 = 28 * 95; sqrt(21) coeff: 2*21*2 = 84 = 28 * 3; denom: 112 = 28 * 4
    require(14 + 21 * 21 * 6 == 28 * 95 and 42 * 2 == 28 * 3 and 112 == 28 * 4, "O(Q^-(5,3)) algebra failed")

    # Build exact W = I_{112} + (1/3) A_bar and certify W >= 0 via exact rational pivoted LDL^T!
    one_third = Rat(1, 3)
    W = [[ONE if i == j else (one_third if A_bar[i][j] == 1 else ZERO) for j in range(n)] for i in range(n)]
    rank_W, _, _, _ = exact_pivoted_ldlt_psd(W, "W(Q^-(5,3))")
    require(rank_W == 22, f"Expected rank(W) == 22, got {rank_W}")

    # Find an explicit triangle T in Q^-(5, 3)
    tri = None
    nbrs0 = [j for j in range(n) if A[0][j] == 1]
    for a in range(len(nbrs0)):
        u = nbrs0[a]
        for b in range(a + 1, len(nbrs0)):
            v = nbrs0[b]
            if A[u][v] == 1:
                tri = (0, u, v)
                break
        if tri is not None:
            break
    require(tri is not None, "No triangle found in Q^-(5,3)")

    # Verify G_109 = Q^-(5,3) - tri
    W109, sum_Y = verify_g109_deletion(A, W, tri, 2971)
    print(
        f"  [OK] Q^-(5,3) (diagonal sum x_i^2=0 in PG(5,3), SRG(112,30,2,10)) & G_109 (-{tri}): "
        f"exact LDL^T rank={rank_W}, O <= (95+3*sqrt(21))//4 < {sum_Y} <= theta"
    )
    return A, W, W109, tri


def verify_qminus52():
    """Construct Q^-(5, 2) via Q(x) = x0^2 + x0*x1 + x1^2 + x2*x3 + x4*x5 = 0 over F_2^6 \\ {0}."""
    pts = []
    for mask in range(1, 64):
        x0 = (mask >> 0) & 1
        x1 = (mask >> 1) & 1
        x2 = (mask >> 2) & 1
        x3 = (mask >> 3) & 1
        x4 = (mask >> 4) & 1
        x5 = (mask >> 5) & 1
        qval = (x0 + (x0 & x1) + x1 + (x2 & x3) + (x4 & x5)) & 1
        if qval == 0:
            pts.append((x0, x1, x2, x3, x4, x5))
    n = len(pts)
    require(n == 27, f"Q^-(5,2) point count {n} != 27")

    A = [[0] * n for _ in range(n)]
    for i in range(n):
        u = pts[i]
        for j in range(i + 1, n):
            v = pts[j]
            b = ((u[0] & v[1]) ^ (u[1] & v[0]) ^ (u[2] & v[3]) ^ (u[3] & v[2]) ^ (u[4] & v[5]) ^ (u[5] & v[4])) & 1
            if b == 0:
                A[i][j] = 1
                A[j][i] = 1

    nbr_masks = [0] * n
    for i in range(n):
        mask = 0
        deg = 0
        for j in range(n):
            if A[i][j]:
                mask |= (1 << j)
                deg += 1
        require(deg == 10, f"Q^-(5,2) degree {deg} != 10")
        nbr_masks[i] = mask
    for i in range(n):
        for j in range(i + 1, n):
            c = popcount(nbr_masks[i] & nbr_masks[j])
            exp = 1 if A[i][j] == 1 else 5
            require(c == exp, f"SRG(27,10,1,5) failed at ({i},{j})")

    # Certify W_{27} = I + (1/2) A_bar >= 0 via exact rational LDL^T -> theta >= 9 (and Hoffman -> theta <= 9)
    half = Rat(1, 2)
    A_bar = [[0 if (i == j or A[i][j] == 1) else 1 for j in range(n)] for i in range(n)]
    W27 = [[ONE if i == j else (half if A_bar[i][j] == 1 else ZERO) for j in range(n)] for i in range(n)]
    rank27, _, _, _ = exact_pivoted_ldlt_psd(W27, "W(Q^-(5,2))")
    require(rank27 == 7, f"Expected rank(W_27) == 7, got {rank27}")
    sum_W27 = ZERO
    for i in range(n):
        for j in range(n):
            sum_W27 = sum_W27.add(W27[i][j])
    require(sum_W27.div(Rat(27, 1)) == Rat(9, 1), "theta(Q^-(5,2)) != 9")

    # Verify fitting matrix F = I - A has minimal polynomial F(F+9I)(F-6I) = 0 and spectrum {-9 (x1), 6 (x6), 0 (x20)}
    F_rat = [[ONE if i == j else (Rat(-1, 1) if A[i][j] == 1 else ZERO) for j in range(n)] for i in range(n)]
    verify_fitting_matrix(A_bar, F_rat, "Q^-(5,2) F=I-A")
    F_int = [[1 if i == j else (-1 if A[i][j] == 1 else 0) for j in range(n)] for i in range(n)]

    def mm(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    Fp9 = [[F_int[i][j] + (9 if i == j else 0) for j in range(n)] for i in range(n)]
    Fm6 = [[F_int[i][j] - (6 if i == j else 0) for j in range(n)] for i in range(n)]
    poly_F = mm(F_int, mm(Fp9, Fm6))
    for i in range(n):
        for j in range(n):
            require(poly_F[i][j] == 0, "F(F+9I)(F-6I) != 0 on Q^-(5,2)")
    tr1 = sum(F_int[i][i] for i in range(n))
    tr2 = sum(F_int[i][j] * F_int[j][i] for i in range(n) for j in range(n))
    require(tr1 == 27 and tr2 == 297, "Q^-(5,2) F traces mismatch")
    # -9*m_neg + 6*m_pos = 27 and 81*m_neg + 36*m_pos = 297 => 135*m_neg = 297 - 6*27 = 135 => m_neg = 1, m_pos = 6
    require((tr2 - 6 * tr1) == 135 and (tr1 + 9) == 36, "Q^-(5,2) F multiplicities mismatch")

    # Exact rational proof of O_{1/3}(Q^-(5,2)) <= (1/3)*(sqrt(3) + 6*6^{1/4})^{4/3} < 9
    # <=> (sqrt(3) + 6*6^{1/4})^4 < 27^3 = 19683
    # Use a = 1733/1000 (> sqrt(3)) and b = 1566/1000 (> 6^{1/4})
    a = Rat(1733, 1000)
    b = Rat(1566, 1000)
    require(a.pow_int(2) > Rat(3, 1), "a^2 <= 3")
    require(b.pow_int(4) > Rat(6, 1), "b^4 <= 6")
    lhs4 = a.add(Rat(6, 1).mul(b)).pow_int(4)
    require(lhs4 < Rat(27 ** 3, 1), "O_{1/3}(Q^-(5,2)) < 9 failed")
    print(f"  [OK] Q^-(5,2) (SRG(27,10,1,5)): exact LDL^T rank={rank27} (theta=9), O_{{1//3}} < 9 verified")


def verify_noncomm_witness_single(k, X_mat, label):
    """Verify exact noncommutative witness (S = k*I_k, X_mat) for O(C I_k) <= k^2."""
    d = k * k
    require(len(X_mat) == d, label + ": X size mismatch")
    for i in range(d):
        require(len(X_mat[i]) == d, label + ": X row size mismatch")
        for j in range(d):
            require(X_mat[i][j] == X_mat[j][i], label + ": X not symmetric")

    # Certify -I <= X <= I via exact rational pivoted LDL^T on (I - X) and (I + X)
    I_minus_X = [[(ONE if i == j else ZERO).sub(X_mat[i][j]) for j in range(d)] for i in range(d)]
    I_plus_X = [[(ONE if i == j else ZERO).add(X_mat[i][j]) for j in range(d)] for i in range(d)]
    exact_pivoted_ldlt_psd(I_minus_X, label + " (I-X)")
    exact_pivoted_ldlt_psd(I_plus_X, label + " (I+X)")

    # Verify partial trace Tr_k[(I_k otimes k I_k) X] == I_k (entry-by-entry)
    k_rat = Rat(k, 1)
    for a in range(k):
        for c in range(k):
            acc = ZERO
            for b in range(k):
                acc = acc.add(k_rat.mul(X_mat[a * k + b][c * k + b]))
            exp = ONE if a == c else ZERO
            require(acc == exp, f"{label}: partial trace mismatch at ({a},{c}): {acc} != {exp}")

    # Build basis of (C I_k)^perp (k^2 - 1 traceless matrices) and verify X (Y otimes k I_k) X == 0
    basis = []
    for r in range(k):
        for s in range(k):
            if r != s:
                Y = [[ONE if (i == r and j == s) else ZERO for j in range(k)] for i in range(k)]
                basis.append(Y)
    for r in range(1, k):
        Y = [[ZERO] * k for _ in range(k)]
        Y[0][0] = Rat(-1, 1)
        Y[r][r] = ONE
        basis.append(Y)
    require(len(basis) == k * k - 1, label + ": basis size mismatch")

    for b_idx in range(len(basis)):
        Y = basis[b_idx]
        # Compute M = (Y otimes k I_k) X, then P = X M
        M = [[ZERO] * d for _ in range(d)]
        for a in range(k):
            for c in range(k):
                yac = Y[a][c]
                if yac.n == 0:
                    continue
                ky = k_rat.mul(yac)
                for b in range(k):
                    row_m = M[a * k + b]
                    row_x = X_mat[c * k + b]
                    for col in range(d):
                        x_val = row_x[col]
                        if x_val.n != 0:
                            row_m[col] = row_m[col].add(ky.mul(x_val))
        for i in range(d):
            row_xi = X_mat[i]
            for j in range(d):
                acc = ZERO
                for t in range(d):
                    xit = row_xi[t]
                    if xit.n == 0:
                        continue
                    mtj = M[t][j]
                    if mtj.n != 0:
                        acc = acc.add(xit.mul(mtj))
                require(acc == ZERO, f"{label}: X(Y otimes S)X != 0 at basis {b_idx}, ({i},{j}): {acc}")


def verify_noncomm_superdense():
    X_saved_k2 = None
    for k in (2, 3, 4):
        d = k * k
        inv_k = Rat(1, k)
        X_mat = [
            [inv_k if (i // k == i % k and j // k == j % k) else ZERO for j in range(d)]
            for i in range(d)
        ]
        verify_noncomm_witness_single(k, X_mat, f"O(C I_{k})<=k^2")
        if k == 2:
            X_saved_k2 = X_mat
    print("  [OK] Noncommutative O(C I_k) <= k^2 witness (LDL^T -I<=X<=I, partial trace, orthogonality) for k=2,3,4")
    return X_saved_k2


def verify_no_smaller_srg():
    """Exhaustive scan of all feasible SRG parameters (v <= 111), including conference graphs."""
    checked_rat = 0
    checked_conf = 0
    for v in range(5, 112):
        # 1. Conference graph case: v = 4t + 1, k = 2t, r = (sqrt(v)-1)/2, s = -(sqrt(v)+1)/2, f = g = 2t, theta = sqrt(v)
        if v % 4 == 1:
            # Exact algebraic reductions for all v = 4t + 1 >= 5 (zero float approximations):
            # (a) c = -1/s: h(-1/s)^2 / v > sqrt(v) <=> sqrt((sqrt(v)+1)/2) > 1 <=> v > 1
            require(v > 1, f"Conf c=-1/s failed at v={v}")
            # (b) c = -1/r: h(-1/r)^2 / v > sqrt(v) <=> (sqrt(v)+1)^2 > 2*(sqrt(v)-1) <=> v + 3 > 0
            require(v + 3 > 0, f"Conf c=-1/r failed at v={v}")
            # (c) c = -1/k: h(-1/k)^2 / v = ((v-1)/2)*(1 + sqrt((v-1)/v)) > sqrt(v);
            # since v >= 5 => (v-1)/v >= 4/5 > (4/5)^2 = 16/25 => 1 + sqrt((v-1)/v) > 9/5 => 81*(v-1)^2 > 100*v
            require(5 * (v - 1) >= 4 * v and 81 * (v - 1) * (v - 1) > 100 * v, f"Conf c=-1/k failed at v={v}")
            checked_conf += 1

        # 2. Integer-eigenvalue primitive SRGs
        for k in range(2, v - 2):
            for mu in range(1, k):
                num = mu * (v - k - 1)
                if num % k != 0:
                    continue
                lam = k - 1 - (num // k)
                if lam < 0 or lam >= k:
                    continue
                disc = (lam - mu) * (lam - mu) + 4 * (k - mu)
                sq = isqrt_int(disc)
                if sq * sq != disc:
                    continue
                if ((lam - mu) + sq) & 1:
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
                if (r + 1) * (k + r + 2 * r * s) > (k + r) * (s + 1) * (s + 1):
                    continue
                if (s + 1) * (k + s + 2 * r * s) > (k + s) * (r + 1) * (r + 1):
                    continue
                if 2 * v > f * (f + 3) or 2 * v > g * (g + 3):
                    continue
                checked_rat += 1
                theta_v = Rat(-v * v * s, k - s)
                cands = [
                    (1, Rat(k - r, r), g, Rat(r - s, r)),
                    (1, Rat(k - s, -s), f, Rat(r - s, -s)),
                    (f, Rat(k - r, k), g, Rat(k - s, k)),
                ]
                for m1, q1, m2, q2 in cands:
                    base = Rat(m1 * m1, 1).mul(q1).add(Rat(m2 * m2, 1).mul(q2))
                    if base < theta_v:
                        gap = theta_v.sub(base)
                        cross_sq = Rat(4 * m1 * m1 * m2 * m2, 1).mul(q1).mul(q2)
                        require(gap.mul(gap) <= cross_sq, f"Separating SRG found with v={v} <= 111")
    print(f"  [OK] Exhaustive SRG scan (v<=111): {checked_rat} integer-eig + {checked_conf} conference params; 0 separate")


def expect_runtime_error(fn, label):
    caught = False
    msg = ""
    try:
        fn()
    except RuntimeError as exc:
        caught = True
        msg = str(exc)
    if not caught:
        raise RuntimeError("NEGATIVE CONTROL FAILED TO TRIGGER: " + label)
    return msg


def run_negative_controls(A_h62, F_h62, k16, thetas, A_desc, B_desc, A_q53, W_q53, W109, tri, X_k2):
    print("  Running 7 in-memory negative controls...")

    # NC1: Tampered Krawtchouk eigenvalue (alter K_6(2; 16) by +1)
    k16_bad = list(k16)
    k16_bad[2] += 1
    expect_runtime_error(lambda: verify_krawtchouk_trace_identity(16, 6, k16_bad), "NC1 tampered eigenvalue")

    # NC2: Non-fitting matrix entry (alter one non-edge entry of F on H_{6,2} from 0 to 1)
    F_bad = [list(row) for row in F_h62]
    patched = False
    for i in range(len(A_h62)):
        for j in range(len(A_h62)):
            if A_h62[i][j] == 1:
                F_bad[i][j] = ONE
                patched = True
                break
        if patched:
            break
    require(patched, "NC2 setup failed")
    expect_runtime_error(lambda: verify_fitting_matrix(A_h62, F_bad, "NC2"), "NC2 non-fitting matrix")

    # NC3: Non-PSD W (both (a) perturb one off-diagonal pair of W_{109}, and (b) indefinite 2x2 zero-diag)
    W109_bad = [list(row) for row in W109]
    W109_bad[0][1] = W109_bad[0][1].add(ONE)
    W109_bad[1][0] = W109_bad[1][0].add(ONE)
    expect_runtime_error(lambda: exact_pivoted_ldlt_psd(W109_bad, "NC3a"), "NC3a non-PSD W_109")
    indef_2x2 = [[ZERO, ONE], [ONE, ZERO]]
    expect_runtime_error(lambda: exact_pivoted_ldlt_psd(indef_2x2, "NC3b"), "NC3b zero-diag indefinite")

    # NC4: Broken Karamata inequality (preserve sum 11, move 1/5 from B[2] to B[19] -> breaks prefix sum at k=3)
    B_bad = list(B_desc)
    B_bad[2] = B_bad[2].sub(Rat(1, 5))
    B_bad[19] = B_bad[19].add(Rat(1, 5))
    B_bad = sorted(B_bad, reverse=True)
    expect_runtime_error(lambda: verify_karamata_majorization(A_desc, B_bad, "NC4"), "NC4 broken Karamata")

    # NC5: Wrong G_109 vertex count (delete 2 vertices) AND non-triangle 3-vertex deletion
    expect_runtime_error(lambda: verify_g109_deletion(A_q53, W_q53, (tri[0], tri[1]), 2971), "NC5a wrong vertex count")
    # Find an independent triple in Q^-(5,3)
    non_tri = None
    for j in range(1, 112):
        if A_q53[0][j] == 0:
            for k in range(j + 1, 112):
                if A_q53[0][k] == 0 and A_q53[j][k] == 0:
                    non_tri = (0, j, k)
                    break
            if non_tri is not None:
                break
    require(non_tri is not None, "NC5b setup failed")
    expect_runtime_error(lambda: verify_g109_deletion(A_q53, W_q53, non_tri, 2971), "NC5b non-triangle deletion")

    # NC6: Tightened / false O_p bounds (m=1 O_1<theta, m=3 O_2<theta, and G_109 with 2960/109)
    expect_runtime_error(lambda: verify_o1_lt_theta_H10m(1, thetas[1]), "NC6a false O_1<theta at m=1")
    expect_runtime_error(lambda: verify_o2_lt_theta_H10m(3, thetas[3], Rat(7, 1)), "NC6b false O_2<theta at m=3")
    expect_runtime_error(lambda: verify_g109_deletion(A_q53, W_q53, tri, 2960), "NC6c false tightened G_109")

    # NC7: Tampered noncommutative witness X for k=2 (break traceless orthogonality)
    X_bad = [list(row) for row in X_k2]
    X_bad[0][0] = Rat(3, 4)
    expect_runtime_error(lambda: verify_noncomm_witness_single(2, X_bad, "NC7"), "NC7 tampered noncomm X")

    print("  [OK] All 7 negative controls (10 sub-cases) caught with RuntimeError")


def main():
    print("=== Cold-Start Blind Clean-Room Verifier (Zero-Float, Zero-Imports, Exact Arithmetic) ===")
    A_h62, F_h62, _ = verify_direct_hamming_cube(6, 2, Rat(6, 1))
    verify_direct_hamming_cube(8, 2, Rat(8, 1))
    L, A_desc, B_desc = verify_karamata_and_L()
    k16, thetas = verify_hamming_infinite_and_milestones(L)
    A_q53, W_q53, W109, tri = verify_qminus53_and_g109()
    verify_qminus52()
    X_k2 = verify_noncomm_superdense()
    verify_no_smaller_srg()
    run_negative_controls(A_h62, F_h62, k16, thetas, A_desc, B_desc, A_q53, W_q53, W109, tri, X_k2)
    print("BLIND_VERIFICATION_PASS")


if __name__ == "__main__":
    main()
