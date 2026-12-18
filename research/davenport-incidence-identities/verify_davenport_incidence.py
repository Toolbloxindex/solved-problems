"""
Exact, float-free, ast.Div-free verification script for:
  "Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-p Exactness,
   and Exact Thresholds for Elementary Abelian 2-Groups"
(building on Pop, Rad, and Turcas, arXiv:2611.20197v1).

Requires Python 3.10+ (uses int.bit_count). Uses Python stdlib only
(fractions, itertools, math) with exact integer and rational arithmetic.
Contains zero float literals, zero ast.Div operators, and zero assert statements.
"""

import itertools
from fractions import Fraction
from math import comb


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def is_power_of_two(n):
    return n > 0 and (n & (n - 1)) == 0


def exact_det_and_solve(mat_rows, rhs):
    """Exact Gauss-Jordan elimination over Q using Fraction arithmetic.
    Returns (det, sol) for an n x n invertible system."""
    n = len(mat_rows)
    aug = [list(mat_rows[r]) + [rhs[r]] for r in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv != -1, "matrix is singular")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        pv = aug[col][col]
        det = det * pv
        inv_pv = Fraction(pv.denominator, pv.numerator)
        aug[col] = [val * inv_pv for val in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [aug[r][c] - factor * aug[col][c] for c in range(n + 1)]
    sol = [aug[r][n] for r in range(n)]
    return det, sol


def check_identity_over_ring(N, weights_by_mask, t, mod=0):
    """Verify exact I_t-identity moments for weights_by_mask (dict mask -> int).
    If mod == 0, verifies over Z; otherwise verifies modulo mod."""
    tot = sum(weights_by_mask.values())
    if mod:
        tot = tot % mod
    require(tot == 1, f"total weight {tot} != 1 (mod={mod})")
    items = list(weights_by_mask.items())
    for k in range(1, t + 1):
        for comb_idx in itertools.combinations(range(N), k):
            jmask = 0
            for idx in comb_idx:
                jmask |= (1 << idx)
            s = 0
            for emask, w in items:
                if (emask & jmask) == jmask:
                    s += w
            if mod:
                s = s % mod
            require(s == 0, f"nonzero moment {s} at J={comb_idx} (mod={mod})")


def has_identity_mod_p_general(seq, add_fn, zero_elem, t, p):
    """Check if seq has an I_t-identity over F_p via Gaussian elimination."""
    N = len(seq)
    sums = [zero_elem] * (1 << N)
    zsets = []
    for i in range(N):
        bit = 1 << i
        e = seq[i]
        for mask in range(bit):
            s = add_fn(sums[mask], e)
            sums[mask | bit] = s
            if s == zero_elem:
                zsets.append(mask | bit)
    J_list = []
    for k in range(1, t + 1):
        for comb_idx in itertools.combinations(range(N), k):
            m = 0
            for idx in comb_idx:
                m |= (1 << idx)
            J_list.append(m)
    J_list.append(0)
    num_rows = len(J_list)
    basis = {}
    for E in zsets:
        v = [1 if (E & J) == J else 0 for J in J_list]
        for piv in sorted(basis.keys()):
            val = v[piv]
            if val:
                bv = basis[piv]
                for r in range(piv, num_rows):
                    if bv[r]:
                        v[r] = (v[r] - val * bv[r]) % p
        piv = -1
        for r in range(num_rows):
            if v[r]:
                piv = r
                break
        if piv == num_rows - 1:
            return True
        if piv != -1:
            inv = pow(v[piv], p - 2, p)
            basis[piv] = [(x * inv) % p for x in v]
    return False


def build_hamming_generator_columns(m):
    """Build columns v_1, ..., v_{2^m - 1} in F_2^{k_m} (as k_m-bit integers)
    of a generator matrix G_m of the [2^m - 1, 2^m - 1 - m, 3] binary Hamming code
    dual to H_m with columns h_j = j (so h_1 = e_1, h_2 = e_2, h_3 = e_1 + e_2)."""
    nm = (1 << m) - 1
    km = nm - m
    # Pivot columns are powers of 2: 1, 2, 4, ..., 2^{m-1}.
    # Non-pivot columns are the remaining km integers in 1..nm.
    pivots = [1 << b for b in range(m)]
    non_pivots = [j for j in range(1, nm + 1) if not is_power_of_two(j)]
    require(len(non_pivots) == km, "non-pivot count mismatch")
    # Row r of G_m (0 <= r < km) corresponds to non_pivots[r]:
    # it has a 1 at column non_pivots[r], and for each bit b of non_pivots[r]
    # a 1 at pivot column (1 << b), so H_m * row^T = non_pivots[r] XOR non_pivots[r] = 0.
    cols = [0] * nm
    for r, np_col in enumerate(non_pivots):
        bit_r = 1 << r
        cols[np_col - 1] |= bit_r
        for b in range(m):
            if (np_col >> b) & 1:
                cols[(1 << b) - 1] |= bit_r
    # Verify H_m * G_m^T == 0 over F_2 (each row r of G_m is in ker(H_m))
    for r in range(km):
        h_dot = 0
        for j in range(1, nm + 1):
            if (cols[j - 1] >> r) & 1:
                h_dot ^= j
        require(h_dot == 0, f"H_m * G_m^T != 0 on row {r}")
    # Verify rank(G_m) == km by confirming the non-pivot columns form the identity matrix
    for r, np_col in enumerate(non_pivots):
        require(cols[np_col - 1] == (1 << r), f"G_m non-pivot column {np_col} != e_{r}")
    return cols


def verify_theorem_1():
    print("=== [1] Verifying Theorem 1 (Iterated Transfer, Characteristic-p Exactness, Non-Homocyclic Sharpness) ===")
    # 1(1) Toy instance of iterated p-characteristic transfer on Q + H = C_3 + C_2 (p=2, D(H)-1=1, s=1).
    # Nine copies of 1 in C_3 form 3 disjoint zero triples, giving an integral I_2-identity on Q.
    v_seq = [1, 0, 1, 1, 1, 0, 1, 0, 1]
    N = 9
    blocks = [0b000000111, 0b000111000, 0b111000000]
    w_Q = {}
    for k in range(1, 4):
        sign = 1 if (k % 2 == 1) else -1
        for cb in itertools.combinations(blocks, k):
            m = 0
            for b in cb:
                m |= b
            w_Q[m] = sign
    check_identity_over_ring(N, w_Q, 2, mod=0)
    w_QH = {}
    for emask, w in w_Q.items():
        vsum = 0
        for i in range(N):
            if (emask >> i) & 1:
                vsum = (vsum + v_seq[i]) % 2
        if vsum == 0:
            w_QH[emask] = w % 2
    check_identity_over_ring(N, w_QH, 1, mod=2)
    print("  1(1) Toy instance of iterated F_2-transfer on C_3 + C_2 (I_2 -> I_1): PASS")

    # 1(2) Exact kappa_t(H; F_p) = D(H) + t checked exhaustively on small p-groups.
    xor_add = lambda a, b: a ^ b
    for t in range(4):
        lb_seq = [1, 2] + [0] * t
        require(not has_identity_mod_p_general(lb_seq, xor_add, 0, t, 2), f"C_2^2 lb failed at t={t}")
    for t in range(3):
        L = 3 + t
        cnt = 0
        for seq in itertools.combinations_with_replacement([0, 1, 2, 3], L):
            require(has_identity_mod_p_general(seq, xor_add, 0, t, 2), f"C_2^2 ub failed at t={t}, seq={seq}")
            cnt += 1
        print(f"  1(2) Exhaustive kappa_{t}(C_2^2; F_2) = {L}: {cnt} multisets PASS")

    add4 = lambda a, b: (a + b) % 4
    for t in range(3):
        lb_seq = [1, 1, 1] + [0] * t
        require(not has_identity_mod_p_general(lb_seq, add4, 0, t, 2), f"C_4 lb failed at t={t}")
        L = 4 + t
        cnt = 0
        for seq in itertools.combinations_with_replacement([0, 1, 2, 3], L):
            require(has_identity_mod_p_general(seq, add4, 0, t, 2), f"C_4 ub failed at t={t}, seq={seq}")
            cnt += 1
        print(f"  1(2) Exhaustive kappa_{t}(C_4; F_2) = {L}: {cnt} multisets PASS")

    add3 = lambda a, b: (a + b) % 3
    for t in range(3):
        lb_seq = [1, 1] + [0] * t
        require(not has_identity_mod_p_general(lb_seq, add3, 0, t, 3), f"C_3 lb failed at t={t}")
        L = 3 + t
        cnt = 0
        for seq in itertools.combinations_with_replacement([0, 1, 2], L):
            require(has_identity_mod_p_general(seq, add3, 0, t, 3), f"C_3 ub failed at t={t}, seq={seq}")
            cnt += 1
        print(f"  1(2) Exhaustive kappa_{t}(C_3; F_3) = {L}: {cnt} multisets PASS")

    # 1(4) Non-homocyclic sharpness determinant det(comb(m*k, j)) = m^(t(t+1)//2) for m in {4,6,8}, t=0..5.
    for m in (4, 6, 8):
        for t in range(6):
            mat = [[Fraction(comb(m * k, j)) for j in range(t + 1)] for k in range(t + 1)]
            rhs = [Fraction(1 if k == 0 else 0) for k in range(t + 1)]
            det, _ = exact_det_and_solve(mat, rhs)
            expected = Fraction(m ** (t * (t + 1) // 2))
            require(abs(det) == expected, f"Thm 1(4) det mismatch m={m}, t={t}")
    print("  1(4) Binomial determinant m^(t(t+1)//2) for m in {4,6,8}, t=0..5: PASS")


def verify_theorem_2():
    print("\n=== [2] Verifying Theorem 2 (Cyclotomic-Fourier & Covering-Radius Criterion) ===")
    # 2(1) Cyclotomic-Fourier over C_3^3 (m=3) at N=10, t=1 on a doubled 5-cap.
    cap5 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 2, 2)]
    U10 = cap5 + cap5
    b10 = (0, 0, 0, 0, 0, 0, 1, 1, 2, 1)
    for a0 in range(3):
        for a1 in range(3):
            for a2 in range(3):
                agrees = 0
                for j in range(10):
                    u = U10[j]
                    val = (a0 * u[0] + a1 * u[1] + a2 * u[2]) % 3
                    if val == b10[j]:
                        agrees += 1
                require(agrees >= 2, f"C_3^3 agreement failed for char {(a0, a1, a2)}")
    pi3 = {0: 1, 1: 0, 2: -1}
    w_c33 = {}
    for mask in range(1, 1 << 10):
        s0 = 0
        s1 = 0
        s2 = 0
        bsum = 0
        sz = 0
        for j in range(10):
            if (mask >> j) & 1:
                u = U10[j]
                s0 = (s0 + u[0]) % 3
                s1 = (s1 + u[1]) % 3
                s2 = (s2 + u[2]) % 3
                bsum = (bsum + b10[j]) % 3
                sz += 1
        if s0 == 0 and s1 == 0 and s2 == 0:
            sign = 1 if (sz % 2 == 1) else -1
            w = sign * pi3[(-bsum) % 3]
            if w != 0:
                w_c33[mask] = w
    check_identity_over_ring(10, w_c33, 1, mod=0)
    print(f"  2(1) Cyclotomic-Fourier integral I_1-identity on C_3^3 (N=10, {len(w_c33)} nonzero weights in {{-1,1}}): PASS")

    # 2(1) Concrete cyclotomic-Fourier verification over C_4 (m=4) at N=8, t=1.
    sp_c4_lhs = 4 * (3**10 + 10 * (3**9))
    sp_c4_rhs = 4**10
    require(sp_c4_lhs < sp_c4_rhs, "C_4 sphere packing at N=10 failed")
    U8_c4 = [1, 1, 1, 1, 1, 1, 1, 1]
    b8_c4 = (0, 0, 1, 1, 2, 2, 3, 3)
    for a in range(4):
        agrees = sum(1 for j in range(8) if (a * U8_c4[j]) % 4 == b8_c4[j])
        require(agrees >= 2, f"C_4 agreement failed for a={a}")
    pi4 = {0: 1, 1: 0, 2: -1, 3: 0}
    w_c4 = {}
    for mask in range(1, 1 << 8):
        s = 0
        bsum = 0
        sz = 0
        for j in range(8):
            if (mask >> j) & 1:
                s = (s + U8_c4[j]) % 4
                bsum = (bsum + b8_c4[j]) % 4
                sz += 1
        if s == 0:
            sign = 1 if (sz % 2 == 1) else -1
            w = sign * pi4[(-bsum) % 4]
            if w != 0:
                w_c4[mask] = w
    check_identity_over_ring(8, w_c4, 1, mod=0)
    print(f"  2(1) Cyclotomic-Fourier integral I_1-identity on C_4 (N=8, {len(w_c4)} nonzero weights): PASS")

    # 2(2) Exact Sphere-Packing inequalities for C_2^3 (t=1, N=6) and C_2^4 (t=1, N=8 and t=2, N=10).
    require(8 * (1 + 6) == 56 and 56 < 64, "C_2^3 sphere packing failed")
    require(16 * (1 + 8) == 144 and 144 < 256, "C_2^4 t=1 sphere packing failed")
    require(16 * (1 + 10 + comb(10, 2)) == 896 and 896 < 1024, "C_2^4 t=2 sphere packing failed")
    print("  2(2) Exact Sphere-Packing inequalities for C_2^3 (56<64) and C_2^4 (144<256, 896<1024): PASS")


def verify_theorem_3():
    print("\n=== [3] Verifying Theorem 3 (Hamming-Simplex 4t x 4t Determinant & Exact kappa_1(C_2^r; K)) ===")
    # 3(1a) Exact 4-state partition of binary simplex code S_m for m in {3, 4, 5, 6}.
    for m in (3, 4, 5, 6):
        q = 1 << (m - 2)
        nm = (1 << m) - 1
        states = set()
        for ell in range(1 << m):
            y_par = (ell & 1).bit_count() & 1
            a = ((ell & 2).bit_count() & 1) + ((ell & 3).bit_count() & 1)
            w = sum(((ell & v).bit_count() & 1) for v in range(4, nm + 1))
            states.add((y_par, a, w))
        expected_states = {(0, 0, 0), (1, 1, 2 * q - 2), (0, 2, 2 * q - 2), (0, 0, 2 * q)}
        require(states == expected_states, f"Simplex state mismatch at m={m}")
    print("  3(1a) Exact 4-state simplex code partition for m in {3,4,5,6}: PASS")

    # 3(1b) Exact determinant |det(M_{m,t})| = 2^(2t^2 + (m-3)t + 1) and Z[1/2]-solvability.
    hamming_cols = {
        3: build_hamming_generator_columns(3),
        4: build_hamming_generator_columns(4),
    }
    for m in (3, 4, 5, 6):
        q = 1 << (m - 2)
        for t in range(1, 6):
            cols = (
                [(0, j) for j in range(t + 1)]
                + [(1, j) for j in range(t)]
                + [(2, j) for j in range(t)]
                + [(3, j) for j in range(t - 1)]
            )
            pts = (
                [(0, 0, 2 * k) for k in range(t)]
                + [(1, 2 * q - 2, 2 * k + 1) for k in range(t)]
                + [(2, 2 * q - 2, 2 * k) for k in range(t)]
                + [(0, 2 * q, 2 * k) for k in range(t)]
            )
            def ev(f, j, a, w, y):
                v = 1 if f == 0 else (a if f == 1 else (w if f == 2 else comb(a, 2)))
                return Fraction(v * comb(y, j))
            mat = [[ev(f, j, a, w, y) for (f, j) in cols] for (a, w, y) in pts]
            rhs = [Fraction(1 if i == 0 else 0) for i in range(4 * t)]
            det, sol = exact_det_and_solve(mat, rhs)
            exp2 = 2 * t * t + (m - 3) * t + 1
            require(abs(det) == Fraction(1 << exp2), f"det mismatch m={m}, t={t}")
            for val in sol:
                require(is_power_of_two(val.denominator), f"non-power-of-2 denom {val} at m={m}, t={t}")

            # Direct group-sum verification of the separator P(z) over ALL 2^N subsets of U_{m,t}
            # for m=3, t in {1, 2, 3} (N=7, 9, 11) and m=4, t=1 (N=15, 32768 subsets).
            if (m == 3 and t in (1, 2, 3)) or (m == 4 and t == 1):
                gcols = hamming_cols[m]
                ny = 2 * t - 1
                seq = [gcols[0]] * ny + gcols[1:]
                N = len(seq)
                sums = [0] * (1 << N)
                for idx in range(N):
                    bit = 1 << idx
                    val_i = seq[idx]
                    for mask in range(bit):
                        sums[mask | bit] = sums[mask] ^ val_i
                zero_count = 0
                y_mask = (1 << ny) - 1
                for mask in range(1 << N):
                    if sums[mask] == 0:
                        y_val = (mask & y_mask).bit_count()
                        a_val = ((mask >> ny) & 3).bit_count()
                        w_val = (mask >> (ny + 2)).bit_count()
                        pval = Fraction(0)
                        for c_idx, (f, j) in enumerate(cols):
                            pval += sol[c_idx] * ev(f, j, a_val, w_val, y_val)
                        if mask == 0:
                            require(pval == 1, f"P(0) != 1 for m={m}, t={t}")
                        else:
                            require(pval == 0, f"P(1_E) != 0 for m={m}, t={t}, mask={mask}")
                            zero_count += 1
                expected_zcount = (1 << (2 * t - 2 + m)) - 1
                require(zero_count == expected_zcount, f"zero count {zero_count} != {expected_zcount} for m={m}, t={t}")
                print(
                    f"  3(1b) Direct group-sum separator check on ALL {zero_count} nonempty zero sets"
                    f" of U_{{{m},{t}}} (N={N}, 2^N={1 << N} subsets): PASS"
                )
    print("  3(1b) Exact |det(M_{m,t})| = 2^(2t^2+(m-3)t+1) and Z[1/2]-solvability for m=3..6, t=1..5: PASS")

    # 3(2) Exact kappa_1(C_2^r; K) = r + m(r) + 1 = min{N : 2^r(N+1) < 2^N} for r = 1..100.
    for r in range(1, 101):
        m = 2
        while (1 << (m + 1)) - (m + 1) - 1 <= r:
            m += 1
        require((1 << m) - m - 1 <= r <= (1 << (m + 1)) - m - 3, f"m(r) range failed at r={r}")
        N_formula = r + m + 1
        N_min = 1
        while (1 << r) * (N_min + 1) >= (1 << N_min):
            N_min += 1
        require(N_formula == N_min, f"kappa_1 formula mismatch at r={r}: {N_formula} vs {N_min}")
    print("  3(2) Exact kappa_1(C_2^r; K) = r + m(r) + 1 = min{N : 2^r(N+1) < 2^N} for r=1..100: PASS")


def build_c24_binary_identity(seq, t):
    """Find a valid covering-radius vector b in F_2^N and return the explicit
    integral {+-1} I_t-identity dict {mask: +-1} for seq over C_2^4."""
    N = len(seq)
    cws = []
    for ell in range(16):
        cw = 0
        for j in range(N):
            if (ell & seq[j]).bit_count() & 1:
                cw |= (1 << j)
        cws.append(cw)
    b_good = -1
    for b in range(1 << N):
        ok = True
        for cw in cws:
            if N - (b ^ cw).bit_count() < t + 1:
                ok = False
                break
        if ok:
            b_good = b
            break
    require(b_good != -1, f"No covering-radius vector found for N={N}, t={t}")
    weights = {}
    sums = [0] * (1 << N)
    for i in range(N):
        bit = 1 << i
        e = seq[i]
        for mask in range(bit):
            s = sums[mask] ^ e
            sums[mask | bit] = s
            if s == 0:
                em = mask | bit
                exp_sign = (em.bit_count() + 1 + (em & b_good).bit_count()) & 1
                weights[em] = -1 if exp_sign else 1
    return b_good, weights


def verify_theorem_4():
    print("\n=== [4] Verifying Theorem 4 (Exact Rank-4 Integral Hierarchy for C_2^4) ===")
    def apply_mat(mat, x):
        res = 0
        if x & 1: res ^= mat[0]
        if x & 2: res ^= mat[1]
        if x & 4: res ^= mat[2]
        if x & 8: res ^= mat[3]
        return res

    gens = [(2, 1, 4, 8), (2, 4, 8, 1), (3, 2, 4, 8)]
    gen_perms = [[apply_mat(g, x) for x in range(16)] for g in gens]

    def get_comp_orbits(comp_size):
        seen = set()
        orbits = []
        for cb in itertools.combinations(range(1, 16), comp_size):
            mask = 0
            for x in cb:
                mask |= (1 << x)
            if mask in seen:
                continue
            queue = [mask]
            seen.add(mask)
            while queue:
                cur = queue.pop()
                for perm in gen_perms:
                    nxt = 0
                    m = cur
                    while m:
                        lsb = m & -m
                        bit = lsb.bit_length() - 1
                        nxt |= (1 << perm[bit])
                        m ^= lsb
                    if nxt not in seen:
                        seen.add(nxt)
                        queue.append(nxt)
            orbits.append(cb)
        return orbits

    # 4(1a) Exhaustive verification of ALL short-zero-free GL_4(F_2)-orbits at N=8, 10, 12, 13.
    all_nz = set(range(1, 16))
    for N, t in [(8, 1), (10, 2), (12, 3), (13, 4)]:
        comp_orbs = get_comp_orbits(15 - N)
        orbs = [tuple(sorted(all_nz - set(c))) for c in comp_orbs]
        for idx, seq in enumerate(orbs):
            cws = []
            for ell in range(16):
                cw = 0
                for j in range(N):
                    if (ell & seq[j]).bit_count() & 1:
                        cw |= (1 << j)
                cws.append(cw)
            if N >= 12:
                b_good = 0
                for cw in cws:
                    agrees = N - cw.bit_count()
                    require(agrees >= t + 1, f"Hyperplane-Fourier failed at N={N}, t={t}, orb={idx}")
            else:
                b_good = -1
                for b in range(1 << N):
                    ok = True
                    for cw in cws:
                        if N - (b ^ cw).bit_count() < t + 1:
                            ok = False
                            break
                    if ok:
                        b_good = b
                        break
                require(b_good != -1, f"No covering-radius vector found for N={N}, t={t}, orb={idx}")
            weights = {}
            sums = [0] * (1 << N)
            for i in range(N):
                bit = 1 << i
                e = seq[i]
                for mask in range(bit):
                    s = sums[mask] ^ e
                    sums[mask | bit] = s
                    if s == 0:
                        em = mask | bit
                        exp_sign = (em.bit_count() + 1 + (em & b_good).bit_count()) & 1
                        weights[em] = -1 if exp_sign else 1
            check_identity_over_ring(N, weights, t, mod=0)
        print(
            f"  4(1a) C_2^4 N={N:2d}, t={t}: ALL {len(orbs)} short-zero-free GL_4-orbits"
            f" verified with explicit integral {{+-1}} I_{t}-identities: PASS"
        )

    # 4(1b) Concrete verification of the short-zero lifting step (Lemma 2.1(2)) at N=12, t=3:
    # (i) Repeated element (|B|=2): B = {10, 11} with u_10 = u_11 = 15, remainder U' of length 10.
    # (ii) Zero element (|B|=1): B = {11} with u_11 = 0, remainder U' of length 11 (uses 10-term subseq).
    rem10 = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10)
    _, w_rem10 = build_c24_binary_identity(rem10, 2)
    check_identity_over_ring(10, w_rem10, 2, mod=0)

    # Case (i): seq = rem10 + (15, 15), B_mask = (1 << 10) | (1 << 11)
    seq_rep = rem10 + (15, 15)
    B_rep = (1 << 10) | (1 << 11)
    w_lift_rep = {B_rep: 1}
    for em, w in w_rem10.items():
        w_lift_rep[em] = w
        w_lift_rep[em | B_rep] = -w
    # Verify every weighted mask is genuinely a zero-sum subset of seq_rep
    for em in w_lift_rep:
        s = 0
        for j in range(12):
            if (em >> j) & 1:
                s ^= seq_rep[j]
        require(s == 0, f"lifted mask {em} not zero-sum in seq_rep")
    check_identity_over_ring(12, w_lift_rep, 3, mod=0)

    # Case (ii): seq = rem10 + (15, 0), B_mask = (1 << 11), extending w_rem10 by zero weights on index 10
    seq_zero = rem10 + (15, 0)
    B_zero = 1 << 11
    w_lift_zero = {B_zero: 1}
    for em, w in w_rem10.items():
        w_lift_zero[em] = w
        w_lift_zero[em | B_zero] = -w
    for em in w_lift_zero:
        s = 0
        for j in range(12):
            if (em >> j) & 1:
                s ^= seq_zero[j]
        require(s == 0, f"lifted mask {em} not zero-sum in seq_zero")
    check_identity_over_ring(12, w_lift_zero, 3, mod=0)
    print(
        "  4(1b) Short-zero lifting (Lemma 2.1(2)) at N=12, t=3 for |B|=2 (repeat) and |B|=1 (zero): PASS"
    )


def verify_theorem_5():
    print("\n=== [5] Verifying Theorem 5 (General Rank-r C_2^r Constants c_r and Square-Root Bound) ===")
    # Exact rational bracket for 2*ln(2): 1386294/1000000 < 2*ln(2) < 1386296/1000000.
    expected_cr = {
        2: 3,
        3: 4,
        4: 6,
        5: 10,
        6: 16,
        7: 26,
        8: 41,
        9: 63,
        10: 96,
        11: 145,
        12: 219,
    }
    # 5(1) Exact Pascal monotonicity identity (Lemma 7.1) for c=2..9, t=0..9.
    for c_test in range(2, 10):
        for t_test in range(0, 10):
            N_test = 2 * t_test + c_test
            lhs_m = sum(comb(N_test + 2, k) for k in range(t_test + 2)) - 4 * sum(
                comb(N_test, k) for k in range(t_test + 1)
            )
            rhs_m = comb(N_test, t_test + 1) - comb(N_test, t_test)
            require(lhs_m == rhs_m and rhs_m > 0, f"monotonicity identity failed at c={c_test}, t={t_test}")
    print("  5(1) Exact Pascal monotonicity identity (Lemma 7.1) verified for c=2..9, t=0..9: PASS")

    def binom_tail_sum(N, t):
        s = 1
        cur = 1
        for k in range(1, t + 1):
            cur = (cur * (N - k + 1)) // k
            s += cur
        return s

    print(f"  {'r':>2} | {'D(C_2^r)':>8} | {'eta=2^r':>7} | {'c_r':>4} | {'sqrt-bound':>10} | {'D*-excess':>9}")
    for r in range(2, 13):
        c = r + 1
        while True:
            t_max = (1 << (r - 1)) - c
            if t_max < 1:
                break
            N_max = 2 * t_max + c
            if (1 << r) * binom_tail_sum(N_max, t_max) < (1 << N_max):
                break
            c += 1
        if r <= 9:
            for t in range(1, (1 << (r - 1)) - c + 1):
                N = 2 * t + c
                require((1 << r) * binom_tail_sum(N, t) < (1 << N), f"all-t check failed r={r}, c={c}, t={t}")
        if c > r + 1:
            t_prev = (1 << (r - 1)) - (c - 1)
            N_prev = 2 * t_prev + (c - 1)
            require((1 << r) * binom_tail_sum(N_prev, t_prev) >= (1 << N_prev), f"minimality check failed at r={r}")
        b_lo = 1
        while 1000000 * b_lo * b_lo < 1386294 * r * (1 << r):
            b_lo += 1
        b_hi = 1
        while 1000000 * b_hi * b_hi < 1386296 * r * (1 << r):
            b_hi += 1
        require(b_lo == b_hi, f"sqrt bracket ambiguous at r={r}: {b_lo} vs {b_hi}")
        require(c <= b_hi, f"c_r={c} exceeded sqrt bound {b_hi} at r={r}")
        require(c == expected_cr[r], f"c_{r} mismatch: got {c}, expected {expected_cr[r]}")
        print(f"  {r:2d} | {r + 1:8d} | {1 << r:7d} | {c:4d} | {b_hi:10d} | {c - (r + 1):+9d}")


def main():
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    verify_theorem_4()
    verify_theorem_5()
    print("\nALL FINITE VERIFICATIONS PASSED WITH EXACT ARITHMETIC.")


if __name__ == "__main__":
    main()
