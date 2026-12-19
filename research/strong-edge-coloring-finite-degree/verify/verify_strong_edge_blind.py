#!/usr/bin/env python3
"""
Clean-Room Independent Exact-Arithmetic Verifier for Strong Edge Coloring at Finite Maximum Degree.
Standard library Python 3.10+ only. Strictly exact integers and fractions.Fraction.
"""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, isqrt
import random


def ceil_mesh(val, scale):
    """Exact upward rounding of Fraction val to a multiple of 1/scale."""
    n = val.numerator * scale
    d = val.denominator
    q, r = divmod(n, d)
    if r > 0:
        q += 1
    return Q(q, scale)


def floor_mesh(val, scale):
    """Exact downward rounding of Fraction val to a multiple of 1/scale."""
    n = val.numerator * scale
    d = val.denominator
    return Q(n // d, scale)


def verify_strong_coloring(edges, coloring, max_colors):
    """Independent strong edge coloring oracle (checks properness and no distance-1 conflicts)."""
    assert set(coloring.keys()) == set(edges)
    adj = {}
    for u, v in edges:
        assert u < v
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    by_color = {}
    for e, col in coloring.items():
        assert isinstance(col, int) and 0 <= col < max_colors
        by_color.setdefault(col, []).append(e)
    for col, elist in by_color.items():
        verts = set()
        for u, v in elist:
            assert u not in verts and v not in verts, f"Shared endpoint in color {col}"
            verts.add(u)
            verts.add(v)
        # Induced matching check: no edge of G connects endpoints of two distinct edges of same color
        for i in range(len(elist)):
            u1, v1 = elist[i]
            for j in range(i + 1, len(elist)):
                u2, v2 = elist[j]
                assert u2 not in adj[u1] and v2 not in adj[u1], f"Conflict in color {col}"
                assert u2 not in adj[v1] and v2 not in adj[v1], f"Conflict in color {col}"


# ============================================================================
# 1. EXACT ORDER-STATISTIC INTEGRATION & SECTION 6.1 / 6.3 AFFINE ENDPOINTS
# ============================================================================
def check_order_stats_and_weights():
    print("=== 1. Exact Order-Statistic Integration & Section 6.1 / 6.3 Bounds ===")

    def integrate_bivariate_direct(t, i):
        """
        Directly compute E[(P + Q)^i] = t(t-1) * int_0^1 int_0^y (x + y)^i (1 - y)^{t-2} dx dy
        by expanding binomial terms and integrating monomials exactly in Q.
        """
        # int_0^y (x+y)^i dx = sum_{r=0}^i C(i,r) y^{i-r} * y^{r+1}/(r+1) = y^{i+1} * sum C(i,r)/(r+1)
        # Expand (1 - y)^{t-2} = sum_{s=0}^{t-2} C(t-2, s) (-1)^s y^s
        inner_coeff = Q(0)
        for r in range(i + 1):
            c_ir = factorial(i) // (factorial(r) * factorial(i - r))
            inner_coeff += Q(c_ir, r + 1)
        outer = Q(0)
        for s in range(t - 1):
            c_ts = factorial(t - 2) // (factorial(s) * factorial(t - 2 - s))
            sign = -1 if s % 2 else 1
            outer += Q(sign * c_ts, i + 2 + s)
        return t * (t - 1) * inner_coeff * outer

    def moment_formula(t, i):
        return Q(factorial(t) * factorial(i + 1) * ((1 << (i + 1)) - 1),
                 factorial(i + t) * (i + 1))

    c_lam = Q(106, 100)
    targets = {2: (Q(380, 1000), Q(150, 1000)),
               3: (Q(480, 1000), Q(145, 1000)),
               4: (Q(550, 1000), Q(135, 1000))}

    for t in (2, 3, 4):
        e_exp = Q(0)
        e_half_t_exp = Q(0)
        # Degree 17 Taylor lower bound for exp(-c_lam * T): odd truncation is strict lower bound
        for q in range(18):
            m_q = integrate_bivariate_direct(t, q)
            assert m_q == moment_formula(t, q), f"Moment mismatch at t={t}, q={q}"
            m_q1 = integrate_bivariate_direct(t, q + 1)
            assert m_q1 == moment_formula(t, q + 1)
            term_coeff = ((-c_lam) ** q) / factorial(q)
            e_exp += term_coeff * m_q
            e_half_t_exp += term_coeff * (m_q1 / 2)
        ct_min, bt_min = targets[t]
        assert e_exp > ct_min, f"c_{t} failed: {e_exp} <= {ct_min}"
        assert e_half_t_exp > bt_min, f"b_{t} failed: {e_half_t_exp} <= {bt_min}"
    print("  [1a] Direct bivariate integration + Taylor-17 lower bounds certify (380,150), (480,145), (550,135) PASS!")

    # Verify F_t(y) monotonicity, F_t(y)/F_2(y) monotonicity, and (6.1) / (6.3) affine endpoints!
    c_map = {2: Q(380, 1000), 3: Q(480, 1000), 4: Q(550, 1000)}
    b_map = {2: Q(150, 1000), 3: Q(145, 1000), 4: Q(135, 1000)}
    dmax = Q(212, 100)
    H0 = Q(7, 10)
    H_hi = Q(84, 100)
    zmax = Q(3, 5)

    for t in (2, 3, 4):
        assert c_map[t] - Q(99, 100) * b_map[t] > 0  # F_t'(1) > 0 => F_t increasing on [0,1]
    for t in (3, 4):
        assert b_map[t] * c_map[2] <= b_map[2] * c_map[t]  # F_t/F_2 increasing

    # (6.1) endpoints at delta in {0, 212/100}
    for delta in (Q(0), dmax):
        w2 = c_map[2] + b_map[2] * delta
        w3 = c_map[3] + b_map[3] * delta
        w4 = c_map[4] + b_map[4] * delta
        assert w2 <= H0 and w3 <= H_hi and w4 <= H_hi
        # Monotonicity in occupancy (used in upper bound of 6.3)
        assert w2 <= w3 <= w4
        # (t-1) w_{t+1} <= (t+1) w_t (used in lower bound of 6.3)
        assert w3 <= 3 * w2
        assert 2 * w4 <= 4 * w3
        # w_{t+1} <= (3/2) w_2 (used in lower bound of 6.3)
        assert w3 <= Q(3, 2) * w2
        assert w4 <= Q(3, 2) * w2

    # L_i / n bound: v * (380/1000 + (150/1000)*(106/100)*(2 - v)) on [0, 1]
    assert Q(380, 1000) + Q(150, 1000) * Q(106, 100) * (2 - 2 * 1) > 0  # derivative > 0 at v=1
    assert Q(380, 1000) + Q(150, 1000) * Q(106, 100) == Q(539, 1000) <= Q(54, 100)

    # (6.3) factor bounds on 0 <= z <= 3/5:
    # Upper: H_hi / (6(1 - z H_hi)) <= H0 / (3(1 - z H0)) <=> H_hi(1 - z H0) <= 2 H0(1 - z H_hi)
    for z in (Q(0), zmax):
        assert H_hi * (1 - z * H0) <= 2 * H0 * (1 - z * H_hi)
        # Lower: 3 / (t(t+1)(1 - z H_t)) <= 1 at t=2 (H0) and t=3 (H_hi)
        assert 3 <= 6 * (1 - z * H0)
        assert 3 <= 12 * (1 - z * H_hi)
    print("  [1b] Section 6.1 and 6.3 affine endpoint & factor inequalities verified PASS!")


# ============================================================================
# 2. INDEPENDENT EXACT RECOMPUTATION OF ALL 100 + 95 LLL BANDS & CROSSOVERS
# ============================================================================
def check_lll_bands_and_crossovers():
    print("\n=== 2. Independent Exact Fraction Recomputation of 100 + 95 LLL Bands ===")

    # Verify e > 2718/1000 (degree 7 series) and e < 3 (geometric tail)
    e_lb = sum(Q(1, factorial(q)) for q in range(8))
    assert e_lb > Q(2718, 1000)
    e_ub = sum(Q(1, factorial(q)) for q in range(5)) + Q(1, factorial(5)) * Q(6, 5)
    assert e_ub < 3

    def build_intervals(l_start):
        out = []
        l = l_start
        while True:
            if l >= 1200:
                out.append((l, None))
                break
            elif l < 95:
                u = l
            elif l < 140:
                u = l + 2
            elif l < 225:
                u = l + 8
            elif l < 400:
                u = l + 24
            else:
                u = l + l // 5
            out.append((l, u))
            l = u + 1
        return out

    gen_intervals = build_intervals(34)
    bip_intervals = build_intervals(39)
    assert len(gen_intervals) == 100 and gen_intervals[-1] == (1216, None)
    assert len(bip_intervals) == 95 and bip_intervals[-1] == (1216, None)

    c_w = (Q(380, 1000), Q(480, 1000), Q(550, 1000))
    b_w = (Q(150, 1000), Q(145, 1000), Q(135, 1000))
    H0 = Q(7, 10)
    J0 = Q(54, 100)
    M6 = 10 ** 6

    # Precompute U_i (upper bound on -log(1 - z_i), rounded up to 10^-6)
    U_tab = [Q(0)]
    for i in range(1, 61):
        zi = Q(i, 100)
        raw = sum((zi ** q) / q for q in range(1, 17)) + (zi ** 17) / (17 * (1 - zi))
        U_tab.append(ceil_mesh(raw, M6))

    def verify_family(intervals, beta, A_const, label):
        min_s = None
        for l, u in intervals:
            inv_u = Q(0) if u is None else Q(1, u)
            n0 = beta - Q(1, l * l)
            d0 = 2 - 2 * inv_u
            h = d0 - n0
            assert n0 - h > 0
            # Also check 5 / (beta*l^2 - 2) <= 3 / l^2 and 1 + 2 sum_{i=1}^8 (l-1)^i <= 3 l^8
            assert Q(5, 1) * (l * l) <= 3 * (beta * l * l - 2)
            assert 1 + 2 * sum((l - 1) ** j for j in range(1, 9)) <= 3 * (l ** 8)

            r = ceil_mesh(d0 / (n0 - Q(1, l * l)), 10000)
            assert r <= Q(106, 100), f"{label} [{l},{u}]: r={r} > 1.06"

            # b = A/(2 n0 l) + sqrt(A h / n0 + (A/(2 n0 l))^2)
            half_term = Q(A_const, 2 * l) / n0
            radicand = (A_const * h) / n0 + half_term * half_term
            # Exact upper bound on sqrt(radicand) using isqrt(floor(radicand * 10^12)) + 1
            scaled_rad = (radicand.numerator * (10 ** 12)) // radicand.denominator
            sqrt_ub = Q(isqrt(scaled_rad) + 1, M6)
            assert sqrt_ub * sqrt_ub >= radicand
            b_raw = half_term + sqrt_ub
            x = ceil_mesh(b_raw + Q(1, l), M6)
            b = x - Q(1, l)
            assert x <= 1
            assert b * d0 <= A_const
            assert 3 - 2 * x >= 2 * b * d0 / A_const

            E_raw = h + n0 * (3 * x - x * x) / 2 - (b * n0) ** 2 / (2 * A_const) - ((n0 - h) ** 2) * inv_u / 4
            E = ceil_mesh(E_raw, M6)
            rho_raw = 1 - (2 * E) / (n0 * (n0 - Q(1, l * l)))
            rho = floor_mesh(rho_raw, M6)
            assert 0 < rho < 1

            f_v = floor_mesh(rho * (c_w[0] + Q(99, 100) * b_w[0] * (1 - rho)), M6)
            g_v = floor_mesh(rho * (c_w[1] + Q(99, 100) * b_w[1] * (1 - rho)), M6)
            j_v = floor_mesh(rho * (c_w[2] + Q(99, 100) * b_w[2] * (1 - rho)), M6)
            assert f_v > 0 and g_v > 0 and j_v > 0

            # Compute V_1 .. V_60 and gamma
            v_sum = Q(0)
            best_gamma = Q(-1)
            f_up = f_v + Q(1, M6)
            for i in range(1, 61):
                zi = Q(i, 100)
                zprev = Q(i - 1, 100)
                assert 1 - zi * J0 * r > 0
                a_exp = ceil_mesh(r + (zi * r * r * f_up) / (1 - zi * J0 * r), M6)
                Tz = 1 / (1 + (zi * H0 * r) / (3 * (1 - zi * H0)))
                w_val = floor_mesh(Tz * (1 - Q(3, l * l)), M6)
                assert w_val > 0
                exp_neg_a = sum(((-a_exp) ** q) / factorial(q) for q in range(10))
                assert exp_neg_a > 0
                poly_w = f_v * (w_val ** 2) / 2 + g_v * (w_val ** 3) / 6 + j_v * sum((w_val ** q) / factorial(q) for q in range(4, 8))
                P_i = floor_mesh(exp_neg_a * poly_w, M6)
                assert P_i > 0 and 1 - zprev * P_i > 0
                V_i = floor_mesh(P_i / (1 - zprev * P_i), M6)
                v_sum += V_i
                gam_i = floor_mesh(n0 * v_sum / 100 - h * U_tab[i], M6)
                if gam_i > best_gamma:
                    best_gamma = gam_i

            s_val = best_gamma * l * l
            assert s_val > 4, f"{label} [{l},{u}]: s={s_val} <= 4"
            p_int = s_val.numerator // s_val.denominator
            lhs = (Q(2718, 1000) ** min(p_int, 120)) * (1 + s_val - p_int)
            assert lhs > 9 * (l ** 8), f"{label} [{l},{u}]: LLL inequality failed!"
            if min_s is None or s_val < min_s:
                min_s = s_val
        return min_s

    min_s_gen = verify_family(gen_intervals, Q(191, 100), 4, "General")
    min_s_bip = verify_family(bip_intervals, Q(19, 10), 2, "Bipartite")

    # Crossover checks (Section 6.5 & Section 1.1 table)
    for d in range(5, 34):
        fin = 2 * d * d - 3 * d + (1 if d <= 16 else 0)
        assert fin <= (191 * d * d) // 100
    for d in range(34, 200):
        assert (191 * d * d) // 100 <= 2 * d * d - 3 * d
    for d in range(4, 39):
        fin = 2 * d * d - 4 * d + 4
        assert fin <= (19 * d * d) // 10
    for d in range(39, 200):
        assert (19 * d * d) // 10 <= 2 * d * d - 4 * d + 4

    # Verify Table 1.1 exact values
    table_expect = [
        (4, 20), (5, 36, 34), (6, 55, 52), (7, 78, 74), (8, 105, 100),
        (9, 136, 130), (10, 171, 164), (12, 253, 244), (17, 527, 514),
        (18, 594, 580), (19, 665, 650), (20, 740, 724), (25, 1175, 1154),
        (33, 2079, 2050), (34, 2207, 2180), (39, 2905, 2889),
        (100, 19100, 19000), (240, 110016, 109440),
    ]
    for row in table_expect:
        if len(row) == 2:
            d, b_exp = row
            assert min(2 * d * d - 4 * d + 4, (19 * d * d) // 10) == b_exp
        else:
            d, g_exp, b_exp = row
            g_got = min(2 * d * d - 3 * d + (1 if d <= 16 else 0), (191 * d * d) // 100)
            b_got = min(2 * d * d - 4 * d + 4, (19 * d * d) // 10)
            assert g_got == g_exp and b_got == b_exp

    print(f"  [2] ALL 100 general bands (min s={min_s_gen}) + ALL 95 bipartite bands (min s={min_s_bip}) + crossovers & table PASS!")


# ============================================================================
# 3. INDEPENDENT RECOMPUTATION OF ALL 6,154 SECTION 4 PACKING CASES (17<=d<=33)
# ============================================================================
def check_section4_packing():
    print("\n=== 3. Independent Recomputation of All 6,154 Section 4 Packing Cases ===")

    def U_cap(w, Z):
        if w <= 0:
            return 0
        # Exact floor((w + sqrt(w^2 + 4*w*Z)) / 2)
        return (w + isqrt(w * w + 4 * w * Z)) // 2

    counts = Counter()
    total_cases = 0
    for d in range(17, 34):
        m = d - 1
        D = 2 * d * m
        K = D - d
        p = t = m // 2
        # Check global Section 4 coloring & greedy pair bounds
        assert 4 * m * p < K
        assert (m - p) * t - 2 * (m - 1) > t + m
        assert 2 * (2 * p + (m - 1) * (p + 5)) < K
        assert 2 * (d - p) >= d + 1
        assert 1 + 4 <= p

        for j in range(1, d + 1):
            for s in range(1, j + 2):
                total_cases += 1
                b = j + 1 - s
                assert 0 <= b <= d
                L = (s * m + (p - 3) - 1) // (p - 3)
                J, B = (d - 2, d) if b == d else (j, b)

                # First test
                Z = (J * B) // 2
                N_a = {}
                g_a = {}
                for a in range(1, J + 1):
                    N_a[a] = J * t - (J * B) // a
                    worst = max(ap * t + U_cap(d - ap, Z) for ap in range(1, a + 1))
                    g_a[a] = J * t - B - worst

                def get_G(idx):
                    if idx < 1 or idx > J * t:
                        return None
                    for a in range(1, J + 1):
                        if N_a[a] >= idx:
                            return g_a[a]
                    return None

                g1, g2 = get_G(2 * L - 1), get_G(2 * L)
                if g1 is not None and g2 is not None and g1 + g2 >= 2 * L:
                    counts["first"] += 1
                    continue

                # Second test (only when b < d)
                if b < d:
                    P0 = j * (t - b) - (L - 1)
                    H0 = (d - j) * t - (j + 2) * b - (L - 1)
                    if P0 > 0 and H0 > 0:
                        if P0 > d or H0 > m * ((d - P0 + 1) // 2):
                            counts["second"] += 1
                            continue
                        # Exceptional balanced odd-group test for d=17, 20
                        if d in (17, 20) and j == 1 and s == 2:
                            a_star = d - P0
                            assert (d == 17 and (L, P0, H0, a_star) == (7, 2, 122, 15)) or (
                                    d == 20 and (L, P0, H0, a_star) == (7, 3, 165, 17))
                            extra = ((d * m) // a_star + 1) // 2
                            assert m * (a_star - 1) // 2 + extra < H0
                            counts["odd_group"] += 1
                            continue
                        # Exceptional six-pair case at d=18
                        if d == 18 and j == 1 and s == 2:
                            assert (L, P0, H0) == (7, 2, 130)
                            # At most 5 low candidates in cover => >=3 private, >=130 high, max cap 129
                            assert 17 * 7 + ((18 * 17) // 15 + 1) // 2 == 129 < 130
                            # Rounding load checks at d=18 (ALL cases, incl. non-special high row at exceptional center!):
                            assert Q(10, 3) <= 5                         # X vertex with dummy (10)
                            assert Q(6 + 9, 3) <= 5                      # special row
                            assert Q(7, 3) + 8 * Q(5, 17) < 5            # non-special at ordinary center, high-hit
                            assert Q(7, 3) + 6 * Q(1, 3) < 5             # non-special at exceptional center, high-hit!
                            assert 9 * Q(5, 17) + 6 * Q(1, 3) < 5        # non-special at exceptional center, no 1/3 hit!
                            assert 17 * Q(5, 17) <= 5                    # ordinary everywhere
                            counts["six_pair_18"] += 1
                            continue

                raise AssertionError(f"Packing case uncovered: d={d}, j={j}, s={s}")

    assert total_cases == 6154
    assert counts == Counter({"first": 5924, "second": 227, "odd_group": 2, "six_pair_18": 1})
    print(f"  [3] All {total_cases} Section 4 packing cases verified: {dict(counts)} + d=18 load bounds PASS!")


# ============================================================================
# 4. CLEAN-ROOM CONSTRUCTIVE IMPLEMENTATIONS & STRESS TESTS (SEC 2 & SEC 3)
# ============================================================================
def regularize_graph(n, edges, d):
    """Regularize a simple graph of max degree <= d to a d-regular simple graph by doubling."""
    cur_n = n
    cur_edges = set(edges)
    while True:
        deg = [0] * cur_n
        for u, v in cur_edges:
            deg[u] += 1
            deg[v] += 1
        if all(x == d for x in deg):
            return cur_n, sorted(cur_edges)
        new_edges = set(cur_edges)
        for u, v in cur_edges:
            new_edges.add((u + cur_n, v + cur_n))
        for u in range(cur_n):
            if deg[u] < d:
                new_edges.add((u, u + cur_n))
        cur_edges = new_edges
        cur_n *= 2


def max_matching_general(verts, adj):
    """Clean-room Edmonds blossom maximum matching on a small graph."""
    verts = list(verts)
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    g = [[idx[u] for u in adj[v] if u in idx] for v in verts]
    match = [-1] * n

    def find_path(root):
        used = [False] * n
        p = [-1] * n
        base = list(range(n))
        q = deque([root])
        used[root] = True

        def lca(a, b):
            visited = [False] * n
            while True:
                a = base[a]
                visited[a] = True
                if match[a] == -1:
                    break
                a = p[match[a]]
            while True:
                b = base[b]
                if visited[b]:
                    return b
                b = p[match[b]]

        def mark_path(v, b, children):
            while base[v] != b:
                blossom[base[v]] = blossom[base[match[v]]] = True
                p[v] = children
                children = match[v]
                v = p[match[v]]

        while q:
            v = q.popleft()
            for to in g[v]:
                if base[v] == base[to] or match[v] == to:
                    continue
                if to == root or (match[to] != -1 and p[match[to]] != -1):
                    curbase = lca(v, to)
                    blossom = [False] * n
                    mark_path(v, curbase, to)
                    mark_path(to, curbase, v)
                    for i in range(n):
                        if blossom[base[i]]:
                            base[i] = curbase
                            if not used[i]:
                                used[i] = True
                                q.append(i)
                elif p[to] == -1:
                    p[to] = v
                    if match[to] == -1:
                        cur = to
                        while cur != -1:
                            pv = p[cur]
                            ppv = match[pv]
                            match[cur] = pv
                            match[pv] = cur
                            cur = ppv
                        return True
                    to2 = match[to]
                    used[to2] = True
                    q.append(to2)
        return False

    # Greedy initialization
    for v in range(n):
        if match[v] == -1:
            for u in g[v]:
                if match[u] == -1:
                    match[v] = u
                    match[u] = v
                    break
    for v in range(n):
        if match[v] == -1:
            find_path(v)

    pairs = []
    for i in range(n):
        if match[i] > i:
            pairs.append((verts[i], verts[match[i]]))
    return pairs


def color_section2_component(n, edges, d):
    """
    Completely clean-room implementation of Section 2's constructive algorithm
    for a connected d-regular simple graph (d >= 5), using K = 2*d^2 - 3*d + 1 colors.
    """
    m = d - 1
    D = 2 * d * m
    K = D - d + 1
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(adj[u]) == d for u in range(n))

    def norm(u, v):
        return (u, v) if u < v else (v, u)

    # Precompute Q = L(G)^2 conflict adjacency
    q_adj = {e: set() for e in edges}
    for e in edges:
        u, v = e
        for nb in adj[u] | adj[v]:
            for w in adj[nb]:
                e2 = norm(nb, w)
                if e2 != e:
                    q_adj[e].add(e2)

    # 2.1 Choose v and component C of G - B_2(v) maximizing |C|
    best_v, best_C = 0, set()
    for v in range(n):
        W_v = adj[v]
        B2 = {v} | W_v | set().union(*(adj[w] for w in W_v))
        rem = set(range(n)) - B2
        seen = set()
        for start in rem:
            if start in seen:
                continue
            comp = {start}
            dq = deque([start])
            while dq:
                cur = dq.popleft()
                for nb in adj[cur]:
                    if nb in rem and nb not in comp:
                        comp.add(nb)
                        dq.append(nb)
            seen |= comp
            if len(comp) > len(best_C):
                best_C = comp
                best_v = v

    v = best_v
    C = best_C
    W = set(adj[v])
    X = (set().union(*(adj[w] for w in W))) - W - {v}
    T = {x for x in X if adj[x] & C}

    # 2.2 Order W by increasing q(vw)
    w_rows = sorted(W, key=lambda w: D - len(q_adj[norm(v, w)]))
    q_vals = [D - len(q_adj[norm(v, w)]) for w in w_rows]
    s = 0
    best_j = 0
    for idx_1, qi in enumerate(q_vals, 1):
        if idx_1 - qi > s:
            s = idx_1 - qi
            best_j = idx_1

    # 2.4 Protect a clean path and find s nonconflicting pairs between permitted rows and unforbidden X
    precolor = {}
    clean_path = []
    if s > 0:
        j = best_j
        low_rows = set(w_rows[:j])
        if j == d:
            if C:
                h = next(w for w in W if adj[w] & T)
            else:
                h = w_rows[0]
        else:
            outside_low = [w for w in W if w not in low_rows]
            if j <= 2:
                h = next(w for w in outside_low if not (adj[w] & W))
            else:
                h = outside_low[0]

        forbidden = set()
        if C:
            if adj[h] & T:
                t_chosen = next(iter(adj[h] & T))
                forbidden.add(t_chosen)
                clean_path = [v, h, t_chosen]
            else:
                t_chosen = next(iter(T))
                # Distance observation guarantees a common neighbor z of h and t_chosen
                z = next(iter(adj[h] & adj[t_chosen]))
                assert z != v
                forbidden.add(t_chosen)
                if z in X:
                    forbidden.add(z)
                clean_path = [v, h, z, t_chosen]

        permitted = (low_rows - {h}) if j >= 3 else (W - {h})
        elig_edges = []
        for w in permitted:
            for x in adj[w]:
                if x in X and x not in forbidden:
                    elig_edges.append(norm(w, x))
        elig_set = set(elig_edges)
        aux_adj = {e: [e2 for e2 in elig_edges if e2 != e and e2 not in q_adj[e]] for e in elig_edges}
        pairs = max_matching_general(elig_edges, aux_adj)
        assert len(pairs) >= s, f"Section 2.4 pair matching failed! need {s}, got {len(pairs)}"
        for col_idx, (e1, e2) in enumerate(pairs[:s]):
            precolor[e1] = col_idx
            precolor[e2] = col_idx
        P_verts = {u for e in precolor for u in e}
        assert all(u not in P_verts for u in clean_path)
    elif C:
        t_chosen = next(iter(T))
        h = next(w for w in W if t_chosen in adj[w])
        clean_path = [v, h, t_chosen]

    # 2.3 Build backward greedy order S
    root_edges = [norm(v, w) for w in w_rows]
    S = set(root_edges)
    P = set(precolor.keys())
    order_added = []

    def try_append(e):
        if e in S or e in P:
            return False
        if len(q_adj[e] - S) <= D - d:
            S.add(e)
            order_added.append(e)
            return True
        return False

    # Append all remaining edges touching W
    for w in W:
        for u in adj[w]:
            assert norm(w, u) in S or norm(w, u) in P or try_append(norm(w, u))

    # Spread along clean path, C, T, and neighbors of t_chosen
    P_verts = {u for e in P for u in e}
    def complete_vertex(u):
        for nb in adj[u]:
            e = norm(u, nb)
            if e not in S and e not in P:
                ok = try_append(e)
                assert ok, f"Failed to complete vertex {u} on edge {e}"

    if C:
        for u in clean_path[1:]:
            complete_vertex(u)
        # BFS through C from t_chosen
        vis = set()
        dq = deque([u for u in adj[clean_path[-1]] if u in C])
        while dq:
            u = dq.popleft()
            if u in vis:
                continue
            vis.add(u)
            complete_vertex(u)
            for nb in adj[u]:
                if nb in C and nb not in vis:
                    dq.append(nb)
        for t_vert in T:
            complete_vertex(t_vert)
        for nb in adj[clean_path[-1]]:
            complete_vertex(nb)

    # All remaining missing edges
    for e in edges:
        if e not in S and e not in P:
            ok = try_append(e)
            assert ok, f"Final missing edge {e} could not be appended!"

    # Color in reverse order
    coloring = dict(precolor)
    for e in reversed(order_added):
        used_cols = {coloring[e2] for e2 in q_adj[e] if e2 in coloring}
        col = next(c for c in range(K) if c not in used_cols)
        coloring[e] = col
    # Color root edges in increasing order of q_i
    for e in root_edges:
        used_cols = {coloring[e2] for e2 in q_adj[e] if e2 in coloring}
        col = next(c for c in range(K) if c not in used_cols)
        coloring[e] = col

    verify_strong_coloring(edges, coloring, K)
    return coloring, s, len(C)


def color_section3_bipartite(A_verts, B_verts, edges, a, b):
    """
    Completely clean-room implementation of Section 3's bipartite algorithm
    with degree bounds a, b >= 2, using 2*a*b - 2*a - 2*b + 4 colors.
    """
    if a < b:
        a, b = b, a
        A_verts, B_verts = B_verts, A_verts
    A_set = set(A_verts)
    B_set = set(B_verts)
    A_order = {x: idx for idx, x in enumerate(A_verts)}
    adj_A = {x: set() for x in A_verts}
    adj_B = {y: set() for y in B_verts}
    for u, v in edges:
        x, y = (u, v) if u in A_set else (v, u)
        assert x in A_set and y in B_set
        adj_A[x].add(y)
        adj_B[y].add(x)
    assert all(len(adj_A[x]) <= a for x in A_verts)
    assert all(len(adj_B[y]) <= b for y in B_verts)

    cols = [[] for _ in range(b)]  # columns 0 .. b-1
    for y in B_verts:
        nbs = sorted(adj_B[y], key=lambda x: A_order[x])
        if not nbs:
            continue
        cols[0].append((nbs[0], y))
        if len(nbs) >= 2:
            cols[b - 1].append((nbs[-1], y))
            for idx_mid, x in enumerate(nbs[1:-1], 1):
                cols[idx_mid].append((x, y))

    def conflicts_bip(e1, e2):
        x1, y1 = e1
        x2, y2 = e2
        return x1 == x2 or y1 == y2 or (y2 in adj_A[x1]) or (y1 in adj_A[x2])

    coloring = {}
    palette_offset = 0

    # Column 1 (index 0): increasing A order, a colors
    for e in sorted(cols[0], key=lambda xy: A_order[xy[0]]):
        used = {coloring[e2] for e2 in coloring if conflicts_bip(e, e2)}
        c = next(col for col in range(palette_offset, palette_offset + a) if col not in used)
        coloring[e] = c
    palette_offset += a

    # Column b (index b-1): decreasing A order, a colors
    for e in sorted(cols[b - 1], key=lambda xy: -A_order[xy[0]]):
        used = {coloring[e2] for e2 in coloring if conflicts_bip(e, e2)}
        c = next(col for col in range(palette_offset, palette_offset + a) if col not in used)
        coloring[e] = c
    palette_offset += a

    # Middle columns 1 .. b-2: degeneracy <= 2a - 3 => 2a - 2 colors each
    for mid in range(1, b - 1):
        U = list(cols[mid])
        c_adj = {e: {e2 for e2 in U if e2 != e and conflicts_bip(e, e2)} for e in U}
        elim = []
        rem = set(U)
        while rem:
            pick = next((e for e in rem if len(c_adj[e] & rem) <= 2 * a - 3), None)
            assert pick is not None, f"Middle Column Lemma violated at (a,b)=({a},{b})!"
            elim.append(pick)
            rem.remove(pick)
        for e in reversed(elim):
            used = {coloring[e2] for e2 in c_adj[e] if e2 in coloring}
            c = next(col for col in range(palette_offset, palette_offset + 2 * a - 2) if col not in used)
            coloring[e] = c
        palette_offset += 2 * a - 2

    K_bip = 2 * a * b - 2 * a - 2 * b + 4
    assert palette_offset == K_bip
    norm_coloring = {((u, v) if u < v else (v, u)): c for (u, v), c in coloring.items()}
    verify_strong_coloring(edges, norm_coloring, K_bip)
    return norm_coloring


def stress_test_section2_and_section3():
    print("\n=== 4. Adversarial Stress Testing of Section 2 & Section 3 Algorithms ===")
    rng = random.Random(20261219)

    def make_random_regular(n, d):
        """Construct a connected d-regular simple graph via circulant start + random edge switches."""
        assert (n * d) % 2 == 0 and n > d
        es = set()
        for step in range(1, d // 2 + 1):
            for u in range(n):
                v = (u + step) % n
                es.add((u, v) if u < v else (v, u))
        if d % 2 == 1:
            assert n % 2 == 0
            for u in range(n // 2):
                es.add((u, u + n // 2))
        elist = list(es)
        for _ in range(4 * n * d):
            i = rng.randrange(len(elist))
            j = rng.randrange(len(elist))
            if i == j:
                continue
            a, b = elist[i]
            c, e_v = elist[j]
            if len({a, b, c, e_v}) < 4:
                continue
            if rng.randrange(2):
                c, e_v = e_v, c
            e1 = (a, c) if a < c else (c, a)
            e2 = (b, e_v) if b < e_v else (e_v, b)
            if e1 in es or e2 in es:
                continue
            es.remove(elist[i]); es.remove(elist[j])
            es.add(e1); es.add(e2)
            elist[i] = e1; elist[j] = e2
        # Ensure connected (reconnect components if switching split them)
        while True:
            adj = [set() for _ in range(n)]
            for u, v in es:
                adj[u].add(v); adj[v].add(u)
            seen = {0}; dq = deque([0])
            while dq:
                w = dq.popleft()
                for nb in adj[w]:
                    if nb not in seen:
                        seen.add(nb); dq.append(nb)
            if len(seen) == n:
                return sorted(es)
            e_in = next(e for e in es if e[0] in seen)
            e_out = next(e for e in es if e[0] not in seen)
            a, b = e_in; c, e_v = e_out
            es.remove(e_in); es.remove(e_out)
            es.add((a, c) if a < c else (c, a))
            es.add((b, e_v) if b < e_v else (e_v, b))

    # (a) Hoffman-Singleton induced layers (k=3 -> d=5, n=30; k=4 -> d=6, n=40; k=5 -> d=7, n=50; ALL girth >= 5!)
    #     PLUS their bipartite double covers (girth >= 6, HUGE C and MAXIMUM s = d, j = d!)
    def hoffman_singleton_layers(k_layers):
        """Induced subgraph of Hoffman-Singleton on k_layers pentagons + k_layers pentagrams: (k_layers+2)-regular, girth >= 5."""
        n_v = 10 * k_layers
        es = set()
        for i in range(k_layers):
            p_base = 5 * i
            q_base = 5 * k_layers + 5 * i
            for x in range(5):
                u, v = p_base + x, p_base + (x + 1) % 5
                es.add((u, v) if u < v else (v, u))
                u2, v2 = q_base + x, q_base + (x + 2) % 5
                es.add((u2, v2) if u2 < v2 else (v2, u2))
        for i in range(k_layers):
            for j in range(k_layers):
                for x in range(5):
                    u = 5 * i + x
                    v = 5 * k_layers + 5 * j + (x + i * j) % 5
                    es.add((u, v) if u < v else (v, u))
        return n_v, sorted(es)

    def bipartite_double_cover(n_v, es):
        out = []
        for u, v in es:
            out.append((u, v + n_v))
            out.append((v, u + n_v))
        return 2 * n_v, sorted(out)

    s2_runs = 0
    s2_nonzero_s = 0
    s2_nonzero_C = 0

    for k_l in (3, 4, 5):
        d = k_l + 2
        n_hs, es_hs = hoffman_singleton_layers(k_l)
        _, s_v, c_sz = color_section2_component(n_hs, es_hs, d)
        assert s_v == d, f"Expected max s={d} on girth-5 HS layer, got {s_v}"
        s2_runs += 1
        s2_nonzero_s += 1
        if c_sz > 0:
            s2_nonzero_C += 1
        n_dc, es_dc = bipartite_double_cover(n_hs, es_hs)
        _, s_v2, c_sz2 = color_section2_component(n_dc, es_dc, d)
        assert s_v2 == d and c_sz2 > 0
        s2_runs += 1
        s2_nonzero_s += 1
        s2_nonzero_C += 1
        # Perturb 1 edge pair in double cover to create a single C_4 / triangle-like defect -> exercises 1 <= s < d, j < d!
        for sw_seed in range(2):
            es_p = set(es_dc)
            # Pick two disjoint edges in es_dc and switch them
            el = sorted(es_p)
            e1 = el[sw_seed]
            e2 = next(e for e in el[10:] if len({e1[0], e1[1], e[0], e[1]}) == 4
                      and (min(e1[0], e[0]), max(e1[0], e[0])) not in es_p
                      and (min(e1[1], e[1]), max(e1[1], e[1])) not in es_p)
            es_p.remove(e1); es_p.remove(e2)
            es_p.add((min(e1[0], e2[0]), max(e1[0], e2[0])))
            es_p.add((min(e1[1], e2[1]), max(e1[1], e2[1])))
            _, s_vp, c_szp = color_section2_component(n_dc, sorted(es_p), d)
            s2_runs += 1
            if s_vp > 0: s2_nonzero_s += 1
            if c_szp > 0: s2_nonzero_C += 1

    for d in (5, 6, 7):
        # Complete graph K_{d+1} (C empty, dense)
        es = [(i, j) for i in range(d + 1) for j in range(i + 1, d + 1)]
        _, s_v, c_sz = color_section2_component(d + 1, es, d)
        s2_runs += 1

        # Complete bipartite K_{d, d} (C empty, C_4-rich)
        es = [(i, d + j) for i in range(d) for j in range(d)]
        _, s_v, c_sz = color_section2_component(2 * d, es, d)
        s2_runs += 1

        # Ring of 5 K_{d+1}-minus-edge gadgets (multi-component G - B_2(v), cliquish!)
        g_size = d + 1
        num_g = 5
        ring_es = set()
        for g in range(num_g):
            base = g * g_size
            for i in range(g_size):
                for j in range(i + 1, g_size):
                    ring_es.add((base + i, base + j))
            ring_es.remove((base, base + 1))
        for g in range(num_g):
            u = g * g_size + 1
            v = ((g + 1) % num_g) * g_size
            ring_es.add((u, v) if u < v else (v, u))
        _, s_v, c_sz = color_section2_component(num_g * g_size, sorted(ring_es), d)
        s2_runs += 1
        if s_v > 0: s2_nonzero_s += 1
        if c_sz > 0: s2_nonzero_C += 1

        # Random regular graphs of sizes 4*d, 6*d, 10*d (forces large C and diverse s!)
        for n_sz in (4 * d, 6 * d, 10 * d):
            if (n_sz * d) % 2 == 1:
                n_sz += 1
            for _ in range(3):
                es = make_random_regular(n_sz, d)
                _, s_v, c_sz = color_section2_component(n_sz, es, d)
                s2_runs += 1
                if s_v > 0: s2_nonzero_s += 1
                if c_sz > 0: s2_nonzero_C += 1

        # Regularization test on a sparse non-regular graph (C_5 + random chords + leaves)
        base_n = d + 4
        raw_es = set()
        for i in range(base_n):
            u, v = i, (i + 1) % base_n
            raw_es.add((u, v) if u < v else (v, u))
        deg_r = [2] * base_n
        for _ in range(base_n * d):
            u, v = rng.randrange(base_n), rng.randrange(base_n)
            if u != v and deg_r[u] < d and deg_r[v] < d:
                e = (u, v) if u < v else (v, u)
                if e not in raw_es:
                    raw_es.add(e); deg_r[u] += 1; deg_r[v] += 1
        rn, res = regularize_graph(base_n, raw_es, d)
        if rn <= 128:
            adj_r = [set() for _ in range(rn)]
            for u, v in res:
                adj_r[u].add(v); adj_r[v].add(u)
            seen_r = set()
            for st in range(rn):
                if st in seen_r: continue
                comp = []; dq = deque([st]); seen_r.add(st)
                while dq:
                    w = dq.popleft(); comp.append(w)
                    for nb in adj_r[w]:
                        if nb not in seen_r:
                            seen_r.add(nb); dq.append(nb)
                mp = {u: i for i, u in enumerate(comp)}
                ces = sorted({(mp[u], mp[v]) if mp[u] < mp[v] else (mp[v], mp[u])
                              for u in comp for v in adj_r[u]})
                color_section2_component(len(comp), ces, d)
                s2_runs += 1
                break

    assert s2_nonzero_s >= 10 and s2_nonzero_C >= 10
    print(f"  [4a] Section 2 clean-room algorithm verified on {s2_runs} graphs (d=5,6,7; {s2_nonzero_s} with s>0, {s2_nonzero_C} with C!=empty) PASS!")

    # Section 3 adversarial bipartite test suite: (4,4)->20, (4,5)->26, (5,5)->34, (6,6)->52, (4,7)->38
    s3_runs = 0
    for a, b, exp_K in [(4, 4, 20), (4, 5, 26), (5, 5, 34), (6, 6, 52), (4, 7, 38)]:
        assert 2 * a * b - 2 * a - 2 * b + 4 == exp_K
        # (i) Complete bipartite K_{b, a} (note shore A has degree <= a, shore B has degree <= b!)
        A_v = list(range(b))
        B_v = list(range(b, b + a))
        es = [(x, y) for x in A_v for y in B_v]
        color_section3_bipartite(A_v, B_v, es, a, b)
        s3_runs += 1

        # (ii) Random dense, sparse, disconnected, and isolated-vertex bipartite graphs (10 per pair)
        for trial in range(10):
            na = max(b + 3, 10)
            nb = max(a + 3, 10)
            A_v = list(range(na))
            B_v = list(range(na, na + nb))
            all_pairs = [(x, y) for x in A_v for y in B_v]
            rng.shuffle(all_pairs)
            da = Counter(); db = Counter()
            es = []
            # Leave isolated vertex on trial 0, disconnected components on trial 1
            for x, y in all_pairs:
                if trial == 0 and (x == 0 or y == na):
                    continue
                if trial == 1 and ((x < na // 2) != (y - na < nb // 2)):
                    continue
                if da[x] < a and db[y] < b:
                    es.append((x, y))
                    da[x] += 1; db[y] += 1
            color_section3_bipartite(A_v, B_v, es, a, b)
            s3_runs += 1
    print(f"  [4b] Section 3 clean-room bipartite algorithm verified on {s3_runs} adversarial graphs ((4,4)=20, (4,5)=26, (5,5)=34, (6,6)=52, (4,7)=38) PASS!")


# ============================================================================
# 5. SECTION 7.2 EXACT 2(d-1) TRANSFER TREE & SECTION 2.4 m=4, s=1 LEMMA
# ============================================================================
def check_transfers_and_m4_lemma():
    print("\n=== 5. Section 7.2 Exact 2(d-1) Transfer Construction & Section 2.4 m=4, s=1 Lemma ===")

    # 5a. Build the exact depth-4 tree for d = 4, 5, 6, 7 and verify BOTH lower bound & 2(d-1) transfer extension!
    for d in (4, 5, 6, 7):
        m = d - 1
        K = 2 * d * m - d
        assert K == 2 * m * m + m - 1
        A_blk = list(range(0, m * m))
        B_blk = list(range(m * m, 2 * m * m))
        R_blk = list(range(2 * m * m, K))

        # Construct tree vertices and edges by level
        vid = 0
        u_root, v_root = 0, 1
        vid = 2
        edges = [(u_root, v_root)]
        # side 0 = u side (C=A, opp=B), side 1 = v side (C=B, opp=A)
        spokes = {0: [], 1: []}
        rows = {}  # (side, row_idx) -> list of level-2 edges
        l3_by_l2 = {}  # l2_edge -> list of level-3 edges
        l4_by_l3 = {}  # l3_edge -> list of level-4 edges

        for side, root in ((0, u_root), (1, v_root)):
            for r_idx in range(m):
                w1 = vid; vid += 1
                e1 = (root, w1)
                edges.append(e1)
                spokes[side].append(e1)
                rows[side, r_idx] = []
                for j2 in range(m):
                    w2 = vid; vid += 1
                    e2 = (w1, w2)
                    edges.append(e2)
                    rows[side, r_idx].append(e2)
                    l3_by_l2[e2] = []
                    for j3 in range(m):
                        w3 = vid; vid += 1
                        e3 = (w2, w3)
                        edges.append(e3)
                        l3_by_l2[e2].append(e3)
                        l4_by_l3[e3] = []
                        for j4 in range(m):
                            w4 = vid; vid += 1
                            e4 = (w3, w4)
                            edges.append(e4)
                            l4_by_l3[e3].append(e4)

        # Build partial K-coloring on levels 3 and 4
        adj = [set() for _ in range(vid)]
        for x, y in edges:
            adj[x].add(y); adj[y].add(x)

        partial = {}
        row_ext_edges = {}
        row_T = {}
        row_z = {}
        for side in (0, 1):
            C_blk = A_blk if side == 0 else B_blk
            Opp_blk = B_blk if side == 0 else A_blk
            for r_idx in range(m):
                T_r = C_blk[r_idx * m:(r_idx + 1) * m]
                z_r = T_r[0]
                row_T[side, r_idx] = T_r
                row_z[side, r_idx] = z_r
                l3_palette = [c for c in C_blk if c not in T_r] + [z_r] + R_blk
                assert len(l3_palette) == m * m
                row_l3 = [e3 for e2 in rows[side, r_idx] for e3 in l3_by_l2[e2]]
                assert len(row_l3) == m * m
                ext_this_row = []
                for e3, col3 in zip(row_l3, l3_palette):
                    partial[e3] = col3
                    ext_this_row.append(e3)
                for e2 in rows[side, r_idx]:
                    l4_under_e2 = [e4 for e3 in l3_by_l2[e2] for e4 in l4_by_l3[e3]]
                    assert len(l4_under_e2) == m * m
                    for e4, col4 in zip(l4_under_e2, Opp_blk):
                        partial[e4] = col4
                        ext_this_row.append(e4)
                row_ext_edges[side, r_idx] = ext_this_row

        # Verify partial coloring is a valid strong partial K-coloring on the induced subgraph of colored edges
        def conflict_in_tree(e1, e2):
            a1, b1 = e1; a2, b2 = e2
            return a1 == a2 or a1 == b2 or b1 == a2 or b1 == b2 or (a2 in adj[a1]) or (b2 in adj[a1]) or (a2 in adj[b1]) or (b2 in adj[b1])

        # Fast check via color-class endpoint independence in the full tree
        by_c = {}
        for e, col in partial.items():
            by_c.setdefault(col, []).append(e)
        for col, elist in by_c.items():
            verts = set()
            for x, y in elist:
                assert x not in verts and y not in verts
                verts.add(x); verts.add(y)
            for x, y in elist:
                # No vertex in verts other than x, y is adjacent to x or y
                assert not ((adj[x] - {y}) & verts)
                assert not ((adj[y] - {x}) & verts)

        # Verify (i) exact list T \ {z} (size m-1) on EVERY level-2 edge, and (ii) ZERO conflicts between exterior rows!
        ext_owner = {}
        for key, elist in row_ext_edges.items():
            for e in elist:
                ext_owner[e] = key
        # Check no two colored exterior edges from different rows conflict:
        # In a tree, any vertex of an exterior edge is at level >= 2; its neighbors are in its own row (level 1 is uncolored!)
        for key, elist in row_ext_edges.items():
            row_verts = {w for e in elist for w in e}
            # No vertex of another row's exterior edges is in row_verts or adjacent to row_verts!
            for e in elist:
                x, y = e
                for nb in adj[x] | adj[y]:
                    for nb2 in adj[nb]:
                        e_other = (nb, nb2) if nb < nb2 else (nb2, nb)
                        if e_other in ext_owner:
                            assert ext_owner[e_other] == key, "Exterior rows conflict in Q!"
        for side in (0, 1):
            for r_idx in range(m):
                T_r = set(row_T[side, r_idx])
                z_r = row_z[side, r_idx]
                for e2 in rows[side, r_idx]:
                    # Conflicts of e2 among colored edges
                    seen_cols = set()
                    x, y = e2
                    for nb in adj[x] | adj[y]:
                        for nb2 in adj[nb]:
                            e_other = (nb, nb2) if nb < nb2 else (nb2, nb)
                            if e_other in partial:
                                seen_cols.add(partial[e_other])
                    avail = set(range(K)) - seen_cols
                    assert avail == T_r - {z_r} and len(avail) == m - 1

        # Execute the exact 2(d-1) single-component Kempe transfers!
        transfers = 0
        for side in (0, 1):
            for r_idx in range(m):
                z_r = row_z[side, r_idx]
                e2_list = rows[side, r_idx]
                # Find the unique level-3 edge with color z_r and its parent e2
                e3_z = next(e3 for e2 in e2_list for e3 in l3_by_l2[e2] if partial[e3] == z_r)
                parent_z = next(e2 for e2 in e2_list if e3_z in l3_by_l2[e2])
                other_e2 = next(e2 for e2 in e2_list if e2 != parent_z)
                e3_target = l3_by_l2[other_e2][0]
                c_swap = partial[e3_target]
                # Confirm e3_z is an ISOLATED vertex in the {z_r, c_swap} colored exterior subgraph of Q!
                assert not conflict_in_tree(e3_z, e3_target)
                for e_other in row_ext_edges[side, r_idx]:
                    if e_other != e3_z and partial[e_other] in (z_r, c_swap):
                        assert not conflict_in_tree(e3_z, e_other)
                # Perform single-component swap on {e3_z}
                partial[e3_z] = c_swap
                transfers += 1
        assert transfers == 2 * (d - 1)

        # Complete the coloring of levels 2, 1, 0 as prescribed and verify full strong K-coloring!
        full = dict(partial)
        for side in (0, 1):
            for r_idx in range(m):
                for e2, col2 in zip(rows[side, r_idx], row_T[side, r_idx]):
                    full[e2] = col2
        for e1, col1 in zip(spokes[0], B_blk[:m]):
            full[e1] = col1
        for e1, col1 in zip(spokes[1], A_blk[:m]):
            full[e1] = col1
        full[(u_root, v_root)] = R_blk[0]

        # Full fast tree strong-coloring verification
        assert len(full) == len(edges)
        by_c = {}
        for e, col in full.items():
            assert 0 <= col < K
            by_c.setdefault(col, []).append(e)
        for col, elist in by_c.items():
            verts = set()
            for x, y in elist:
                assert x not in verts and y not in verts
                verts.add(x); verts.add(y)
            for x, y in elist:
                assert not ((adj[x] - {y}) & verts)
                assert not ((adj[y] - {x}) & verts)
    print("  [5a] Section 7.2 exact 2(d-1) transfer trees verified (lower bound + extension) for d=4,5,6,7 PASS!")

    # 5b. Exhaustive verification of Section 2.4 m=4, s=1 overlap lemma!
    # Check ALL l in 0..4 and ALL nondecreasing 8-tuples (a_1..a_8) >= 1 summing to 16 - l:
    # 16 >= l^2 + sum a_x(a_x - 1) forces l in {0, 1, 2} and all a_x in {1, 2}.
    valid_profiles = []
    def gen_a(rem_cnt, min_v, rem_sum, cur):
        if rem_cnt == 0:
            if rem_sum == 0:
                valid_profiles.append(cur)
            return
        for v in range(min_v, rem_sum - rem_cnt + 2):
            if v * rem_cnt > rem_sum:
                break
            gen_a(rem_cnt - 1, v, rem_sum - v, cur + (v,))

    for l_val in range(5):
        valid_profiles.clear()
        gen_a(8, 1, 16 - l_val, ())
        for prof in valid_profiles:
            if l_val * l_val + sum(a * (a - 1) for a in prof) <= 16:
                assert l_val <= 2, f"Unexpected l={l_val} with {prof}"
                assert all(a in (1, 2) for a in prof), f"Unexpected a>2 at l={l_val}: {prof}"
                assert prof.count(1) == l_val
    # Now exhaustively test ALL multisets of 8 subsets of {0,1,2,3} of sizes 1 or 2 with l in {0,1,2} singletons,
    # row capacities <= 4, checking that NO multiset gives every doubleton >= 5 comparable points!
    sub12 = [(i,) for i in range(4)] + list(combinations(range(4), 2))
    surviving_m4 = 0
    def bt_m4(idx, chosen, r_deg, sing_cnt):
        nonlocal surviving_m4
        if len(chosen) == 8:
            if sing_cnt <= 2:
                # Check every doubleton has >= 5 comparable points
                ok = True
                for L in chosen:
                    if len(L) == 2:
                        sL = set(L)
                        comp = sum(1 for M in chosen if set(M) <= sL or sL <= set(M))
                        if comp < 5:
                            ok = False
                            break
                if ok:
                    surviving_m4 += 1
            return
        if idx == len(sub12):
            return
        S = sub12[idx]
        max_add = min(8 - len(chosen), min(4 - r_deg[r] for r in S))
        if len(S) == 1:
            max_add = min(max_add, 2 - sing_cnt)
        for cnt in range(max_add + 1):
            for r in S:
                r_deg[r] += cnt
            bt_m4(idx + 1, chosen + [S] * cnt, r_deg, sing_cnt + (cnt if len(S) == 1 else 0))
            for r in S:
                r_deg[r] -= cnt
    bt_m4(0, [], [0, 0, 0, 0], 0)
    assert surviving_m4 == 0, f"Found counterexample to m=4, s=1 lemma!"
    print("  [5b] Section 2.4 m=4, s=1 overlap & comparable-count lemma exhaustively verified (0 counterexamples) PASS!")


if __name__ == "__main__":
    check_order_stats_and_weights()
    check_lll_bands_and_crossovers()
    check_section4_packing()
    stress_test_section2_and_section3()
    check_transfers_and_m4_lemma()
    print("\nALL CLEAN-ROOM BLIND REFEREE CHECKS FOR STRONG EDGE COLORING PASSED WITH ZERO ERRORS!")
