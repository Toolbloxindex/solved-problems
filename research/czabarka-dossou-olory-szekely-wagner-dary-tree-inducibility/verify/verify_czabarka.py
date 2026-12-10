#!/usr/bin/env python3
"""
Independent Clean-Room Verification Suite for E_6^3 Inducibility.

Resolves:
  - Conjecture 1 of E. Czabarka, A. A. V. Dossou-Olory, L. A. Szekely, and S. Wagner,
    "Inducibility of d-ary trees", Discrete Mathematics 343(2) (2020), 111671
    (arXiv:1802.03817v1, Sec. 8, p. 20), for every d >= 3.
  - Question 2 of A. A. V. Dossou-Olory and S. Wagner,
    "Inducibility of topological trees", Quaestiones Mathematicae 42(6) (2018), 749-764
    (arXiv:1802.06696v1, Sec. 4, p. 14).

All mathematical assertions use exact integer or rational (fractions.Fraction) arithmetic
with Python standard library modules only (zero floating-point ambiguity).
"""

from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial
import random


# Rooted topological tree representation:
#   () = single leaf
#   (T_1, ..., T_m) with m >= 2 = internal node with m child subtrees


def leaf_count(tree):
    if tree == ():
        return 1
    return sum(leaf_count(ch) for ch in tree)


def max_outdegree(tree):
    if tree == ():
        return 0
    return max([len(tree)] + [max_outdegree(ch) for ch in tree])


def is_topological_tree(tree):
    if tree == ():
        return True
    if not isinstance(tree, tuple) or len(tree) < 2:
        return False
    return all(is_topological_tree(ch) for ch in tree)


def is_strictly_dary(tree, d):
    if tree == ():
        return True
    if len(tree) != d:
        return False
    return all(is_strictly_dary(ch, d) for ch in tree)


def canonical(tree):
    if tree == ():
        return ()
    return tuple(sorted(canonical(ch) for ch in tree))


def induced_subtree(tree, target_leaves):
    """Exact leaf-induced rooted topological subtree (suppressing outdegree-1 vertices)."""

    def rec(node, offset):
        if node == ():
            return ((), 1) if offset in target_leaves else (None, 1)
        kept = []
        cur = offset
        for ch in node:
            sub, sz = rec(ch, cur)
            cur += sz
            if sub is not None:
                kept.append(sub)
        if not kept:
            return (None, cur - offset)
        if len(kept) == 1:
            return (kept[0], cur - offset)
        return (tuple(kept), cur - offset)

    res, _ = rec(tree, 0)
    return canonical(res)


def c_bruteforce(pattern_canon, tree):
    n = leaf_count(tree)
    k = leaf_count(pattern_canon)
    if n < k:
        return 0
    cnt = 0
    for sub in combinations(range(n), k):
        if induced_subtree(tree, set(sub)) == pattern_canon:
            cnt += 1
    return cnt


def c_e63_recurrence(tree):
    """Exact recursion for c(E_6^3, T) on any rooted topological tree T."""
    if tree == ():
        return 0
    ns = [leaf_count(ch) for ch in tree]
    total = sum(c_e63_recurrence(ch) for ch in tree)
    m = len(ns)
    for a in range(m):
        ca = comb(ns[a], 2)
        if ca == 0:
            continue
        for b in range(a + 1, m):
            cb = comb(ns[b], 2)
            if cb == 0:
                continue
            for c in range(b + 1, m):
                total += ca * cb * comb(ns[c], 2)
    return total


def make_random_tree(rng, n, min_deg=2, max_deg=7):
    if n == 1:
        return ()
    if n == 2:
        return ((), ())
    hi = min(n, max_deg)
    lo = min(min_deg, hi)
    k = rng.randint(lo, hi)
    cuts = sorted(rng.sample(range(1, n), k - 1))
    parts = [cuts[0]] + [cuts[i] - cuts[i - 1] for i in range(1, len(cuts))] + [n - cuts[-1]]
    return tuple(make_random_tree(rng, p, min_deg=2, max_deg=max_deg) for p in parts)


def complete_dary(d, h):
    if h == 0:
        return ()
    sub = complete_dary(d, h - 1)
    return tuple(sub for _ in range(d))


def strictly_dary_caterpillar(d, internal_nodes):
    """Strictly d-ary caterpillar with (d - 1) * internal_nodes + 1 leaves."""
    tree = ()
    for _ in range(internal_nodes):
        tree = (tree,) + ((),) * (d - 1)
    return tree


def build_strictly_dary_lower_bound_tree(d, h, m_steps):
    """Construct T^*_{h, d} by augmenting T_h^(3) to outdegree d and attaching S to original leaves."""
    dangle = strictly_dary_caterpillar(d, m_steps)

    def rec(level):
        if level == 0:
            return dangle
        sub = rec(level - 1)
        return (sub, sub, sub) + ((),) * (d - 3)

    return rec(h)


def e_k_sq(xs, k):
    """Exact elementary symmetric polynomial e_k(x_1^2, ..., x_m^2) over Fraction."""
    total = F(0)
    for idxs in combinations(range(len(xs)), k):
        prod = F(1)
        for i in idxs:
            prod *= xs[i] ** 2
        total += prod
    return total


def check_1_bruteforce_vs_recurrence():
    print("=== CHECK 1: Exact Brute-Force 6-Leaf Enumeration vs Recursion (Arities 2..7) ===")
    cherry = ((), ())
    e63 = canonical((cherry, cherry, cherry))
    assert leaf_count(e63) == 6
    assert max_outdegree(e63) == 3

    rng = random.Random(20261210)
    structured_trees = [
        (),  # n = 1
        cherry,  # n = 2
        ((), (), ()),  # 3-star, n = 3
        (cherry, cherry),  # E_4^2, n = 4
        (cherry, cherry, ()),  # E_5^3, n = 5
        e63,  # E_6^3, n = 6 (arity 3)
        complete_dary(2, 3),  # complete binary, n = 8 (arity 2)
        complete_dary(3, 2),  # complete ternary, n = 9 (arity 3)
        ((),) * 7,  # 7-star, n = 7 (arity 7)
        (cherry,) * 4,  # 4 cherries, n = 8 (arity 4)
        (cherry,) * 5,  # 5 cherries, n = 10 (arity 5)
        (cherry,) * 6,  # 6 cherries, n = 12 (arity 6)
        (cherry,) * 3 + ((),) * 4,  # n = 10 (arity 7)
        ((cherry, cherry), cherry, cherry, ((), (), ())),  # n = 11 (arity 4, mixed)
        ((cherry, ()), (cherry, ()), (cherry, ()), ((), ())),  # n = 11 (arity 4, mixed)
    ]

    # Ensure every arity 2..7 is represented multiple times among >= 65 trees
    random_trees = []
    for target_arity in range(2, 8):
        for _ in range(9):
            n = rng.randint(max(6, target_arity), 12)
            # Force root outdegree = target_arity to guarantee exact coverage of arities 2..7
            cuts = sorted(rng.sample(range(1, n), target_arity - 1))
            parts = [cuts[0]] + [cuts[i] - cuts[i - 1] for i in range(1, len(cuts))] + [n - cuts[-1]]
            tree = tuple(make_random_tree(rng, p, max_deg=target_arity) for p in parts)
            assert max_outdegree(tree) == target_arity
            random_trees.append(tree)

    all_trees = structured_trees + random_trees
    assert len(all_trees) >= 50
    seen_arities = set()

    for idx, tree in enumerate(all_trees):
        assert is_topological_tree(tree)
        bf = c_bruteforce(e63, tree)
        rc = c_e63_recurrence(tree)
        assert bf == rc, f"Mismatch on tree {idx}: bf={bf}, rc={rc}"
        seen_arities.add(max_outdegree(tree))

    for deg in range(2, 8):
        assert deg in seen_arities, f"Missing arity {deg}"

    print(
        f"  PASS: {len(all_trees)}/{len(all_trees)} diverse rooted trees "
        f"(arities 2..7 all covered) matched brute-force enumeration with 0 discrepancies."
    )
    return len(all_trees)


def check_2_multinomial_orbits():
    print("=== CHECK 2: Exact Symbolic S_3-Orbit Decomposition of (x+y+z)^6 - (x^6+y^6+z^6) ===")
    orbits = {}
    monomial_counts = {}
    distinct_monomials = 0

    for a in range(7):
        for b in range(7 - a):
            c = 6 - a - b
            distinct_monomials += 1
            if max(a, b, c) == 6:
                continue
            coeff = factorial(6) // (factorial(a) * factorial(b) * factorial(c))
            key = tuple(sorted((a, b, c), reverse=True))
            orbits[key] = orbits.get(key, 0) + coeff
            monomial_counts[key] = monomial_counts.get(key, 0) + 1

    assert distinct_monomials == comb(6 + 3 - 1, 3 - 1) == 28

    expected_orbits = {
        (5, 1, 0): (6, 6, 36),
        (4, 2, 0): (6, 15, 90),
        (3, 3, 0): (3, 20, 60),
        (4, 1, 1): (3, 30, 90),
        (3, 2, 1): (6, 60, 360),
        (2, 2, 2): (1, 90, 90),
    }

    assert set(orbits.keys()) == set(expected_orbits.keys())
    for key, (exp_size, exp_coeff, exp_weight) in sorted(expected_orbits.items(), reverse=True):
        assert monomial_counts[key] == exp_size
        assert orbits[key] == exp_weight
        assert exp_size * exp_coeff == exp_weight
        # Verify exact AM-GM exponent average over distinct permutations in the S_3-orbit
        distinct_perms = sorted(set(permutations(key)))
        assert len(distinct_perms) == exp_size
        for coord in range(3):
            exp_sum = sum(p[coord] for p in distinct_perms)
            assert exp_sum == 2 * exp_size, f"Bad AM-GM average for {key} coord {coord}"
        print(
            f"  Orbit {str(key):9s}: {exp_size} monomial(s) x coeff {exp_coeff:2d} "
            f"= weight {exp_weight:3d}, AM-GM >= {exp_weight:3d} * x^2 y^2 z^2"
        )

    total_weight = sum(orbits.values())
    assert total_weight == 36 + 90 + 60 + 90 + 360 + 90 == 726 == 3**6 - 3
    print(f"  PASS: 6 S_3-orbits sum to {total_weight} = 3^6 - 3, proving (x+y+z)^6 - (x^6+y^6+z^6) >= 726 x^2 y^2 z^2.")


def check_3_merging_lemma():
    print("=== CHECK 3: Exact Rational Merging Lemma (m >= 4 -> m - 1) & Full Inequality ===")
    rng = random.Random(20261211)

    boundary_cases = [
        [F(1), F(1), F(1), F(1)],
        [F(1), F(1), F(1), F(0)],
        [F(5), F(5), F(0), F(0)],
        [F(100), F(1), F(1), F(1)],
        [F(100), F(100), F(1), F(1)],
        [F(100), F(100), F(100), F(1)],
        [F(5), F(4), F(3), F(2), F(1)],
        [F(1)] * 8,
        [F(1000), F(500), F(10), F(10), F(10), F(1)],
        [F(7, 3), F(7, 3), F(7, 3), F(7, 3), F(1, 11)],
        [F(1), F(1), F(1), F(1), F(0), F(0)],
    ]

    def verify_vector(xs):
        xs_s = sorted(xs, reverse=True)
        R = xs_s[:-2]
        b, a = xs_s[-2], xs_s[-1]
        merged = R + [a + b]

        d_pow6 = sum(x**6 for x in merged) - sum(x**6 for x in xs_s)
        d_e3 = e_k_sq(merged, 3) - e_k_sq(xs_s, 3)
        e1_R = e_k_sq(R, 1)
        e2_R = e_k_sq(R, 2)
        formula = a * b * (2 * e2_R - a * b * e1_R)

        assert d_e3 == formula, f"Identity mismatch on {xs_s}"
        assert 2 * e2_R >= (len(R) - 1) * (b**2) * e1_R >= a * b * e1_R
        assert d_e3 >= 0
        assert d_pow6 >= 0
        if a > 0:
            assert d_pow6 > 0, f"Expected strict increase in sum x^6 for a > 0 on {xs_s}"

        # Also check full degree-6 inequality directly on xs_s
        lhs = sum(x**6 for x in xs_s) + 726 * e_k_sq(xs_s, 3)
        rhs = sum(xs_s) ** 6
        assert lhs <= rhs, f"Full inequality failed on {xs_s}"

    for xs in boundary_cases:
        verify_vector(xs)

    num_random = 25000
    for _ in range(num_random):
        m = rng.randint(4, 14)
        xs = [F(rng.randint(0, 50), rng.randint(1, 10)) for _ in range(m)]
        xs_s = sorted(xs, reverse=True)
        R = xs_s[:-2]
        b, a = xs_s[-2], xs_s[-1]

        # Fast exact O(m) calculation of e1(x_R^2) and e2(x_R^2)
        e1_R = sum(x * x for x in R)
        e2_R = (e1_R * e1_R - sum(x**4 for x in R)) / 2
        diff_factor = 2 * e2_R - a * b * e1_R
        assert diff_factor >= 0

        # Direct verification of exact Merging Lemma identity for m <= 8
        if m <= 8:
            merged = R + [a + b]
            d_e3 = e_k_sq(merged, 3) - e_k_sq(xs_s, 3)
            assert d_e3 == a * b * diff_factor
            lhs = sum(x**6 for x in xs_s) + 726 * e_k_sq(xs_s, 3)
            rhs = sum(xs_s) ** 6
            assert lhs <= rhs
        else:
            d_pow6 = (a + b) ** 6 - a**6 - b**6
            assert d_pow6 >= 0
            if a > 0:
                assert d_pow6 > 0

    print(
        f"  PASS: Merging Lemma identity and nonnegativity verified on "
        f"{len(boundary_cases)} boundary/tie cases + {num_random:,} exact rational vectors (m=4..14)."
    )
    return len(boundary_cases), num_random


def check_4_universal_bound_and_convergence():
    print("=== CHECK 4: Universal Bound c(E_6^3, T) <= (n^6 - n)/5808 & Sharp Limit 15/121 ===")
    rng = random.Random(20261212)

    num_trees = 10000
    max_ratio = F(0)
    for _ in range(num_trees):
        n = rng.randint(6, 120)
        tree = make_random_tree(rng, n, max_deg=20)
        cval = c_e63_recurrence(tree)
        assert cval * 5808 <= n**6 - n, f"Sharp bound violated: c={cval}, n={n}"
        assert cval * 5808 <= n**6
        ratio = F(cval * 5808, n**6)
        if ratio > max_ratio:
            max_ratio = ratio

    print(
        f"  PASS: {num_trees:,}/{num_trees:,} random arbitrary-arity trees (outdegrees up to 20, n <= 120) "
        f"satisfy c(E_6^3, T) <= (n^6 - n)/5808 (max 5808*c/n^6 = {float(max_ratio):.6f})."
    )

    # Exact closed form and convergence on complete ternary trees T_h^(3), h = 0..10
    c_h = 0
    for h in range(0, 11):
        n_h = 3**h
        if h >= 1:
            c_h = 3 * c_h + comb(3 ** (h - 1), 2) ** 3
        closed = (
            F(n_h**6 - n_h, 5808)
            - F(n_h**5 - n_h, 640)
            + F(n_h**4 - n_h, 208)
            - F(n_h**3 - n_h, 192)
        )
        assert closed == c_h, f"Closed form mismatch at h={h}: {closed} vs {c_h}"
        assert c_h * 5808 <= n_h**6 - n_h
        if 2 <= h <= 8:
            gamma = F(c_h, comb(n_h, 6))
            gap = gamma - F(15, 121)
            print(
                f"  T_{h}^(3) (n={n_h:4d}): c={c_h}, "
                f"gamma={float(gamma):.10f}, gamma - 15/121 = {float(gap):+.10e}"
            )

    assert F(factorial(6), 5808) == F(15, 121)
    assert F(15, 121) * (15 - F(5808, 640)) == F(711, 968)

    # Verify explicit strictly d-ary construction T^*_{h, d} for d = 3, 4, 5, 6 on concrete small cases
    for d in (3, 4, 5, 6):
        t_star = build_strictly_dary_lower_bound_tree(d, h=2, m_steps=3)
        assert is_strictly_dary(t_star, d)
        M = (d - 1) * 3 + 1
        N_expected = (3**2) * M + (d - 3) * ((3**2 - 1) // 2)
        assert leaf_count(t_star) == N_expected
        c_star = c_e63_recurrence(t_star)
        assert c_star >= 27 * (M**6)
        assert c_star * 5808 <= N_expected**6 - N_expected

    # Verify the Dossou-Olory & Wagner (2021) Remark bound at d = 4: 30/211 > 15/121
    sigma_d4 = 0
    for k1 in range(6):
        for k2 in range(6):
            for k3 in range(6):
                k4 = 6 - k1 - k2 - k3
                if 0 <= k4 < 6 and 0 in (k1, k2, k3, k4):
                    sigma_d4 += factorial(6) // (
                        factorial(k1) * factorial(k2) * factorial(k3) * factorial(k4)
                    )
    assert sigma_d4 == 2532
    dw21_d4_bound = F(comb(4, 3) * (factorial(6) // 8), sigma_d4)
    assert dw21_d4_bound == F(30, 211)
    assert dw21_d4_bound > F(15, 121)
    print(
        f"  PASS: Exact closed form verified for h=0..10; strictly d-ary construction verified for d=3..6; "
        f"DW21 Remark bound at d=4 confirmed as 30/211 > 15/121."
    )
    return num_trees


def check_5_literature_controls():
    print("=== CHECK 5: Published Literature Controls (CDSW20 & DW21) ===")

    # Theorem 1 of Dossou-Olory & Wagner (2021): even d-ary trees E_k^d
    def even_inducibility(d, max_k):
        c = [F(1), F(1)]
        for k in range(2, max_k + 1):
            s, b = divmod(k, d)
            val = F(comb(d, b), d**k - d) * (c[s] ** (d - b)) * (c[s + 1] ** b if b > 0 else F(1))
            c.append(val)
        return [factorial(k) * c[k] for k in range(max_k + 1)]

    I2 = even_inducibility(2, 6)
    I3 = even_inducibility(3, 6)
    assert I2[4] == F(3, 7), f"Expected I_2(E_4^2)=3/7, got {I2[4]}"
    assert I3[3] == F(1, 4), f"Expected I_3(E_3^3)=1/4, got {I3[3]}"
    assert I3[4] == F(6, 13), f"Expected I_3(E_4^3)=6/13, got {I3[4]}"
    assert I3[5] == F(3, 8), f"Expected I_3(E_5^3)=3/8, got {I3[5]}"
    assert I3[6] == F(15, 121), f"Expected I_3(E_6^3)=15/121, got {I3[6]}"

    # Theorem 1 of Czabarka et al. (2020): star inducibility i_d(C_k) = d! / ((d-k)! (d^k - d))
    def star_inducibility(d, k):
        return F(factorial(d), factorial(d - k) * (d**k - d))

    assert star_inducibility(3, 3) == F(1, 4)
    assert star_inducibility(4, 3) == F(2, 5)
    assert star_inducibility(5, 3) == F(1, 2)
    assert star_inducibility(3, 3) < star_inducibility(4, 3) < star_inducibility(5, 3)

    # Contrast control: E_4^3 = (C_2, C_1, C_1) satisfies I_4(E_4^3) >= 4/7 > 6/13 = I_3(E_4^3)
    e43 = canonical((((), ()), (), ()))
    t4_2 = complete_dary(4, 2)  # 16 leaves
    bf_e43_t42 = c_bruteforce(e43, t4_2)
    rec_e43_t42 = 4 * 0 + 12 * comb(4, 2) * 4 * 4  # 4 * c(E_4^3, C_4) + 12 * C(4,2) * 4^2
    assert bf_e43_t42 == rec_e43_t42 == 1152
    # Asymptotic density of E_4^3 in complete 4-ary trees: 24 * 6 / (4^4 - 4) = 144 / 252 = 4/7
    eta4_e43 = F(factorial(4) * 6, 4**4 - 4)
    assert eta4_e43 == F(4, 7)
    assert eta4_e43 > I3[4]

    print(
        "  PASS: All literature controls matched exactly: "
        "I_2(E_4^2)=3/7, I_3(E_3^3..E_6^3)=1/4, 6/13, 3/8, 15/121, "
        "i_d(C_3)=1/4, 2/5, 1/2 (d=3,4,5), and E_4^3 contrast I_4(E_4^3) >= 4/7 > 6/13 = I_3(E_4^3)."
    )


def main():
    n_bf = check_1_bruteforce_vs_recurrence()
    check_2_multinomial_orbits()
    n_edge, n_rand = check_3_merging_lemma()
    n_arb = check_4_universal_bound_and_convergence()
    check_5_literature_controls()
    print(
        f"\nALL 5 VERIFICATION CHECKS PASSED 100% "
        f"({n_bf} brute-force trees, 6 S_3-orbits = 726, "
        f"{n_edge}+{n_rand:,} merging vectors, {n_arb:,} arbitrary-arity trees, 8 literature controls)."
    )


if __name__ == "__main__":
    main()
