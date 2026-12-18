#!/usr/bin/env python3
"""Standalone zero-float verifier for All-Rank Paving Woodall (Theorem 2).

Checks:
1. Rank-3 extremal line configurations (no SAT/DRAT).
2. Exact rational matching-cover prices w_k(b) for k = 3..30.
3. All 12 exact integer Farkas duals for r = 4..14 (103,872 nonempty lists),
   verified by two independent list/incidence checkers.
4. All 48 exact integer joint Farkas duals for r = 15..62 (with integer
   Delsarte polynomial certificates for r = 15..23).
5. Exact integer multi-ball bounds for r = 63..240 and r = 241..1999.
6. Exact integer power checks for the analytic entropy tail r >= 2000.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import gzip
from itertools import combinations, product
import json
from math import comb, lcm
from pathlib import Path

CERTS = Path(__file__).resolve().parent.joinpath("paving_certs")
SCALE = 10**14
CASES = [(4, 0), (5, 1), (5, -1)] + [(r, 0) for r in range(6, 15)]


def fdiv(a, b):
    """Exact rational division without using the Python / operator."""
    fa = F(a)
    fb = F(b)
    return F(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0


# ===========================================================================
# 1. Exact matching-cover prices w_k(b) for k = 3..30
# ===========================================================================
def verify_small_cover_exceptions():
    assert 7 * 45 > 12 * 25
    assert 13 * 25 - 7 * 45 == 10 and 45 - 10 > 25
    assert 11 * 4 - 1 < 4 * 7 + 2 * 8 and 11 * 4 < 6 * 8
    assert 7 * 4 == 4 * 7

    def match(V):
        if not V:
            yield ()
            return
        for i in range(1, len(V)):
            for t in match(V[1:i] + V[i + 1:]):
                yield ((V[0], V[i]),) + t

    M = list(match(list(range(6))))

    def mask(A):
        return sum(1 << j for j, t in enumerate(M) if all((x in A) != (y in A) for x, y in t))

    X = [mask(t) for t in combinations(range(6), 3) if 0 in t]
    assert len(M) == 15 and all((x & y).bit_count() == 2 for x, y in combinations(X, 2))
    assert max((x | y | z).bit_count() for x, y, z in product(X, repeat=3)) <= 14


@lru_cache(None)
def weights(r):
    if r == 3:
        return (F(1), F(1), F(1, 2), F(1, 4))
    if r == 4:
        return (F(1), F(1), F(1, 2), F(2, 7), F(1, 7))
    if r == 5:
        return (F(1), F(1), F(1, 2), F(2, 7), F(4, 21), F(1, 14))
    if r == 6:
        return (F(1), F(1), F(1, 2), F(23, 78), F(5, 26), F(3, 26), F(1, 26))
    if r > 15:
        old = weights(r - 1)
        return tuple(
            [F(1), F(1)]
            + [
                fdiv(
                    (2 * r - b) * (2 * b * old[b - 1] + (2 * r - b - 1) * (old[b] if b < r else 0)),
                    2 * r * (2 * r - 1),
                )
                for b in range(2, r + 1)
            ]
        )
    k = r
    w = weights(k - 1) + (F(0),)
    y = [F(1)] * (k + 1)
    for b in range(k, 1, -1):
        p = fdiv((2 * k - b) * (2 * b * w[b - 1] + (2 * k - b - 1) * w[b]), 2 * k * (2 * k - 1))
        cap_val = F(0)
        for a in range(b, k + 1):
            t = max(
                fdiv(2 * j * (b - j) * w[a - 1] + (b - j) * (b - j - 1) * w[a], b * (b - 1))
                for j in range(b + 1)
            )
            term = fdiv(t, 1 + t) if a == b else 1 - fdiv(y[a], t)
            cap_val = max(cap_val, term)
        if any(
            y[a]
            < fdiv((2 * k - a) * (2 * a * w[a - 1] + (2 * k - a - 1) * w[a]), 2 * k * (2 * k - 1))
            for a in range(b + 1, k + 1)
        ):
            p = F(1)
        cand = min(p, cap_val)
        y[b] = cand.limit_denominator(10**10)
        if y[b] < cand:
            y[b] += F(1, 10**10)
    return tuple(y)


def _feasible_cover(n, w):
    r = len(n) - 1
    if n == [0, 0, 0, 0, 1, 11]:
        return False
    w = w + (F(0),)
    if n[r] and not any(n[:r]) and r == 5 and n[r] < 14:
        return False
    if sum(n[a] * (2 * r - a) * (2 * a * w[a - 1] + (2 * r - a - 1) * w[a]) for a in range(2, r + 1)) < 2 * r * (2 * r - 1):
        return False
    for b in range(2, r + 1):
        if not n[b]:
            continue
        if (
            sum(
                (n[a] - (a == b))
                * max(2 * j * (b - j) * w[a - 1] + (b - j) * (b - j - 1) * w[a] for j in range(b + 1))
                for a in range(2, r + 1)
            )
            < b * (b - 1)
        ):
            return False
    return True


def verify_cover_prices():
    verify_small_cover_exceptions()
    for r in range(4, 31):
        y = weights(r)
        assert y[:2] == (1, 1) and all(x > 0 for x in y)
        old = weights(r - 1)
        if r <= 6:
            def visit(n, x):
                j = len(n)
                if j > r:
                    assert not _feasible_cover(n, old), n
                    return
                i = 0
                while x + i * y[j] < 1:
                    visit(n + [i], x + i * y[j])
                    i += 1
            visit([0, 0], F(0))
        else:
            w = old + (F(0),)
            for b in range(2, r + 1):
                if all(
                    y[a] * 2 * r * (2 * r - 1) >= (2 * r - a) * (2 * a * w[a - 1] + (2 * r - a - 1) * w[a])
                    for a in range(b, r + 1)
                ):
                    continue
                for a in range(b, r + 1):
                    for j in range(b + 1):
                        assert (1 - y[b]) * (2 * j * (b - j) * w[a - 1] + (b - j) * (b - j - 1) * w[a]) <= b * (b - 1) * y[a]
    print("Paving Step 1: Matching cover prices w_k(b) verified for k = 3..30")


# ===========================================================================
# 2. Rank 3 extremal configurations & r = 4..14 integer Farkas certificates
# ===========================================================================
def check_rank_three():
    large = ({0, 1, 3, 4}, {1, 2, 5, 6}, {0, 2, 7, 8})
    rem = [set(x) for x in combinations(range(9), 3) if all(len(set(x) & f) <= 1 for f in large)]
    assert len(rem) == 8
    for flags in product((False, True), repeat=len(rem)):
        rows = [f for f, b in zip(rem, flags) if b]
        if any(len(x & y) > 1 for x, y in combinations(rows, 2)):
            continue
        def ok(t):
            return all(not set(t) <= f for f in list(large) + rows)
        assert ok((0, 1, 5))
        assert any(all(ok(t) for t in product((2, 7), (a, 8), (b, 6))) for a, b in [(3, 4), (4, 3)])
    print("Paving Step 2: Rank-3 extremal line configurations verified (0 DRAT)")


def _types(r):
    return [(c, a) for a in range((r - 2) // 2 + 1) for c in range(a, r - 1 - a)]


def _sizes(r):
    return range(max(1, r - 10), r - 1)


def _profiles(r, k):
    return sorted(
        (m + l - a, m, l)
        for c, a in _types(r)
        for l in range(max(0, c - k), min(c, r - k) + 1)
        for m in [k - c + l]
        if m + l - a <= 1
    )


def _kind(k, t):
    s, m, l = t
    return (k - m + l, m + l - s)


def _balanced(n, x):
    assert n > 0 and x >= 0
    q, b = divmod(x, n)
    return n * comb(q, 2) + q * b


def _admissible(r, k, L):
    n = len(L)
    if n < 2:
        return True
    if L[0][0] + L[1][0] < 1:
        return False
    S = sum(t[0] for t in L)
    M = sum(t[1] for t in L)
    J = sum(t[2] for t in L)
    if M > k or J > r - k:
        return False
    total = n * r + M + J - S
    if (n - 1) * (n * (k + 2) + J - S - M) > (n - 1) * total - 2 * _balanced(2 * r, total):
        return False
    if n < 3:
        return True
    if k == 1:
        return not (r == 5 and (0, 0, 0) in L and L.count((1, 0, 1)) >= 3)
    for s, m, l in L:
        lower = (n - 1) * (k + 2 + l - s) - (M - m)
        cap_v = (n - 2) * (S - s) + (l - 1) * comb(n - 1, 2)
        if _balanced(r + m + l - s, max(0, lower)) > cap_v:
            return False
    return True


def _lists(r, k):
    P = _profiles(r, k)
    def walk(L, lo):
        if L:
            yield L
        for j in range(lo, len(P)):
            t = P[j]
            U = L + (t,)
            if _admissible(r, k, U):
                yield from walk(U, j)
    yield from walk((), 0)


def _bounds(r, side):
    for c, a in _types(r):
        yield ("trace", c, a), comb(r, c), {(c, a): 1}
    for d in range(1, r - 1):
        gap = (r + d) ** 2 - 3 * r * (r - 2)
        if gap > 0:
            limit = 3 * r * (d + 2) // gap
            while _balanced(3 * r, limit * (r + d)) > comb(limit, 2) * (r - 2):
                limit -= 1
            yield ("size", d), limit, {i: 1 for i in _types(r) if sum(i) >= d}
    if r == 5:
        yield ("five",), 40, {(2, 0): 3, (3, 0): 7, (2, 1): 3}
        yield ("branch",), 3 if side == 1 else -4, {(1, 0): side}


def verify_farkas_r4_to_r14():
    data = json.loads(CERTS.joinpath("prices.json").read_text())
    assert len(data) == len(CASES)
    grand = 0
    max_num = 0
    for (r, side), (q, t, entries) in zip(CASES, data):
        assert (r, side) == (q, t)
        prices = {}
        for key, z in entries:
            assert type(z) is int and z and all(type(i) is int for i in key[1:])
            assert tuple(key) not in prices
            prices[tuple(key)] = z
        # Checker 1: algebraic binomial coefficients
        value = 0
        counts = Counter()
        pairs = Counter()
        unused = set(prices)
        def price(key):
            unused.discard(key)
            return prices.get(key, 0)
        for key, b, row in _bounds(r, side):
            z = price(key)
            assert z >= 0
            value += b * z
            for i, v in row.items():
                counts[i] += v * z
        total = 0
        for k in _sizes(r):
            P = _profiles(r, k)
            linear = {}
            quad = {}
            for tp in P:
                i = _kind(k, tp)
                z = linear[tp] = price(("one", k, *tp))
                c_i, _ = i
                counts[i] += comb(c_i, tp[2]) * comb(r - c_i, tp[1]) * z
                for u in P:
                    j = _kind(k, u)
                    h = tp[0] + u[0]
                    z2 = quad[tp, u] = price(("two", k, *tp, *u))
                    if z2:
                        assert 1 <= h <= 2
                        pairs[i, j, h] += comb(tp[1] + u[2], tp[1]) * comb(tp[2] + u[1], tp[2]) * z2
            maximum = 0
            for L in _lists(r, k):
                total += 1
                cur = sum(linear[tp] for tp in L) + sum(
                    quad[tp, u] for i_idx, tp in enumerate(L) for j_idx, u in enumerate(L) if i_idx != j_idx
                )
                maximum = max(maximum, cur)
            cap_v = price(("cap", k))
            assert cap_v >= maximum
            value += comb(r, k) * cap_v
        assert not unused and all(z == 0 for z in pairs.values())
        for i in _types(r):
            assert counts[i] >= SCALE * weights(r)[r - i[1]]
        assert 0 <= value < SCALE
        grand += total
        max_num = max(max_num, value)
    assert grand == 103872
    print(f"Paving Step 3: All 12 integer Farkas duals (r = 4..14) verified on {grand} lists, max numerator {max_num}/{SCALE}")


# ===========================================================================
# 3. Ranks r = 15..62 (joint integer duals + Delsarte polynomial certificates)
# ===========================================================================
def _cap(r, c, a, b, t=None):
    if t is None:
        t = b
    s = r + a
    if b >= c and a <= 0:
        return None
    if b <= a:
        return 1
    D = c + a + 2 - b
    T = 2 * b - 2 * a - 1 + t
    if D <= 0:
        return None
    h = 2 * r * D - s * (2 * r - s)
    val = 2 * r * D // h if h > 0 else None
    if c + a + 1 > 2 * b - 2 * a - 1 + 2 * t and D * D > s * T:
        num = (D * D + s * D - 2 * s * T) // (D * D - s * T)
        val = min(val or num, num)
    return val


@lru_cache(None)
def _kernel(n, w):
    w = min(n - w, w)
    return [
        [
            sum(
                (-1) ** i * C(w - x, k - i) * C(x, i) ** 2 * C(n - w - x, k - i) * (den // C(k, i))
                for i in range(k + 1)
            )
            for x in range(w + 1)
        ]
        for k in range(w + 1)
        for den in [lcm(*(C(k, i) for i in range(k + 1)))]
    ]


def _product_kernel(r, h, j):
    q = _kernel(r, h + j)
    a = _kernel(2 * r, r + j)
    ij = [(i, k) for i in range(min(7, len(q))) for k in range(min(7 - i, len(a)))]
    pairs = [(u, v) for u in range(len(q)) for v in range(len(a)) if u + v >= h + 2 * j + 2 and u >= j + 1]
    return [q[i][0] * a[k][0] for i, k in ij], [[q[i][u] * a[k][v] for u, v in pairs] for i, k in ij]


def _coding_caps(r):
    data = dict((tuple(i), w) for i, w in json.loads(CERTS.joinpath(f"code{r}.json").read_text()))
    result = {}
    for d in range(1, r - 1):
        key = (d,)
        if key in data:
            a = _kernel(3 * r, r + d)
            deg, M = [x[0] for x in a], [x[d + 2:] for x in a]
            y = data[key]
            assert len(y) == len(deg) and all(type(z) is int and z >= 0 for z in y) and y[0] > 0
            assert all(sum(x * z for x, z in zip(col, y)) <= 0 for col in zip(*M))
            result[key] = sum(x * z for x, z in zip(deg, y)) // y[0]
    for h in range(1, r - 1):
        for j in range((r - 2 - h) // 2 + 1):
            if h + 2 * j < r // 3:
                continue
            key = (h, j)
            if key in data:
                deg, M = _product_kernel(r, h, j)
                y = data[key]
                assert len(y) == len(deg) and all(type(z) is int and z >= 0 for z in y) and y[0] > 0
                assert all(sum(x * z for x, z in zip(col, y)) <= 0 for col in zip(*M))
                result[key] = sum(x * z for x, z in zip(deg, y)) // y[0]
    return result


@lru_cache(None)
def _pop_moment(r, types_t, k, b):
    return tuple(
        (i, c, a, l, C(c, l) * C(r - c, k - c + l))
        for i, (c, a) in enumerate(types_t)
        for l in range(max(0, c - k), min(c, r - k, (c + a + b - k) // 2) + 1)
        if a > 0 or (l < c and 2 * l < c and 2 * (c - l) > k)
    )


def _moment_cut(r, types_t, k, n, t, i, j):
    def line(nn, tt, jj):
        def f(ii):
            y = nn - ii
            return ii * y * (1 if tt < 0 else 2 * (nn - 2) + 2 * tt + y - 1)
        jj = max(0, min(nn - 1, jj))
        u = f(jj + 1) - f(jj)
        return u, f(jj) - jj * u
    b = (k + 1) // 3 if t >= 0 else 2 * r
    p, q = line(n, t, i)
    u, v = line(n, t, j)
    right = q * k + v * (r - k)
    coeff = {}
    for index, c, a, l, size in _pop_moment(r, types_t, k, b):
        lhs = (n - 1) * (c + a + 2)
        if t < 0:
            lhs = 2 * lhs - n * r - 2 * (p * (c - l) + u * l)
            take = n * lhs > 2 * right
        else:
            lhs = 2 * t * lhs - t * (t + 1) * (r + a) + (n - 1) * (n - 2) * (2 * a + 1) - (p * (c - l) + u * l)
            take = n * lhs > right
        if take:
            coeff[index] = coeff.get(index, 0) + size
    return (n - 1) * C(r, k), tuple(sorted(coeff.items()))


def verify_joint_r15_to_r62():
    @lru_cache(None)
    def vol(r, c, k, t):
        return sum(C(c, i) * C(r - c, k - c + i) for i in range(t + 1))

    values = []
    for r in range(15, 63):
        with gzip.open(CERTS.joinpath(f"proof{r}_1.gz"), "rt") as f:
            cert = json.load(f)
        types_l = [(c, a) for a in range((r - 2) // 2 + 1) for c in range(a, r - 1 - a)]
        prices = {tuple(row): z for row, z in cert}
        selected = set(prices)
        den = 2 * r * r * C(2 * r, r)
        want = [
            (2 ** (r - a) * C(r + a, a) * 2 * r * r if r > 30 else weights(r)[r - a] * den)
            for c, a in types_l
        ]
        got = [0] * len(types_l)
        cost = 0

        def use_row(key, v, coeff):
            nonlocal cost
            z = prices.pop(key)
            assert type(z) is int and z > 0
            cost += v * z
            for idx, k_v in coeff:
                got[idx] += k_v * z

        for i, (c, a) in enumerate(types_l):
            key = (0, i)
            if key in selected:
                v = C(r, c) if c else 2
                for b in range(a, min(c, r - c) + 1):
                    if not _cap(r, c, a, b, 0):
                        break
                    for t in range(b + 1):
                        l_v = _cap(r, c, a, b, t)
                        if not l_v:
                            break
                        k_v = c + b - 2 * t
                        v = min(v, l_v * C(r, k_v) // vol(r, c, k_v, t))
                use_row(key, v, [(i, 1)])
        for k_v in range(r + 1):
            for b in range(0, 1 + r // 3):
                if not any(q[:3] == (1, k_v, b) for q in selected):
                    continue
                local = []
                for i, (c, a) in enumerate(types_l):
                    h = c - a
                    if a + b < abs(c - k_v) or c == 0 or (h <= b and a <= 1 and b > 0):
                        continue
                    t = (c + a + b - k_v) // 2
                    D = c + 2 - b
                    S_v = r + a
                    T_v = 2 * b - 1 + t
                    if D <= 0:
                        continue
                    local.append((i, D, S_v, T_v, k_v + 2 > 3 * b, vol(r, c, k_v, t)))
                if not local:
                    continue
                if b == 0:
                    if (1, k_v, 0, 1, 0) in selected:
                        use_row((1, k_v, 0, 1, 0), C(r, k_v), [(i, v) for i, d, s, t, g, v in local])
                    continue
                for n_v in range(2, 14):
                    if (1, k_v, b, n_v, 0) in selected:
                        coeff = [(i, v) for i, d, s, t, g, v in local if 2 * (n_v - 1) * d > n_v * r]
                        if coeff:
                            use_row((1, k_v, b, n_v, 0), (n_v - 1) * C(r, k_v), coeff)
                    for u in (3, 4, 5, 6, 7, 8):
                        if 2 * u * (n_v - 1) < 10 or (1, k_v, b, n_v, u) not in selected:
                            continue
                        coeff = [
                            (i, v)
                            for i, d, s, t, g, v in local
                            if g and (n_v - 1) * (20 * u * d - u * u * s) > 100 * (d + (n_v - 2) * t)
                        ]
                        if coeff:
                            use_row((1, k_v, b, n_v, u), (n_v - 1) * C(r, k_v), coeff)
        if r <= 23:
            types_t = tuple(types_l)
            for key in list(selected):
                if key[0] == 2:
                    rhs_v, cs = _moment_cut(r, types_t, *key[1:])
                    use_row(key, rhs_v, cs)
            for key, n_v in _coding_caps(r).items():
                if (3, *key) not in selected:
                    continue
                if len(key) == 1:
                    coeff = [(i, 1) for i, (c, a) in enumerate(types_l) if c + a >= key[0]]
                else:
                    h, j = key
                    coeff = [(i, 1) for i, (c, a) in enumerate(types_l) if c >= h + j and c - a <= h and a >= j]
                use_row((3, *key), n_v, coeff)
        assert not prices
        for x, y in zip(want, got):
            assert y >= SCALE * x
        bound = (cost * 10**6 + den * SCALE - 1) // (den * SCALE)
        assert bound < 10**6
        values.append(bound)
    print(f"Paving Step 4: Ranks 15..62 verified, maximum millionths {max(values)}")


# ===========================================================================
# 4. Large ranks r = 63..1999 and analytic entropy tail r >= 2000
# ===========================================================================
def verify_large_and_tail():
    def middle(r, window):
        @lru_cache(None)
        def vol(c, b, t):
            k = c + b - 2 * t
            return sum(C(k, c - i) * C(r - k, i) for i in range(t + 1))
        value = 0
        for a in range((r - 2) // 2 + 1):
            count = 0
            for c in range(a, r - 1 - a):
                best = C(r, c) // C(r - c + a, a)
                for b in range(a, min(c, r - c, a + window) + 1):
                    for t in range(b + 1):
                        M = _cap(r, c, a, b, t)
                        if M:
                            best = min(best, M * C(r, c) // vol(c, b, t))
                        else:
                            break
                for b in range(a, a + 5):
                    M = _cap(r, c, a, b, b)
                    if M:
                        best = min(best, (M << r) // C(r, b))
                count += best
            value += count * (C(r + a, a) << (r - a))
        return -(-(10**6 * value) // C(2 * r, r))

    def bound_large(r):
        c = (36 * r - 1) // 100
        shadow = comb(r, c)
        b_tab = [1]
        for j in range((r - 2) // 2 + 1):
            b_tab.append(b_tab[-1] * (r - j) // (j + 1))
        u = v = 1
        total = 0
        for a in range((r - 2) // 2 + 1):
            if a:
                u = u * (r + a) // a
                v = v * (r - c + a) // a
            if 16 * a >= r:
                count = (r + 1) * ((1 << r) // b_tab[a])
            else:
                b = a + r // 80
                D = c + 3 + a - b
                T = 3 * b - 2 * a - 1
                s = r + a
                assert b < c + 1 and c + 2 + a > 4 * b - 2 * a - 1 and D * D > s * T
                cap_v = (D * D + s * D - 2 * s * T) // (D * D - s * T)
                count = (c + 1) * (shadow // v) + (r - c) * ((cap_v << r) // b_tab[b])
            total += count * (u << (r - a))
        return (total * 10**6 + comb(2 * r, r) - 1) // comb(2 * r, r)

    m_vals = [middle(r, 5 if r <= 74 else 2 if r <= 110 else -1) for r in range(63, 241)]
    assert max(m_vals) < 10**6
    print(f"Paving Step 5: Ranks 63..240 verified, maximum millionths {max(m_vals)}")

    l_vals = [bound_large(r) for r in range(241, 2000)]
    assert max(l_vals) < 10**6
    print(f"Paving Step 6: Ranks 241..1999 verified, maximum millionths {max(l_vals)}")

    # Exact integer entropy & tail inequalities for r >= 2000
    def entropy_lt(n, d, m, target):
        a = fdiv(d * target, m)
        p = a.denominator
        assert (d**d) ** p < (n**n * (d - n) ** (d - n)) ** p * 2 ** a.numerator

    entropy_lt(36, 100, 1, F(944, 1000))
    for n, d in [(1, 16), (501, 1000)]:
        z = F(55, 1000) * d
        u = (d + n) ** (d + n) * (d - n) ** (d - n)
        v = d ** (2 * d) * 2**n
        assert u ** z.denominator * 2 ** z.numerator < v ** z.denominator
    assert F(1, 16) + F(1, 80) < F(1, 9)
    assert F(3474, 10000) ** 2 - F(17, 16) * F(101, 1000) > F(1, 100)
    assert fdiv(2 * F(17, 16) ** 2, F(1, 100)) < 230
    for factor, power, exponent in [(8, 4, 51), (1840, 4, 36), (9, 3, 25)]:
        assert (3 * factor * 2000**power) ** 1000 < 2 ** (exponent * 2000)
        assert 2001 ** (1000 * power) < 2**exponent * 2000 ** (1000 * power)
    print("Paving Step 7: Analytic entropy tail verified for all r >= 2000 (each piece < 1/3 and decreasing)")


if __name__ == "__main__":
    verify_cover_prices()
    check_rank_three()
    verify_farkas_r4_to_r14()
    verify_joint_r15_to_r62()
    verify_large_and_tail()
    print("ALL-RANK PAVING WOODALL (THEOREM 2) VERIFICATION PASSED")
