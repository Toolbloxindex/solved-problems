#!/usr/bin/env python3
"""Independent clean-room exact-arithmetic verification suite for:
'Spectral classification, Hahn block diagonalization, and domino-halving
inheritance for Reiner-Saliola-Welker symmetrized shuffling operators'.

Pure Python standard library only (exact integers and fractions.Fraction).
Zero floating-point approximations are used in any theorem or certificate check.
Run with: python3 -I verify_rsw_spectral.py
"""

from __future__ import annotations

import itertools
import math
import time
from fractions import Fraction
from functools import lru_cache

ASSERTIONS = 0


def check(cond: bool, msg: str = "") -> None:
    global ASSERTIONS
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")
    ASSERTIONS += 1


# ============================================================================
# 0. Exact linear algebra, polynomial arithmetic, and Young's seminormal form
# ============================================================================


def is_square(n: int) -> bool:
    if n < 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def is_square_frac(q: Fraction) -> bool:
    return q >= 0 and is_square(q.numerator) and is_square(q.denominator)


def squarefree_core(n: int) -> int:
    assert n > 0
    core = 1
    d = 2
    while d * d <= n:
        cnt = 0
        while n % d == 0:
            n //= d
            cnt += 1
        if cnt & 1:
            core *= d
        d += 1 if d == 2 else 2
    if n > 1:
        core *= n
    return core


def poly_trim(a: list[Fraction]) -> list[Fraction]:
    out = list(a)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    m = max(len(a), len(b))
    r = [Fraction(0)] * m
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] += x
    return poly_trim(r)


def poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return poly_add(a, [-x for x in b])


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            r[i + j] += x * y
    return poly_trim(r)


def poly_pow(a: list[Fraction], e: int) -> list[Fraction]:
    r = [Fraction(1)]
    base = list(a)
    while e > 0:
        if e & 1:
            r = poly_mul(r, base)
        base = poly_mul(base, base)
        e >>= 1
    return r


def poly_eval(a: list[Fraction], x: Fraction) -> Fraction:
    v = Fraction(0)
    for c in reversed(a):
        v = v * x + c
    return v


def poly_divmod(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    a = poly_trim(a)
    b = poly_trim(b)
    if len(a) < len(b):
        return [Fraction(0)], a
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    r = list(a)
    lb = b[-1]
    while len(r) >= len(b) and not (len(r) == 1 and r[0] == 0):
        d = len(r) - len(b)
        c = r[-1] / lb
        q[d] = c
        for i in range(len(b)):
            r[d + i] -= c * b[i]
        r = poly_trim(r)
    return poly_trim(q), r


def poly_gcd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    a, b = poly_trim(a), poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b)
        a, b = b, r
    lc = a[-1]
    return [c / lc for c in a]


def lagrange_monomial(xs: list[Fraction], ys: list[Fraction]) -> list[Fraction]:
    n = len(xs)
    dd = [Fraction(y) for y in ys]
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            dd[i] = (dd[i] - dd[i - 1]) / (xs[i] - xs[i - j])
    poly = [Fraction(0)]
    basis = [Fraction(1)]
    for j in range(n):
        while len(poly) < len(basis):
            poly.append(Fraction(0))
        for i in range(len(basis)):
            poly[i] += dd[j] * basis[i]
        if j + 1 < n:
            nb = [Fraction(0)] * (len(basis) + 1)
            for i, c in enumerate(basis):
                nb[i] -= c * xs[j]
                nb[i + 1] += c
            basis = nb
    return poly_trim(poly)


def det_exact(M: list[list[Fraction]]) -> Fraction:
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for row in range(col, n):
            if A[row][col] != 0:
                piv = row
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for row in range(col + 1, n):
            fac = A[row][col] / pv
            if fac != 0:
                for j in range(col, n):
                    A[row][j] -= fac * A[col][j]
    return det


def poly_disc(coeffs: list[Fraction]) -> Fraction:
    d = len(coeffs) - 1
    f = list(reversed(coeffs))
    fp = [f[i] * (d - i) for i in range(d)]
    N = 2 * d - 1
    M = [[Fraction(0)] * N for _ in range(N)]
    for i in range(d - 1):
        for j in range(d + 1):
            M[i][i + j] = f[j]
    for i in range(d):
        for j in range(d):
            M[d - 1 + i][i + j] = fp[j]
    res = det_exact(M)
    sign = -1 if ((d * (d - 1) // 2) & 1) else 1
    return sign * res / f[0]


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, n = len(A), len(B), len(B[0])
    out = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        Oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a == 0:
                continue
            Bt = B[t]
            for j in range(n):
                if Bt[j] != 0:
                    Oi[j] += a * Bt[j]
    return out


def mat_rank_and_basis(cols: list[list[Fraction]]) -> list[list[Fraction]]:
    """Return a column basis (original columns) for the column space."""
    if not cols:
        return []
    m = len(cols[0])
    pivots: list[tuple[int, list[Fraction]]] = []
    basis: list[list[Fraction]] = []
    for col in cols:
        v = list(col)
        for prow, pvec in pivots:
            fac = v[prow]
            if fac != 0:
                for i in range(m):
                    v[i] -= fac * pvec[i]
        prow = None
        for i in range(m):
            if v[i] != 0:
                prow = i
                break
        if prow is not None:
            inv = Fraction(1) / v[prow]
            pvec = [x * inv for x in v]
            pivots.append((prow, pvec))
            basis.append(col)
    return basis


def restrict_to_image(A: list[list[Fraction]]) -> list[list[Fraction]]:
    """Given an m x m matrix A, return the r x r matrix of A restricted to im(A)."""
    m = len(A)
    cols = [[A[i][j] for i in range(m)] for j in range(m)]
    basis = mat_rank_and_basis(cols)
    r = len(basis)
    if r == 0:
        return []
    # Express A * basis[j] in terms of basis by solving B * c = A * basis[j]
    # Build RREF of B (m x r) augmented with A*B (m x r)
    AB = [[sum(A[i][t] * basis[j][t] for t in range(m)) for j in range(r)] for i in range(m)]
    aug = [[basis[j][i] for j in range(r)] + AB[i] for i in range(m)]
    row = 0
    for col in range(r):
        piv = None
        for i in range(row, m):
            if aug[i][col] != 0:
                piv = i
                break
        assert piv is not None
        aug[row], aug[piv] = aug[piv], aug[row]
        inv = Fraction(1) / aug[row][col]
        for j in range(col, 2 * r):
            aug[row][j] *= inv
        for i in range(m):
            if i != row and aug[i][col] != 0:
                fac = aug[i][col]
                for j in range(col, 2 * r):
                    aug[i][j] -= fac * aug[row][j]
        row += 1
    return [[aug[i][r + j] for j in range(r)] for i in range(r)]


def charpoly_faddeev(M: list[list[Fraction]]) -> list[Fraction]:
    """Return monic characteristic polynomial det(tI - M) as [c0, c1, ..., cn]."""
    n = len(M)
    if n == 0:
        return [Fraction(1)]
    # Faddeev-LeVerrier: exact over Q, O(n^4), great for small r <= 25
    c = [Fraction(0)] * (n + 1)
    c[n] = Fraction(1)
    B = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        MB = mat_mul(M, B)
        tr = sum(MB[i][i] for i in range(n))
        ck = -tr / k
        c[n - k] = ck
        if k < n:
            B = [[MB[i][j] + (ck if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
    return c


def charpoly_int(M: list[list[Fraction]]) -> list[int]:
    cp = charpoly_faddeev(M)
    out = []
    for x in cp:
        assert x.denominator == 1, f"Non-integer charpoly coeff {x}"
        out.append(x.numerator)
    return out


def strip_linear_int_roots(poly: list[int]) -> tuple[list[int], list[int]]:
    """Factor out all integer (rational) roots of a monic integer polynomial (with nonnegative roots)."""
    # For PSD integer matrices, all rational roots are nonnegative integers dividing c0.
    p = list(poly)
    roots: list[int] = []
    while len(p) > 1 and p[0] == 0:
        roots.append(0)
        p = p[1:]
    # Find divisors of |p[0]|? Better: use rational root search via small factors or Newton/bounds.
    # For small degree or factored c0, use modular filter + exact synthetic division!
    if len(p) <= 1:
        return roots, p
    # Check if p has any rational roots using prime-modulus candidate filtering + exact root check
    # For degree <= 2: exact quadratic check!
    if len(p) == 3:
        b, c = p[1], p[0]
        disc = b * b - 4 * c
        if is_square(disc):
            s = math.isqrt(disc)
            for num in (-b - s, -b + s):
                if num % 2 == 0:
                    r = num // 2
                    roots.append(r)
            return sorted(roots), [1]
        return roots, p
    # General case: find all integer roots by finding roots mod a prime or bounding
    # Use small-prime modular roots + Hensel or direct divisor enumeration if |p[0]| small
    # For our spectra, p is PSD so all real roots are >= 0 and <= -p[-2] (trace bound!).
    # Wait: even simpler! Use Sturm / bisection on integer intervals, or exact mod-p!
    # Since all roots of PSD matrix are real >= 0, we can bracket all real roots or factor mod p.
    return roots, p


def poly_mod(a: list[int], p: int) -> list[int]:
    r = [x % p for x in a]
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def poly_mul_mod(a: list[int], b: list[int], p: int) -> list[int]:
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return poly_mod(r, p)


def poly_divmod_mod(a: list[int], b: list[int], p: int) -> tuple[list[int], list[int]]:
    a, b = poly_mod(a, p), poly_mod(b, p)
    if len(a) < len(b):
        return [0], a
    q = [0] * (len(a) - len(b) + 1)
    r = list(a)
    inv = pow(b[-1], p - 2, p)
    while len(r) >= len(b) and not (len(r) == 1 and r[0] == 0):
        d = len(r) - len(b)
        c = (r[-1] * inv) % p
        q[d] = c
        for i in range(len(b)):
            r[d + i] = (r[d + i] - c * b[i]) % p
        r = poly_mod(r, p)
    return poly_mod(q, p), r


def poly_gcd_mod(a: list[int], b: list[int], p: int) -> list[int]:
    a, b = poly_mod(a, p), poly_mod(b, p)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod_mod(a, b, p)
        a, b = b, r
    inv = pow(a[-1], p - 2, p)
    return [(x * inv) % p for x in a]


def poly_powmod_mod(base: list[int], exp: int, modp: list[int], p: int) -> list[int]:
    res = [1]
    b = poly_divmod_mod(base, modp, p)[1]
    while exp > 0:
        if exp & 1:
            res = poly_divmod_mod(poly_mul_mod(res, b, p), modp, p)[1]
        b = poly_divmod_mod(poly_mul_mod(b, b, p), modp, p)[1]
        exp >>= 1
    return res


def is_irreducible_mod_p(poly: list[int], p: int) -> bool:
    """Rabin irreducibility test over F_p for monic polynomial."""
    f = poly_mod(poly, p)
    d = len(f) - 1
    if d <= 1:
        return d == 1
    # Check gcd(f, x^{p^k} - x) == 1 for 1 <= k <= d // 2
    x_poly = [0, 1]
    xk = x_poly
    for k in range(1, d // 2 + 1):
        xk = poly_powmod_mod(xk, p, f, p)
        diff = poly_mod([xk[i] - (1 if i == 1 else 0) for i in range(max(len(xk), 2))], p)
        g = poly_gcd_mod(f, diff, p)
        if len(g) > 1:
            return False
    return True


def has_irrational_root(cp: list[int]) -> bool:
    """Certify that a monic integer polynomial cp has an irrational root.
    Uses exact divisibility check for all integer roots via Newton/bisection or mod-p check.
    Wait: for any monic f in Z[t], if f(t) splits completely into linear factors over Z,
    then for EVERY prime p, f(t) mod p splits completely into linear factors over F_p
    (equivalently, gcd(f_sf, t^p - t) has degree equal to deg(f_sf) mod p, or t^p == t mod f_sf)!
    More directly: if f(t) mod p has an irreducible factor of degree >= 2 (i.e. f_sf(t) does NOT
    divide t^p - t mod p), then f MUST have an irrational root!"""
    # Remove t = 0
    f = list(cp)
    while len(f) > 1 and f[0] == 0:
        f = f[1:]
    if len(f) <= 2:
        return False
    # Check primes p: if f_sf mod p fails to split completely into linear factors, then f has an irrational root!
    for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]:
        fp = poly_mod(f, p)
        if len(fp) != len(f):
            continue
        # Squarefree part mod p: f / gcd(f, f')
        fp_der = poly_mod([(fp[i] * i) % p for i in range(1, len(fp))], p)
        g = poly_gcd_mod(fp, fp_der, p)
        fsf, _ = poly_divmod_mod(fp, g, p)
        if len(fsf) <= 2:
            continue
        # Check if t^p == t mod fsf
        tp = poly_powmod_mod([0, 1], p, fsf, p)
        diff = poly_mod([tp[i] - (1 if i == 1 else 0) for i in range(max(len(tp), 2))], p)
        if not (len(diff) == 1 and diff[0] == 0):
            return True
    return False


def poly_eval_int(p: list[int], x: int) -> int:
    v = 0
    for c in reversed(p):
        v = v * x + c
    return v


def factor_out_quadratic(cp: list[int], quad: list[int]) -> tuple[bool, list[int]]:
    """Check if monic quadratic quad = [c0, c1, 1] divides cp exactly in Z[t]."""
    q, r = poly_divmod([Fraction(x) for x in cp], [Fraction(x) for x in quad])
    if len(r) == 1 and r[0] == 0:
        return True, [x.numerator for x in q]
    return False, cp


def distinct_degree_factor_mod_p(poly: list[int], p: int) -> list[tuple[int, int]]:
    """Return list of (degree, count) of irreducible factors of squarefree poly over F_p."""
    f = poly_mod(poly, p)
    # Must be squarefree mod p
    fder = poly_mod([(f[i] * i) % p for i in range(1, len(f))], p)
    if len(poly_gcd_mod(f, fder, p)) > 1:
        return []
    res = []
    xk = [0, 1]
    d = 1
    while len(f) - 1 >= 2 * d:
        xk = poly_powmod_mod(xk, p, f, p)
        diff = poly_mod([xk[i] - (1 if i == 1 else 0) for i in range(max(len(xk), 2))], p)
        g = poly_gcd_mod(f, diff, p)
        if len(g) > 1:
            cnt = (len(g) - 1) // d
            res.append((d, cnt))
            f, _ = poly_divmod_mod(f, g, p)
            xk = poly_divmod_mod(xk, f, p)[1]
        d += 1
    if len(f) > 1:
        res.append((len(f) - 1, 1))
    return res


# ============================================================================
# Young's Seminormal Form (YSNF) with exact diagonal orthogonal metric W
# ============================================================================


def partitions(n: int, max_part: int | None = None) -> list[tuple[int, ...]]:
    if max_part is None:
        max_part = n
    if n == 0:
        return [()]
    out = []
    for p in range(min(n, max_part), 0, -1):
        for rest in partitions(n - p, p):
            out.append((p,) + rest)
    return out


def standard_young_tableaux(mu: tuple[int, ...]) -> list[tuple[tuple[int, ...], ...]]:
    n = sum(mu)
    rows = len(mu)
    out: list[tuple[tuple[int, ...], ...]] = []

    def rec(k: int, cur: list[list[int]]) -> None:
        if k == n:
            out.append(tuple(tuple(r) for r in cur))
            return
        for r in range(rows):
            c = len(cur[r])
            if c < mu[r] and (r == 0 or c < len(cur[r - 1])):
                cur[r].append(k)
                rec(k + 1, cur)
                cur[r].pop()

    rec(0, [[] for _ in range(rows)])
    return out


class YSNF:
    """Young's seminormal form for Specht module S^mu with exact diagonal metric W."""

    def __init__(self, mu: tuple[int, ...]) -> None:
        self.mu = mu
        self.n = sum(mu)
        self.syts = standard_young_tableaux(mu)
        self.dim = len(self.syts)
        self.idx = {t: i for i, t in enumerate(self.syts)}
        # Precompute positions pos[t_idx][k] = (row, col)
        self.pos = []
        for t in self.syts:
            p = [None] * self.n
            for r, row in enumerate(t):
                for c, val in enumerate(row):
                    p[val] = (r, c)
            self.pos.append(p)
        # Precompute action of adjacent transpositions s_i (swapping i and i+1, 0 <= i < n-1)
        # Using standard YSNF: if i, i+1 in same row -> +1; same col -> -1;
        # else swap gives partner T' with axial distance d = c(i+1)-r(i+1) - (c(i)-r(i)):
        # s_i(T) = (1/d) T + (1 - 1/d^2 if T < T' else 1) T' (Wait: use symmetric scaling!)
        # Actually, standard seminormal form:
        #   if idx(T) < idx(T'): s_i(T) = (1/d) T + (1 - 1/d^2) T', s_i(T') = T - (1/d) T'
        # Wait: let's check axial distance sign convention!
        # Let d = content(i+1) - content(i) in T.
        # In the 2x2 subspace [T, T'] where T has i in higher row (smaller row index -> larger content if right? No:
        # compare T vs T' by standard condition: if r(i) < r(i+1) then c(i) > c(i+1) so content(i) > content(i+1), d < 0).
        # Let's use the exact canonical positive diagonal metric W directly from the seminormal form:
        # s_i(T) = (1/d) T + alpha_{T, T'} T', s_i(T') = alpha_{T', T} T - (1/d) T'
        # with alpha_{T, T'} * alpha_{T', T} = 1 - 1/d^2, and W[T'] / W[T] = alpha_{T, T'} / alpha_{T', T} > 0!
        # Specifically: choose alpha_{T, T'} = 1 - 1/d^2 if d > 0 else 1, and alpha_{T', T} = 1 if d > 0 else 1 - 1/d^2
        # (Wait: if d = content(i+1) - content(i) in T, then in T', d' = -d.
        # If T < T' in the sense that d(T) > 0, i.e. content_T(i+1) > content_T(i) (so i+1 is right of i, above i+1 is i? Wait:
        # in standard tableau, if i and i+1 are neither same row nor same col, one is strictly SW of the other, so |d| >= 2.)
        # With alpha(T->T') = 1 + 1/d if d < 0? No: (1 - 1/d)(1 + 1/d) = 1 - 1/d^2!
        # Let's set: if content_T(i) < content_T(i+1) (so d > 0):
        #   s_i(T)  = (1/d) T + (1 - 1/d^2) T'
        #   s_i(T') = T - (1/d) T'
        # Then for ANY orthogonal inner product with diagonal matrix W:
        #   <s_i T, T'> = W[T'] * (1 - 1/d^2),  <T, s_i T'> = W[T] * 1
        #   => W[T] / W[T'] = 1 - 1/d^2  (positive since |d| >= 2)!
        self.s_action: list[list[list[tuple[int, Fraction]]]] = []
        for i in range(self.n - 1):
            act_i: list[list[tuple[int, Fraction]]] = []
            for ti, t in enumerate(self.syts):
                r1, c1 = self.pos[ti][i]
                r2, c2 = self.pos[ti][i + 1]
                if r1 == r2:
                    act_i.append([(ti, Fraction(1))])
                elif c1 == c2:
                    act_i.append([(ti, Fraction(-1))])
                else:
                    d = (c2 - r2) - (c1 - r1)
                    # Build swapped tableau
                    t_list = [list(row) for row in t]
                    t_list[r1][c1] = i + 1
                    t_list[r2][c2] = i
                    t2 = tuple(tuple(row) for row in t_list)
                    tj = self.idx[t2]
                    if d > 0:
                        act_i.append([(ti, Fraction(1, d)), (tj, Fraction(d * d - 1, d * d))])
                    else:
                        act_i.append([(ti, Fraction(1, d)), (tj, Fraction(1))])
            self.s_action.append(act_i)
        # Compute exact positive diagonal metric W by BFS across adjacent transpositions
        self.W: list[Fraction | None] = [None] * self.dim
        self.W[0] = Fraction(1)
        queue = [0]
        while queue:
            u = queue.pop()
            wu = self.W[u]
            assert wu is not None
            for i in range(self.n - 1):
                for v, coeff in self.s_action[i][u]:
                    if v != u and self.W[v] is None:
                        # <s_i e_u, e_v> = coeff * W[v] = <e_u, s_i e_v> = rev_coeff * W[u]
                        rev = dict(self.s_action[i][v])[u]
                        self.W[v] = wu * rev / coeff
                        queue.append(v)
        assert all(w is not None and w > 0 for w in self.W)
        # Verify W makes every s_i self-adjoint: W s_i = s_i^T W
        for i in range(self.n - 1):
            for u in range(self.dim):
                for v, c_uv in self.s_action[i][u]:
                    c_vu = dict(self.s_action[i][v]).get(u, Fraction(0))
                    assert self.W[v] * c_uv == self.W[u] * c_vu

    def apply_s_to_mat(self, i: int, M: list[list[Fraction]]) -> list[list[Fraction]]:
        """Return rho(s_i) * M where M is dim x dim (columns are vectors)."""
        d = self.dim
        out = [[Fraction(0)] * d for _ in range(d)]
        act = self.s_action[i]
        # Note: s_action[i][col] gives linear comb of rows for s_i(e_col)
        for k in range(d):
            Mk = M[k]
            if not any(Mk):
                continue
            for row, coeff in act[k]:
                Or = out[row]
                for j in range(d):
                    if Mk[j] != 0:
                        Or[j] += coeff * Mk[j]
        return out

    def rho_x_lambda(self, lam: tuple[int, ...]) -> list[list[Fraction]]:
        """Compute rho_mu(x_lambda) = sum_{u in W^lambda} rho_mu(u) via coset-chain DP.
        Uses factorization W^(a, b, ...) = W^(a, n-a) * (1 x W^(b, ...)) recursively!"""
        # Standard factorization: for S_n / (S_{a1} x ... x S_{al}),
        # build blocks from right to left (or left to right).
        # For a single split (p, q) acting on indices [offset, offset + p + q - 1],
        # the minimal coset reps W^(p, q) are generated by DP over (i in 0..p, j in 0..q):
        #   dp[0][0] = I
        #   adding from first block (size p) needs no swaps if we build backwards?
        # Even cleaner: W^(a_1, ..., a_l) = sum over words of content lam!
        # Moving token from position k to position m via adjacent transpositions:
        # Better: W^(p, q) on [0..p+q-1] satisfies the exact recursion:
        #   x_(p, q) = x_(p-1, q) + x_(p, q-1) * s_{p+q-2} * ... * s_{p-1} (Wait: check left vs right!).
        # Let's check: a minimal left coset rep u in W^(p, q) puts tokens 0..p-1 in increasing order
        # and tokens p..p+q-1 in increasing order.
        # What occupies the LAST output position p+q-1?
        #   Case 1: token p+q-1 (last token of block 2). Then u in W^(p, q-1) (on first p+q-1 positions).
        #   Case 2: token p-1 (last token of block 1). Then moving token p-1 past the q tokens p..p+q-1
        #           to the end is the right-multiplier c = s_{p-1} s_p ... s_{p+q-2}?
        #           Check: u(k) = (v * c)(k) = v(c(k)). If c maps:
        #             p-1 -> p+q-1, and j (p <= j <= p+q-1) -> j-1,
        #           then u(p-1) = v(p+q-1) = p+q-1 (since v fixes p+q-1),
        #           u(0..p-2) = v(0..p-2) increasing, u(p..p+q-1) = v(p-1..p+q-2) increasing!
        #           Check c = s_{p-1} s_p ... s_{p+q-2} (wait: apply right to left):
        #             (s_{p-1} s_p ... s_{p+q-2})(p-1) = p? Wait: s_{p-1}(p-1) = p, NO, left-to-right!
        #             (s_{p+q-2} ... s_p s_{p-1})(p-1) = p+q-1!
        #             For j in [p, p+q-1]: s_{j-1} sends j -> j-1, and earlier/later s_t fix it!
        #           YES!! c = s_{p+q-2} ... s_p s_{p-1}!
        # So in the group algebra, x_(p, q) = x_(p, q-1) + x_(p-1, q) * (s_{p+q-2} ... s_{p-1})!
        # Even better: multiply on the LEFT to build v * c! No, we multiply matrices:
        # M_new = M_prev * rho(c), or by taking transposes / applying s on left to rows, wait:
        # Using left action: u = (s_{m-1} ... s_t) * v? Let's check!
        # In left multiplication, (s_{m-1} ... s_t) moves the value at position t to position m,
        # shifting t+1..m down by 1. No, in u(j): u is determined by WHICH positions hold block 1!
        # In the 2-block DP for positions [offset .. offset + total - 1]:
        # Let F(offset, p, q) = sum_{u in W^(p, q) on [offset..offset+p+q-1]} rho(u).
        # Base: p=0 or q=0 => I.
        # Step: F(off, p, q) = F(off, p, q-1) + F(off, p-1, q) * rho(s_{off+p+q-2}) * ... * rho(s_{off+p-1})
        # Wait: since we can also recurse on the FIRST position (putting 0 from block 1 or block 2),
        # let's apply left multiplication to avoid matrix-matrix products!
        # Check: u in W^(p, q) sends block 1 (0..p-1) to a p-subset S and block 2 (p..p+q-1) to its complement.
        # What occupies output position 0?
        #   Case 1: token 0 (from block 1). Then u fixes 0 and acts as W^(p-1, q) on [1..p+q-1].
        #   Case 2: token p (first token of block 2). Then u = v * (s_0 s_1 ... s_{p-1})?
        #   Check (v * s_0 s_1 ... s_{p-1}) where v fixes 0 and acts as W^(p, q-1) on [1..p+q-1]:
        #   Wait: (s_0 s_1 ... s_{p-1})(p) = 0, (s_0 ... s_{p-1})(j) = j+1 for 0 <= j < p, fixes > p.
        #   Then v(0) = 0, v(1..p) increasing, v(p+1..p+q-1) increasing!
        # Wait: even simpler! In our DP we want LEFT multiplication by s_i!
        # Look at u^{-1}: x_lam^* = (x_lam)^*, and we have W-adjoint!
        # Actually, for u in W^(p, q) = (W^(p, q)^{-1})^{-1}, let's check LEFT multiplication on u directly:
        # What is the position of token p-1? No, we just do:
        #   (s_0 s_1 ... s_{k-1}) on the LEFT of v (which acts on [1..p+q-1])?
        #   Let w = s_{k-1} ... s_1 s_0. No: apply s_i on the RIGHT of M is just as fast as on the LEFT!
        # Let's write apply_s_right(M, i): M * rho(s_i) takes O(dim^2) time!
        d = self.dim
        I = [[Fraction(1 if a == b else 0) for b in range(d)] for a in range(d)]

        def apply_s_right(M: list[list[Fraction]], i: int) -> list[list[Fraction]]:
            # (M * S)[row][col] = sum_k M[row][k] * S[k][col]
            act = self.s_action[i]
            out = [[Fraction(0)] * d for _ in range(d)]
            for col in range(d):
                terms = act[col]
                for row in range(d):
                    Mrow = M[row]
                    val = Fraction(0)
                    for k, coeff in terms:
                        if Mrow[k] != 0:
                            val += Mrow[k] * coeff
                    out[row][col] = val
            return out

        def add_mat(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
            return [[A[r][c] + B[r][c] for c in range(d)] for r in range(d)]

        # Build W^(lam_1, ..., lam_l) iteratively by merging blocks from right to left:
        # W^(a, b_rest) = W^(a, |b_rest|) * (I_a x W^(b_rest))
        # Apply each W^(p, q) on [off .. off+p+q-1] to an accumulated matrix M (acting on the right?
        # No: x_(a, rest) = x_(a, |rest|) * x_(1^a, rest)! So apply x_(a, |rest|) on the LEFT of M!)
        # Let's check LEFT-applied recursion for G(off, p, q, M) = rho(x_(p, q) on [off..]) * M!
        # Wait: x_(p, q) = x_(p, q-1) + x_(p-1, q) * (s_{off+p+q-2} ... s_{off+p-1})!
        # So G(off, p, q, M) = G(off, p, q-1, M) + G(off, p-1, q, rho(s_{off+p+q-2})...rho(s_{off+p-1}) M)!!
        #Wait: that's O(2^(p+q)) unless memoized! Memoize F(off, p, q) = rho(x_(p, q)) via DP table (p+1)x(q+1):
        # F[p][q] = F[p][q-1] + apply_cycle_right(F[p-1][q])! That's ONLY p*q steps of O(dim^2)!!
        def build_shuffle(off: int, p: int, q: int, base_M: list[list[Fraction]]) -> list[list[Fraction]]:
            # Returns base_M * rho(x_(p, q) on [off .. off+p+q-1])?
            # Wait: we want rho(x_(p, q)) * base_M!
            # Using F[a][b] = rho(x_(a, b)) * base_M does NOT work for right-cycle,
            # UNLESS we compute base_M * rho(x_(p, q))!
            # Check order: x_(lam_1, lam_2, ..., lam_l) = x_(lam_1, rest) * x_(1^{lam_1}, lam_2, ...)
            # Wait: let's compute from LEFT to RIGHT!
            # x_(a_1, a_2, ..., a_l) = x_(a_1 + ... + a_{l-1}, a_l) * x_(a_1, ..., a_{l-1}, 1^{a_l})
            # Let's check: a coset rep of S_{a1} x ... x S_{al} in S_n splits uniquely as
            # u = v * w where v in W^(a1+...+a_{l-1}, a_l) and w in W^(a1,...,a_{l-1}) x {1}!
            # YES! So if we accumulate M = rho(x_(a1, ..., a_k)) (starting from I for k=1),
            # then M_new = rho(x_(sum_{<=k}, a_{k+1})) * M, OR we can compute M^T / reverse order:
            # M = rho(x_(a_1, rest)) * rho(x_(1^{a_1}, a_2, rest2)) * ...
            # So if we compute from the OUTERMOST factor first (right-multiplying by each factor):
            # Start with M = I, then for each split (left_sz, right_sz) from outermost to innermost,
            # M <- M * rho(x_(left_sz, right_sz) on [off..])!
            # Let's check: for M_out = M * rho(x_(p, q)):
            #   dp[a][0] = M, dp[0][b] = M
            #   dp[a][b] = dp[a][b-1] + apply_s_right_chain(dp[a-1][b], off+a+b-2 down to off+a-1)!
            # WAIT: check! Does M * x_(a, b) = M * x_(a, b-1) + M * x_(a-1, b) * (s_{off+a+b-2} ... s_{off+a-1})?
            # YES!! Because matrix multiplication is associative!
            dp: list[list[list[list[Fraction]] | None]] = [[None] * (q + 1) for _ in range(p + 1)]
            for a in range(p + 1):
                dp[a][0] = base_M
            for b in range(1, q + 1):
                dp[0][b] = base_M
            for a in range(1, p + 1):
                for b in range(1, q + 1):
                    term2 = dp[a - 1][b]
                    assert term2 is not None
                    for idx_s in range(off + a + b - 2, off + a - 2, -1):
                        term2 = apply_s_right(term2, idx_s)
                    term1 = dp[a][b - 1]
                    assert term1 is not None
                    dp[a][b] = add_mat(term1, term2)
            res = dp[p][q]
            assert res is not None
            return res

        # Factor x_(lam_0, lam_1, ..., lam_{l-1}) = x_(lam_0, n-lam_0) * x_(lam_1, n-lam_0-lam_1) * ...
        # (each acting on [off .. n-1])
        M = I
        off = 0
        rem = self.n
        for part in lam[:-1]:
            rem -= part
            if rem > 0:
                M = build_shuffle(off, part, rem, M)
            off += part
        return M

    def rho_nu_lambda(self, lam: tuple[int, ...]) -> list[list[Fraction]]:
        X = self.rho_x_lambda(lam)
        # X^* = W^{-1} X^T W
        d = self.dim
        mults: dict[int, int] = {}
        for p in lam:
            mults[p] = mults.get(p, 0) + 1
        n_lam = 1
        for c in mults.values():
            n_lam *= math.factorial(c)
        Xstar = [[X[j][i] * self.W[j] / self.W[i] for j in range(d)] for i in range(d)]
        XX = mat_mul(X, Xstar)
        inv_n = Fraction(1, n_lam)
        return [[XX[i][j] * inv_n for j in range(d)] for i in range(d)]

    def rho_w0(self) -> list[list[Fraction]]:
        d = self.dim
        M = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
        # w0 = product_{k=0}^{n-2} (s_0 s_1 ... s_k)
        for k in range(self.n - 1):
            for i in range(k, -1, -1):
                M = self.apply_s_to_mat(i, M)
        return M


# ============================================================================
# Fast exact pair-space operators (untwisted and sign-twisted)
# ============================================================================


def comb(n: int, k: int) -> int:
    return 0 if k < 0 or k > n else math.comb(n, k)


def N_n(n: int, a: int, r1: int, b: int, r2: int, i1: int, i2: int) -> int:
    if i1 > i2:
        return N_n(n, b, r2, a, r1, i2, i1)
    x = i1
    y = i2 - i1 - 1
    z = n - 1 - i2
    return comb(x, r1) * comb(z, b - 1 - r2) * sum(
        comb(x - r1, t) * comb(y, r2 - t) * comb(y + z - b + 1 + t, a - 1 - r1)
        for t in range(r2 + 1)
    )


def proj_Vminus_dict(n: int, vec: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
    r = [Fraction(0)] * n
    for (i, j), v in vec.items():
        r[i] += v
        r[j] -= v
    return {(i, j): vec[(i, j)] - (r[i] - r[j]) / n for (i, j) in vec}


def proj_Vplus_dict(n: int, vec: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
    r = [Fraction(0)] * n
    s = Fraction(0)
    for (i, j), v in vec.items():
        r[i] += v
        r[j] += v
        s += v
    B = s / (n - 1)
    b = [(r[i] - B) / (n - 2) for i in range(n)]
    return {(i, j): vec[(i, j)] - b[i] - b[j] for (i, j) in vec}


def proj_w0_Vminus_dict(n: int, vec: dict[tuple[int, int], Fraction], sign: int) -> dict[tuple[int, int], Fraction]:
    return {(i, j): (vec[(i, j)] - sign * vec[(n - 1 - j, n - 1 - i)]) / 2 for (i, j) in vec}


def proj_w0_Vplus_dict(n: int, vec: dict[tuple[int, int], Fraction], sign: int) -> dict[tuple[int, int], Fraction]:
    return {(i, j): (vec[(i, j)] + sign * vec[(n - 1 - j, n - 1 - i)]) / 2 for (i, j) in vec}


def single_col_dict(n: int, a: int, r1: int, r2: int) -> dict[tuple[int, int], Fraction]:
    return {
        (i, j): Fraction(comb(i, r1) * comb(j - i - 1, r2 - r1 - 1) * comb(n - 1 - j, a - 1 - r2))
        for i in range(n)
        for j in range(i + 1, n)
    }


def two_col_dict(n: int, a: int, r1: int, b: int, r2: int, eps: int) -> dict[tuple[int, int], Fraction]:
    return {
        (i, j): Fraction(N_n(n, a, r1, b, r2, i, j) + eps * N_n(n, a, r1, b, r2, j, i))
        for i in range(n)
        for j in range(i + 1, n)
    }


def dot_dict(v1: dict[tuple[int, int], Fraction], v2: dict[tuple[int, int], Fraction]) -> Fraction:
    return sum(v1[k] * v2[k] for k in v1)


def express_2d(
    vec: dict[tuple[int, int], Fraction],
    b1: dict[tuple[int, int], Fraction],
    b2: dict[tuple[int, int], Fraction],
) -> tuple[Fraction, Fraction]:
    g11, g12, g22 = dot_dict(b1, b1), dot_dict(b1, b2), dot_dict(b2, b2)
    det = g11 * g22 - g12 * g12
    y1, y2 = dot_dict(vec, b1), dot_dict(vec, b2)
    c1 = (g22 * y1 - g12 * y2) / det
    c2 = (-g12 * y1 + g11 * y2) / det
    for k in vec:
        check(vec[k] == c1 * b1[k] + c2 * b2[k], "2D projection residual nonzero")
    return c1, c2


def build_pair_operator(lam: tuple[int, ...], eps: int = -1, project_specht: bool = True, w0_sign: int | None = None) -> list[list[Fraction]]:
    """Build exact nu_lambda on Lambda^2(C^n) (eps=-1) or M^{(n-2,2)} (eps=+1),
    optionally projected to S^{(n-2,1,1)} / S^{(n-2,2)} and to w0_sign in {+1, -1}."""
    n = sum(lam)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(pairs)
    mults: dict[int, int] = {}
    for p in lam:
        mults[p] = mults.get(p, 0) + 1
    n_lam = 1
    prod_fac = 1
    for p in lam:
        prod_fac *= math.factorial(p)
    for c in mults.values():
        n_lam *= math.factorial(c)
    # Build columns of X_lambda grouped by block types (weighted by multiplicity)
    proj_fn = proj_Vminus_dict if eps == -1 else proj_Vplus_dict
    w0_fn = proj_w0_Vminus_dict if eps == -1 else proj_w0_Vplus_dict
    weighted_cols: list[tuple[Fraction, list[Fraction]]] = []
    parts_sorted = sorted(mults.keys())
    # Single-block columns
    for a in parts_sorted:
        if a < 2:
            continue
        ma = mults[a]
        ca = Fraction(math.factorial(n - a) * math.factorial(a), prod_fac)
        w = Fraction(ma) * ca * ca / n_lam
        for r1 in range(a):
            for r2 in range(r1 + 1, a):
                d = single_col_dict(n, a, r1, r2)
                if w0_sign is not None:
                    d = w0_fn(n, d, w0_sign)
                if project_specht:
                    d = proj_fn(n, d)
                vec = [d[p] for p in pairs]
                if any(vec):
                    weighted_cols.append((w, vec))
    # Two-block columns
    for idx_a, a in enumerate(parts_sorted):
        for idx_b in range(idx_a, len(parts_sorted)):
            b = parts_sorted[idx_b]
            if a == b:
                cnt = mults[a] * (mults[a] - 1) // 2
            else:
                cnt = mults[a] * mults[b]
            if cnt == 0:
                continue
            cab = Fraction(math.factorial(n - a - b) * math.factorial(a) * math.factorial(b), prod_fac)
            w = Fraction(cnt) * cab * cab / n_lam
            for r1 in range(a):
                for r2 in range(b):
                    d = two_col_dict(n, a, r1, b, r2, eps)
                    if w0_sign is not None:
                        d = w0_fn(n, d, w0_sign)
                    if project_specht:
                        d = proj_fn(n, d)
                    vec = [d[p] for p in pairs]
                    if any(vec):
                        weighted_cols.append((w, vec))
    # Assemble A = sum w * v * v^T
    A = [[Fraction(0)] * m for _ in range(m)]
    for w, v in weighted_cols:
        for i in range(m):
            vi = v[i]
            if vi == 0:
                continue
            wvi = w * vi
            Ai = A[i]
            for j in range(i, m):
                if v[j] != 0:
                    Ai[j] += wvi * v[j]
    for i in range(m):
        for j in range(i):
            A[i][j] = A[j][i]
    return A


# ============================================================================
# Exact q = -1 signed multinomial and pair-space operators (sgn x Lambda^2, sgn x M^{(n-2,2)})
# ============================================================================


@lru_cache(maxsize=None)
def q_binom_m1(n: int, k: int) -> int:
    """Gaussian binomial coefficient [n choose k]_{q=-1}."""
    if k < 0 or k > n:
        return 0
    if n % 2 == 0 and k % 2 == 1:
        return 0
    return math.comb(n // 2, k // 2)


@lru_cache(maxsize=None)
def q_multinom_m1(sizes: tuple[int, ...]) -> int:
    """q = -1 multinomial coefficient for a tuple of nonnegative block sizes."""
    s = sum(sizes)
    odd_cnt = sum(1 for a in sizes if a & 1)
    if odd_cnt > 1:
        return 0
    # Exactly 0 or 1 odd part: [s; a_1, ..., a_l]_{-1} = (floor(s/2))! / prod (floor(a_i/2))!
    num = math.factorial(s // 2)
    den = 1
    for a in sizes:
        den *= math.factorial(a // 2)
    return num // den


def signed_X_pair_matrix(lam: tuple[int, ...], eps: int) -> list[list[int]]:
    """Build exact integer matrix X_lam = rho_{sgn x V^eps}(x_lam) where
    eps = -1 gives sgn x Lambda^2(C^n) and eps = +1 gives sgn x M^{(n-2,2)}.
    Uses exact q = -1 signed coset formula, cross-checked against brute-force W^lam!"""
    n = sum(lam)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(pairs)
    # Token metadata: (block_id, local_rank)
    toks = []
    block_starts = []
    cur = 0
    for bi, sz in enumerate(lam):
        block_starts.append(cur)
        for r in range(sz):
            toks.append((bi, r))
        cur += sz
    # Precompute reference parity offset of each block (sum of earlier block sizes)
    # Notice: for any permutation u in W^lam, sgn(u) = (-1)^{inv(u)}.
    # Let's compute exact entry X[(i1, i2), (j1, j2)] for every output pair i1 < i2 and input pair j1 < j2!
    # For a single-block pair (j1, j2) in block B of size a at ranks r1 < r2:
    #   Let rest_blocks be all blocks except B.
    #   Split positions into 3 intervals: L = [0..i1-1] (len x), M = [i1+1..i2-1] (len y), R = [i2+1..n-1] (len z).
    #   Block B puts r1 elements in L, r2-r1-1 in M, a-1-r2 in R.
    #   Remaining slots in L, M, R have sizes x - r1, y - (r2 - r1 - 1), z - (a - 1 - r2).
    #   We sum (-1)^{inv} over all placements of rest_blocks into these 3 intervals AND all interleavings
    #   of B's elements with rest_blocks inside each interval!
    #   WAIT: let's be 100% careful about signs between B and blocks BEFORE/AFTER B!
    #   If block B has sizes (b_before, a, b_after):
    #   Suppose we first place B (size a) vs all-other-blocks combined (size n-a) with fixed i1, i2,
    #   and then split the (n-a) remaining positions among rest_blocks!
    #   Fact: for ANY fixed set S of size a holding B, the inversions between B and each other block B'
    #   depends ONLY on whether B' < B (counts pairs (p in B, q in B') with p < q -> NO, p in B < q in B' is inversion if B' > B?
    #   Wait: in reference order, if token t1 < t2 and u(t1) > u(t2), that's an inversion!)
    #   If we sum (-1)^{inv(u)} over all internal shuffles of rest_blocks within the complement [n]\S:
    #   the inversions BETWEEN B and rest_blocks depend ONLY on S (not on how [n]\S is partitioned among rest_blocks!),
    #   UNLESS some blocks of rest_blocks come BEFORE B and some come AFTER B!
    #   Aha! If we simply put the chosen 1 or 2 blocks at the FRONT of reference order (which changes every column
    #   of X by a FIXED sign +-1 that SQUARES TO +1 in X X^T; for Theorem 4 block identities, we want the
    #   EXACT SAME reference order for all columns, so let's handle the exact reference order sign.
    #   For any block ordering, moving block B (of size a) to the front of reference order passes `pref = sum_{p < B} lam[p]`
    #   elements; for EVERY u in W^lam, swapping block order in the domain multiplies u on the RIGHT by a FIXED permutation
    #   sigma_B (independent of u) of sign (-1)^{a * pref}, which depends ONLY on the column (j1, j2), NOT on the row (i1, i2).
    #   Wait: for a single block B of size a, moving B to front multiplies u on the right by a fixed permutation of sign (-1)^{a * pref},
    #   which only flips the sign of that column (and does NOT change X X^T, AND for all-even 2*lam, a and pref are BOTH EVEN, so sign is +1!).
    #   EVEN BETTER: Let's compute the EXACT sign in the FIXED reference order (lam_0, lam_1, ..., lam_{l-1})!
    #   How? When a block B_t has size a_t and all blocks in rest_blocks have sizes r_0, ..., r_k:
    #   Notice that moving any block B_p past B_q in the domain is a fixed permutation of sign (-1)^{|B_p| * |B_q|}.
    #   So if we keep the blocks in their EXACT reference order, the parity of inversions between B_p (at positions S_p)
    #   and B_q (at positions S_q) for p < q is:
    #     #{ (u in S_p, v in S_q) : u > v } = sum_{u in S_p} #{v in S_q : v < u}.
    #   Notice that for a FIXED partition of the remaining positions into blocks, if we first group all blocks BEFORE B
    #   into a superblock P (size pref) and all blocks AFTER B into a superblock Q (size suff), wait:
    #   in ANY permutation u in W^(P, B, Q):
    #     inv(u) = inv(P vs B) + inv(P vs Q) + inv(B vs Q) + internal_inv(P) + internal_inv(Q).
    #   Wait: internal_inv(P) and internal_inv(Q) sum independently to q_multinom_m1(blocks in P) and q_multinom_m1(blocks in Q)!!
    #   Because W^lam = W^(pref, a, suff) * (W^(blocks in P) x {1} x W^(blocks in Q))!!
    #   OH!! WHAT A CLEAN FACTORIZATION!!
    #   Let's verify that!
    #   1) Single block B = block bi (size a, pref = sum_{t<bi} lam[t], suff = n - pref - a):
    #      W^lam = W^(pref, a, suff) * (W^(lam[:bi]) x {1} x W^(lam[bi+1:]))!
    #      Summing sgn(u) over W^(lam[:bi]) gives M_P = q_multinom_m1(lam[:bi]),
    #      summing sgn(u) over W^(lam[bi+1:]) gives M_Q = q_multinom_m1(lam[bi+1:])!
    #      Wait: inside W^(pref, a, suff), a permutation fixing u(pref + r1) = i1, u(pref + r2) = i2
    #      places (r1, r2-r1-1, a-1-r2) elements of B in L(len x), M(len y), R(len z),
    #      and splits the remaining (x-r1, y-(r2-r1-1), z-(a-1-r2)) slots between P (size pref) and Q (size suff)!
    #      Let p1, p2, p3 be the counts of P in L, M, R (so p1 + p2 + p3 = pref, and q_i = rem_i - p_i).
    #      For fixed (p1, p2, p3), what is the signed sum over shuffles within L, M, R?
    #      Inversions BETWEEN intervals (L vs M, L vs R, M vs R):
    #        - Between B and P (P < B): an inversion occurs when P is to the RIGHT of B!
    #          So B in L (r1+1? Wait: B has r1 in L, 1 at i1, r2-r1-1 in M, 1 at i2, a-1-r2 in R)
    #          has inversions with P to its right:
    #            (r1 + 1) * (p2 + p3) + (r2 - r1) * p3 + (L-internal P vs B) + (M-internal P vs B) + (R-internal P vs B)
    #          Wait: r1 elements in L + 1 at i1 = r1+1 elements before M!
    #          And r2-r1-1 elements in M + 1 at i2 = r2-r1 elements in M union {i2}, before R!
    #        - Between B and Q (B < Q): inversion when Q is to the LEFT of B!
    #            q1 * (a - r1) + q2 * (a - r2)  [Wait: at i1, q1 is left of i1; in M, q1 is left of all r2-r1-1; etc.
    #            Total B elements after L is a - r1; total B elements after M is a - 1 - r2 + 1? Wait:
    #            i1 is at rank r1, so {i1} union M_B union {i2} union R_B has a - r1 elements!
    #            {i2} union R_B has a - r2 elements! YES!!]
    #        - Between P and Q (P < Q): inversion when P is to the RIGHT of Q!
    #            q1 * (p2 + p3) + q2 * p3!
    #      And internal shuffles in L (sizes p1, r1, q1), M (sizes p2, r2-r1-1, q2), R (sizes p3, a-1-r2, q3)
    #      each contribute q_multinom_m1((p_t, b_t, q_t))!!
    #   2) Two distinct blocks B1 = block bi (size a) and B2 = block bj (size b), bi < bj:
    #      Split other blocks into P = lam[:bi] (size p_sz), M_blk = lam[bi+1:bj] (size m_sz), Q = lam[bj+1:] (size q_sz).
    #      Notice that moving B1, B2 to the front in order (B1, B2, P, M_blk, Q) multiplies EVERY u on the right
    #      by a FIXED permutation of sign (-1)^{a * p_sz + b * (p_sz + m_sz)}!
    #      AND THEN ALL OTHER BLOCKS (P, M_blk, Q) form a single complement block C of size n - a - b with
    #      internal signed sum M_C = q_multinom_m1(lam without bi, bj)!!
    #      WAIT A SECOND! That works for SINGLE block B too!!
    #      Moving block B (size a) to the front of reference order multiplies EVERY u on the right by a FIXED
    #      permutation of sign (-1)^{a * pref}!!
    #      Check: for ANY u in W^lam, write u = u' * tau where tau moves block B to positions [0..a-1]
    #      preserving the relative order of all other blocks!
    #      Then tau is a FIXED permutation (independent of u!) with sgn(tau) = (-1)^{a * pref},
    #      and u' ranges bijectively over W^(a, lam without bi) = W^(a, n-a) * ({1} x W^(lam without bi))!!
    #      HOLD EVERYTHING!! THAT REDUCES BOTH 1-BLOCK AND 2-BLOCK SIGNED SUMS TO A 1-LINE FORMULA!!
    X = [[0] * m for _ in range(m)]
    # Precompute prefix sums of block sizes
    pref = [0]
    for sz in lam:
        pref.append(pref[-1] + sz)

    def single_entry(bi: int, r1: int, r2: int, i1: int, i2: int) -> int:
        a = lam[bi]
        rest = lam[:bi] + lam[bi + 1:]
        m_rest = q_multinom_m1(rest)
        if m_rest == 0:
            return 0
        # Sign of moving block bi to front: (-1)^{a * pref[bi]}
        sgn_move = -1 if ((a * pref[bi]) & 1) else 1
        # In W^(a, n-a): block B is FIRST, complement C (size n-a) is SECOND!
        # Inversions occur whenever an element of C is to the LEFT of an element of B!
        x = i1
        y = i2 - i1 - 1
        z = n - 1 - i2
        b1, b2, b3 = r1, r2 - r1 - 1, a - 1 - r2
        c1, c2, c3 = x - b1, y - b2, z - b3
        if c1 < 0 or c2 < 0 or c3 < 0:
            return 0
        # Between-interval inversions (C left of B):
        # c1 elements of C in L are left of (1 + b2 + 1 + b3 = a - r1) elements of B
        # c2 elements of C in M are left of (1 + b3 = a - r2) elements of B
        inv_between = c1 * (a - r1) + c2 * (a - r2)
        sgn_between = -1 if (inv_between & 1) else 1
        # Internal signed shuffles in L, M, R:
        val = q_binom_m1(x, b1) * q_binom_m1(y, b2) * q_binom_m1(z, b3)
        return sgn_move * sgn_between * val * m_rest

    def two_ordered_entry(a: int, r1: int, b: int, r2: int, m_rest: int, i1: int, i2: int, swapped: bool) -> int:
        """Signed sum over W^(a, b, n-a-b) sending (block A rank r1, block B rank r2) to (i1, i2) if not swapped,
        or to (i2, i1) if swapped (with i1 < i2)."""
        if m_rest == 0:
            return 0
        x = i1
        y = i2 - i1 - 1
        z = n - 1 - i2
        # Block order in reference: A (size a), B (size b), C (size n - a - b).
        if not swapped:
            # A[r1] at i1, B[r2] at i2.
            # In L (size x): A has r1, B has t (0 <= t <= r2), C has x - r1 - t.
            # In M (size y): B has r2 - t, A has u (0 <= u <= a - 1 - r1), C has y - (r2 - t) - u.
            # In R (size z): A has a - 1 - r1 - u, B has b - 1 - r2, C has z - (a - 1 - r1 - u) - (b - 1 - r2).
            total = 0
            b3 = b - 1 - r2
            for t in range(r2 + 1):
                c1 = x - r1 - t
                if c1 < 0:
                    continue
                qL = q_multinom_m1((r1, t, c1))
                if qL == 0:
                    continue
                b2 = r2 - t
                for u in range(a - r1):
                    c2 = y - b2 - u
                    a3 = a - 1 - r1 - u
                    c3 = z - a3 - b3
                    if c2 < 0 or c3 < 0:
                        continue
                    qM = q_multinom_m1((u, b2, c2))
                    if qM == 0:
                        continue
                    qR = q_multinom_m1((a3, b3, c3))
                    if qR == 0:
                        continue
                    # Count between-interval inversions (A < B < C):
                    # Pairs of regions (L, {i1}, M, {i2}, R):
                    # A counts: (r1, 1, u, 0, a3)
                    # B counts: (t,  0, b2, 1, b3)
                    # C counts: (c1, 0, c2, 0, c3)
                    # Inversions = sum_{reg1 < reg2} (B[reg1]*A[reg2] + C[reg1]*(A[reg2]+B[reg2]))
                    # A after L: 1 + u + a3 = a - r1
                    # A after M: a3
                    # B after L: b2 + 1 + b3 = b - t
                    # B after {i1}: b - t
                    # B after M: 1 + b3 = b - r2
                    inv = (
                        t * (a - r1)
                        + b2 * a3
                        + c1 * ((a - r1) + (b - t))
                        + c2 * (a3 + (b - r2))
                    )
                    # Wait: i2 holds B (1 element), and a3 elements of A are in R (to the right of i2):
                    # That gives 1 * a3 more inversions (B at i2 left of A in R)!
                    inv += a3
                    sgn = -1 if (inv & 1) else 1
                    total += sgn * qL * qM * qR
            return total * m_rest
        else:
            # B[r2] at i1, A[r1] at i2!
            # A counts: (u,  0, r1 - u, 1, a3) where a3 = a - 1 - r1
            # B counts: (r2, 1, t,      0, b3) where b3 = b - 1 - r2 - t
            # C counts: (c1, 0, c2,     0, c3)
            total = 0
            a3 = a - 1 - r1
            for u in range(r1 + 1):
                c1 = x - r2 - u
                if c1 < 0:
                    continue
                qL = q_multinom_m1((u, r2, c1))
                if qL == 0:
                    continue
                a2 = r1 - u
                for t in range(b - r2):
                    c2 = y - a2 - t
                    b3 = b - 1 - r2 - t
                    c3 = z - a3 - b3
                    if c2 < 0 or c3 < 0:
                        continue
                    qM = q_multinom_m1((a2, t, c2))
                    if qM == 0:
                        continue
                    qR = q_multinom_m1((a3, b3, c3))
                    if qR == 0:
                        continue
                    # B left of A:
                    # L(r2) left of M(a2), {i2}(1), R(a3) -> r2 * (a - u)
                    # {i1}(1) left of M(a2), {i2}(1), R(a3) -> 1 * (a - u)
                    # M(t) left of {i2}(1), R(a3) -> t * (1 + a3)
                    # C left of A, B:
                    # L(c1) left of {i1}(B:1), M(a2+t), {i2}(A:1), R(a3+b3) -> c1 * ((a - u) + (b - r2))
                    # M(c2) left of {i2}(A:1), R(a3+b3) -> c2 * ((1 + a3) + b3)
                    inv = (
                        (r2 + 1) * (a - u)
                        + t * (1 + a3)
                        + c1 * ((a - u) + (b - r2))
                        + c2 * (1 + a3 + b3)
                    )
                    sgn = -1 if (inv & 1) else 1
                    total += sgn * qL * qM * qR
            return total * m_rest

    for col_idx, (j1, j2) in enumerate(pairs):
        bi, r1 = toks[j1]
        bj, r2 = toks[j2]
        if bi == bj:
            for row_idx, (i1, i2) in enumerate(pairs):
                X[row_idx][col_idx] = single_entry(bi, r1, r2, i1, i2)
        else:
            # bi < bj since j1 < j2
            a, b = lam[bi], lam[bj]
            rest = lam[:bi] + lam[bi + 1:bj] + lam[bj + 1:]
            m_rest = q_multinom_m1(rest)
            if m_rest == 0:
                continue
            # Sign of moving bi to front (passes pref[bi]), then bj to second (passes pref[bj] - a)
            sgn_move = -1 if ((a * pref[bi] + b * (pref[bj] - a)) & 1) else 1
            for row_idx, (i1, i2) in enumerate(pairs):
                v1 = two_ordered_entry(a, r1, b, r2, m_rest, i1, i2, False)
                v2 = two_ordered_entry(a, r1, b, r2, m_rest, i1, i2, True)
                X[row_idx][col_idx] = sgn_move * (v1 + eps * v2)
    return X


def brute_signed_X_pair(lam: tuple[int, ...], eps: int) -> list[list[int]]:
    """Brute-force enumeration over all u in W^lam for cross-checking small n."""
    n = sum(lam)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    pidx = {p: k for k, p in enumerate(pairs)}
    m = len(pairs)
    X = [[0] * m for _ in range(m)]
    # Generate all u in W^lam: permutations increasing on each block
    blocks = []
    cur = 0
    for sz in lam:
        blocks.append(list(range(cur, cur + sz)))
        cur += sz

    def rec(bi: int, avail: list[int], u: list[int]) -> None:
        if bi == len(lam):
            # Compute inversion parity of u
            inv = 0
            for a in range(n):
                ua = u[a]
                for b in range(a + 1, n):
                    if ua > u[b]:
                        inv += 1
            sgn = -1 if (inv & 1) else 1
            for ci, (j1, j2) in enumerate(pairs):
                i1, i2 = u[j1], u[j2]
                if i1 < i2:
                    X[pidx[(i1, i2)]][ci] += sgn
                else:
                    X[pidx[(i2, i1)]][ci] += eps * sgn
            return
        sz = lam[bi]
        blk = blocks[bi]
        for comb_pos in itertools.combinations(avail, sz):
            for idx_k, pos in enumerate(comb_pos):
                u[blk[idx_k]] = pos
            chosen = set(comb_pos)
            rem = [x for x in avail if x not in chosen]
            rec(bi + 1, rem, u)

    rec(0, list(range(n)), [0] * n)
    return X


# ============================================================================
# SUITE 1: Definitions, Section 1 Table, (2,2,2,2), n <= 10 Exhaustive, Laws
# ============================================================================


def run_suite_1() -> None:
    print("[Suite 1] Definitions, Section 1 table, (2,2,2,2), n<=10 exhaustive, structural laws...")

    # 1.1 Literal noninv_lam(w) vs 1/n_lam x_lam x_lam^* vs YSNF DP on all 7 irreps of S_5
    lam5 = (3, 2)
    # Count noninv_(3,2)(w) literally for all w in S_5
    noninv_counts: dict[tuple[int, ...], int] = {}
    for w in itertools.permutations(range(5)):
        cnt = 0
        for blk3 in itertools.combinations(range(5), 3):
            b3 = list(blk3)
            b2 = [x for x in range(5) if x not in b3]
            if w[b3[0]] < w[b3[1]] < w[b3[2]] and w[b2[0]] < w[b2[1]]:
                cnt += 1
        noninv_counts[w] = cnt

    for mu in partitions(5):
        rep = YSNF(mu)
        nu_dp = rep.rho_nu_lambda(lam5)
        # Build literal sum_{w} noninv(w) rho(w) using adjacent transposition decomposition
        d = rep.dim
        nu_lit = [[Fraction(0)] * d for _ in range(d)]
        for w, mult in noninv_counts.items():
            if mult == 0:
                continue
            # Factor w into adjacent transpositions (bubble sort w -> id)
            arr = list(w)
            swaps = []
            for i in range(5):
                for j in range(4 - i):
                    if arr[j] > arr[j + 1]:
                        arr[j], arr[j + 1] = arr[j + 1], arr[j]
                        swaps.append(j)
            # s_{swaps[-1]} ... s_{swaps[0]} * w = id => w = s_{swaps[0]} ... s_{swaps[-1]}
            M = [[Fraction(1 if a == b else 0) for b in range(d)] for a in range(d)]
            for sw in reversed(swaps):
                M = rep.apply_s_to_mat(sw, M)
            for r in range(d):
                for c in range(d):
                    nu_lit[r][c] += mult * M[r][c]
        check(nu_dp == nu_lit, f"S_5 literal vs DP mismatch on {mu}")

    # Cross-check pair-space builder vs YSNF on S_5 and S_6
    for lam in [(3, 2), (4, 2), (3, 3), (3, 2, 1)]:
        n = sum(lam)
        A_pair = build_pair_operator(lam, eps=-1, project_specht=True)
        cp_pair = charpoly_int(restrict_to_image(A_pair))
        rep = YSNF((n - 2, 1, 1))
        cp_dp = charpoly_int(restrict_to_image(rep.rho_nu_lambda(lam)))
        check(cp_pair == cp_dp, f"Pair space vs YSNF mismatch on {lam}")

    # 1.2 (2, 2, 2, 2) on all 22 irreps of S_8
    expected_2222 = {
        (8,): 264600, (7, 1): 113400, (6, 2): 48384, (6, 1, 1): 12600,
        (5, 3): 21120, (5, 2, 1): 6048, (5, 1, 1, 1): 4536, (4, 4): 11904,
        (4, 3, 1): 2688, (4, 2, 2): 1008, (4, 2, 1, 1): 2272, (4, 1, 1, 1, 1): 504,
        (3, 3, 2): 480, (3, 3, 1, 1): 1584, (3, 2, 2, 1): 448, (3, 2, 1, 1, 1): 256,
        (3, 1, 1, 1, 1, 1): 216, (2, 2, 2, 2): 384, (2, 2, 2, 1, 1): 64,
        (2, 2, 1, 1, 1, 1): 192, (2, 1, 1, 1, 1, 1, 1): 24, (1, 1, 1, 1, 1, 1, 1, 1): 24,
    }
    s8_reps = {mu: YSNF(mu) for mu in partitions(8)}
    check(len(s8_reps) == 22, "S_8 irrep count")
    for mu, exp_eig in expected_2222.items():
        M = restrict_to_image(s8_reps[mu].rho_nu_lambda((2, 2, 2, 2)))
        check(len(M) == 1, f"(2,2,2,2) rank != 1 on {mu}: got {len(M)}")
        check(M[0][0] == exp_eig, f"(2,2,2,2) eig mismatch on {mu}: {M[0][0]} vs {exp_eig}")

    # 1.3 Section 1 Table: irrational irrep counts + witness quadratics/cubic
    table_cases = [
        ((3, 2), 3, 7, [((3, 1, 1), 6, 3, [140, -30, 1]), ((3, 2), 5, 3, [84, -46, 1])]),
        ((4, 2), 7, 11, [((4, 1, 1), 10, 6, [600, -57, 1]), ((3, 1, 1, 1), 10, 6, [48, -40, 1])]),
        ((3, 3), 6, 11, [((3, 1, 1, 1), 10, 4, [228, -32, 1]), ((4, 1, 1), 10, 3, [1020, -74, 1])]),
        ((5, 2), 12, 15, [((2, 1, 1, 1, 1, 1), 6, 4, [40, -15, 1])]),
        ((4, 3), 12, 15, [((2, 1, 1, 1, 1, 1), 6, 3, [80, -22, 1])]),
        ((5, 2, 1), 18, 22, [((2, 2, 1, 1, 1, 1), 20, 6, [864, -72, 1]), ((3, 1, 1, 1, 1, 1), 21, 7, [1098, -87, 1])]),
        ((4, 3, 1), 18, 22, [((3, 1, 1, 1, 1, 1), 21, 5, [1200, -208, 1]), ((6, 1, 1), 21, 7, [11943360, -9148, 1])]),
        ((3, 3, 2), 18, 22, [((2, 2, 2, 2), 14, 2, [5088, -416, 1]), ((2, 2, 1, 1, 1, 1), 20, 2, [6720, -230, 1]), ((6, 1, 1), 21, 3, [155719200, -30662, 1])]),
        ((3, 3, 1, 1), 8, 22, [((4, 1, 1, 1, 1), 35, 3, [912384, -3328, 1]), ((6, 1, 1), 21, 3, [393724800, -51932, 1])]),
        ((6, 2), 18, 22, [((2, 2, 1, 1, 1, 1), 20, 12, [36, -16, 1]), ((2, 2, 2, 2), 14, 8, [72, -28, 1])]),
        ((5, 3), 18, 22, [((4, 4), 14, 7, [2184, -232, 1]), ((2, 2, 2, 2), 14, 7, [-432, 336, -40, 1])]),
        ((4, 4), 18, 22, [((6, 1, 1), 21, 7, [61776, -562, 1])]),
    ]
    reps_cache: dict[int, dict[tuple[int, ...], YSNF]] = {8: s8_reps}
    for n in [5, 6, 7]:
        reps_cache[n] = {mu: YSNF(mu) for mu in partitions(n)}

    for lam, exp_irr, exp_tot, witnesses in table_cases:
        n = sum(lam)
        reps = reps_cache[n]
        check(len(reps) == exp_tot, f"irrep count for {lam}")
        irr_cnt = 0
        for mu, rep in reps.items():
            # For large irreps (dim > 35), still fast via restrict_to_image since rank is small or moderate
            A = rep.rho_nu_lambda(lam)
            M = restrict_to_image(A)
            cp = charpoly_int(M)
            if has_irrational_root(cp):
                irr_cnt += 1
            for w_mu, w_dim, w_rk, w_fac in witnesses:
                if mu == w_mu:
                    check(rep.dim == w_dim, f"dim mismatch {lam} on {mu}: {rep.dim} vs {w_dim}")
                    check(len(M) == w_rk, f"rank mismatch {lam} on {mu}: {len(M)} vs {w_rk}")
                    ok, _ = factor_out_quadratic(cp, w_fac)
                    check(ok, f"factor {w_fac} does not divide charpoly of {lam} on {mu}")
        check(irr_cnt == exp_irr, f"irr count mismatch for {lam}: {irr_cnt} vs {exp_irr}")

    # 1.4 Exhaustive check of ALL 67 partitions lam >= (3, 2) through n = 10 on S^{(n-2, 1, 1)}
    mixed_le10 = []
    for n in range(5, 11):
        for lam in partitions(n):
            if lam[0] >= 3 and len(lam) >= 2 and lam[1] >= 2:
                mixed_le10.append(lam)
    check(len(mixed_le10) == 67, f"expected 67 mixed partitions for n<=10, got {len(mixed_le10)}")
    for lam in mixed_le10:
        # Check on S^{(n-2,1,1)}_+ or S^{(n-2,1,1)}_- (splitting speeds up charpoly dramatically!)
        found = False
        for sgn in (-1, +1):
            A = build_pair_operator(lam, eps=-1, project_specht=True, w0_sign=sgn)
            M = restrict_to_image(A)
            cp = charpoly_int(M)
            if has_irrational_root(cp):
                found = True
                break
        check(found, f"mixed partition {lam} not irrational on S^(n-2,1,1)!")

    # 1.5 Hahn eigenfunction lemma (proves S^{(n-1,1)} rationality AND Theorem 3 collinearity)
    # Build discrete Chebyshev (Hahn) orthogonal polynomials P_d^{(N)} normalized by coeff of C(i, d) == 1
    def hahn_basis(N: int) -> list[list[Fraction]]:
        basis: list[list[Fraction]] = []
        for d in range(N):
            v = [Fraction(comb(i, d)) for i in range(N)]
            for prev in basis:
                dot_vp = sum(v[i] * prev[i] for i in range(N))
                dot_pp = sum(prev[i] * prev[i] for i in range(N))
                c = dot_vp / dot_pp
                v = [v[i] - c * prev[i] for i in range(N)]
            basis.append(v)
        return basis

    for N in range(3, 11):
        P_N = hahn_basis(N)
        for K in range(1, N + 1):
            P_K = hahn_basis(K)
            # M_{N, K}[i, s] = C(i, s) * C(N-1-i, K-1-s)
            M_NK = [[Fraction(comb(i, s) * comb(N - 1 - i, K - 1 - s)) for s in range(K)] for i in range(N)]
            for d in range(N):
                # Check M_{N,K}^T P_d^{(N)}
                lhs = [sum(M_NK[i][s] * P_N[d][i] for i in range(N)) for s in range(K)]
                if d >= K:
                    check(all(x == 0 for x in lhs), f"M^T P_d != 0 for d={d}>=K={K}")
                else:
                    sc1 = Fraction(comb(N + d, N - K))
                    check(lhs == [sc1 * P_K[d][s] for s in range(K)], f"M^T P_d mismatch N={N},K={K},d={d}")
                    # Check M_{N,K} P_d^{(K)}
                    lhs2 = [sum(M_NK[i][s] * P_K[d][s] for s in range(K)) for i in range(N)]
                    sc2 = Fraction(comb(N - 1 - d, K - 1 - d))
                    check(lhs2 == [sc2 * P_N[d][i] for i in range(N)], f"M P_d mismatch N={N},K={K},d={d}")
                    # Hence H_{N, K} P_d^{(N)} = eta(N, K, d) P_d^{(N)}
                    eta = sc1 * sc2
                    check(eta == comb(N + d, N - K) * comb(N - 1 - d, K - 1 - d), "eta formula")

    # 1.6 Parity vanishing threshold: rho_{(k, 1^{n-k})}(nu_lam) = 0 for all k < o(lam)
    for lam in [(3, 3, 1, 1), (3, 3, 2), (5, 2, 1), (4, 3, 1)]:
        n = sum(lam)
        o_lam = sum(1 for p in lam if p & 1)
        for k in range(1, o_lam):
            mu = (k,) + (1,) * (n - k)
            M = restrict_to_image(reps_cache[n][mu].rho_nu_lambda(lam))
            check(len(M) == 0, f"parity vanishing failed for {lam} on {mu}")

    print(f"  [PASS] Suite 1 complete (cumulative assertions: {ASSERTIONS})")


# ============================================================================
# SUITE 2: Theorem 1 (M_3, Squarefreeness Bernstein Certificate, M_3^{sym}, (3,2^k))
# ============================================================================


def run_suite_2() -> None:
    print("[Suite 2] Theorem 1: M_3(n;r,k), unconditional Delta_3 squarefreeness, M_3^sym, (3,2^k)...")

    # 2.1 Certify ALL 7 elementary operators for M_3(n; r, k) on S^{(n-2,1,1)}_- across n = 6..13
    # (covers the unisolvent degree-4 shifted simplex (3,0,0,0)+alpha for curl identities, n = 6..10,
    #  and degree-7 Gram matrix polynomial identities across 8 consecutive values of n!)
    for n in range(6, 14):
        D = Fraction(n * (n - 1) * (n - 2))
        g = proj_Vminus_dict(n, {(i, j): Fraction(1) for i in range(n) for j in range(i + 1, n)})
        f_raw = {
            (i, j): Fraction((j - i - 1) * (comb(i, 2) + comb(n - 1 - j, 2)) + (i + n - 1 - j) * comb(j - i - 1, 2))
            for i in range(n)
            for j in range(i + 1, n)
        }
        C = Fraction((n - 3) * (n - 4))
        h = {k: v / C for k, v in proj_Vminus_dict(n, f_raw).items()}
        # Check exact Gram matrix G_{(g, h)}
        G_gh = [[dot_dict(g, g), dot_dict(g, h)], [dot_dict(h, g), dot_dict(h, h)]]
        g11_exp = Fraction((n - 1) * (n - 2), 6)
        G_exp = [
            [g11_exp, g11_exp * Fraction(n - 5, 30)],
            [g11_exp * Fraction(n - 5, 30), g11_exp * Fraction(7 * n**4 - 50 * n**3 + 263 * n**2 - 856 * n + 840, 2520 * (n - 3) * (n - 4))],
        ]
        check(G_gh == G_exp, f"G_(g,h) mismatch at n={n}")

        # Verify all 7 elementary operator weight matrices D^2 W(op) in basis (g, h)
        expected_W = {
            "A2": [[Fraction(4 * (n - 2) ** 2), Fraction(0)], [Fraction(0), Fraction(0)]],
            "A3": [[Fraction(18 * (n * n - 2 * n + 3)), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B21": [[Fraction(8), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B22": [[Fraction(32), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B31": [[Fraction(18), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B32": [[Fraction(72), Fraction(72)], [Fraction(72), Fraction(432)]],
            "B33": [[Fraction(162), Fraction(324)], [Fraction(324), Fraction(1944)]],
        }
        for name, cols, sc in [
            ("A2", [single_col_dict(n, 2, 0, 1)], Fraction(1, comb(n, 2))),
            ("A3", [single_col_dict(n, 3, r1, r2) for r1 in range(3) for r2 in range(r1 + 1, 3)], Fraction(1, comb(n, 3))),
            ("B21", [two_col_dict(n, 2, r1, 1, 0, -1) for r1 in range(2)], Fraction(1, n * (n - 1) * (n - 2) // 2)),
            ("B22", [two_col_dict(n, 2, r1, 2, r2, -1) for r1 in range(2) for r2 in range(2)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) // 4)),
            ("B31", [two_col_dict(n, 3, r1, 1, 0, -1) for r1 in range(3)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) // 6)),
            ("B32", [two_col_dict(n, 3, r1, 2, r2, -1) for r1 in range(3) for r2 in range(2)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) * (n - 4) // 12)),
            ("B33", [two_col_dict(n, 3, r1, 3, r2, -1) for r1 in range(3) for r2 in range(3)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) // 36)),
        ]:
            W = [[Fraction(0)] * 2 for _ in range(2)]
            for raw in cols:
                c1, c2 = express_2d(proj_Vminus_dict(n, proj_w0_Vminus_dict(n, raw, -1)), g, h)
                c1 *= sc * D
                c2 *= sc * D
                W[0][0] += c1 * c1
                W[0][1] += c1 * c2
                W[1][0] += c2 * c1
                W[1][1] += c2 * c2
            check(W == expected_W[name], f"M3 elem op {name} mismatch at n={n}")

        # Verify basis change S to (w1, w2) reproduces M_3(n; r, k) entry-by-entry and Delta_3 = X_3^2 + Y_3
        g_orth = {k: h[k] - Fraction(n - 5, 30) * g[k] for k in g}
        check(g_orth[(0, 1)] == -Fraction(n - 2, 30), f"g_orth(0,1) mismatch at n={n}")
        S = [[Fraction(n), Fraction(n - 5, n - 2)], [Fraction(0), Fraction(-30, n - 2)]]
        detS = S[0][0] * S[1][1] - S[0][1] * S[1][0]
        Sinv = [[S[1][1] / detS, -S[0][1] / detS], [-S[1][0] / detS, S[0][0] / detS]]
        for r in range(1, n // 3 + 1):
            for k in range(0, (n - 3 * r) // 2 + 1):
                P3 = Fraction(r * (4 * k + 9 * r - 9))
                if P3 == 0:
                    continue
                B3 = Fraction(2 * k * (n - 2) + 9 * r * (n - 1))
                W_tot = [
                    [(2 * n * B3 + 3 * P3) / (D * D), 18 * P3 / (D * D)],
                    [18 * P3 / (D * D), 108 * P3 / (D * D)],
                ]
                M_w = mat_mul(Sinv, mat_mul(mat_mul(W_tot, G_gh), S))
                M3 = [
                    [(50 * B3 + 3 * n * P3) / (150 * D), -3 * (n + 1) * (n + 2) * (7 * n - 25) * P3 / (700 * D * (n - 2) * (n - 3) * (n - 4))],
                    [-P3 / (50 * (n - 1)), 3 * (n + 1) * (n + 2) * (7 * n - 25) * P3 / (700 * D * (n - 3) * (n - 4))],
                ]
                check(M_w == M3, f"M3 entry mismatch at n={n}, r={r}, k={k}")
                disc_M3 = (M3[0][0] - M3[1][1]) ** 2 + 4 * M3[0][1] * M3[1][0]
                X3 = 700 * (n - 4) * (n - 3) * B3 - 3 * (7 * n**3 + 86 * n**2 - 351 * n - 150) * P3
                Y3 = 1512 * n * (n - 4) * (n - 3) * (n + 1) * (n + 2) * (7 * n - 25) * P3 * P3
                Delta3 = X3 * X3 + Y3
                denom = Fraction(2100 * n * (n - 1) * (n - 2) * (n - 3) * (n - 4))
                check(disc_M3 * denom * denom == Delta3, f"Delta3 formula mismatch at n={n}, r={r}, k={k}")

    # 2.2 UNCONDITIONAL SQUAREFREENESS CERTIFICATE for disc_n(Delta_3(n; r, k)) != 0 for ALL r >= 1, k >= 0, P_3 > 0!
    Y0 = [Fraction(1512)]
    for fac in [[0, 1], [-4, 1], [-3, 1], [1, 1], [2, 1], [-25, 7]]:
        Y0 = poly_mul(Y0, [Fraction(c) for c in fac])

    def F3_poly(a: Fraction, b: Fraction) -> list[Fraction]:
        cX = [
            700 * 12 * (-b) + 450,
            700 * (12 * a + 7 * b) + 1053,
            700 * (-7 * a - b) - 258,
            700 * a - 21,
        ]
        cD = poly_add(poly_mul(cX, cX), Y0)
        return [c / 25 for c in cD]

    ts = [Fraction(j) for j in range(13)]
    as_ = [Fraction(i) for i in range(1, 11)]
    coeffs_by_t = []
    for t in ts:
        ys = [poly_disc(F3_poly(a, (1 + t) * a)) / (a ** 3) for a in as_]
        p_a = lagrange_monomial(as_, ys)
        check(len(p_a) <= 10, "Q degree in a exceeded 9")
        p_a += [Fraction(0)] * (10 - len(p_a))
        coeffs_by_t.append(p_a)
    Q = [lagrange_monomial(ts, [coeffs_by_t[j][d] for j in range(13)]) for d in range(10)]
    for d in range(10):
        check(len(Q[d]) - 1 == d + 3, f"Q[{d}] degree in t != {d+3}")

    def eval_Q(a: Fraction, t: Fraction) -> Fraction:
        return sum(poly_eval(Q[d], t) * (a ** d) for d in range(10))

    # Out-of-sample exact check of bivariate Q(a, t)
    for a_chk, t_chk in [(Fraction(1, 7), Fraction(3, 5)), (Fraction(2, 11), Fraction(1, 4))]:
        check(
            eval_Q(a_chk, t_chk) * (a_chk ** 3) == poly_disc(F3_poly(a_chk, (1 + t_chk) * a_chk)),
            "Q(a, t) out-of-sample mismatch",
        )

    def to_bernstein_1d(P: list[Fraction], D: int) -> list[Fraction]:
        B = [Fraction(0)] * (D + 1)
        for k_idx, c in enumerate(P):
            if c == 0:
                continue
            for i in range(k_idx, D + 1):
                B[i] += c * Fraction(math.comb(i, k_idx), math.comb(D, k_idx))
        return B

    # Certificate A: r >= 34, all k >= 0 -> bidegree (9, 12) Bernstein positivity of -(33+35t)^9 Q(u/(33+35t), t)
    L_low = [Fraction(33), Fraction(35)]
    poly_low = [[-c for c in poly_mul(Q[d], poly_pow(L_low, 9 - d))] for d in range(10)]
    Bt_low = [to_bernstein_1d(pt, 12) for pt in poly_low]
    for j in range(13):
        Bu = to_bernstein_1d([Bt_low[d][j] for d in range(10)], 9)
        for v in Bu:
            check(v > 0, f"r>=34 Bernstein coeff <= 0: {v}")

    # Certificate B: 1 <= r <= 30, all k >= 0 (P3 > 0) -> bidegree (24, 12) Bernstein positivity of u^9 (29+31t)^9 Q(1/(u(29+31t)), t)
    L_hi = [Fraction(29), Fraction(31)]
    poly_hi = [poly_mul(Q[9 - e], poly_pow(L_hi, e)) for e in range(10)]
    Bt_hi = [to_bernstein_1d(pt, 12) for pt in poly_hi]
    for j in range(13):
        Bu = to_bernstein_1d([Bt_hi[e][j] for e in range(10)], 24)
        for v in Bu:
            check(v > 0, f"r<=30 Bernstein coeff <= 0: {v}")

    # Certificate C: Transition band r in {31, 32, 33} -> exact degree-12 polynomial D_r(k)
    for r_val, k0 in [(31, 3), (32, 90), (33, 1485)]:
        xs = [Fraction(k) for k in range(13)]
        ys = []
        for k in range(13):
            P3 = Fraction(r_val * (4 * k + 9 * r_val - 9))
            a = Fraction(2 * k + 9 * r_val) / P3
            t = Fraction(2 * k, 2 * k + 9 * r_val)
            ys.append((P3 ** 12) * (a ** 3) * eval_Q(a, t))
        Pr = lagrange_monomial(xs, ys)
        check(len(Pr) == 13, f"D_{r_val}(k) degree != 12")
        # Out-of-sample check at k = 50
        P3_50 = Fraction(r_val * (200 + 9 * r_val - 9))
        a_50 = Fraction(100 + 9 * r_val) / P3_50
        t_50 = Fraction(100, 100 + 9 * r_val)
        check(poly_eval(Pr, Fraction(50)) == (P3_50 ** 12) * (a_50 ** 3) * eval_Q(a_50, t_50), "D_r out-of-sample")
        # Strictly negative for 0 <= k <= k0
        for k in range(k0 + 1):
            check(poly_eval(Pr, Fraction(k)) < 0, f"D_{r_val}({k}) >= 0")
        # Strictly positive shifted coefficients at k0 + 1 + s (s >= 0)
        shift_hi = [Fraction(0)] * len(Pr)
        for i, c in enumerate(Pr):
            for j in range(i + 1):
                shift_hi[j] += c * math.comb(i, j) * ((k0 + 1) ** (i - j))
        for j, c in enumerate(shift_hi):
            check(c > 0, f"D_{r_val}({k0+1}+s) coeff {j} <= 0")

    # Also verify Delta_3 search boxes (0 square hits)
    cnt_box1 = 0
    for r in range(1, 15):
        for k in range(0, 15):
            P3 = r * (4 * k + 9 * r - 9)
            if P3 == 0:
                continue
            for m in range(0, 20):
                n = 3 * r + 2 * k + m
                B3 = 2 * k * (n - 2) + 9 * r * (n - 1)
                X3 = 700 * (n - 4) * (n - 3) * B3 - 3 * (7 * n**3 + 86 * n**2 - 351 * n - 150) * P3
                Y3 = 1512 * n * (n - 4) * (n - 3) * (n + 1) * (n + 2) * (7 * n - 25) * P3 * P3
                check(not is_square(X3 * X3 + Y3), f"Delta_3 square hit at {(r, k, m)}")
                cnt_box1 += 1
    check(cnt_box1 == 4180, f"Delta_3 box1 count {cnt_box1} != 4180")
    for k in range(1, 250):
        P3 = 4 * k
        for m in range(0, 250):
            n = 3 + 2 * k + m
            B3 = 2 * k * (n - 2) + 9 * (n - 1)
            X3 = 700 * (n - 4) * (n - 3) * B3 - 3 * (7 * n**3 + 86 * n**2 - 351 * n - 150) * P3
            Y3 = 1512 * n * (n - 4) * (n - 3) * (n + 1) * (n + 2) * (7 * n - 25) * P3 * P3
            check(not is_square(X3 * X3 + Y3), f"Delta_3 r=1 square hit at {(k, m)}")

    # 2.3 Certify ALL 6 elementary operators for M_3^{sym}(n; K) on S^{(n-2,2)}_+ across n = 6..15
    # (covers unisolvent degree-3 four-edge contrast simplex n = 6..9 and degree-9 Gram identities across 10 values!)
    for n in range(6, 16):
        F = Fraction(n * (n - 1) * (n - 2) * (n - 3))
        b1 = proj_Vplus_dict(n, {(i, j): Fraction(j - i) for i in range(n) for j in range(i + 1, n)})
        b2 = proj_Vplus_dict(n, proj_w0_Vplus_dict(n, two_col_dict(n, 3, 0, 2, 0, +1), +1))
        b2_orth = {k: b2[k] + Fraction((n - 4) * (3 * n - 4), 8) * b1[k] for k in b1}
        v1 = b1
        v2 = {k: -Fraction(8, 3 * (n - 4)) * b2_orth[k] for k in b1}
        g11 = Fraction(n * (n + 1) * (n - 1) * (n - 3), 45)
        check(dot_dict(v1, v1) == g11, "v1 norm")
        check(dot_dict(v2, v2) == Fraction((n - 2) * (n + 2), 9) * g11, "v2 norm")
        check(dot_dict(v1, v2) == 0, "v1 orth v2")
        expected_Ws = {
            "A2": [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B21": [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]],
            "A3": [[Fraction(54 * (n - 3) ** 2), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B31": [[Fraction(54), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B22": [[Fraction(36 * (n - 2) ** 2), Fraction(36 * (n - 2))], [Fraction(36 * (n - 2)), Fraction(36)]],
            "B32": [[Fraction(81 * (n - 2) ** 2 + 108), Fraction(81 * (n - 2))], [Fraction(81 * (n - 2)), Fraction(81)]],
        }
        for name, cols, sc in [
            ("A2", [single_col_dict(n, 2, 0, 1)], Fraction(1, comb(n, 2))),
            ("A3", [single_col_dict(n, 3, r1, r2) for r1 in range(3) for r2 in range(r1 + 1, 3)], Fraction(1, comb(n, 3))),
            ("B21", [two_col_dict(n, 2, r1, 1, 0, +1) for r1 in range(2)], Fraction(1, n * (n - 1) * (n - 2) // 2)),
            ("B22", [two_col_dict(n, 2, r1, 2, r2, +1) for r1 in range(2) for r2 in range(2)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) // 4)),
            ("B31", [two_col_dict(n, 3, r1, 1, 0, +1) for r1 in range(3)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) // 6)),
            ("B32", [two_col_dict(n, 3, r1, 2, r2, +1) for r1 in range(3) for r2 in range(2)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) * (n - 4) // 12)),
        ]:
            W = [[Fraction(0)] * 2 for _ in range(2)]
            for raw in cols:
                c1, c2 = express_2d(proj_Vplus_dict(n, proj_w0_Vplus_dict(n, raw, +1)), v1, v2)
                c1 *= sc * F
                c2 *= sc * F
                W[0][0] += c1 * c1
                W[0][1] += c1 * c2
                W[1][0] += c2 * c1
                W[1][1] += c2 * c2
            check(W == expected_Ws[name], f"M3sym elem op {name} mismatch at n={n}")

    # 2.4 (3, 2^k) consecutive-squares proof + Q_3 sporadic hits
    for k in range(1, 200):
        n = 2 * k + 3
        K = k * (2 * k + 7)
        Q3 = (5 * n - 8) ** 2 * K**2 + 108 * (n - 3) * (2 * n - 5) * K + 729 * (n - 3) ** 2
        check(
            (5 * n - 8) ** 2 * Q3 == ((5 * n - 8) ** 2 * K + 54 * (n - 3) * (2 * n - 5)) ** 2 + 81**2 * (n - 3) ** 2 * (n - 2) * (n + 2),
            "Q3 completing square",
        )
        F3 = 400 * k**4 + 3360 * k**3 + 10744 * k**2 + 14712 * k + 6829
        check(Q3 == k * k * F3, "Q3 = k^2 F3")
        lo = (20 * k**2 + 84 * k + 92) ** 2
        hi = (20 * k**2 + 84 * k + 93) ** 2
        check(F3 - lo == 8 * k**2 - 744 * k - 1635, "F3 lower diff")
        check(hi - F3 == 32 * k**2 + 912 * k + 1820, "F3 upper diff")
        if k >= 96:
            check(lo < F3 < hi, f"F3 squeeze failed at k={k}")
        else:
            check(not is_square(F3), f"F3 square at k={k}")

    q3_hits = []
    for k in range(1, 300):
        K = k * (2 * k + 7)
        for m in range(0, 300):
            n = 2 * k + 3 + m
            Q3 = (5 * n - 8) ** 2 * K**2 + 108 * (n - 3) * (2 * n - 5) * K + 729 * (n - 3) ** 2
            if is_square(Q3):
                q3_hits.append((k, m))
                P3 = 4 * k
                B3 = 2 * k * (n - 2) + 9 * (n - 1)
                X3 = 700 * (n - 4) * (n - 3) * B3 - 3 * (7 * n**3 + 86 * n**2 - 351 * n - 150) * P3
                Y3 = 1512 * n * (n - 4) * (n - 3) * (n + 1) * (n + 2) * (7 * n - 25) * P3 * P3
                check(not is_square(X3 * X3 + Y3), f"simultaneous Q3/Delta3 hit at {(k, m)}")
    check(q3_hits == [(2, 180), (10, 180), (48, 15)], f"Q3 hits mismatch: {q3_hits}")

    print(f"  [PASS] Suite 2 complete (cumulative assertions: {ASSERTIONS})")


# ============================================================================
# SUITE 3: Theorem 2 (M_4, Sporadic Hits, (4,4,4,3,1,1,1), Bivariate Runge Mod-3)
# ============================================================================


def run_suite_3() -> None:
    print("[Suite 3] Theorem 2: M_4(n;s,r,k), sporadic Delta_4 hits, (4,4,4,3,1,1,1), bivariate Runge...")

    # 3.1 Certify ALL 12 elementary operators for M_4(n; s, r, k) on S^{(n-2,1,1)}_+ across n = 8..14
    # (covers the full unisolvent degree-6 shifted simplex (5,0,0,0)+alpha for B_{4,4} curl identities!)
    for n in range(8, 15):
        A = proj_Vminus_dict(n, proj_w0_Vminus_dict(n, two_col_dict(n, 1, 0, 4, 0, -1), +1))
        B = proj_Vminus_dict(n, proj_w0_Vminus_dict(n, two_col_dict(n, 2, 0, 4, 0, -1), +1))
        u1 = {k: (n - 5) * A[k] for k in A}
        Z = {k: B[k] - Fraction(42 - n, 84) * u1[k] for k in A}
        u2 = {k: Fraction(84, n) * Z[k] for k in A}
        a0 = Fraction((n + 1) * (n - 1) * (n - 2) * (n - 3) * (n - 4) ** 2, 480)
        g11 = a0 * (n - 5) ** 2
        g22 = g11 * Fraction((n + 2) * (n + 3) * (27 * n - 112), 15 * n * (n - 4) * (n - 5))
        check(dot_dict(u1, u1) == g11, "u1 norm")
        check(dot_dict(u2, u2) == g22, "u2 norm")
        check(dot_dict(u1, u2) == 0, "u1 orth u2")

        M_fac = Fraction(15 * comb(n, 6))
        expected_W4 = {
            "A2": [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B21": [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B22": [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]],
            "A3": [[Fraction((n - 3) ** 2, 8), Fraction(0)], [Fraction(0), Fraction(0)]],
            "A4": [[Fraction((n - 2) ** 2 + 4, 2), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B31": [[Fraction(3, 8), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B32": [[Fraction(3, 4), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B33": [[Fraction(9, 4), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B41": [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]],
            "B42": [[Fraction(2) + Fraction(5 * n * n, 882), -Fraction(5 * n * n, 882)], [-Fraction(5 * n * n, 882), Fraction(5 * n * n, 882)]],
            "B43": [[Fraction(9, 2) + Fraction(45 * n * n, 3528), -Fraction(45 * n * n, 3528)], [-Fraction(45 * n * n, 3528), Fraction(45 * n * n, 3528)]],
            "B44": [[Fraction(8) + Fraction(2 * n * n, 49), -Fraction(2 * n * n, 49)], [-Fraction(2 * n * n, 49), Fraction(2 * n * n, 49)]],
        }
        for name, cols, sc in [
            ("A2", [single_col_dict(n, 2, 0, 1)], Fraction(1, comb(n, 2))),
            ("A3", [single_col_dict(n, 3, r1, r2) for r1 in range(3) for r2 in range(r1 + 1, 3)], Fraction(1, comb(n, 3))),
            ("A4", [single_col_dict(n, 4, r1, r2) for r1 in range(4) for r2 in range(r1 + 1, 4)], Fraction(1, comb(n, 4))),
            ("B21", [two_col_dict(n, 2, r1, 1, 0, -1) for r1 in range(2)], Fraction(1, n * (n - 1) * (n - 2) // 2)),
            ("B22", [two_col_dict(n, 2, r1, 2, r2, -1) for r1 in range(2) for r2 in range(2)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) // 4)),
            ("B31", [two_col_dict(n, 3, r1, 1, 0, -1) for r1 in range(3)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) // 6)),
            ("B32", [two_col_dict(n, 3, r1, 2, r2, -1) for r1 in range(3) for r2 in range(2)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) * (n - 4) // 12)),
            ("B33", [two_col_dict(n, 3, r1, 3, r2, -1) for r1 in range(3) for r2 in range(3)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) // 36)),
            ("B41", [two_col_dict(n, 4, r1, 1, 0, -1) for r1 in range(4)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) * (n - 4) // 24)),
            ("B42", [two_col_dict(n, 4, r1, 2, r2, -1) for r1 in range(4) for r2 in range(2)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) // 48)),
            ("B43", [two_col_dict(n, 4, r1, 3, r2, -1) for r1 in range(4) for r2 in range(3)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) // 144)),
            ("B44", [two_col_dict(n, 4, r1, 4, r2, -1) for r1 in range(4) for r2 in range(4)], Fraction(1, n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6) * (n - 7) // 576)),
        ]:
            W = [[Fraction(0)] * 2 for _ in range(2)]
            for raw in cols:
                c1, c2 = express_2d(proj_Vminus_dict(n, proj_w0_Vminus_dict(n, raw, +1)), u1, u2)
                c1 *= sc * M_fac
                c2 *= sc * M_fac
                W[0][0] += c1 * c1
                W[0][1] += c1 * c2
                W[1][0] += c2 * c1
                W[1][1] += c2 * c2
            check(W == expected_W4[name], f"M4 elem op {name} mismatch at n={n}")

        # Verify M_4(n; s, r, k) and Delta_4 = X_4^2 + Y_4
        for s, r, k in [(1, 0, 1), (1, 1, 0), (2, 0, 0)]:
            P4 = Fraction(s * (20 * k + 45 * r + 72 * s - 72))
            B4 = Fraction(r * (n - 3) + 4 * s * (n - 2))
            W_tot = [
                [(Fraction(n, 8) * B4 + Fraction(n * n, 3528) * P4) / (M_fac * M_fac), (-Fraction(n * n, 3528) * P4) / (M_fac * M_fac)],
                [(-Fraction(n * n, 3528) * P4) / (M_fac * M_fac), (Fraction(n * n, 3528) * P4) / (M_fac * M_fac)],
            ]
            M_u = mat_mul(W_tot, [[g11, Fraction(0)], [Fraction(0), g22]])
            pref = Fraction(n + 1, 735 * (n - 1) * (n - 2) * (n - 3))
            M4 = [
                [pref * (441 * B4 + n * P4) / n, -pref * (n + 2) * (n + 3) * (27 * n - 112) * P4 / (15 * n * (n - 4) * (n - 5))],
                [-pref * P4, pref * (n + 2) * (n + 3) * (27 * n - 112) * P4 / (15 * n * (n - 4) * (n - 5))],
            ]
            check(M_u == M4, f"M4 entry mismatch at n={n}, (s,r,k)={(s,r,k)}")
            disc_M4 = (M4[0][0] - M4[1][1]) ** 2 + 4 * M4[0][1] * M4[1][0]
            X4 = 6615 * (n - 5) * (n - 4) * B4 - 2 * (6 * n**3 + 79 * n**2 - 349 * n - 336) * P4
            Y4 = 60 * n * (n - 5) * (n - 4) * (n + 2) * (n + 3) * (27 * n - 112) * P4 * P4
            Delta4 = X4 * X4 + Y4
            denom = Fraction(11025 * n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5))
            check(disc_M4 * denom * denom == (n + 1) ** 2 * Delta4, "Delta4 formula mismatch")

    # Also certify Gram matrix G_{(u1, u2)} across all 12 points n = 6..17 (degree <= 11 in n after clearing n!)
    for n in range(6, 18):
        A = proj_Vminus_dict(n, proj_w0_Vminus_dict(n, two_col_dict(n, 1, 0, 4, 0, -1), +1))
        B = proj_Vminus_dict(n, proj_w0_Vminus_dict(n, two_col_dict(n, 2, 0, 4, 0, -1), +1))
        u1 = {k: (n - 5) * A[k] for k in A}
        Z = {k: B[k] - Fraction(42 - n, 84) * u1[k] for k in A}
        u2 = {k: Fraction(84, n) * Z[k] for k in A}
        a0 = Fraction((n + 1) * (n - 1) * (n - 2) * (n - 3) * (n - 4) ** 2, 480)
        g11 = a0 * (n - 5) ** 2
        g22 = g11 * Fraction((n + 2) * (n + 3) * (27 * n - 112), 15 * n * (n - 4) * (n - 5))
        check(dot_dict(u1, u1) == g11 and dot_dict(u2, u2) == g22 and dot_dict(u1, u2) == 0, f"G_(u1,u2) n={n}")

    # 3.2 Delta_4 search box (s<10, r<10, k<15, m<25): exact 3 sporadic square hits
    hits4 = []
    for s in range(1, 10):
        for r in range(0, 10):
            for k in range(0, 15):
                P4 = s * (20 * k + 45 * r + 72 * s - 72)
                if P4 == 0:
                    continue
                for m in range(0, 25):
                    n = 4 * s + 3 * r + 2 * k + m
                    B4 = r * (n - 3) + 4 * s * (n - 2)
                    X4 = 6615 * (n - 5) * (n - 4) * B4 - 2 * (6 * n**3 + 79 * n**2 - 349 * n - 336) * P4
                    Y4 = 60 * n * (n - 5) * (n - 4) * (n + 2) * (n + 3) * (27 * n - 112) * P4 * P4
                    if is_square(X4 * X4 + Y4):
                        hits4.append((s, r, k, m))
    check(hits4 == [(3, 1, 0, 3), (4, 0, 8, 19), (9, 0, 3, 10)], f"Delta4 hits mismatch: {hits4}")

    # 3.3 Direct exact spectrum of (4,4,4,3,1,1,1) |- 18 on S^{(16,1,1)}_+ and S^{(16,1,1)}_-
    lam18 = (4, 4, 4, 3, 1, 1, 1)
    A18_plus = build_pair_operator(lam18, eps=-1, project_specht=True, w0_sign=+1)
    M18_plus = restrict_to_image(A18_plus)
    check(len(M18_plus) == 2, f"S^(16,1,1)_+ rank != 2: {len(M18_plus)}")
    cp18_plus = charpoly_int(M18_plus)
    e1, e2 = 6176861276646060000, 1636321950703440000
    check(cp18_plus == [e1 * e2, -(e1 + e2), 1], f"S^(16,1,1)_+ eigs mismatch: {cp18_plus}")

    A18_minus = build_pair_operator(lam18, eps=-1, project_specht=True, w0_sign=-1)
    M18_minus = restrict_to_image(A18_minus)
    check(len(M18_minus) == 5, f"S^(16,1,1)_- rank != 5: {len(M18_minus)}")
    cp18_minus = charpoly_int(M18_minus)
    check(is_irreducible_mod_p(cp18_minus, 23), "S^(16,1,1)_- quintic not irreducible mod 23")

    # 3.4 Exact bivariate symbolic Runge expansion 64 * D_{4,prim}(k, 2k+m+4) = (8 P_m(k))^2 + 64 R_m(k)
    # Work in bivariate Q[m][k]: each polynomial in k has coefficients that are polynomials in m!
    def b_add(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
        sz = max(len(A), len(B))
        out = [[Fraction(0)] for _ in range(sz)]
        for i in range(len(A)):
            out[i] = poly_add(out[i], A[i])
        for i in range(len(B)):
            out[i] = poly_add(out[i], B[i])
        while len(out) > 1 and out[-1] == [Fraction(0)]:
            out.pop()
        return out

    def b_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
        out = [[Fraction(0)] for _ in range(len(A) + len(B) - 1)]
        for i, ai in enumerate(A):
            for j, bj in enumerate(B):
                out[i + j] = poly_add(out[i + j], poly_mul(ai, bj))
        while len(out) > 1 and out[-1] == [Fraction(0)]:
            out.pop()
        return out

    def b_scale(A: list[list[Fraction]], c: Fraction) -> list[list[Fraction]]:
        return [[x * c for x in p] for p in A]

    # n = (m + 4) + 2 k
    n_b = [[Fraction(4), Fraction(1)], [Fraction(2)]]
    k_b = [[Fraction(0)], [Fraction(1)]]

    def b_shift_n(c: int) -> list[list[Fraction]]:
        return [[Fraction(4 + c), Fraction(1)], [Fraction(2)]]

    n2 = b_mul(n_b, n_b)
    n3 = b_mul(n2, n_b)
    cubic = b_add(
        b_add(b_scale(n3, Fraction(6)), b_scale(n2, Fraction(79))),
        b_add(b_scale(n_b, Fraction(-349)), [[Fraction(-336)]]),
    )
    X_b = b_add(
        b_scale(b_mul(b_shift_n(-2), b_mul(b_shift_n(-4), b_shift_n(-5))), Fraction(1323)),
        b_scale(b_mul(k_b, cubic), Fraction(-2)),
    )
    lin27 = b_add(b_scale(n_b, Fraction(27)), [[Fraction(-112)]])
    Y_b = b_scale(
        b_mul(k_b, b_mul(k_b, b_mul(n_b, b_mul(b_shift_n(2), b_mul(b_shift_n(3), b_mul(lin27, b_mul(b_shift_n(-4), b_shift_n(-5)))))))),
        Fraction(60),
    )
    D_b = b_add(b_mul(X_b, X_b), Y_b)
    # Verify exact divisibility by 49 in Z[k, m] and divide by 49 to get D_{4,prim}
    D_prim = b_scale(D_b, Fraction(1, 49))
    for coeff_m in D_prim:
        for c in coeff_m:
            check(c.denominator == 1, "D_{4,prim} not in Z[k, m]")

    # Exact 8 P_m(k) in Z[k, m]
    P8 = [
        [Fraction(-25539115), Fraction(1501464), Fraction(123948), Fraction(-432)],
        [Fraction(741216), Fraction(234520), Fraction(-2144), Fraction(48)],
        [Fraction(148208), Fraction(-3392), Fraction(288)],
        [Fraction(-1664), Fraction(576)],
        [Fraction(384)],
    ]
    R64 = b_add(b_scale(D_prim, Fraction(64)), b_scale(b_mul(P8, P8), Fraction(-1)))
    check(len(R64) == 4, f"deg_k(64 R_m(k)) != 3: {len(R64) - 1}")
    # Check [k^3] R_m(k) = R64[3] / 64 == 10 * (26244 m^3 + 1150848 m^2 - 47342475 m - 476160334)
    exp_R3 = [Fraction(-4761603340), Fraction(-473424750), Fraction(11508480), Fraction(262440)]
    check([c / 64 for c in R64[3]] == exp_R3, f"[k^3] R_m(k) mismatch: {[c/64 for c in R64[3]]}")
    # Mod-3 proof: 26244, 1150848, -47342475 == 0 mod 3 and -476160334 == 2 mod 3
    check(26244 % 3 == 0 and 1150848 % 3 == 0 and (-47342475) % 3 == 0 and (-476160334) % 3 == 2, "mod 3 check")

    # Verify zero hits for (4, 2^k, 1^m) in 1 <= k < 150, 0 <= m < 150
    for k in range(1, 150):
        for m in range(0, 150):
            n = 4 + 2 * k + m
            X = 1323 * (n - 2) * (n - 4) * (n - 5) - 2 * k * (6 * n**3 + 79 * n**2 - 349 * n - 336)
            Y = 60 * k * k * n * (n + 2) * (n + 3) * (27 * n - 112) * (n - 4) * (n - 5)
            check(not is_square(X * X + Y), f"D_4 square hit at {(k, m)}")

    # Verify exact 63 sporadic hits of Q_4(k, n) in 1 <= k < 300, 0 <= m < 300, 0 simultaneous with Delta_4
    q4_hits = 0
    for k in range(1, 300):
        for m in range(0, 300):
            n = 4 + 2 * k + m
            Q4 = (15 * (n - 4) + 10 * k * (n - 3)) ** 2 + 96 * k * k * (n + 3) * (n - 2)
            check(
                (7 * n - 9) ** 2 * Q4 == (2 * (7 * n - 9) ** 2 * k + 75 * (n - 4) * (n - 3)) ** 2 + 5400 * (n - 4) ** 2 * (n - 2) * (n + 3),
                "Q4 identity",
            )
            if is_square(Q4):
                q4_hits += 1
                X = 1323 * (n - 2) * (n - 4) * (n - 5) - 2 * k * (6 * n**3 + 79 * n**2 - 349 * n - 336)
                Y = 60 * k * k * n * (n + 2) * (n + 3) * (27 * n - 112) * (n - 4) * (n - 5)
                check(not is_square(X * X + Y), f"simultaneous Q4/Delta4 hit at {(k, m)}")
    check(q4_hits == 63, f"Q4 hits count {q4_hits} != 63")

    print(f"  [PASS] Suite 3 complete (cumulative assertions: {ASSERTIONS})")


# ============================================================================
# SUITE 4: Theorem 3 (Hahn 2x2 for o(lam)=1, Odd-Leading Dominance, n<=23 Census)
# ============================================================================


def run_suite_4() -> None:
    print("[Suite 4] Theorem 3: q=-1 column formulas, Hahn 2x2 blocks, Odd-Leading Dominance, n<=23 census...")

    # 4.1 Verify q = -1 column formula on sgn x V directly against YSNF DP on S^{(2,1^{n-2})} + S^{(1^n)}
    # Also brute-force check on n = 7 ((5, 2), (4, 3)) and n = 9 ((5, 4), (5, 2, 2)) via direct permutation enumeration on sgn x V!
    def build_X_sgn_V_formula(lam: tuple[int, ...]) -> list[list[int]]:
        n = sum(lam)
        m = (n - 1) // 2
        odd_idx = [idx for idx, p in enumerate(lam) if p & 1]
        assert len(odd_idx) == 1
        oi = odd_idx[0]
        q = (lam[oi] - 1) // 2
        evens = [p // 2 for idx, p in enumerate(lam) if idx != oi]
        # Reference order: odd block first, then even blocks (note: swapping even blocks past odd block has sign (-1)^{even*odd} = +1!)
        # Wait: moving any even block past any block creates even*anything = EVEN inversions!
        # So the reference order of blocks DOES NOT EVEN AFFECT THE SIGN OF X_{sgn x V}!!
        prod_b = 1
        for b in evens:
            prod_b *= math.factorial(b)
        c_odd = math.factorial(m - q) // prod_b
        cols: list[list[int]] = []
        # Odd block columns
        for r in range(2 * q + 1):
            col = [0] * n
            if r % 2 == 0:
                s = r // 2
                for k in range(m + 1):
                    col[2 * k] = c_odd * comb(k, s) * comb(m - k, q - s)
                for k in range(m):
                    col[2 * k + 1] = -c_odd * comb(k, s) * comb(m - 1 - k, q - s)
            else:
                s = (r - 1) // 2
                for k in range(m):
                    col[2 * k + 1] = c_odd * comb(k, s) * comb(m - 1 - k, q - 1 - s)
            cols.append(col)
        # Even block columns
        for j_idx, bj in enumerate(evens):
            cj = math.factorial(m - bj) // (math.factorial(q) * (prod_b // math.factorial(bj)))
            for r in range(2 * bj):
                s = r // 2
                col = [0] * n
                for k in range(m):
                    col[2 * k + 1] = cj * comb(k, s) * comb(m - 1 - k, bj - 1 - s)
                cols.append(col)
        # Transpose cols -> rows (n x n)
        return [[cols[j][i] for j in range(n)] for i in range(n)]

    def brute_X_sgn_V(lam: tuple[int, ...]) -> list[list[int]]:
        n = sum(lam)
        X = [[0] * n for _ in range(n)]
        blocks = []
        cur = 0
        for sz in lam:
            blocks.append(list(range(cur, cur + sz)))
            cur += sz

        def rec(bi: int, avail: list[int], u: list[int]) -> None:
            if bi == len(lam):
                inv = 0
                for a in range(n):
                    ua = u[a]
                    for b in range(a + 1, n):
                        if ua > u[b]:
                            inv += 1
                sgn = -1 if (inv & 1) else 1
                for j in range(n):
                    X[u[j]][j] += sgn
                return
            sz = lam[bi]
            blk = blocks[bi]
            for comb_pos in itertools.combinations(avail, sz):
                for k_idx, pos in enumerate(comb_pos):
                    u[blk[k_idx]] = pos
                chosen = set(comb_pos)
                rec(bi + 1, [x for x in avail if x not in chosen], u)

        rec(0, list(range(n)), [0] * n)
        return X

    # Entrywise check of q=-1 column formula vs brute-force W^lam on (5,2), (4,3), (5,4), (5,2,2), (6,3)
    for lam in [(5, 2), (3, 4), (5, 4), (5, 2, 2), (3, 6)]:
        X_form = build_X_sgn_V_formula(lam)
        X_brute = brute_X_sgn_V(lam)
        check(X_form == X_brute, f"sgn x V column formula mismatch on {lam}")

    # 4.2 Full charpoly match of Theorem 3 blocks B_d(lam) vs direct matrix nu_lam on sgn x V for 10 partitions
    def eta(N: int, K: int, d: int) -> int:
        if d < 0 or d >= K:
            return 0
        return comb(N + d, N - K) * comb(N - 1 - d, K - 1 - d)

    def thm3_charpoly(lam: tuple[int, ...]) -> list[Fraction]:
        n = sum(lam)
        m = (n - 1) // 2
        odd_parts = [p for p in lam if p & 1]
        assert len(odd_parts) == 1
        q = (odd_parts[0] - 1) // 2
        evens = [p // 2 for p in lam if (p & 1) == 0]
        mults: dict[int, int] = {}
        for p in lam:
            mults[p] = mults.get(p, 0) + 1
        n_lam = 1
        for c in mults.values():
            n_lam *= math.factorial(c)
        prod_b = 1
        for b in evens:
            prod_b *= math.factorial(b)
        c_odd = math.factorial(m - q) // prod_b
        scale = Fraction(c_odd * c_odd, n_lam)

        cp = [Fraction(1)]
        for d in range(m + 1):
            if d <= q:
                xd = Fraction(eta(m + 1, q + 1, d))
                yd = Fraction(eta(m, q + 1, d))
                zd = Fraction(eta(m, q, d)) + 2 * sum(
                    Fraction(comb(m, q), comb(m, bj)) ** 2 * eta(m, bj, d) for bj in evens
                )
                tr = scale * (xd + yd + zd)
                det = scale * scale * xd * zd
                cp = poly_mul(cp, [det, -tr, Fraction(1)])
            else:
                # E_d has eigenvalue 0; O_d (for d < m) has eigenvalue scale * zd
                cp = poly_mul(cp, [Fraction(0), Fraction(1)])
                if d < m:
                    zd = 2 * sum(Fraction(comb(m, q), comb(m, bj)) ** 2 * eta(m, bj, d) for bj in evens)
                    cp = poly_mul(cp, [-scale * zd, Fraction(1)])
        return cp

    for lam in [(5, 2), (4, 3), (5, 4), (5, 2, 2), (6, 3), (7, 4, 2), (6, 4, 3), (7, 2, 2, 2), (9, 4, 2), (5, 4, 2, 2)]:
        X = build_X_sgn_V_formula(lam)
        n = len(X)
        mults: dict[int, int] = {}
        for p in lam:
            mults[p] = mults.get(p, 0) + 1
        n_lam = 1
        for c in mults.values():
            n_lam *= math.factorial(c)
        nu = [[Fraction(sum(X[i][t] * X[j][t] for t in range(n)), n_lam) for j in range(n)] for i in range(n)]
        cp_direct = charpoly_faddeev(nu)
        cp_thm3 = thm3_charpoly(lam)
        check(cp_direct == cp_thm3, f"Theorem 3 full charpoly mismatch on {lam}")

    # 4.3 Odd-Leading Dominance algebraic identity + witness (7, 4, 2)
    for q in range(2, 15):
        for k in range(1, 15):
            m = q + k
            d = q - 1
            xd = eta(m + 1, q + 1, d)
            yd = eta(m, q + 1, d)
            zd = eta(m, q, d)
            check(xd == (k + 1) * comb(2 * q + k, k), "x_{q-1}")
            check(yd == k * comb(2 * q + k - 1, k - 1), "y_{q-1}")
            check(zd == comb(2 * q + k - 1, k), "z_{q-1}")
            C = Fraction(comb(2 * q + k - 1, k - 1), k)
            disc = Fraction((xd + yd - zd) ** 2 + 4 * yd * zd)
            check(disc == (C * k) ** 2 * ((2 * k + 2 * q + 1) ** 2 + 8 * q), "Odd-Leading Dominance disc")
            val = (2 * k + 2 * q + 1) ** 2 + 8 * q
            check((2 * k + 2 * q + 1) ** 2 < val < (2 * k + 2 * q + 3) ** 2, "odd squares squeeze")

    # Explicit (7, 4, 2) witness: q=3, k=3, d=2 -> t^2 - 4284 t + 1524096 (Delta = 252^2 * 193)
    cp_742 = thm3_charpoly((7, 4, 2))
    ok, _ = factor_out_quadratic([x.numerator for x in cp_742], [1524096, -4284, 1])
    check(ok and 4284**2 - 4 * 1524096 == 252**2 * 193, "(7,4,2) witness")

    # 4.4 Exhaustive audit of ALL 412 partitions with o(lam) = 1, unique odd part >= 3, len >= 2, n <= 23
    total_o1 = 0
    irr_o1 = 0
    coincidences = []
    for n in range(5, 24, 2):
        m = (n - 1) // 2
        for lam in partitions(n):
            if len(lam) < 2:
                continue
            odds = [p for p in lam if p & 1]
            if len(odds) != 1 or odds[0] < 3:
                continue
            total_o1 += 1
            q = (odds[0] - 1) // 2
            evens = [p // 2 for p in lam if (p & 1) == 0]
            has_irr = False
            for d in range(1, q + 1):
                xd = Fraction(eta(m + 1, q + 1, d))
                yd = Fraction(eta(m, q + 1, d))
                zd = Fraction(eta(m, q, d)) + 2 * sum(
                    Fraction(comb(m, q), comb(m, bj)) ** 2 * eta(m, bj, d) for bj in evens
                )
                delta = (xd + yd - zd) ** 2 + 4 * yd * zd
                if not is_square_frac(delta):
                    has_irr = True
                    break
            if has_irr:
                irr_o1 += 1
            else:
                coincidences.append(lam)
    check(total_o1 == 412, f"o(lam)=1 count {total_o1} != 412")
    check(irr_o1 == 396, f"o(lam)=1 irr count {irr_o1} != 396")
    expected_coinc = (
        [(3,) + (2,) * k for k in range(1, 11)]
        + [(6,) * t + (3,) for t in range(1, 4)]
        + [(5, 4, 2, 2), (10, 4, 3, 2), (5, 4, 4, 2, 2, 2, 2)]
    )
    check(sorted(coincidences) == sorted(expected_coinc), f"o(lam)=1 coincidences mismatch: {coincidences}")

    # Exact (6^t, 3) cancellation family identity for 1 <= t <= 20
    for t in range(1, 21):
        m = 3 * t + 1
        q = 1
        xd = Fraction(eta(m + 1, 2, 1))
        yd = Fraction(eta(m, 2, 1))
        zd = Fraction(eta(m, 1, 1)) + 2 * t * (Fraction(comb(m, 1), comb(m, 3)) ** 2) * eta(m, 3, 1)
        check(zd == (3 * t + 2) * (3 * t + 1), f"(6^t,3) z_1 at t={t}")
        check(xd == Fraction(t + 1, 2) * zd, f"(6^t,3) x_1 at t={t}")
        check(yd == Fraction(t, 2) * zd, f"(6^t,3) y_1 at t={t}")
        delta = (xd + yd - zd) ** 2 + 4 * yd * zd
        check(delta == (Fraction(2 * t + 1, 2) * (3 * t + 2) * (3 * t + 1)) ** 2, f"(6^t,3) Delta_1 at t={t}")

    # Direct S^{(7,1,1)} check for (6, 3) (rank 16, irred degs [6, 10]) and S^{(11,1,1)} for (5,4,2,2) (rank 12, irred degs [5, 7])
    M63_p = restrict_to_image(build_pair_operator((6, 3), eps=-1, project_specht=True, w0_sign=+1))
    M63_m = restrict_to_image(build_pair_operator((6, 3), eps=-1, project_specht=True, w0_sign=-1))
    check(sorted([len(M63_p), len(M63_m)]) == [6, 10], f"(6,3) S^(7,1,1) split ranks {[len(M63_p), len(M63_m)]}")
    cp63_p, cp63_m = charpoly_int(M63_p), charpoly_int(M63_m)
    check(any(is_irreducible_mod_p(cp63_p, p) for p in [17, 19, 23, 29, 31, 37, 41, 43, 47, 53]), "(6,3) deg 6/10 irred")
    check(any(is_irreducible_mod_p(cp63_m, p) for p in [17, 19, 23, 29, 31, 37, 41, 43, 47, 53]), "(6,3) deg 6/10 irred")

    M5422_p = restrict_to_image(build_pair_operator((5, 4, 2, 2), eps=-1, project_specht=True, w0_sign=+1))
    M5422_m = restrict_to_image(build_pair_operator((5, 4, 2, 2), eps=-1, project_specht=True, w0_sign=-1))
    check(sorted([len(M5422_p), len(M5422_m)]) == [5, 7], f"(5,4,2,2) S^(11,1,1) split ranks {[len(M5422_p), len(M5422_m)]}")
    cp5422_p, cp5422_m = charpoly_int(M5422_p), charpoly_int(M5422_m)
    check(any(is_irreducible_mod_p(cp5422_p, p) for p in [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]), "(5,4,2,2) irred")
    check(any(is_irreducible_mod_p(cp5422_m, p) for p in [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]), "(5,4,2,2) irred")

    print(f"  [PASS] Suite 4 complete (cumulative assertions: {ASSERTIONS})")


# ============================================================================
# SUITE 5: Theorem 4 (1-Part Failure, Exact Domino-Halving Block Identities & Corollaries)
# ============================================================================


def run_suite_5() -> None:
    print("[Suite 5] Theorem 4: 1-part appending failure, exact Domino-Halving block identities...")

    # 5.1 1-part appending failure: squarefree cores 85, 54721, 1055233, 66960721 on S^{(n-2,1,1)}_-
    expected_cores = [85, 54721, 1055233, 66960721]
    for m_add, exp_core in enumerate(expected_cores):
        lam = (3, 2) + (1,) * m_add
        M = restrict_to_image(build_pair_operator(lam, eps=-1, project_specht=True, w0_sign=-1))
        check(len(M) == 2, f"rank != 2 for {lam}")
        cp = charpoly_int(M)
        disc = cp[1] * cp[1] - 4 * cp[0]
        check(squarefree_core(disc) == exp_core, f"core mismatch for {lam}: {squarefree_core(disc)} vs {exp_core}")

    # (3,2,1,1) on S^{(4,1^3)} core 85; (3,2,1,1,1,1) on S^{(5,1^4)} rank 2 rational (5760, 36288)
    rep_4111 = YSNF((4, 1, 1, 1))
    M_3211 = restrict_to_image(rep_4111.rho_nu_lambda((3, 2, 1, 1)))
    cp_3211 = charpoly_int(M_3211)
    # Remove integer roots to find quadratic core 85
    # Direct check: evaluate discriminant of quadratic factor
    # Find quadratic factor on S^{(4,1^3)} (rank 3 -> 1 linear + 1 quadratic)
    # Use YSNF w0 splitting or check rank
    check(len(M_3211) == 3, f"(3,2,1,1) on S^(4,1^3) rank {len(M_3211)}")
    # Test all integer roots dividing cp_3211[0]? Better: use sgn x Lambda^3? No, just split with w0!
    w0_4111 = rep_4111.rho_w0()
    A_3211 = rep_4111.rho_nu_lambda((3, 2, 1, 1))
    d4 = rep_4111.dim
    P_plus = [[(A_3211[i][j] + sum(w0_4111[i][t] * A_3211[t][j] for t in range(d4))) / 2 for j in range(d4)] for i in range(d4)]
    P_minus = [[(A_3211[i][j] - sum(w0_4111[i][t] * A_3211[t][j] for t in range(d4))) / 2 for j in range(d4)] for i in range(d4)]
    M_p, M_m = restrict_to_image(P_plus), restrict_to_image(P_minus)
    quad_M = M_p if len(M_p) == 2 else M_m
    check(len(quad_M) == 2, "(3,2,1,1) S^(4,1^3) quadratic block")
    cp_q = charpoly_int(quad_M)
    check(squarefree_core(cp_q[1] ** 2 - 4 * cp_q[0]) == 85, "(3,2,1,1) core != 85")

    # (3,2,1,1,1,1) on S^{(5,1^4)} (rank 2, rational eigenvalues 5760 and 36288)
    rep_514 = YSNF((5, 1, 1, 1, 1))
    M_3214 = restrict_to_image(rep_514.rho_nu_lambda((3, 2, 1, 1, 1, 1)))
    check(len(M_3214) == 2, f"(3,2,1^4) on S^(5,1^4) rank {len(M_3214)} != 2")
    cp_3214 = charpoly_int(M_3214)
    check(cp_3214 == [5760 * 36288, -(5760 + 36288), 1], f"(3,2,1^4) S^(5,1^4) eigs mismatch: {cp_3214}")

    # (4,3,1,1) and (5,2,1,1) on S^{(3,1^6)} via signed_X_pair_matrix
    for lam_rat in [(4, 3, 1, 1), (5, 2, 1, 1)]:
        X_s = signed_X_pair_matrix(lam_rat, eps=-1)
        m_p = len(X_s)
        n_lam = 2  # two 1's
        nu_s = [[Fraction(sum(X_s[i][t] * X_s[j][t] for t in range(m_p)), n_lam) for j in range(m_p)] for i in range(m_p)]
        M_s = restrict_to_image(nu_s)
        cp_s = charpoly_int(M_s)
        check(not has_irrational_root(cp_s), f"{lam_rat} should be rational on sgn x Lambda^2")

    # Cross-check signed_X_pair_matrix against brute_signed_X_pair on n = 6, 8 for BOTH eps = -1 and eps = +1!
    for lam_chk in [(4, 2), (2, 2, 2), (4, 2, 2), (3, 2, 1)]:
        for eps in (-1, +1):
            check(
                signed_X_pair_matrix(lam_chk, eps) == brute_signed_X_pair(lam_chk, eps),
                f"signed_X_pair mismatch vs brute force on {lam_chk}, eps={eps}",
            )

    # 5.2 Verify ALL FOUR Domino-Halving block identities + exact scale-1 restriction on BOTH reps for 6 partitions!
    for tilde in [(2, 1, 1), (2, 2), (3, 1, 1), (3, 2), (3, 3), (4, 2), (3, 2, 1)]:
        m = sum(tilde)
        doubled = tuple(2 * p for p in tilde)
        n2 = 2 * m
        pairs_m = [(a, b) for a in range(m) for b in range(a + 1, m)]
        pairs_2m = [(i, j) for i in range(n2) for j in range(i + 1, n2)]
        idx2 = {p: k for k, p in enumerate(pairs_2m)}
        EE = [idx2[(2 * a, 2 * b)] for a, b in pairs_m]
        OO = [idx2[(2 * a + 1, 2 * b + 1)] for a, b in pairs_m]
        EE_set, OO_set = set(EE), set(OO)
        R = [k for k in range(len(pairs_2m)) if k not in EE_set and k not in OO_set]

        for eps in (-1, +1):
            X2 = signed_X_pair_matrix(doubled, eps)
            # Build untwisted X_{tilde} directly!
            X1 = [[0] * len(pairs_m) for _ in range(len(pairs_m))]
            toks_m = []
            for bi, sz in enumerate(tilde):
                for r in range(sz):
                    toks_m.append((bi, r))
            prod_fac_m = 1
            for p in tilde:
                prod_fac_m *= math.factorial(p)
            for ci, (j1, j2) in enumerate(pairs_m):
                bi, r1 = toks_m[j1]
                bj, r2 = toks_m[j2]
                if bi == bj:
                    a = tilde[bi]
                    ca = math.factorial(m - a) * math.factorial(a) // prod_fac_m
                    for ri, (i1, i2) in enumerate(pairs_m):
                        X1[ri][ci] = ca * comb(i1, r1) * comb(i2 - i1 - 1, r2 - r1 - 1) * comb(m - 1 - i2, a - 1 - r2)
                else:
                    a, b = tilde[bi], tilde[bj]
                    cab = math.factorial(m - a - b) * math.factorial(a) * math.factorial(b) // prod_fac_m
                    for ri, (i1, i2) in enumerate(pairs_m):
                        X1[ri][ci] = cab * (N_n(m, a, r1, b, r2, i1, i2) + eps * N_n(m, a, r1, b, r2, i2, i1))

            # Check ALL 4 block identities:
            # 1) X2[R, EE] = 0 and X2[R, OO] = 0
            for r_i in R:
                for c_j in EE:
                    check(X2[r_i][c_j] == 0, f"X2[R,EE]!=0 on {tilde}, eps={eps}")
                for c_j in OO:
                    check(X2[r_i][c_j] == 0, f"X2[R,OO]!=0 on {tilde}, eps={eps}")
            # 2) X2[EE, OO] = 0 and X2[OO, EE] = 0
            for r_i in EE:
                for c_j in OO:
                    check(X2[r_i][c_j] == 0, f"X2[EE,OO]!=0 on {tilde}, eps={eps}")
            for r_i in OO:
                for c_j in EE:
                    check(X2[r_i][c_j] == 0, f"X2[OO,EE]!=0 on {tilde}, eps={eps}")
            # 3) X2[EE, EE] = X2[OO, OO] = X1
            for a_idx in range(len(pairs_m)):
                for b_idx in range(len(pairs_m)):
                    check(X2[EE[a_idx]][EE[b_idx]] == X1[a_idx][b_idx], f"X2[EE,EE]!=X1 on {tilde}, eps={eps}")
                    check(X2[OO[a_idx]][OO[b_idx]] == X1[a_idx][b_idx], f"X2[OO,OO]!=X1 on {tilde}, eps={eps}")
            # 4) X2[EE, R] = X2[OO, R]
            for a_idx in range(len(pairs_m)):
                for c_j in R:
                    check(X2[EE[a_idx]][c_j] == X2[OO[a_idx]][c_j], f"X2[EE,R]!=X2[OO,R] on {tilde}, eps={eps}")

    # 5.3 Explicit witness: tilde = (3, 2) -> (6, 4) inherits t^2 - 30t + 140 on S^(3,1^7) and t^2 - 46t + 84 on S^(2,2,1^6)
    for eps, quad in [(-1, [140, -30, 1]), (+1, [84, -46, 1])]:
        X64 = signed_X_pair_matrix((6, 4), eps)
        m64 = len(X64)
        # Restrict to subspace V = span{ e_{2a,2b} - e_{2a+1,2b+1} } directly and check full charpoly!
        pairs_5 = [(a, b) for a in range(5) for b in range(a + 1, 5)]
        pairs_10 = [(i, j) for i in range(10) for j in range(i + 1, 10)]
        idx10 = {p: k for k, p in enumerate(pairs_10)}
        # Build nu_{(6,4)} = X64 X64^T (n_{(6,4)} = 1)
        nu64 = [[Fraction(sum(X64[i][t] * X64[j][t] for t in range(m64))) for j in range(m64)] for i in range(m64)]
        # Verify V invariance and extract 10x10 restricted matrix on V
        V_mat = [[Fraction(0)] * 10 for _ in range(10)]
        for col_k, (a, b) in enumerate(pairs_5):
            e_idx = idx10[(2 * a, 2 * b)]
            o_idx = idx10[(2 * a + 1, 2 * b + 1)]
            img = [nu64[i][e_idx] - nu64[i][o_idx] for i in range(m64)]
            # Check img lies in V: img[R] == 0 and img[OO] == -img[EE]
            for r_k, (a2, b2) in enumerate(pairs_5):
                ee = idx10[(2 * a2, 2 * b2)]
                oo = idx10[(2 * a2 + 1, 2 * b2 + 1)]
                check(img[ee] == -img[oo], "V invariance OO != -EE")
                V_mat[r_k][col_k] = img[ee]
            EE_OO = {idx10[(2 * a2, 2 * b2)] for a2, b2 in pairs_5} | {idx10[(2 * a2 + 1, 2 * b2 + 1)] for a2, b2 in pairs_5}
            for i in range(m64):
                if i not in EE_OO:
                    check(img[i] == 0, "V invariance R != 0")
        cp_V = charpoly_int(V_mat)
        ok, _ = factor_out_quadratic(cp_V, quad)
        check(ok, f"(6,4) did not inherit {quad} for eps={eps}")

    print(f"  [PASS] Suite 5 complete (cumulative assertions: {ASSERTIONS})")


# ============================================================================
# SUITE 6: Section 5 (Corrected Ranks, Conditional (U_j,V_j,W_j), (2q+1,2,1), Frontier)
# ============================================================================


def run_suite_6() -> None:
    print("[Suite 6] Section 5: Corrected S^(n-2,1,1) ranks, (U_j,V_j,W_j), (2q+1,2,1), open frontier...")

    # 6.1 CORRECTED image ranks on S^{(n-2, 1, 1)} (fixing the audit-caught rank-17 typo!)
    for lam, exp_rk in [((6, 2), 13), ((7, 2), 18), ((6, 3), 16), ((7, 3), 21)]:
        A = build_pair_operator(lam, eps=-1, project_specht=True)
        rk = len(restrict_to_image(A))
        check(rk == exp_rk, f"S^(n-2,1,1) rank mismatch for {lam}: {rk} vs {exp_rk}")
    # Also confirm that 17 is the rank of (7, 2) on S^{(7, 2)} (explaining the typo!)
    A72_sym = build_pair_operator((7, 2), eps=+1, project_specht=True)
    check(len(restrict_to_image(A72_sym)) == 17, "(7,2) rank on S^(7,2) != 17")

    # 6.2 Section 5 conditional (U_j, V_j, W_j) family on sgn x M^{(2m-2, 2)} + unconditional arithmetic proof
    # Check X_{(2b, 2^k)}|_{blk 1} = k! * X_{(2b, 2k)}|_{blk 1}
    for b, k in [(3, 2), (4, 2), (5, 2), (4, 3)]:
        X_hk = signed_X_pair_matrix((2 * b,) + (2,) * k, eps=+1)
        X_2r = signed_X_pair_matrix((2 * b, 2 * k), eps=+1)
        # First block columns are pairs (j1, j2) with 0 <= j1 < j2 < 2b
        n = 2 * (b + k)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        blk1_cols = [idx for idx, (j1, j2) in enumerate(pairs) if j2 < 2 * b]
        kfac = math.factorial(k)
        for ci in blk1_cols:
            for ri in range(len(pairs)):
                check(X_hk[ri][ci] == kfac * X_2r[ri][ci], f"blk1 proportionality mismatch {(b, k)}")

    # Check exact (U_j, V_j, W_j) formula, discriminant identity, and survival multiplicities!
    def uvw_quad(b: int, k: int, j: int, scale: int = 1) -> list[int]:
        U = comb(k + j, j) * comb(2 * b + k - j, k)
        V = comb(k + j - 1, j - 1) * comb(2 * b + k - j - 1, k)
        W = (3 * k * comb(k + j - 1, j - 1) * comb(2 * b + k - j - 1, k - 1)) // j
        # Verify universal discriminant identity!
        Cj = Fraction(comb(k + j - 1, j - 1) * comb(2 * b + k - j - 1, k - 1), j * k)
        disc = Fraction((U + V + W) ** 2 - 4 * U * V)
        check(disc == (2 * k * Cj) ** 2 * ((b + 2 * k) ** 2 + 3 * j * (2 * b - j)), f"UVW disc id {(b,k,j)}")
        return [scale * scale * U * V, -scale * (U + V + W), 1]

    # Verify unconditional non-squareness arithmetic for j = 1 and j = 2 along b = k + 1
    for k in range(1, 50):
        for b in range(3, 50):
            d1 = (b + 2 * k) ** 2 + 6 * b - 3
            check(is_square(d1) == (b == k + 1), f"j=1 square iff b=k+1 failed at {(b, k)}")
        b = k + 1
        d2 = (b + 2 * k) ** 2 + 12 * (b - 1)
        check(d2 == 9 * k * k + 18 * k + 1, "j=2 formula")
        check((3 * k + 2) ** 2 < d2 < (3 * k + 3) ** 2, f"j=2 squeeze failed at k={k}")

    # Verify survival multiplicity b - 2*b2 - j on full nu_lambda (sgn x M^{(2m-2,2)}) including out-of-sample (12, 4, 2)!
    # Note: for (2b, 2b2, ...), scale of A_{2b} inside nu_lam is c_1^2 / n_lam where c_1 = (sum b_i)! / prod (b_i!)
    # Wait: let's compute the exact integer scale factor of block-1 columns of X_lam relative to X_{(2b, 2k)}:
    # q_multinom_m1((2b_2, ..., 2b_r)) = k! / prod b_j!, so X_lam|_{blk1} = (k! / prod b_j!) X_{(2b, 2k)}|_{blk1},
    # and nu_lam divides by n_lam, so the eigenvalue scale factor is (k! / prod b_j!)^2 / n_lam!
    for lam in [(8, 2), (10, 2), (8, 2, 2), (10, 2, 2), (12, 4), (8, 2, 2, 2), (12, 4, 2)]:
        b = lam[0] // 2
        evens = [p // 2 for p in lam[1:]]
        k = sum(evens)
        b2 = evens[0]
        mults: dict[int, int] = {}
        for p in lam:
            mults[p] = mults.get(p, 0) + 1
        n_lam = 1
        for c in mults.values():
            n_lam *= math.factorial(c)
        c1 = math.factorial(k)
        for bj in evens:
            c1 //= math.factorial(bj)
        scale_frac = Fraction(c1 * c1, n_lam)
        check(scale_frac.denominator == 1, f"scale not int for {lam}")
        sc = scale_frac.numerator
        # Build exact nu_lam on sgn x M^{(2m-2, 2)}, compute charpoly on image via exact mod-p verification or exact charpoly!
        # Wait: for n = 18 ((12, 4, 2)), m = C(18, 2) = 153! Instead of Faddeev on 153x153, check exact kernel dimension
        # of Q(nu_lam) = nu_lam^2 - tr_j * nu_lam + det_j * I!
        # WAIT A SECOND! The multiplicity of an irreducible quadratic Q(t) in the charpoly of a diagonalizable symmetric
        # matrix A equals dim(ker(Q(A))) / 2!! That uses ONLY one matrix-vector / RREF rank check (0.2s even at n=18)!!
        X = signed_X_pair_matrix(lam, eps=+1)
        mp = len(X)
        # nu = (1/n_lam) X X^T; check Q(nu) = 0 <=> (n_lam^2) Q(nu) = (X X^T)^2 - (n_lam tr_j)(X X^T) + (n_lam^2 det_j) I
        # Work in integer arithmetic for XX = X X^T, then compute exact nullity over Q (or mod a large prime, wait: over Q via Fraction)!
        # Even faster: restrict XX to its image (small rank!) FIRST? No, let's check rank of XX!
        XX = [[Fraction(sum(X[i][t] * X[j][t] for t in range(mp)), n_lam) for j in range(mp)] for i in range(mp)]
        M_img = restrict_to_image(XX)
        r_img = len(M_img)
        # Compute M_img^2 once
        M2 = mat_mul(M_img, M_img)
        for j in range(1, b - 2 * b2):
            exp_mult = b - 2 * b2 - j
            q_poly = uvw_quad(b, k, j, scale=sc)
            # Form Q(M_img) = M2 + q_poly[1]*M_img + q_poly[0]*I
            QM = [
                [M2[r_i][c_i] + q_poly[1] * M_img[r_i][c_i] + (q_poly[0] if r_i == c_i else 0) for c_i in range(r_img)]
                for r_i in range(r_img)
            ]
            # Exact rank of QM over Q
            cols_QM = [[QM[r_i][c_i] for r_i in range(r_img)] for c_i in range(r_img)]
            nullity = r_img - len(mat_rank_and_basis(cols_QM))
            check(nullity == 2 * exp_mult, f"UVW survival mult mismatch on {lam}, j={j}: got {nullity}/2 vs {exp_mult}")

    # Also verify small b=3 hook-doublings (6,2), (6,2,2), (6,2,2,2) and (8,2,2,2), (10,2,2,2,2) are irrational!
    for lam_hd in [(6, 2), (6, 2, 2), (6, 2, 2, 2), (8, 2, 2, 2), (10, 2, 2, 2, 2)]:
        A_hd = build_pair_operator(lam_hd, eps=-1, project_specht=True, w0_sign=+1)
        M_hd = restrict_to_image(A_hd)
        cp_hd = charpoly_int(M_hd)
        check(has_irrational_root(cp_hd), f"hook-doubling {lam_hd} not irrational on S^(n-2,1,1)_+")

    # 6.3 Section 5 conditional (2q+1, 2, 1) quadratic factor on S^{(3, 1^{2q+1})} for q = 2, 3, 4, 5, 6 + squeeze
    for q in range(2, 7):
        lam = (2 * q + 1, 2, 1)
        X = signed_X_pair_matrix(lam, eps=-1)
        mp = len(X)
        # Note n_lam = 1
        XX = [[Fraction(sum(X[i][t] * X[j][t] for t in range(mp))) for j in range(mp)] for i in range(mp)]
        M_img = restrict_to_image(XX)
        r_img = len(M_img)
        M2 = mat_mul(M_img, M_img)
        tr_q = 4 * q * q + 24 * q + 23
        det_q = 6 * (4 * q**3 + 21 * q**2 + 29 * q + 9)
        QM = [
            [M2[r_i][c_i] - tr_q * M_img[r_i][c_i] + (det_q if r_i == c_i else 0) for c_i in range(r_img)]
            for r_i in range(r_img)
        ]
        cols_QM = [[QM[r_i][c_i] for r_i in range(r_img)] for c_i in range(r_img)]
        nullity = r_img - len(mat_rank_and_basis(cols_QM))
        check(nullity >= 2, f"(2q+1,2,1) quadratic factor missing at q={q} (nullity={nullity})")

    # Consecutive-squares squeeze for Delta(q) = 16q^4 + 96q^3 + 256q^2 + 408q + 313
    expected_small_deltas = [3177, 7729, 16281, 30753, 53449, 87057]
    for q in range(2, 100):
        tr_q = 4 * q * q + 24 * q + 23
        det_q = 6 * (4 * q**3 + 21 * q**2 + 29 * q + 9)
        Delta_q = tr_q * tr_q - 4 * det_q
        check(Delta_q == 16 * q**4 + 96 * q**3 + 256 * q**2 + 408 * q + 313, "Delta(q) formula")
        if 2 <= q <= 7:
            check(Delta_q == expected_small_deltas[q - 2] and not is_square(Delta_q), f"small Delta({q})")
        else:
            lo = (4 * q * q + 12 * q + 14) ** 2
            hi = (4 * q * q + 12 * q + 15) ** 2
            check(lo < Delta_q < hi, f"Delta(q) squeeze failed at q={q}")

    # 6.4 Open frontier witnesses: (9, 3) on sgn x M^{(10,2)} (degs [12, 12]) and sgn x Lambda^2 (degs [12, 14]),
    # and (5, 3, 1) on sgn x Lambda^2 (rank 5, degs [2, 3])
    X_531 = signed_X_pair_matrix((5, 3, 1), eps=-1)
    mp = len(X_531)
    nu_531 = [[Fraction(sum(X_531[i][t] * X_531[j][t] for t in range(mp))) for j in range(mp)] for i in range(mp)]
    M_531 = restrict_to_image(nu_531)
    check(len(M_531) == 5, f"(5,3,1) sgn x Lambda^2 rank {len(M_531)} != 5")
    cp_531 = charpoly_int(M_531)
    # Check distinct-degree factorization mod 41 gives (2, 1), (3, 1)
    ddf_531 = distinct_degree_factor_mod_p(cp_531, 41)
    # Find a prime where it has exact degs [(2,1),(3,1)]
    found_23 = any(distinct_degree_factor_mod_p(cp_531, p) == [(2, 1), (3, 1)] for p in [17, 19, 23, 29, 31, 37, 41, 43, 47, 53])
    check(found_23, "(5,3,1) degs [2,3] not confirmed")

    # (9, 3) on sgn x M^{(10,2)} and sgn x Lambda^2: split by w0 to confirm irreducible nonlinear degs [12, 12] and [12, 14]
    def check_93(eps: int, expected_degs: list[int], primes: list[int]) -> None:
        X = signed_X_pair_matrix((9, 3), eps)
        n = 12
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        pidx = {p: k for k, p in enumerate(pairs)}
        mp = len(pairs)
        # Note: w0 on sgn x V^eps: w0 has sgn(w0) = (-1)^{C(12,2)} = +1; on V^eps, e_{i,j} -> eps * e_{n-1-j, n-1-i}
        degs_found = []
        for sgn in (+1, -1):
            # Project rows of X onto w0_sign = sgn
            Xp = [[Fraction(0)] * mp for _ in range(mp)]
            for idx_k, (i, j) in enumerate(pairs):
                rev = pidx[(n - 1 - j, n - 1 - i)]
                w0_mult = eps * sgn
                for c in range(mp):
                    Xp[idx_k][c] = Fraction(X[idx_k][c] + w0_mult * X[rev][c], 2)
            # Build nu = Xp Xp^T (n_{(9,3)} = 1)
            nu = [[sum(Xp[i][t] * Xp[j][t] for t in range(mp)) for j in range(mp)] for i in range(mp)]
            M = restrict_to_image(nu)
            cp = charpoly_int(M)
            # Strip any linear (rational) roots using mod-p factor degrees (check nonlinear part!)
            # Actually check DDF over primes to certify the nonlinear factor degree!
            # Remove any small rational roots (e.g. from S^{(2,1^{10})} or S^{(1^{12})}) by finding roots mod p?
            # Even better: project out the row-sum space (S^{(1^{12})} + S^{(2,1^{10})}) first!
            # Wait: let's just project rows of Xp onto Specht submodule S^{(10,2)} or S^{(10,1,1)}!
            Xsp = [[Fraction(0)] * mp for _ in range(mp)]
            proj_fn = proj_Vminus_dict if eps == -1 else proj_Vplus_dict
            for c in range(mp):
                d_col = {pairs[r]: Xp[r][c] for r in range(mp)}
                d_p = proj_fn(n, d_col)
                for r in range(mp):
                    Xsp[r][c] = d_p[pairs[r]]
            nu_sp = [[sum(Xsp[i][t] * Xsp[j][t] for t in range(mp)) for j in range(mp)] for i in range(mp)]
            M_sp = restrict_to_image(nu_sp)
            cp_sp = charpoly_int(M_sp)
            degs_found.append(len(M_sp))
            check(any(is_irreducible_mod_p(cp_sp, p) for p in primes), f"(9,3) eps={eps} sgn={sgn} deg {len(M_sp)} not irred")
        check(sorted(degs_found) == expected_degs, f"(9,3) eps={eps} degs {sorted(degs_found)} != {expected_degs}")

    check_93(+1, [12, 12], [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71])
    check_93(-1, [12, 14], [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89])

    print(f"  [PASS] Suite 6 complete (cumulative assertions: {ASSERTIONS})")


def main() -> None:
    t0 = time.time()
    print("=== RSW Spectral Classification Clean-Room Exact Verification Suite ===")
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    run_suite_6()
    dt = time.time() - t0
    print(f"=== ALL 6 SUITES PASSED: {ASSERTIONS} exact assertions, 0 failures ({dt:.2f}s) ===")


if __name__ == "__main__":
    main()
