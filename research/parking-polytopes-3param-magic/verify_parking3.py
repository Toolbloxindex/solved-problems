"""Exact finite certificates and independent checks for PROOF.md. Python 3.9+."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, groupby, product
from math import comb, factorial as fac, prod


def check(condition, *details):
    if not condition:
        raise RuntimeError(" ".join(map(str, details)))


# Polynomials are lists in ascending order. Series have a fixed precision.
def trim(p):
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p


def add(p, q, scale=1):
    out = list(p) + [0] * max(0, len(q) - len(p))
    for j, v in enumerate(q):
        out[j] += scale * v
    return trim(out)


def mul(p, q, limit=None):
    length = len(p) + len(q) - 1 if limit is None else limit + 1
    out = [0] * length
    for i, v in enumerate(p[:length]):
        if v:
            for j, w in enumerate(q[:length-i]):
                if w:
                    out[i+j] += v * w
    return trim(out) if limit is None else out


def power(p, k):
    out = [1]
    for _ in range(k):
        out = mul(out, p)
    return out


def evaluate(p, x):
    result = 0
    for coefficient in reversed(p):
        result = result * x + coefficient
    return result


# Ordinary series products, independent of the Laurent certificate.
LIMIT = 25
U = [0, F(1)] + [F(i**(i-2), fac(i)) for i in range(2, LIMIT+1)]
T = [i*v for i, v in enumerate(U)]
TREE_SQUARE = [v * F(1, 4) for v in mul(T, T, LIMIT)]
ONE = [1] + [0] * LIMIT


@lru_cache(None)
def series(a, m):
    """Coefficients of (T squared over four) to power a times U to power m."""
    if a:
        return mul(TREE_SQUARE, series(a-1, m), LIMIT)
    if m:
        return mul(U, series(0, m-1), LIMIT)
    return ONE


@lru_cache(None)
def weight(h, p, d):
    """Integer numerator of c, by removing the last linear factor."""
    m = h + p + d
    if not m:
        return 1
    return ((m * weight(h-1, p, d) if h else 0)
            + (weight(h, p-1, d) if p else 0)
            + ((m+1) * weight(h, p, d-1) if d else 0))


def c(h, p, d):
    return F(weight(h, p, d), fac(h+p+d)**2)


LADDER = (0, 0, F(1), F(4, 3), F(31, 20), F(17, 10), F(9, 5), F(19, 10),
          F(39, 20), F(2), F(41, 20), F(21, 10), F(17, 8))


def forest_checks():
    cap = LADDER[12]
    check(U[2] == F(1, 2) and U[3] == U[2], "base ratios")
    check(F(U[11], U[10]) == F(11, 10)**8 > cap, "tree cutoff")
    for m in range(3, 14):
        lam, prev = LADDER[min(12, m)], LADDER[m-1]
        loss = sum(F(max(0, lam*U[j-1]-U[j]), prev**(j-1)) for j in range(2, 11))
        check(0 < lam <= cap and 2*lam <= m+1, "ladder range", m)
        check(loss == 1 if m == 3 else loss < 1, "ladder loss", m, loss)
    for m in range(1, LIMIT):
        for n in range(m+1, LIMIT+1):
            g = series(0, m)
            ratio = F(series(0, m+1)[n], g[n])
            check(ratio <= F(2*(m+1)*(n-m), m*(2*n-m-1)), "forest", m, n)
            if m >= 2:
                check(g[n] >= LADDER[min(12, m)]*g[n-1], "growth", m, n)
            check(ratio <= ratio_bound(m), "chord", m, n)
    print("OK  Ten bootstrap steps, constant continuation and forest checks")


def ratio_bound(m):
    if m <= 2:
        return F(m+1, m)
    return F(m+1, 2*m) * (1 + F(1, LADDER[min(m, 12)]))


def harmonic(n):
    return sum(F(1, j) for j in range(1, n+1))


# Each key (s,p,j) represents the sum over 0 <= a <= j of
# Q^a V_(s-a,p) weighted by the reciprocal of a factorial.
RESIDUAL = {
    (0, 2): 8, (1, 2): 9, (2, 2): 11, (3, 2): 12, (0, 3): 9,
    (2, 1): 10, (3, 1): 11, (4, 1): 13, (5, 1): 14, (6, 1): 16, (7, 1): 18,
    (4, 0): 12, (5, 0): 13, (6, 0): 15, (7, 0): 17,
    (8, 0): 19, (9, 0): 21, (10, 0): 23, (11, 0): 25,
}
BLOCKS = {
    (3, 0, 3): 6, (4, 0, 4): 7, (4, 0, 3): 10, (4, 0, 2): 11,
    (4, 0, 1): 11, (4, 0, 0): 12,
    (1, 1, 1): 7, (2, 1, 2): 7, (2, 1, 1): 9, (2, 1, 0): 10,
}
PREFIX = {
    (0, 2, 0): [F(1, 4), 0],
    (1, 0, 1): [1, -1, F(1, 36), F(-13, 288)],
    (2, 0, 2): [F(1, 2), F(-1, 18)],
}


def direct_checks():
    def bound(m, d):
        return ratio_bound(m) * F(1 + F(harmonic(m+1), m+1), d+1)

    check(bound(2, 2) == F(29, 36) < 1, "alternating tail")
    check(bound(12, 0) == F(29153365, 29405376) < 1, "large first ratio")
    check(bound(13, 1) < 1, "large second ratio")
    exceptional = {(h, 0) for h in range(4)} | {(0, 1), (1, 1)}
    pairs = {(m-p, p) for m in range(1, 12) for p in range(m+1)}
    passed = set()
    for h, p in pairs:
        m = h+p
        if ratio_bound(m)*c(h, p, 1) < c(h, p, 0):
            check(ratio_bound(m+1)*c(h, p, 2) < c(h, p, 1), "second ratio", h, p)
            passed.add((h, p))
    check(len(pairs) == 77 and len(passed) == 53, "direct partition")
    check(len(RESIDUAL) == 19 and pairs-passed == set(RESIDUAL) | (exceptional-{(0, 0)}),
          "residual partition", pairs-passed)
    print("OK  Universal ratios, 53 direct pairs and exact residual partition")


@lru_cache(None)
def tree_polynomial(r):
    check(r >= 1, "tree exponent", r)
    out = [r]
    for j in range(1, r):
        out = mul(out, [1, -j])
    return out


def certificate_polynomial(s, p, j):
    out = [0]
    for a in range(j+1):
        h = s-a
        for d in range(4):
            m = h+p+d
            scale = F((-1)**d, fac(a)*4**a) * c(h, p, d)
            for ell in range(m+1):
                out = add(out, tree_polynomial(2*a+m+ell),
                          scale * F(comb(m, ell), (-2)**ell))
    return out


def block(s, p, j, k, depth=None):
    n = k+s+p
    check(n <= LIMIT, "precision", n)
    last = k if depth is None else depth
    return sum(F((-1)**d, fac(a)) * c(s-a, p, d) * series(a, s-a+p+d)[n]
               for a in range(j+1) for d in range(last+1))


def check_certificate(key, threshold):
    s, p, j = key
    polynomial = certificate_polynomial(*key)
    reduced = list(polynomial)
    while reduced and reduced[0] == 0:
        reduced.pop(0)
    check(reduced and reduced[0] > 0, "leading sign", key)

    def margin(n):
        return reduced[0] + sum(F(v, n**i) for i, v in enumerate(reduced) if v < 0)

    check(s+p <= threshold <= LIMIT and margin(threshold) > 0, "threshold", key)
    if threshold > s+p:
        check(margin(threshold-1) <= 0, "nonminimal threshold", key)
    expected = PREFIX.get(key, [])
    check(len(expected) <= threshold-s-p, "prefix length", key)
    for n in range(s+p, LIMIT+1):
        k = n-s-p
        truncated = block(s, p, j, k, 3)
        check(truncated == T[n]*evaluate(polynomial, F(1, n)), "normalization", key, n)
        exact = block(s, p, j, k)
        check(exact >= truncated, "alternating remainder", key, n)
        if k < len(expected):
            check(exact == expected[k], "exception", key, k, exact)
        else:
            check(exact > 0, "initial sign", key, k, exact)


def laurent_checks():
    for (s, p), threshold in RESIDUAL.items():
        check_certificate((s, p, 0), threshold)
    required = {(3, 0, 3), (1, 1, 1)}
    for s, p in ((4, 0), (2, 1)):
        required.update((s, p, j) for j in range(s+1))
        for r in range(s, LIMIT+1):
            weights = [F(1, comb(r-s+j, j)) for j in range(s+1)] + [0]
            for a in range(s+1):
                recovered = sum(weights[j]-weights[j+1] for j in range(a, s+1))
                check(weights[a] >= weights[a+1] and
                      F(recovered, fac(a)*fac(r-s)) == F(1, fac(r-s+a)), "Abel", r, s, a)
    check(set(BLOCKS) == required, "ten blocks")
    for key, threshold in BLOCKS.items():
        check_certificate(key, threshold)
    check_certificate((1, 0, 1), 10)
    check_certificate((2, 0, 2), 7)
    print("OK  D=3 certificates for 19 pairs, 10 blocks and 2 boundary series")
    print("OK  All thresholds through N=25, direct convolutions and Abel weights")


def prefactor():
    gamma = [1]
    b = [sum(F(j**k, 2*fac(k)) for k in range(j-2)) for j in range(LIMIT+1)]
    for i in range(1, LIMIT+1):
        gamma.append(F(sum(b[j]*gamma[i-j] for j in range(3, i+1)), i))
    check(gamma[:7] == [1, 0, 0, F(1, 6), F(5, 8), F(37, 20), F(367, 72)], "gamma")
    check(all(2*gamma[i] > 3*gamma[i-1] for i in range(4, LIMIT+1)), "growth of gamma")
    check(gamma[3]+PREFIX[1, 0, 1][3] == F(35, 288), "first boundary coefficient")
    check([gamma[i]-gamma[i-1]-F(13, 288)*gamma[i-3] for i in (4, 5, 6)]
          == [F(11, 24), F(49, 40), F(27991, 8640)], "boundary margins")
    check(F(1, 2)-F(13, 288)*F(4, 9) == F(311, 648) > 0, "last margin")
    return gamma


def lower_polynomial(coefficients):
    # k = m + top. Clear the common positive power and factorial.
    top = len(coefficients)-1
    base = [top-1, 1]
    result = [-v for v in power(base, top)]
    falling = [1]
    for q in range(1, top+1):
        falling = mul(falling, [top+1-q, 1])
        result = add(result, mul(falling, power(base, top-q)), (q-1)*coefficients[q])
    return result


def zero_r_checks(gamma):
    g = [1, 0, F(1, 2)]
    for q in range(3, 7):
        g.append(F((q-1)*g[-1] + g[-2] - F(g[-3], 2), q))
    check(g[3:] == [F(1, 6), F(1, 4), F(11, 60), F(13, 72)], "G coefficients")
    for q in (5, 6):
        check(F(g[q-1], 2) <= g[q] <= g[q-1], "G induction", q)
    gt = mul(g, [1, -1, F(1, 2)])[:6]
    check(gt == [1, -1, 1, F(-1, 3), F(1, 3), F(1, 60)], "modified G")
    check(lower_polynomial(gt) ==
          [104, F(2834, 15), F(391, 3), F(128, 3), F(20, 3), F(2, 5)], "F00")
    check(-F(27, 24) + gt[2]*T[3] + gt[3]*2 + gt[4] == F(1, 24), "F00 at four")
    check(lower_polynomial(g[:5]) == mul(mul([1, 1], [2, 1]), mul([3, 1], [F(30, 12), F(7, 12)])),
          "C lower bound")
    tail = sum(F(1, a*fac(a+1)) for a in range(1, 6)) + F(8, 7*6*fac(7))
    check(tail < F(3, 5) and 1-F(9, 10)**7 > F(1, 2) > F(3, 4)*F(3, 5), "K tail")
    k1 = list(U)
    for i in range(1, LIMIT+1):
        k1[i] -= sum(F(fac(a-1), fac(a+1)**2)*series(0, a+1)[i] for a in range(1, i))
        check(k1[i] > 0 and (i < 4 or k1[i] > k1[i-1]), "K sign", i)
        check(series(0, 2)[i] == (1+F(5, i)-F(6, i*i))*U[i], "two trees", i)
    # Check the two Vandermonde specializations against the original alternating sum.
    exp_minus_u = [sum(F((-1)**m, fac(m))*series(0, m)[i] for m in range(i+1))
                   for i in range(LIMIT+1)]
    common = mul(gamma, exp_minus_u, LIMIT)
    check(common[:4] == [1, -1, 0, 0] and min(common[4:]) > 0, "C")
    for p, kseries in enumerate((add([1], U, -1), k1)):
        original = [0]*p + [block(0, p, 0, i-p) for i in range(p, LIMIT+1)]
        final = mul(common, kseries, LIMIT)
        check(final == mul(gamma, original, LIMIT) and min(final[4:]) > 0, "Vandermonde", p)
    print("OK  Prefactor, boundary margins, both Vandermonde cases and polynomial bounds")


def magic(n, a, b, c_last):
    """Expand the coefficient formula directly, grouping the two linear series."""
    alpha = n*b + a-1 - F(b, 2)
    root = [1]
    expo = [1]
    for k in range(1, n+1):
        root.append(root[-1]*F((2*k-3)*b, 2*k))
        expo.append(F(expo[-1]*alpha, k))
    linear = mul(root, expo, n)
    result = [0]*(n+1)
    factor = [1]
    for r in range(n+1):
        if r:
            factor = [F(x, r*r) for x in mul(factor, [r, c_last-b-r])]
        for m in range(n-r+1):
            if 2*m > n-r:
                break
            degree = n-r-m
            left = n-r-2*m
            scale = sum(comb(r, j)*F(-b, 2)**j*linear[left-j]
                        for j in range(min(r, left)+1))
            scale *= F(fac(n), fac(m)) * F(b, 4)**m
            for i, v in enumerate(mul(factor, power([1, -1], m))):
                result[degree+i] += scale*v
    return result


def ehrhart(mu):
    n = len(mu)-1
    return [sum(comb(n-i, k-i)*mu[i] for i in range(k+1)) for k in range(n+1)]


def hstar(e):
    n = len(e)-1
    values = [F(evaluate(e, i)) for i in range(n+1)]
    check(all(v.denominator == 1 for v in values), "integrality", e)
    return trim([sum((-1)**j*comb(n+1, j)*values[i-j] for j in range(i+1))
                 for i in range(n+1)])


def remainder(f, g):
    check(g != [0], "zero divisor")
    r = list(f)
    while r != [0] and len(r) >= len(g):
        shift = len(r)-len(g)
        r = add(r, [0]*shift + g, -F(r[-1], g[-1]))
    return r


def negative_roots(h):
    # For the Sturm chain of h and its derivative, demand degree-many
    # distinct roots between negative infinity and zero in these test cases.
    if len(h) == 1:
        return h[0] > 0
    chain = [h, [i*h[i] for i in range(1, len(h))]]
    while len(chain[-1]) > 1:
        r = remainder(chain[-2], chain[-1])
        if r == [0]:
            return False
        chain.append([-v for v in r])

    def changes(values):
        signs = [v > 0 for v in values if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    left = changes((-1)**(len(p)-1)*p[-1] for p in chain)
    right = changes(p[0] for p in chain)
    return h[0] > 0 and left-right == len(h)-1


def cubic_checks():
    # Key (i,j,k) is the power of (a-1,b-1,c). Rows are coefficients of 6 M.
    raw = [
        {(0, 0, 0): 6},
        {(1, 0, 0): 18, (0, 1, 0): 16, (0, 0, 1): 11, (0, 0, 0): -2},
        {(2, 0, 0): 18, (1, 1, 0): 36, (1, 0, 1): 27, (0, 2, 0): 15,
         (0, 1, 1): 24, (0, 1, 0): -2, (0, 0, 2): 6, (0, 0, 1): 2, (0, 0, 0): 1},
        {(3, 0, 0): 6, (2, 1, 0): 18, (2, 0, 1): 18, (1, 2, 0): 18,
         (1, 1, 1): 36, (1, 0, 2): 9, (1, 0, 1): 9, (0, 3, 0): 5,
         (0, 2, 1): 12, (0, 1, 2): 6, (0, 1, 0): 1, (0, 0, 3): 1, (0, 0, 1): -1},
    ]
    for shift in ((0, 0, 1), (1, 0, 0)):
        rows = []
        for i, row in enumerate(raw):
            shifted = {}
            check(all(sum(key) <= i for key in row), "degree", i)
            for key in product(range(i+1), repeat=3):
                if sum(key) > i:
                    continue
                value = sum(v*prod(comb(e, k)*s**(e-k) for e, k, s in zip(exp, key, shift))
                            for exp, v in row.items() if all(e >= k for e, k in zip(exp, key)))
                zero = i == 3 and sum(key) == 0 and shift[2] == 1
                check(value == 0 if zero else value > 0, "shifted cubic", shift, i, key)
                shifted[key] = value
            rows.append(shifted)
        for x, z, w in product(range(4), repeat=3):
            values = [sum(v*x**i*z**j*w**k for (i, j, k), v in row.items()) for row in rows]
            actual = magic(3, 1+shift[0]+x, 1+z, shift[2]+w)
            check(values == [6*v for v in actual], "cubic identity", shift, x, z, w)
    check([6*v for v in magic(3, 1, 1, 0)] == [6, -2, 1, 0], "excluded boundary")
    check([6*v for v in magic(3, 1, 2, 0)] == [6, 14, 14, 6], "positive boundary")
    print("OK  Both cubic identities on full grids, shifted supports and boundary examples")


def direct_count(prefix):
    n = len(prefix)
    limits = [sum(prefix[n-k:]) for k in range(1, n+1)]
    count = 0
    for point in combinations_with_replacement(range(1, prefix[-1]+1), n):
        if all(sum(point[n-k:]) <= limits[k-1] for k in range(1, n+1)):
            stabilizer = prod(fac(sum(1 for _ in run)) for _, run in groupby(point))
            orbit, rem = divmod(fac(n), stabilizer)
            check(rem == 0, "orbit size", point)
            count += orbit
    return count


@lru_cache(12000)
def slices(prefix):
    if len(prefix) == 1:
        return prefix[0]
    count = prefix[0]*slices(prefix[1:])
    for j in range(1, len(prefix)):
        for v in range(prefix[j-1], prefix[j]):
            count += slices(prefix[:j-1] + (v,) + prefix[j+1:])
    return count


def sample_checks():
    brute = {
        (3, 1, 1, 1), (3, 1, 1, 2), (3, 1, 2, 1), (3, 2, 1, 3), (3, 3, 2, 2),
        (3, 2, 3, 1), (3, 1, 1, 0), (3, 1, 2, 0), (3, 2, 1, 0),
        (4, 1, 1, 1), (4, 1, 1, 2), (4, 1, 2, 1), (4, 2, 1, 1), (4, 2, 2, 1),
        (4, 1, 2, 0), (4, 1, 1, 0), (5, 1, 1, 0), (5, 1, 2, 1),
    }
    tests = set(brute)
    for n in range(3, 10):
        for a, b, last in ((1, 1, 1), (1, 1, 5), (1, 5, 1), (1, 1, 50),
                           (1, 50, 1), (3, 2, 7), (7, 4, 2)):
            tests.add((n, a, b, last))
        if n >= 4:
            tests.update(((n, 1, 1, 0), (n, 1, 7, 0), (n, 5, 3, 0)))
    tests.update(((14, 1, 2, 1), (15, 1, 2, 1), (16, 1, 1, 0), (20, 1, 7, 1)))
    counts = 0
    for key in sorted(tests):
        n, a, b, last = key
        mu = magic(*key)
        e = ehrhart(mu)
        h = hstar(e)
        if key in brute:
            for t in range(n+1):
                prefix = tuple(1+t*(a-1+i*b) for i in range(n-1))
                prefix += (prefix[-1]+t*last,)
                check(evaluate(e, t) == slices(prefix) == direct_count(prefix), "count", key, t)
                counts += 1
        if key == (3, 1, 1, 0):
            check(mu[1] == F(-1, 3), "known failure")
        elif key == (3, 1, 1, 1):
            check(mu == [1, F(3, 2), F(3, 2), 0], "top zero")
        else:
            check(min(mu) > 0, "strict magic", key)
        check(min(e) > 0 and h[0] == 1 and min(h) >= 0, "Ehrhart or numerator", key)
        check(negative_roots(h), "Sturm test", key)
    print(f"OK  {counts} counts on {len(brute)} polytopes by inequalities, slices and formula")
    print(f"OK  Sign and exact Sturm tests on {len(tests)} distinct polytopes through n=20")


def factor_checks(gamma):
    for n in range(3, 11):
        rows = []
        for i in range(n+1):
            r = n-i
            row = []
            for p in range(i+1):
                coeff = sum(gamma[i-p-k]*block(r, p, r, k) for k in range(i-p+1))
                row.append(fac(n)*coeff)
            check(n == 3 or min(row) > 0, "theta sign", n, i)
            rows.append(row)
        for last in range(n+1):
            check([evaluate(row, last) for row in rows] == magic(n, 1, 1, last),
                  "reverse Lagrange", n, last)
        if n == 3:
            continue
        b, last = F(7, 3), F(1, 2)
        scaled = ehrhart(magic(n, 1, 1, F(last, b)))
        check(ehrhart(magic(n, 1, b, last)) == [v*b**i for i, v in enumerate(scaled)],
              "scaling", n)
        # Exact derivative at a=1 from degree-n forward differences.
        table = [magic(n, 1+j, b, last) for j in range(n+1)]
        derivative = [0]
        for j in range(1, n+1):
            table = [add(v, u, -1) for u, v in zip(table, table[1:])]
            derivative = add(derivative, table[0], F((-1)**(j-1), j))
        check(derivative == [0] + [n*v for v in magic(n-1, 1+b, b, last)], "derivative", n)
    print("OK  Factorization on full theta grids through n=10, scaling and derivative samples")


def support_checks():
    # Interpolate L at unit scale using slices alone. A monomial in
    # (a-1, b, c) of degree d contributes to the ordinary coefficient d.
    basis = [[1]]
    for k in range(1, 8):
        basis.append([F(v, k) for v in mul(basis[-1], [1-k, 1])])
    total = 0
    for n in range(4, 8):
        indices = [key for key in product(range(n+1), repeat=3) if sum(key) <= n]
        ordinary = dict.fromkeys(indices, 0)
        counts = {}
        for x, b, last in indices:
            prefix = tuple(1+x+i*b for i in range(n-1))
            counts[x, b, last] = slices(prefix + (prefix[-1]+last,))
        for j, k, p in indices:
            difference = sum((-1)**(j+k+p-x-b-last)*comb(j, x)*comb(k, b)*comb(p, last)
                             * counts[x, b, last]
                             for x in range(j+1) for b in range(k+1) for last in range(p+1))
            for x, u in enumerate(basis[j]):
                for b, v in enumerate(basis[k]):
                    for last, w in enumerate(basis[p]):
                        ordinary[x, b, last] += difference*u*v*w
        rows = [0]*(n+1)
        for i in range(n+1):
            for j, k, p in indices:
                if j+k+p > i:
                    continue
                # Shift b to 1+z after the magic transformation.
                value = sum(ordinary[j, ell, p]*comb(ell, k)
                            * (-1)**(i-j-ell-p)*comb(n-j-ell-p, n-i)
                            for ell in range(k, i-j-p+1))
                check(value > 0, "monomial support", n, i, j, k, p)
                rows[i] += value * 2**k * 4**p
                total += 1
        check(rows == magic(n, 2, 3, 4), "slice interpolation", n)
    print(f"OK  {total} positive monomials from independent slice interpolation for n=4 to 7")


def unrestricted_second(entry):
    # Independent use of the unrestricted formula. Only supports of size
    # one or two can contribute to the first two ordinary coefficients.
    vector = [1]*14
    vector[5] = vector[9] = entry
    n = len(vector)
    w = [0, vector[0]-1]
    for k in range(2, n+1):
        w.append(sum((-1)**j*comb(k-2, j)*vector[k-1-j] for j in range(k-1)))
    e1 = sum(comb(n, k)*w[k]*harmonic(k) for k in range(1, n+1))
    e2 = sum(comb(n, k)*w[k]**2*F(harmonic(i-1), i)
             for k in range(1, n+1) for i in range(2, k+1))
    for k in range(1, n+1):
        for ell in range(1, n+1):
            for overlap in range(max(0, k+ell-n), min(k, ell)+1):
                if k == ell == overlap:
                    continue
                count = comb(n, k)*comb(k, overlap)*comb(n-k, ell-overlap)
                union = k+ell-overlap
                e2 += F(count*w[k]*w[ell], 2)*sum(
                    F(1, i*j) for i in range(1, k+1) for j in range(1, ell+1) if i+j <= union)
    return e2, e2-(n-1)*e1+comb(n, 2)


def main():
    forest_checks()
    direct_checks()
    laurent_checks()
    gamma = prefactor()
    zero_r_checks(gamma)
    cubic_checks()
    factor_checks(gamma)
    support_checks()
    sample_checks()
    check(unrestricted_second(287)[1] == F(-8337823, 11025), "unrestricted magic")
    check(unrestricted_second(318)[0] == F(-777669659, 3880800), "unrestricted Ehrhart")
    print("OK  Both dimension 14 counterexamples reproduced outside the family")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
