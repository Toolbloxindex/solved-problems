#!/usr/bin/env python3
"""Exact certificate and finite-instance tests for the accompanying report."""
import resource

resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, lcm, prod

CHECKS = 0


def require(condition, detail):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise ArithmeticError(detail)


ALPHA = F(2697, 2000)
OMEGA = ALPHA / 2
LAMBDA = ALPHA / (2 - ALPHA)
ZERO, HALF, ONE = F(0), F(1, 2), F(1)
# Columns are 20 y, 10000 g, and the three coordinates of 10000 h.
TABLE = (
    (0, 2500, 0, 0, 0),
    (5, 1628, 7584, -274, -1296),
    (6, 1557, 8426, 809, 535),
    (7, 1324, 8261, 1243, 967),
    (8, 1325, 8105, 802, -989),
    (9, 362, 8249, -1248, -1083),
    (10, 0, 7398, -3578, -22),
    (11, 903, 7740, -514, -2088),
    (12, 2325, 7626, 1557, 1481),
    (13, 4102, 6171, 1270, 2243),
    (14, 6078, 4183, 1222, 452),
    (15, 8252, 1937, 895, -318),
    (16, 10000, -41, -4, 1340),
    (17, 10000, 1800, 3060, 3630),
    (18, 10000, 1932, 3802, 1648),
    (19, 10000, 1096, 2372, 1883),
    (20, 10000, 0, 0, 0),
)
POS = tuple(F(row[0], 20) for row in TABLE)
NEG = (ZERO, F(1, 25), HALF, F(3, 5), ONE)
KNOTS = (NEG, POS)
PAIRS = ((0, 1), (0, 2), (1, 2))
CYCLIC = ((0, 1, 2), (1, 2, 0), (2, 0, 1))


@lru_cache(maxsize=8192)
def parameters(positive, y):
    """Return g, gamma, h. For negatives g is unused."""
    if not positive:
        return ZERO, min(10*y, F(2, 5), 1-y), (ZERO, ZERO, ZERO)
    for i, (a, b) in enumerate(zip(POS, POS[1:])):
        if a <= y <= b:
            r = (y-a)/(b-a)
            g, *h = ((s + r*(t-s))/10000 for s, t in
                     zip(TABLE[i][1:], TABLE[i+1][1:]))
            return g, 1-g, tuple(h)
    raise ArithmeticError("outside table")


def mean(positive, y):
    if positive:
        g = parameters(1, y)[0]
        return y + g*(int(y > HALF)-y)
    return min(3*HALF*y, y*(2-y))


def budget(positive, y):
    return LAMBDA*(2*(1-y)**2 if positive else y*(3-2*y))/(2-y)


def joint(p, x, q, y, t):
    g, a, _ = parameters(p, x)
    r, b, _ = parameters(q, y)
    if p and q:
        # Split the common threshold at g and r.
        return (min(g, r)*int(x > HALF)*int(y > HALF)
                + max(g-r, 0)*int(x > HALF)*y
                + max(r-g, 0)*int(y > HALF)*x
                + (1-max(g, r))*t)
    return mean(p, x)*mean(q, y) + a*b*(t-x*y)


def direct(signs, y, t):
    """D(T) - V(T) evaluated independently of the polynomial machinery."""
    value = ZERO
    for i, j, k in CYCLIC:
        p, q, r = signs[i], signs[j], signs[k]
        m = mean(q, y[j]) + mean(r, y[k])
        u = joint(q, y[j], r, y[k], t)
        h = parameters(q, y[j])[2]
        w = parameters(r, y[k])[2]
        value += (m-u)*budget(p, y[i]) - (m-2*u if p else u)
        value -= 2*sum(a*b for a, b in zip(h, w))*(t-y[j]*y[k])
    return value


# A full dimensional convex polytope is a dictionary from its extreme
# points to bit masks of incident supporting planes. Bits 0 to 3 belong
# to the original tetrahedron. Every actual split introduces one new bit.
def edges(poly):
    for a, b in combinations(poly, 2):
        if (poly[a] & poly[b]).bit_count() >= 2:
            yield a, b


def split(poly, values):
    """Cut by an affine form given through its exact vertex values."""
    if min(values.values()) >= 0 or max(values.values()) <= 0:
        yield poly
        return
    bit = 1 << max(mask.bit_length() for mask in poly.values())
    left, right = {}, {}
    for a, mask in poly.items():
        if values[a] <= 0:
            left[a] = mask | (bit if values[a] == 0 else 0)
        if values[a] >= 0:
            right[a] = mask | (bit if values[a] == 0 else 0)
    for a, b in edges(poly):
        u, v = values[a], values[b]
        if u*v < 0:
            x = tuple((u*t-v*s)/(u-v) for s, t in zip(a, b))
            left[x] = right[x] = (poly[a] & poly[b]) | bit
    yield left
    yield right


def cells(poly, signs, i=0):
    """First cut into affine pieces, then compare positive thresholds."""
    if i < 3:
        low, high = min(a[i] for a in poly), max(a[i] for a in poly)
        for t in KNOTS[signs[i]][1:-1]:
            if low < t < high:
                first, poly = split(poly, {a: a[i]-t for a in poly})
                yield from cells(first, signs, i+1)
        yield from cells(poly, signs, i+1)
    elif i < 6:
        j, k = PAIRS[i-3]
        if signs[j] and signs[k]:
            values = {a: parameters(1, a[j])[0]-parameters(1, a[k])[0]
                      for a in poly}
            for piece in split(poly, values):
                yield from cells(piece, signs, i+1)
        else:
            yield from cells(poly, signs, i+1)
    else:
        yield poly


def triangulate(poly):
    # Cone from a vertex over each nonincident facet, and similarly
    # inside that facet. Planes touching only a vertex or edge add nothing.
    a = max(poly, key=lambda x: poly[x].bit_count())
    for i in range(max(mask.bit_length() for mask in poly.values())):
        bit = 1 << i
        if poly[a] & bit:
            continue
        face = {x: mask for x, mask in poly.items() if mask & bit}
        if len(face) >= 3:
            b = next(iter(face))
            for c, d in edges(face):
                if c != b and d != b:
                    yield (a, b, c, d)


def determinant(vertices):
    a, b, c, d = vertices
    (r, s, t), (u, v, w), (x, y, z) = (
        tuple(h-l for l, h in zip(a, point)) for point in (b, c, d))
    return abs(r*(v*z-w*y) + s*(w*x-u*z) + t*(u*y-v*x))


# Dense homogeneous integer polynomials in four barycentric variables.
# Exponents in each list are ordered lexicographically in descending order.
def exponents(n, d):
    if n == 1:
        yield (d,)
    else:
        for i in range(d, -1, -1):
            for tail in exponents(n-1, d-i):
                yield (i,) + tail


POWERS = {d: tuple(exponents(4, d)) for d in range(1, 9)}
DEGREE = {len(a): d for d, a in POWERS.items()}


@lru_cache(maxsize=None)
def mul_table(m, n):
    indices = {t: i for i, t in enumerate(POWERS[m+n])}
    return tuple(tuple(indices[tuple(a+b for a, b in zip(u, v))]
                       for v in POWERS[n]) for u in POWERS[m])


def mul(a, b):
    if len(a) > len(b):
        a, b = b, a
    m, n = DEGREE[len(a)], DEGREE[len(b)]
    c = [0]*len(POWERS[m+n])
    for u, row in zip(a, mul_table(m, n)):
        if u:
            for v, k in zip(b, row):
                c[k] += u*v
    return c


def add(a, b, scale=1):
    if len(a) != len(b):
        raise ArithmeticError("nonhomogeneous sum")
    return [u+scale*v for u, v in zip(a, b)]


def times(a, scale):
    return [u*scale for u in a]


def prepare(signs, vertices):
    """Clear denominators by scaling each barycentric variable separately."""
    rows = []
    for v in vertices:
        row = [ONE]
        for p, y in zip(signs, v):
            g, gamma, h = parameters(p, y)
            row.extend((y, g, gamma, *h))
        den = 2*lcm(*(x.denominator for x in row))
        rows.append([x.numerator*(den//x.denominator) for x in row])
    cols = list(zip(*rows))
    W = cols[0]
    W2 = mul(W, W)
    data = []
    for i, p in enumerate(signs):
        Y, G, C, *H = cols[1+6*i:7+6*i]
        L = add(times(W, 2), Y, -1)
        bWL = times(mul(W, L), LAMBDA.denominator)
        if p:
            high = max(v[i] for v in vertices) > HALF
            M = mul(Y, C)
            if high:
                M = add(M, mul(G, W))
            X = add(W, Y, -1)
            A = times(mul(X, X), 2*LAMBDA.numerator)
        else:
            high = False
            if max(v[i] for v in vertices) <= HALF:
                M = times(mul(Y, W), 3)
                # The extra factor two in den clears the half in 3y/2.
                require(all(s % 2 == 0 for s in M), "half integral mean")
                M = [s//2 for s in M]
            else:
                M = mul(Y, L)
            A = times(mul(Y, add(times(W, 3), Y, -2)), LAMBDA.numerator)
        data.append((Y, G, C, H, L, bWL, M, A, high))
    return W, W2, data


def coefficients(signs, prepared, upper):
    W, W2, data = prepared
    T = data[0][0] if upper else [max(0, y+z-w) for y, z, w in
                                  zip(data[1][0], data[2][0], W)]
    WT = mul(W, T)
    result = [0]*len(POWERS[8])
    for i, j, k in CYCLIC:
        p = signs[i]
        _, _, _, _, _, bWL, _, A, _ = data[i]
        Y, G, C, H, L, _, M, _, high = data[j]
        Z, R, D, K, S, _, N, _, other = data[k]
        cov = add(WT, mul(Y, Z), -1)
        if signs[j] and signs[k]:
            # Order the two cutoffs. The longer override determines
            # the fixed decision in the middle interval.
            if any(u > v for u, v in zip(G, R)):
                G, R, Y, Z, high, other = R, G, Z, Y, other, high
            require(all(u <= v for u, v in zip(G, R)), "uncut threshold")
            J = mul(add(W, R, -1), T)
            if other:
                J = add(J, mul(add(R, G, -1), Y))
                if high:
                    J = add(J, mul(G, W))
            J = mul(W2, J)
        else:
            J = add(mul(M, N), mul(mul(C, D), cov))
        term = mul(add(A, bWL, -p), mul(W2, add(M, N)))
        term = add(term, mul(add(times(bWL, 3*p-1), A, -1), J))
        if signs[j] and signs[k]:
            dot = [0]*len(POWERS[2])
            for h, w in zip(H, K):
                dot = add(dot, mul(h, w))
            term = add(term, mul(bWL, mul(dot, cov)), -2)
        result = add(result, mul(term, mul(L, S)))
    return result


LEAVES = [0]*2
DEPTH = 0


def certify(signs, vertices, endpoints=(0, 1), depth=0):
    global DEPTH
    prepared = prepare(signs, vertices)
    retry = []
    for upper in endpoints:
        c = coefficients(signs, prepared, upper)
        # Set the four formal variables to one. Reconstruct the rational
        # point from the vertices, then compare with the probability formula.
        weights = prepared[0]
        w = sum(weights)
        y = tuple(sum(r*v[i] for r, v in zip(weights, vertices))/w
                  for i in range(3))
        t = y[0] if upper else max(ZERO, y[1]+y[2]-1)
        scale = LAMBDA.denominator * w**8 * prod(2-u for u in y)
        require(sum(c) == scale*direct(signs, y, t), "polynomial identity")
        if min(c) < 0:
            for v in vertices:
                t = v[0] if upper else max(0, v[1]+v[2]-1)
                require(direct(signs, v, t) >= 0, ("vertex", signs, v, t))
            retry.append(upper)
        else:
            require(len(c) == 165 and all(x >= 0 for x in c), "coefficient")
            LEAVES[upper] += 1
            DEPTH = max(DEPTH, depth)
    if retry:
        require(depth < 36, ("unresolved", signs, vertices, retry))
        i, j = max(combinations(range(4), 2),
                   key=lambda ij: sum((a-b)**2 for a, b in
                                      zip(vertices[ij[0]], vertices[ij[1]])))
        mid = tuple((a+b)/2 for a, b in zip(vertices[i], vertices[j]))
        for k in (i, j):
            sub = vertices[:k] + (mid,) + vertices[k+1:]
            certify(signs, sub, retry, depth+1)


def verify_domain():
    o = (ZERO, ZERO, ZERO)
    a = (ZERO, ZERO, ONE)
    b = (ZERO, HALF, HALF)
    c = (HALF, HALF, HALF)
    d = (ONE, ONE, ONE)
    count = 0
    for signs in product((0, 1), repeat=3):
        start = count
        for root in ((o, a, b, c), (d, a, b, c)):
            poly = {v: 15 ^ (1 << i) for i, v in enumerate(root)}
            total = ZERO
            for part in cells(poly, signs):
                for i, p in enumerate(signs):
                    lo, hi = min(v[i] for v in part), max(v[i] for v in part)
                    require(not any(lo < k < hi for k in KNOTS[p]), "uncut knot")
                for tet in triangulate(part):
                    volume = determinant(tet)
                    require(volume > 0, "degenerate tetrahedron")
                    total += volume
                    count += 1
                    certify(signs, tet)
            require(total == determinant(root) == F(1, 4), ("volume", total))
        print(" ".join("+" if s else "-" for s in signs), count-start,
              "tetrahedra", flush=True)
    print("Initial tetrahedra", count, "leaf checks", LEAVES, "depth", DEPTH)
    print("Nonnegative coefficients on accepted leaves", 165*sum(LEAVES))


def verify_rules():
    require(ALPHA == F(2697, 2000) and LAMBDA == F(2697, 1303), "ratio")
    require(F(2773, 2000)-ALPHA == F(19, 500), "difference")
    require(POS == (ZERO,)+tuple(F(i, 20) for i in range(5, 21)), "knots")
    require(all(0 <= row[1] <= 10000 and len(row) == 5 for row in TABLE),
            "positive probabilities")
    require(parameters(1, HALF)[0] == 0 and mean(1, ONE) == ONE and
            parameters(1, ONE)[2] == (ZERO,)*3, "boundary data")
    a, b = F(2, 5), F(3, 5)
    require(a*(1-parameters(1, a)[0])*parameters(1, b)[0] == F(32271, 400000)
            and joint(1, a, 1, b, ZERO) == F(1, 25), "shared threshold example")
    # Earlier rules and scalar weight, evaluated at this note's target.
    t = F(1, 5)
    q = F(13, 6)*(b-HALF)
    old_m = b+(1-b)*q
    old_j = old_m**2+(1-q)**2*(t-b*b)
    old_square = F(1012, 25)*b*b*(1-b)**4
    old = 3*((2*old_m-old_j)*budget(1, b)-2*(old_m-old_j)
             -2*old_square*(t-b*b))
    require(old == F(-9133542263, 89072265625)
            and direct((1, 1, 1), (b, b, b), t) == F(256447636209, 1425156250000),
            "certificate comparison")
    # Extra point tests. The proof for all pairs uses the degenerate
    # triangle (y,y,1), and the negative coin proof is algebraic.
    for p in (0, 1):
        for i in range(201):
            y = F(i, 200)
            lp = 1-y if p else y
            race = (2 if p else 1)*lp/(2-y)
            b = budget(p, y)
            require(OMEGA*race + (1-OMEGA)*b == ALPHA*lp, "budget")
            m = mean(p, y)
            g, gamma, h = parameters(p, y)
            for bit in (0, 1):
                require(0 <= m+gamma*(bit-y) <= 1, "coin probability")
            pair = 2*(b-(1-m if p else m)-sum(a*a for a in h)*y*(1-y))
            duplicate = direct((p, p, 1), (y, y, ONE), y)
            require(pair >= duplicate >= 0, "duplicate endpoint")


def exact_optimum(vertices, sign, dual):
    """Subset DP for optimum plus all column constraints for a uniform dual."""
    size = 1 << len(vertices)
    positive = sum(sign[u, v] for u, v in combinations(vertices, 2))
    nbr = {u: sum(v for v in vertices if v != u and sign[u, v])
           for u in vertices}
    gain = [0]*size
    degree = [0]*size
    best = [0]*size
    for s in range(1, size):
        u = s & -s
        r = s ^ u
        gain[s] = gain[r] + 2*(r & nbr[u]).bit_count()-r.bit_count()
        degree[s] = degree[r] + nbr[u].bit_count()
        if dual is not None:
            require(dual*s.bit_count() <= F(degree[s], 2)-gain[s], "dual")
        optimum = 0
        a = r
        while True:
            optimum = max(optimum, gain[a | u] + best[r ^ a])
            if not a:
                break
            a = (a-1) & r
        best[s] = optimum
    return positive-best[-1]


def finite_test(name, n, plus, z, opt, dual=None):
    """Single-bit masks represent vertices. A subset is their bitwise union."""
    vertices = tuple(1 << i for i in range(n))
    pairs = tuple(combinations(vertices, 2))
    sign = {}
    for u, v in pairs:
        sign[u, v] = sign[v, u] = int(plus(u.bit_length()-1, v.bit_length()-1))
    require(all(0 < s < (1 << n) and a > 0 for s, a in z.items()), "support")
    for v in vertices:
        require(sum(a for s, a in z.items() if s & v) == 1, "unit cover")
    y, budgets, rates = {}, {}, {}
    lp = ZERO
    for u, v in pairs:
        p = sign[u, v]
        t = sum((a for s, a in z.items() if s & u and s & v), ZERO)
        y[u, v] = y[v, u] = t
        lp += 1-t if p else t
        budgets[u, v] = budget(p, t)
        rates[u, v] = (2*(1-t) if p else t)/(2-t)
    raw = ZERO
    for s, a in z.items():
        for u, v in pairs:
            count = int(bool(s & u)) + int(bool(s & v))
            if sign[u, v] and count == 1:
                raw += a*HALF
            if not sign[u, v] and count == 2:
                raw += a
    require(raw == lp, "LP cost expansion")
    if dual is not None:
        require(lp == dual*n, "dual value")
    require(exact_optimum(vertices, sign, dual) == opt, (name, "optimum"))
    require(opt <= ALPHA*lp and (dual is None or lp <= opt), "finite gap")

    def potential(alive, probs, credits):
        # Expected immediate cost less credit, given independent coins
        # and fixed 0/1 decisions. Edges with two survivors release zero.
        value = ZERO
        for u, v in combinations(alive, 2):
            a, b = probs[u], probs[v]
            payment = a+b-2*a*b if sign[u, v] else a*b
            value += payment - credits[u, v]*(a+b-a*b)
        return value

    def pivot_options(alive, u):
        others = [v for v in alive if v != u]
        cuts = sorted({ZERO, ONE} | {parameters(1, y[u, v])[0]
                                     for v in others if sign[u, v]})
        for s, a in z.items():
            if not s & u:
                continue
            for low, high in zip(cuts, cuts[1:]):
                probs = {u: ONE}
                for v in others:
                    bit = int(bool(s & v))
                    t = y[u, v]
                    if sign[u, v]:
                        g = parameters(1, t)[0]
                        probs[v] = F(int(t > HALF) if high <= g else bit)
                    else:
                        gamma = parameters(0, t)[1]
                        probs[v] = mean(0, t)+gamma*(bit-t)
                    require(0 <= probs[v] <= 1, "conditional coin")
                yield a*(high-low), probs

    def run(pivot):
        alive = vertices
        blocks = []
        credits = budgets if pivot else rates
        while alive:
            total = ZERO
            best = None
            if pivot:
                for u in alive:
                    events = list(pivot_options(alive, u))
                    require(sum(a for a, _ in events) == 1, "event law")
                    for v in alive:
                        if v != u:
                            m = sum(a*r[v] for a, r in events)
                            require(m == mean(sign[u, v], y[u, v]), "mean")
                    for v, w in combinations([v for v in alive if v != u], 2):
                        t = sum((a for s, a in z.items()
                                 if s & u and s & v and s & w), ZERO)
                        j = joint(sign[u, v], y[u, v], sign[u, w], y[u, w], t)
                        require(j == sum(a*r[v]*r[w] for a, r in events), "joint")
                    for a, probs in events:
                        delta = potential(alive, probs, credits)
                        total += a*delta
                        if best is None or delta < best[0]:
                            best = delta, probs
                require(total <= 0, "pivot balance")
            else:
                for s, a in z.items():
                    probs = {v: F(int(bool(v & s))) for v in alive}
                    if not any(probs.values()):
                        continue
                    delta = potential(alive, probs, credits)
                    total += a*delta
                    if best is None or delta < best[0]:
                        best = delta, probs
                require(total == 0, "race balance")
            require(best is not None and best[0] <= 0, "available choice")
            delta, probs = best
            for v in alive:
                if 0 < probs[v] < 1:
                    pr = probs[v]
                    probs[v] = ZERO
                    left = potential(alive, probs, credits)
                    probs[v] = ONE
                    right = potential(alive, probs, credits)
                    require(delta == (1-pr)*left+pr*right, "conditioning")
                    probs[v] = F(int(right < left))
                    delta = min(left, right)
            block = sum(v for v in alive if probs[v])
            require(block > 0 and delta <= 0, "descent")
            blocks.append(block)
            alive = tuple(v for v in alive if not block & v)
        require(all(sum(bool(s & v) for s in blocks) == 1 for v in vertices),
                "partition")
        cost = sum(any(s & u and s & v for s in blocks) != sign[u, v]
                   for u, v in pairs)
        require(opt <= cost <= sum(credits.values()), "rounding cost")
        return cost

    race, pivot = run(False), run(True)
    require(min(race, pivot) <= ALPHA*lp, "finite rounding")
    print(name, "LP witness", lp, "OPT", opt, "race", race, "pivot", pivot)


def benchmarks():
    finite_test("all positive", 4, lambda i, j: True, {15: ONE}, 0, ZERO)
    finite_test("all negative", 4, lambda i, j: False,
                {1 << i: ONE for i in range(4)}, 0, ZERO)
    finite_test("star", 4, lambda i, j: i == 0,
                {3: F(1, 3), 5: F(1, 3), 9: F(1, 3),
                 2: F(2, 3), 4: F(2, 3), 8: F(2, 3)}, 2, HALF)
    finite_test("cycle 5", 5, lambda i, j: j-i in (1, 4),
                {3: HALF, 6: HALF, 12: HALF, 24: HALF, 17: HALF}, 3, HALF)
    for n in (4, 5, 6):
        base = list(combinations(range(n), 2))
        def meet(i, j):
            return bool(set(base[i]) & set(base[j]))
        stars = {sum(1 << i for i, e in enumerate(base) if v in e): HALF
                 for v in range(n)}
        if n == 4:
            finite_test("L(K4) stars", 6, meet, stars, 3)
            stars = {63: ONE}
        finite_test("L(K%d)" % n, len(base), meet, stars, 2*comb(n, 3)-5,
                    F(1, 2) if n == 4 else F(n-2, 2))

    # Length-50 arcs on 100 points give an asymmetric cover with both
    # nearly zero and nearly unit nontrivial marginals.
    starts = (0, 1, 10, 19, 25, 30, 49, 60)
    cover = {}
    for t in range(100):
        s = sum(1 << i for i, a in enumerate(starts) if (t-a) % 100 < 50)
        if s:
            cover[s] = cover.get(s, ZERO) + F(1, 50)
    def mixed(i, j):
        return (i+2*j) % 5 in (1, 2, 3) and (i, j) != (0, 6)
    finite_test("mixed arcs", len(starts), mixed, cover, 8)


if __name__ == "__main__":
    verify_rules()
    benchmarks()
    verify_domain()
    print("Certified Cluster LP rounding factor", ALPHA)
    print("Gap lower limit", F(4, 3), "upper bound", ALPHA)
    print("Improvement from 2773/2000", F(2773, 2000)-ALPHA)
    print("Checks", CHECKS, "failures", 0)
    print("Peak RSS (KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
