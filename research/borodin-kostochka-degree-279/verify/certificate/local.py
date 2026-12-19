from common import *
from functools import lru_cache


@lru_cache(None)
def distribution(N, d):
    """Distribution of potentials divided by the number of mark placements."""
    L = 18
    base = 1 << 20
    A = (
        [base]
        + [base - int(base * integral(i, Q(q, q - d))) for i in range(1, 6)]
        + [base] * (L - 5)
    )
    B = [base - i for i in A]
    assert min(A) >= 0 and min(B) >= 0
    rows = [[0] * (n + 1) for n in range(N + 1)]
    factors = [
        [0] + [comb(n, i) * base ** (i - 1) for i in range(1, min(n, L) + 1)] for n in range(N + 1)
    ]
    h = [1]
    for n in range(1, N + 1):
        h.append(
            sum(
                (comb(n - 1, i - 1) * q - comb(n - 1, i)) * A[i] * base ** (i - 1) * h[n - i]
                for i in range(1, min(n, L) + 1)
            )
        )
    for n in range(N + 1):
        rows[n][0] = h[n]
    for b in range(1, N + 1):
        row = [0] * (N + 1)
        for n in range(b, N + 1):
            row[n] = sum(
                factors[n][i] * (B[i] * h[n - i] - A[i] * row[n - i])
                for i in range(1, min(n - b + 1, L) + 1)
            )
            rows[n][b] = comb(q, b) * row[n]
        h = row
    for n in range(N + 1):
        den = (base * q) ** n
        assert min(rows[n]) >= 0 and 0 <= den - sum(rows[n]) <= den * Q(comb(n, L + 1), q**L)
        rows[n] = [ceiling(i * scale, den * comb(n, b)) for b, i in enumerate(rows[n])]
    return rows


def nextrow(poly, d, empty=False):
    # Index by number of stars with two or more potentials, then by potentials.
    ar = []
    for j, r in enumerate(poly):
        a = [0] * (len(r) + d)
        for i, v in enumerate(r):
            a[i] += v
            a[i + 1] += d * v
        if j > 0 and not empty:
            s = poly[j - 1]
            for i, v in enumerate(s):
                a[i + 2] += comb(d, 2) * v
                if d == 3:
                    a[i + 3] += v
        ar.append(a)
    return ar


unit = 1 << 92
J = 14


def rnd(x):
    return ceiling(x.numerator * unit, x.denominator)


def law(o, P, p, d):
    c = integral(1, Q(p + 1, q - d))
    assert 0 < c < 1
    h = [Q(i + 1) for i in range(p + 1)]
    probs = [rnd(h[-1])]
    for j in range(1, J + 1):
        n = q - 2 * j + 2
        fail = Q(2 * P - 1, n - 1)
        rr = (Q(max(0, o - 2 * j + 1 - P * 3), n) * c) ** 2
        assert fail + rr <= 1
        h = [fail * v + (1 - fail - rr) * (h[i - 1] if i else 0) for i, v in enumerate(h)]
        probs.append(rnd(h[-1]))
    # Separate convex majorant for too few represented successes.
    risk = [unit] + [0] * d
    weak = [(d + 1) * unit]
    for j in range(q):
        pr = unit - rnd(1 - c * max(0, Q(o - P * 3 - j, q - j)))
        risk = [ceiling((unit - pr) * x + pr * y, unit) for x, y in zip(risk, [0] + risk)]
        weak.append(min((d + 1) * unit, sum((d + 1 - i) * x for i, x in enumerate(risk))))
    return probs, weak


def marks(rows, poly, n):
    v = rows[n]
    return [ceiling(sum(x * y for x, y in zip(r, v)) * unit, scale) for r in poly]


def precompute(rows, P, p, d):
    probs = [[comb(n, i) * v for i, v in enumerate(row)] for n, row in enumerate(rows)]
    L = {}
    for o in range(q // 3, q + 1, 4):
        h, x = law(o, P, p, d)
        w = []
        for n, v in enumerate(probs):
            w.append(ceiling(sum(j * a for j, a in zip(x, v)), scale))
        L[o] = h, w
    return [L.get(o - (o - q // 3) % 4) for o in range(q + 1)]


def cost(pp, n, data):
    if data is None:
        return unit
    z, w = data
    return min(
        unit,
        ceiling(sum(i * j for i, j in zip(z, pp)), unit)
        + z[-1]
        + w[n]
        + ceiling(unit * 10 * comb(n, 19), q**18),
    )


def start():
    return [[1]] + [[0] for _ in range(J)]


def mix(counts, boundary=False):
    p = 2
    m = D - p
    N = 214
    rows = distribution(N, 3)
    laws = precompute(rows, 2, p, 3)
    low = [law(o, 1, p, 3)[0] if o >= q // 3 else None for o in range(q + 1)]
    for o in range(q // 3, q + 1):
        assert all(i <= j for i, j in zip(low[o], laws[o][0]))
    maxh = N // 2
    maxt = 0 if boundary else N // 3
    costs = []
    pair = start()
    for h in range(maxh + 1):
        poly = pair
        only = pair
        c = []
        for t in range(maxt + 1):
            n = 2 * h + 3 * t
            if n <= N:
                pp = marks(rows, poly, n)
                x = [sum(a * b for a, b in zip(r, rows[n])) * unit // scale for r in only]
                v = []
                for j in range(m + 1):
                    o = m - j
                    if o < q // 3:
                        v.append(unit)
                    else:
                        z, w = laws[o]
                        val = sum(a * b + (c - a) * d for a, b, c, d in zip(x, low[o], pp, z))
                        v.append(
                            min(
                                unit,
                                ceiling(val, unit)
                                + z[-1]
                                + w[n]
                                + ceiling(unit * 10 * comb(n, 19), q**18),
                            )
                        )
                only = nextrow(only, 3, True)
                poly = nextrow(poly, 3)
            else:
                v = [unit] * (m + 1)
            if h:
                v = list(map(min, v, costs[-1][t]))
            if t:
                v = list(map(min, v, c[-1]))
            c.append(v)
        costs.append(c)
        pair = nextrow(pair, 2)
    # probability per available subset, in units of 1/unit^5
    scaleA = unit**5
    pr = [ceiling(counts[m][m - j] * scaleA, q**m * comb(m, j)) for j in range(m + 1)]
    ignore = 6

    def total(h, t, s):
        j = h + s
        return pr[j] * costs[min(h, maxh)][t][j]

    ar = []

    def record(L, H, num, isolated, shared):
        full = million(Q(D**4 * num, scaleA * unit))
        hh = million(Q(D**4 * isolated, scaleA * unit * max(1, H)))
        tt = million(Q(D**4 * shared, scaleA * unit * max(1, L)))
        ar.append((full, hh, tt, L))

    for L in range(1 if boundary else 4):
        num = isolated = shared = 0
        k = m - 3 - L
        for h in range(k + 1):
            for i in range(4):
                for j in range(L + 1):
                    v = comb(k, h) * comb(3, i) * comb(L, j) * total(h, min(j, 1), i + j)
                    num += v
                    isolated += v * h
                    shared += v * j
        record(L, k, num, isolated, shared)
    if boundary:
        return ar[0][1]
    mass = [comb(ignore, j) for j in range(ignore + 1)]
    values = []
    # extra is the quotient of mass by (1+x). This subtracts the
    # contribution from ignored centres in the pointed triple count.
    extra = [comb(ignore - 1, j) for j in range(ignore)]
    for t in range((m - ignore) // 4 + 1):
        sums = []
        for h in range(m - ignore - 4 * t + 1):
            v = sum(x * total(h, t, s) for s, x in enumerate(mass))
            w = sum(
                (s * x - (ignore * extra[s - 1] if s else 0)) * total(h, t, s)
                for s, x in enumerate(mass)
            )
            sums.append((v, w))
        values.append(sums)
        z = [0] * (len(mass) + 4)
        for i, x in enumerate(mass):
            for j in range(1, 5):
                z[i + j] += x * comb(4, j)
        mass = z
        extra = []
        for x in z[:-1]:
            extra.append(x - (extra[-1] if extra else 0))
        assert extra[-1] == z[-1] and min(extra) >= 0
    for l in range(1, 1 + (m - ignore) // 4):
        hmax = m - ignore - 4 * l
        num = shared = isolated = 0
        for t in range(l + 1):
            k = comb(l, t)
            for h in range(hmax + 1):
                a, b = values[t][h]
                coeff = k * comb(hmax, h)
                num += coeff * a
                shared += coeff * b
                isolated += coeff * a * h
        record(4 * l, hmax, num, isolated, shared)
    full, h, t, L = map(max, zip(*ar))
    assert L == 268 and len(ar) == 71
    print("mixed maxima", full, h, t, flush=True)
    return Q(full, 10**6), Q(max(h, t), 10**6)


def single(counts, p, a, b, P, skip, d=3):
    cap = 214 // d
    rows = distribution(214, d)
    laws = precompute(rows, P, p, d)
    m = D - p
    prob = [[unit] for j in range(m + 1)]
    poly = start()
    for k in range(1, cap + 1):
        poly = nextrow(poly, d)
        pp = marks(rows, poly, d * k)
        for o in range(m + 1):
            prob[o].append(min(prob[o][-1], cost(pp, d * k, laws[o])))
    weights = [max(0, m - skip - i - d * i * (b - 1) // (a - d + 1)) for i in range(cap)] + [0]
    paths = [1] + [0] * cap
    num = wt = 0
    for o in range(m, -1, -1):
        assert sum(paths) * fac[o] == fac[m]
        val = counts[m][o] * fac[o] * sum(x * y for x, y in zip(paths, prob[o]))
        num += val
        wt += val * (m - o)
        flow = 0
        for j, x in enumerate(paths):
            y = min(o, weights[j]) * x
            paths[j] = o * x - y + flow
            flow = y
    den = fac[m] * unit * q**m
    return Q(D**4 * num, den), Q(D**4 * wt, m * den)


def check_small(C, eta):
    from lll import rate, full, price, bound, M

    tail = Q(M * sum(C[214][bound + 1 :]), q**214)
    print("extra and occupancy tail", million(eta), million(tail), flush=True)
    for p in range(1, 7):
        if p == 2:
            x, y = mix(C)
            bulk, by = single(C, 2, 3, 2, 2, 12)
            assert bulk < x and by < y
            print("bulk triples", million(bulk), million(by))
        elif p == 1:
            x, y = single(C, 1, 2, 1, 1, 1, 2)
        elif p == 4:
            x, y = single(C, 4, 4, 3, 3, 4)
        else:
            x, y = single(C, p, max(3, p - 1), 3, 3, 0)
        fee = price(bound, p)
        extra = (eta + tail) * price(214, p)
        print(
            "small",
            p,
            "probabilities",
            million(x),
            million(y),
            "loads",
            million(x * fee + extra),
            million(y * fee + extra),
            flush=True,
        )
        assert x * fee + extra < full and y * fee + extra < rate
