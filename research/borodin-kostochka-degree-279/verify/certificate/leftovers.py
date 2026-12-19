from common import *

pmax = D // 2 - 7
target = Q(334, 1000)
X = Q(113, 100)
z = Q(1, 30)
base = 10**14


def up(v):
    return ceiling(v.numerator * base, v.denominator)


def dn(v):
    return int(v * base)


def expup(v):
    assert 0 <= v <= 2
    return sum(v**i / fac[i] for i in range(24)) + Q(2**25, fac[24])


def match(D=D, simple=False):
    q = D - 1
    mu = 1 - (1 - z) * target
    expX = expup(X)
    tail = Q(up(expX - 1 - X), base)
    neutral = expX - (expX - 1) / X + expX / q
    cap = q * 305 // 1000
    eps = Q(1, 10)
    step = 10**14
    costs = []
    if simple:
        costs = [step] * (cap + 1)
    for r in range(0 if simple else cap + 1):
        err = 0
        for j in range(r):
            n = q - 2 * j
            u = max(eps, 1 - (1 - mu) * q * (q - 1) / (n * (n - 1)))
            k = r - 1 - j
            A = Q(4 * k * (n - 1), (n - 2) * (n - 3))
            assert A <= 1 + u / 2
            err += int(2 * k * (1 - u) * step / (u * (n - 2) * (n - 3))) + 1
        assert err < 32 * step
        costs.append(ceiling((step * 32) ** 32 * step, (step * 32 - err) ** 32))
    s = 0
    for r in range(q // 2 + 1):
        n = q - 1 - r
        h = int((n + 1) * X / (1 + X))
        v = comb(q - 1, r) * tail**r * mu ** min(r, cap) * costs[min(r, cap)] * comb(n, h) * X**h
        s += v
    return D**4 * fac[q] * neutral * s / (z * q**q * X**q * step)


def graph():
    # Bound twice the edges on n vertices with clique number at most a.
    e = [0]
    for n in range(1, q + 1):
        k = max(j for j in range(1, 12) if j == 1 or (j - 1) * j * 9 // 2 < n)
        delta = min(n - 1, (n + comb(k, 2) * 9) // k)
        e.append(e[-1] + 2 * delta)
    table = [e]
    for a in range(10, D - pmax - 1):
        v = table[-1][:]
        for n in range(a, q + 1):
            f = n - a
            v[n] = min(n * (n - 1), max(v[n], v[f] + a * (a - 1) + 2 * min(a * f, 2 * f + a)))
        table.append(v)
    return table


def tangent(x):
    h = b = 0
    for l in range(2, 12):
        for i in range(10):
            v = X**l * (-x) ** i * Q(2 ** (i + 1) - 1, fac[l + i])
            h += v
            if i:
                b -= i * v / x
    tail = expup(X) - 1 - X
    return (h + x * b) / tail, b / tail


def ranges():
    c, b = tangent(Q(7, 10))
    c -= b / (q - 1)
    b /= q - 1
    assert c > q * b > 0
    table = graph()
    s = q * (q - 1) - table[0][q]

    def global_score(s):
        return s * (c - b * (q - 1 + Q(s, q)) / 2) / (q * (q - 1))

    assert min(global_score(s), global_score(q * (q - 1))) >= target
    assert c < Q(9, 10) and c - q * b > 0
    print("small clique edge cap and score floor", table[0][q], int(10**6 * global_score(s)))
    for a in range(10, D - pmax - 1):
        f = q - a - 1
        mx = Q(table[a - 9][f], f)

        def bound(r):
            S = q * (q - 1) - a * (a - 1) - f * r - 2 * (2 * f + q - 1)
            ss = a * (f + 1) ** 2 + f * ((q - 1 - r) ** 2 + r * (f - 1 - r) / 2) + (q - 1) ** 2
            ss -= (f + 1) * (2 * f + a) + (2 * a - 1) * 3 * f + (q - 1) ** 2
            return (c * S - b * ss) / (q * (q - 1))

        assert bound(Q(0)) >= target
        if bound(mx) >= target:
            continue
        r = next((k - 1 for k in range(int(mx) + 2) if bound(Q(k)) < target), int(mx))
        assert 0 <= r <= mx and bound(Q(r)) >= target
        yield a, f, r, mx


def mode(P, w, m):
    def axis(M):
        a = sum(x * y for row in M for x, y in zip(row, row[1:]))
        t = a * 10000 // w**2
        n = m // 2
        assert 0 < 4 * t < 10000
        return Q(
            sum(
                comb(n, 2 * j) * comb(2 * j, j) * t ** (2 * j) * (10000 - 2 * t) ** (n - 2 * j)
                for j in range(n // 2 + 1)
            ),
            10000**n,
        )

    return axis(P) * axis(list(zip(*P)))


def dense(a, f, r):
    assert f == q - a - 1
    alpha = Q(f + 2, q - 1)
    beta = Q(q - r, q - 1)
    X = Q(a, q) * Q(120, 100)
    Y = Q(f, q) * Q(120, 100)
    gg = [0] + [dn(integral(i, beta)) for i in range(1, 16)]
    hh = [0] + [dn(integral(i, alpha)) for i in range(1, 16)]
    for it in range(4):
        assert 0 < X <= 1 and 0 < Y <= 1
        xs = [up(X**i / fac[i]) for i in range(16)]
        ys = [up(Y**i / fac[i]) for i in range(16)]
        P = [[0] * 16 for _ in range(16)]
        V = mx = my = 0
        for i in range(16):
            for j in range(16):
                t = xs[i] * ys[j]
                u = ceiling(t * (30 * base**2 - 29 * gg[j] * hh[i]), 30 * base**3)
                v = ceiling(t * 2 * max(0, i + j - 1), base) if i * j else 0
                P[i][j] = u
                V += v
                mx += i * (u + v // a)
                my += j * (u + v // a)
        W = sum(map(sum, P))
        if it < 3:
            X = Q(dn(X * (W + V // a) * a / (q * mx)), base)
            Y = Q(dn(Y * (W + V // a) * f / (q * my)), base)
    assert 1 < X + Y <= 2 and max(X, Y) < Q(9, 10)
    assert min(gg + hh) >= 0 and max(gg + hh) <= base
    rate = mode(P, W + 100, q - 1 - 18)
    # tail of maximum index >=16 assigned to constant for evaluation only
    W += 100
    V += 1000
    H = X + Y
    free = expup(H) - (expup(H) - 1) / H + 2 * expup(H) / q
    cost = sum(
        Q(comb(q - 1, j) * W ** (q - 1 - j) * V**j * fac[a - j], fac[a]) * (rate if j <= 18 else 1)
        for j in range(min(f, a) + 1)
    )
    return D**4 * fac[a] * fac[f] * free * cost / (z * X**a * Y**f * q ** (a + f) * base ** (q - 1))


def check_leftovers():
    from lll import rate, price

    assert pmax == 132
    x = match()
    cases = list(ranges())
    y, a, r = max((dense(a, f, r), a, r) for a, f, r, mx in cases)
    print(
        "leftover costs",
        million(x),
        million(y),
        "cut range",
        cases[0][0],
        cases[-1][0],
        "worst",
        a,
        r,
        "load",
        million(max(x, y) * price(0)),
        flush=True,
    )
    assert max(x, y) * price(0) < rate


def insertion_comparison():
    """Uncapped single-bin log derivative test, separate from the certificate."""
    c, b = tangent(Q(7, 10))
    r = q - 1
    assert 2 * r * Q(24, 100) <= q - 145 + 2
    assert Q(q, r) < Q(1004, 1000)
    factors = {2: Q(91, 100), 3: Q(107, 100), 4: Q(113, 100)}
    maxima = {2: Q(70, 100), 3: Q(82, 100), 4: Q(86, 100)}
    for l in (2, 3, 4):
        assert factors[l] * (c - b * Q(24, 100)) <= maxima[l]
        for j in range(240, 1004):
            t = Q(j + 1, 1000) + Q(1, r)
            value = sum((-t) ** i * Q((2 ** (i + 1) - 1) * fac[l], fac[l + i]) for i in range(10))
            assert value >= factors[l] * (c - b * Q(j, 1000))
        ratio = factors[min(4, l + 1)] / factors[l]
        e = 2 * factors[min(4, l + 1)] / (l * (l + 1) * factors[2])
        loss = 1 - Q(l - 1, l + 1) * ratio
        assert loss > 0
        assert (e - 1 + maxima[l]) * l * maxima[2] <= loss * maxima[l]
    assert Q(2, 30) * factors[4] / factors[2] <= 1 - maxima[4]
    assert c > b and factors[2] * (c - b / 2) < Q(3, 5)
    score = 0
    for i in range(1, 291):
        t = Q(i, 300)
        increment = max(2 * t * maxima[l] / (l * (l + 1) * (1 - t * maxima[l])) for l in maxima)
        lower = 1 / (r + q * increment)
        exponent = Q(q, r) * (1 + t * target * factors[2] / (1 - t * Q(3, 5)))
        num = sum(comb(q, j) * lower**j * factors[min(j, 4)] * target for j in range(2, 9))
        val = num / (expup(exponent) - Q(i - 1, 300) * num)
        score += int(val * 10**10)
    energy = Q(score * q, 300 * 10**10)
    estimate = D**4 / z * (1 + energy / 10000) ** (-10000)
    print(
        "uncapped insertion test, floor of integrated exponent in millionths",
        int(10**6 * energy),
        "rounded scaled bound",
        ceiling(estimate.numerator, estimate.denominator),
    )
    assert estimate > 1
