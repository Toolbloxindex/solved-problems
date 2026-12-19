from common import *

scale = 1 << 96


def upper(r):
    return ceiling(scale * r.numerator, r.denominator)


def series_product(a, b, low=0, num=1, den=1):
    # Coefficients scaled by scale. Terms below low in a vanish.
    n = len(a)
    out = [0] * n
    for j, y in enumerate(b):
        if y:
            for i in range(low, n - j):
                out[i + j] += a[i] * y
    return [ceiling(num * t, den * scale) for t in out]


def tilted_moments(d, cap, P, pmax, grid, u, v):
    # Weighted exponential generating functions for the colour classes
    N = d * cap
    assert 0 < u <= 1 and 0 < v <= 1
    neutral = grid.step - 1
    assert grid.stop - 1 <= q
    a = [Q(0)] + [integral(i, Q(q, q - d)) if i <= 4 else Q(0) for i in range(1, L + 1)]
    c = integral(1, Q(pmax + 1, q - d))
    assert 0 < c <= 1 and all(0 <= t <= 1 for t in a)
    fresh = [upper((1 - (1 - v) * a[i]) / fac[i]) for i in range(L + 1)]

    # For rank j in a palette of O represented labels the only
    # dependence of the class polynomial on O and j is through h.
    def represented(h):
        result = [0]
        for i in range(1, L + 1):
            t = a[i] * c * max(0, 1 - Q(P * (i + 1), 2 * h))
            result.append(upper((1 - (1 - u) * t) / fac[i]))
        return result

    polynomials = {h: represented(h) for h in range(1, grid[-1] + 1)}
    base = [ceiling(scale * neutral**i, fac[i]) for i in range(N + 1)]
    leftover = q - neutral
    moments = {}
    for O in reversed(grid):
        assert O <= leftover
        for _ in range(leftover - O):
            base = series_product(base, fresh)
        leftover = O
        # row includes the binomial coefficient for the choice of labels
        total = base.copy()
        row = base
        for j in range(1, min(O, N) + 1):
            h = O - j + 1
            row = series_product(row, polynomials[h], j - 1, h, j)
            for n in range(j, N + 1):
                total[n] += row[n]
        moments[O] = [Q(total[n] * fac[n], scale * q**n) for n in range(0, N + 1, d)]
    return moments


def conditional(d, cap, P, pmax, grid, U, V):
    u, v = Q(U, 100), Q(V, 100)
    main = tilted_moments(d, cap, P, pmax, grid, u, v)
    assert d >= 5 and v == 1
    C = [Q(1)]
    for k in range(1, cap + 1):
        C.append(
            max(
                Q(comb(k, b) * d**b + k * comb(d, b), comb(d * k, b)) / u**b
                for b in range(max(k, d) + 1)
            )
        )
    rows = {}
    for O in grid:
        bounds = [scale, scale]
        for k in range(2, cap + 1):
            n = k * d
            x = C[k] * main[O][k] + Q(comb(n, L + 1), q**L)
            bounds.append(min(bounds[-1], upper(x)))
        for o in range(O, O + grid.step):
            rows[o] = bounds
    return rows


def clique_ratio(counts, p, d, cap, rows):
    m = D - p
    a, b = p - 1, 3
    assert a >= d
    weights = [max(0, m - i - d * i * (b - 1) // (a - d + 1)) for i in range(cap)] + [0]
    # The denominator at time m-o is m!/o!. Keep the mass at cap.
    paths = [1] + [0] * cap
    num = 0
    for o in range(m, -1, -1):
        assert sum(paths) * fac[o] == fac[m]
        if o in rows:
            cost = sum(x * y for x, y in zip(paths, rows[o]))
            num += counts[m][o] * fac[o] * cost
        else:
            num += counts[m][o] * fac[m] * scale
        flow = 0
        for j, x in enumerate(paths):
            y = min(o, weights[j]) * x
            paths[j] = o * x - y + flow
            flow = y
    return Q(D**4 * num, fac[m] * scale * q**m)


bands = [
    (7, 8, 5, 44, 36, 115, 232, 4),
    (9, 18, 6, 36, 34, 112, 237, 5),
    (19, 42, 10, 23, 24, 90, 235, 5),
    (43, 83, 18, 14, 17, 85, 230, 5),
    (84, 110, 30, 9, 13, 70, 202, 4),
    (111, 124, 37, 8, 11, 65, 191, 3),
    (125, 132, 43, 7, 10, 65, 179, 3),
]


def check_large(C, eta):
    from lll import price, rate

    deficits = []
    for lo, hi, d, cap, U, low, high, w in bands:
        rows = conditional(d, cap, 3, hi, range(low, high, w), U, 100)
        r, p = max((clique_ratio(C, p, d, cap, rows), p) for p in range(lo, hi + 1))
        fee = max(price(d * cap, t) for t in range(lo, hi + 1))
        print(
            "large",
            lo,
            hi,
            "worst",
            p,
            "probability",
            million(r),
            "load",
            million((r + eta) * fee),
            flush=True,
        )
        assert (r + eta) * fee < rate
        deficits.extend(range(lo, hi + 1))
    assert deficits == list(range(7, 133))
