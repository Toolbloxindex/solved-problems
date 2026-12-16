#!/usr/bin/env python3
"""Exact finite counts, local exhaustions and projection bound for BAC_UDCP_RESULTS.md."""

import resource

resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, pairwise, product
from math import comb, factorial, prod

checks = 0


def require(condition, reason):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(reason)


def digits(value, places):
    q, r = divmod(value, 10**places)
    return f"{q}.{r:0{places}d}"


def rate(label, length, lower, upper=None, shift=0, places=12):
    """Enclose the normalized log of a count in [lower,upper] times 2^shift."""
    if upper is None:
        upper = lower
    exponent = lower.bit_length() - 1
    unit = 1 << 180
    x = (lower * unit) >> exponent
    y = (upper * unit + (1 << exponent) - 1) >> exponent
    require(unit <= x <= y < 2 * unit, "initial log interval")
    acc = exponent + shift
    for _ in range(60):
        x, y = x * x // unit, (y * y + unit - 1) // unit
        bit = int(x >= 2 * unit)
        acc = 2 * acc + bit
        x, y = x >> bit, (y + bit) >> bit
        require(unit <= x <= y < 2 * unit, "ambiguous log digit")
    lo, hi = (F(a, length << 60) for a in (acc, acc + 1))
    dec = int(lo * 10**places)
    require(lo > F(dec, 10**places) and hi < F(dec + 1, 10**places), "decimal bracket")
    print(f"{label:21} n={length:6}  {digits(dec, places)} < R < {digits(dec + 1, places)}")
    return lo, hi


def pack(x, d, base):
    return sum(base**i for i in range(d) if (x >> i) & 1)


def exhaust(d, codes):
    """Test every actual message tuple using integers with carry-free digits."""
    base = len(codes) + 1
    for c in codes:
        require(
            c and len(set(c)) == len(c) and min(c) >= 0 and max(c) < 1 << d, "malformed codebook"
        )
    packed = [[pack(x, d, base) for x in c] for c in codes]
    seen = set()
    for row in product(*packed):
        s = sum(row)
        require(s not in seen, "output collision")
        seen.add(s)
    require(len(seen) == prod(map(len, codes)), "exhaustion count")
    return len(seen)


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return out


def power(p, k):
    out = [1]
    for _ in range(k):
        out = mul(out, p)
    return out


def window(p, k):
    require(0 < k <= len(p), "window length")
    return max((p[i : i + k] for i in range(len(p) - k + 1)), key=sum)


def binwin(n, k):
    a = (n - k + 1) // 2
    return [comb(n, j) for j in range(a, a + k)]


# Balogh et al., arXiv 2312.11723v2, sections 3.1 to 3.7
seeds = {
    2: [
        [3, 4, 7, 10, 14, 17, 21, 27, 32, 36, 42, 49, 56, 59, 60],
        [8, 9, 16, 18, 24, 29, 30, 31, 32, 33, 34, 39, 45, 47, 54, 55],
    ],
    3: [
        [3, 4, 7, 24, 27, 28, 32, 35, 36, 56],
        [0, 2, 12, 14, 16, 18, 30, 33, 45, 47, 49, 51, 56, 61, 63],
        [9, 21, 42, 54],
    ],
    4: [[0, 7, 8, 14], [4, 5, 10, 11], [2, 6, 9, 13], [3, 12]],
    5: [[0, 4, 11], [0, 3, 5, 6, 9, 10, 12, 15], [1, 14], [2, 13], [7, 8]],
    6: [[0, 2, 8, 10], [1, 2, 13, 14], [0, 15], [5, 10], [3, 12], [6, 9]],
    7: [
        [0, 2, 8, 10, 32, 34, 40, 42, 128, 130, 136, 138, 160, 162, 168, 170],
        [17, 18, 29, 30, 33, 34, 45, 46, 209, 210, 221, 222, 225, 226, 237, 238],
        [0, 240, 255],
        [15, 240],
        [85, 90, 165, 170],
        [51, 60, 195, 204],
        [102, 105, 150, 153],
    ],
    8: [
        [0, 8, 16, 24, 32, 40, 48, 56],
        [2, 16, 38, 52],
        [0, 63],
        [9, 54],
        [18, 27, 36, 45],
        [21, 28, 35, 42],
        [7, 56],
        [14, 49],
    ],
}
d = {2: 6, 3: 6, 4: 4, 5: 4, 6: 4, 7: 8, 8: 6}
params = {
    2: (142, 24),
    3: (72, 21, 11),
    4: (245, 20, 20, 0),
    5: (224, 30, 30, 30, 30),
    6: (26, 8, 12, 0, 0, 0),
    7: (16, 10, 16, 0, 0, 0, 0),
    8: (69, 17, 39, 17, 17, 0, 0, 0),
}


def dist(c, n, score=int.bit_count):
    h = Counter(map(score, c))
    return power([h[i] for i in range(max(h) + 1)], n)


def audit_seeds():
    old = {}
    floors = [
        0,
        0,
        1318446971,
        1539572454,
        1750590009,
        1897008675,
        2005264438,
        2077479836,
        2168328140,
    ]
    for t, codes in seeds.items():
        exhaust(d[t], codes)
        n, *g = params[t]
        N = n * d[t]
        cut = N // 2 - sum(g)
        p = dist(codes[0], n)
        count = sum(p[:cut]) + sum(p[: cut + 1])
        for c, radius in zip(codes[1:], g):
            mid, rem = divmod(n * sum(map(int.bit_count, c)), len(c))
            require(rem == 0 and mid >= radius, "central window")
            count *= sum(dist(c, n)[mid - radius : mid + radius + 1])
        old[t] = rate(f"Balogh et al. T={t}", N, count)
        require(all(int(v * 10**9) == floors[t] for v in old[t]), "published digits")
    a, b = seeds[2]
    score = lambda x: sum(w for j, w in enumerate((2, 2, 9, 3, 3, 4)) if (x >> j) & 1)
    p, q = (dist(c, 112, score) for c in (a, b))
    yu = (2 * sum(p[:1188]) + p[1188]) * sum(q[1188:1389])
    require(rate("Yu T=2", 672, yu)[0] > F("1.318639029203"), "Yu bound")
    return old


def interval_catalog():
    """Recompute the public 11 December interval construction independently."""
    a, b = seeds[2]
    e = {x for x in a if 63 - x not in a}
    score = lambda x: (x >> 2).bit_count() - 1
    require(e == {10, 17, 32}, "exceptional symbols")
    require(dist(b, 1, score) == [7, 2, 7], "score distribution")
    table = {}
    shifts = set()
    for x, y in product(set(a) | {63 - u for u in e}, b):
        s = pack(x, 6, 3) + pack(y, 6, 3)
        mask, phase = x in e or 63 - x in e, 63 - x in e
        for xx, yy, mm, pp in table.get(s, ()):
            require(
                mask == mm and phase != pp and score(y) - score(yy) == 2 * (pp - phase),
                "cross collision invariant",
            )
            shifts.add((yy, y) if phase else (y, yy))
        table.setdefault(s, []).append((x, y, mask, phase))
    require(
        shifts == {(29, 8), (30, 16), (31, 32), (45, 9), (47, 33), (54, 18), (55, 34)},
        "switch pairs",
    )
    p = power([12, 3], 41)
    base = [0] * 7
    for j, count in enumerate(p):
        if not 7 < j < 14:
            base[0] += (j // 7) * count
            base[j % 7] += count

    def split(c, s):
        whole, rem = divmod(s, 10)
        values = reduced(c, rem)
        return (values[0] + (whole << len(c)),) + values[1:]

    @lru_cache(None)
    def reduced(c, s):
        if not c:
            return tuple((s // 10) * int(i == 0) + int(i == s % 10) for i in range(10))
        best, key = None, (-1, -1)
        for i, size in enumerate(c):
            if i and c[i - 1] == size:
                continue
            sub = c[:i] + c[i + 1 :]
            for r in range(size // 2 + 1):
                out = tuple(x + y for x, y in zip(split(sub, s + r), split(sub, s + size - r)))
                rank = (sum(out), sum(j * w for j, w in enumerate(out)))
                if rank > key:
                    best, key = out, rank
        return best

    h = [0] * 10
    for k in range(10):
        plain = power(base, 9 - k)
        for c in combinations_with_replacement(range(1, 7), k):
            multiplicity = factorial(9) // (
                factorial(9 - k) * prod(factorial(i) for i in Counter(c).values())
            )
            wt = multiplicity * prod(p[7 + i] for i in c)
            for s, ways in enumerate(plain):
                factor = ways * wt
                for j, cnt in enumerate(split(c, s)):
                    h[j] += factor * cnt
    reduced.cache_clear()
    q = [0] * 10
    v = window(power([7, 2, 7], 41), 14)
    for k in range(10):
        poly = mul(power(v[::2], k), power(v[1::2], 9 - k))
        for j, cnt in enumerate(window(poly, 10)):
            q[j] += comb(9, k) * cnt
    rate("Catalog T=2 stage 2", 2214, sum(h) * sum(q))

    # Bound coefficients in both directions before the 68-fold power.
    def rounded(vec, up):
        shift = max(vec).bit_length() - 150
        vals = [(x + up * ((1 << shift) - 1)) >> shift for x in vec]
        return power(vals, 68), 68 * shift

    def enclosure(up):
        x, sx = rounded(h, up)
        y, sy = rounded(q, up)
        na = sum((1 + i // 53) * w for i, w in enumerate(x))
        nb = sum(window(y, 53))
        return na, nb, sx, sy

    la, lb, sa, sb = enclosure(0)
    ua, ub, sa1, sb1 = enclosure(1)
    require((sa, sb) == (sa1, sb1), "common exponents")
    lower, upper, shift = la * lb, ua * ub, sa + sb
    rate("Catalog user 1", 150552, la, ua, sa)
    rate("Catalog user 2", 150552, lb, ub, sb)
    lo, hi = rate("Catalog T=2 stage 3", 150552, lower, upper, shift)
    require(lo > F("1.319718286257"), "catalog comparison")
    return lo, hi


def options(j, k):
    return [0] * (j // k) + [j % k]


def check_separation():
    # For every active count, the observed sum of levels and weights
    # identifies the interval. Within it, the step plus weight is known.
    for max_active, step in (
        (6, 3),
        (16 * 2, 5),
        (101, 44),
        (300, 21),
        (41, 7),
        (9 * 6, 10),
        (68 * 9, 53),
    ):
        for n in range(max_active + 1):
            intervals = [(i * step, length) for i, length in enumerate(options(n, step))]
            for start, length in intervals:
                require(0 <= start <= start + length <= n, "level range")
            for (base, length), (next_base, _) in pairwise(intervals):
                require(base + length + step - 1 < next_base, "disjoint received intervals")
    for d0 in range(1, 7):
        for split in range(d0 // 2 + 1):
            left = {x + y for x in range(split + 1) for y in range(7)}
            right = {x + y for x in range(7 + split, 8 + d0) for y in range(7)}
            require(left.isdisjoint(right), "adaptive branches")


def layered(groups, axes):
    # First six tags, then a bivariate or univariate generating function.
    paths = Counter()
    z = (0,) * axes
    for j in range(7):
        o = [options(j, 3), options(6 - j, 3)]
        for v in product(*o[:axes]):
            paths[v] += comb(6, j)
    hist = {z: 1}
    for _ in range(groups):
        update = Counter()
        for v, c in hist.items():
            for w, b in paths.items():
                update[tuple(x + y for x, y in zip(v, w))] += c * b
        hist = update
    a = sum(c * prod(1 + x // 5 for x in v) for v, c in hist.items())
    b = sum(window(power(binwin(6, 3), groups), 5))
    return a, b


def check_parity():
    # All local tag and direction choices.
    outputs = {}
    for tag, bit, b, c in product(range(2), repeat=4):
        z = (bit + b + c, (bit ^ tag) + b + 1 - c)
        info = (tag, b + (1 - tag) * bit, c + tag * bit)
        u, v = z
        require(
            ((u + v - 1) % 2, (u + v - 1 - tag) // 2, (u - v + 1 + tag) // 2) == info,
            "local decoder",
        )
        require(outputs.setdefault(z, info) == info, "parity and projections")
    # Full size-six inner instance, including all 425000 outputs.
    a = []
    for mask in range(64):
        pos = [[i for i in range(6) if ((mask >> i) & 1) == j] for j in (0, 1)]
        for x, y in product(*(range(0, len(p) + 1, 3) for p in pos)):
            r = sum(1 << i for i in pos[0][:x] + pos[1][:y])
            a.append(r + ((r ^ mask) << 6))
    mid = [j for j in range(64) if 2 <= j.bit_count() <= 4]
    require(
        exhaust(12, [a, [65 * j for j in mid], [j + 64 * (63 - j) for j in mid]]) == 170 * 50**2,
        "short parity construction",
    )
    rate("Short T=3", 12, 425000)
    # Exhaust a two-group version with 2 positions per group, k=2, K=2.
    short = []
    for mask in range(16):
        by_axis = []
        for j in (0, 1):
            blocks = [
                [i for i in range(start, start + 2) if (mask >> i) & 1 == j] for start in (0, 2)
            ]
            choices = []
            for starts in product(*(range(0, len(p) + 1, 2) for p in blocks)):
                fixed = [i for p, r in zip(blocks, starts) for i in p[:r]]
                path = [i for p, r in zip(blocks, starts) if len(p) - r < 2 for i in p[r:]]
                choices.extend(fixed + path[:k] for k in range(0, len(path) + 1, 2))
            by_axis.append(choices)
        for x, y in product(*by_axis):
            r = sum(1 << i for i in x + y)
            short.append(r + ((r ^ mask) << 4))
    mid = [j for j in range(16) if (j & 3) != 3 and j >> 2 != 3 and j.bit_count() in (1, 2)]
    exhaust(8, [short, [17 * j for j in mid], [j + 16 * (15 - j) for j in mid]])


def four():
    a, b, c, e = seeds[4]
    low = {0, 14}
    high = {1, 15}
    shared = {7, 8}
    require(set(a) == low | shared and {15 - u for u in a} == high | shared, "switch sets")
    table = {}
    cases = Counter()
    for x, y, z, w in product(low | shared | high, b, c, e):
        s = sum(pack(u, 4, 5) for u in (x, y, z, w))
        r = (y & 1) + 2 * (z >> 3)
        for xx, rr in table.get(s, ()):
            require(
                x not in shared
                and xx not in shared
                and (x in high) != (xx in high)
                and r - rr == int(xx in high) - int(x in high),
                "four-user score",
            )
            start, end, r0, r1 = (xx, x, rr, r) if x in high else (x, xx, r, rr)
            cases[start, end, (r0 & 1) - (r1 & 1), r0 // 2 - r1 // 2] += 1
        table.setdefault(s, []).append((x, r))
    require(
        cases
        == {
            (0, 1, 1, 0): 16,
            (0, 1, -1, 1): 2,
            (14, 15, 1, 0): 16,
            (14, 15, -1, 1): 2,
            (14, 1, -1, 1): 1,
        },
        "four-user collision table",
    )
    n, k, l = 101, 18, 14
    step = k + 2 * l - 2
    na = 2**n * sum(comb(n, j) * (1 + j // step) for j in range(n + 1))
    nb, nc = (2**n * sum(binwin(n, v)) for v in (k, l))
    return na * nb * nc * 2**n


def hadamard():
    axes = (0, 5, 3, 6)
    odd = tuple(x for x in range(16) if x.bit_count() % 2)

    def column(v):
        return tuple(1 - 2 * ((v >> i) & 1) for i in range(4))

    def project(x):
        return tuple(sum(z * ((x >> j) & 1) for j, z in enumerate(column(v))) for v in axes)

    for i, j in product(axes, repeat=2):
        require(sum(x * y for x, y in zip(column(i), column(j))) == 4 * (i == j), "orthogonality")
        require(
            project(15 - i)[axes.index(j)] - project(i)[axes.index(j)] == 4 * (i == j),
            "complement direction",
        )
    for a, b in ((axes + odd, (0,)), ((6, 14), odd)):
        tags = {
            tuple((u + v) % 4 for u, v in zip(project(x), project(y))) for x, y in product(a, b)
        }
        require(len(tags) == len(a) * len(b), "distinct tag sums")
        exhaust(4, [list(a), list(b)] + [[i, 15 - i] for i in axes])
        # Test all projections with up to two permanent users per axis
        # and a possible additional tag bit, after removing fixed offsets.
        registry = {}
        for x, y in product(a, b):
            for bits in product(*(range(3 + int(x == i)) for i in axes)):
                sums = tuple(
                    ((x >> j) & 1)
                    + ((y >> j) & 1)
                    + sum(k * column(v)[j] for k, v in zip(bits, axes))
                    for j in range(4)
                )
                require(sums not in registry, "joint directional sums")
                registry[sums] = (x, y, bits)

    n, k = 300, 21

    def merge(p):
        return [sum(comb(j, i) * p[i] * p[j - i] for i in range(j + 1)) for j in range(n + 1)]

    h = merge(merge([1 + i // k for i in range(n + 1)]))
    a = sum(comb(n, j) * 8 ** (n - j) * x for j, x in enumerate(h))
    return a * sum(binwin(n, k)) ** 4


def improvements(old, pair):
    check_separation()
    check_parity()
    a, b = layered(15, 2)
    require(
        a == 16034975291280500050830381137251250 and b == 18108968539746398925781250,
        "parity counts",
    )
    instances = {3: (180, a * b * b), 4: (404, four()), 5: (1200, hadamard())}
    a, b = layered(16, 1)
    require(
        a == 733354657310951688130736041030798 and b == 882550586025962829589843750,
        "one active direction",
    )
    for r in range(4):
        instances[6 + r] = (384, a * b * 8**96 * 2 ** (96 * (3 - r)) * 240 ** (16 * r))
    gaps = {3: 23964, 4: 830, 5: 888, 6: 12152, 7: 19390, 8: 7996}
    six = None
    for t, (n, v) in instances.items():
        lo, hi = rate(f"Construction T={t}", n, v)
        if t == 6:
            six = lo, hi
        if t in old:
            require(lo - old[t][1] > F(gaps[t], 10**6), "certified improvement")

    for r in range(1, 4):
        lo, hi = [z + r * (w - 1) / 4 for z, w in zip(six, pair)]
        c = int(lo * 10**11)
        require(c == int(hi * 10**11) and lo > F(c, 10**11), "composition digits")
        print(f"Long composition T={6 + r} n=2408832  {digits(c, 11)} < R < {digits(c + 1, 11)}")


def ln_bounds(x):
    """For 0 < x <= 3, scale by powers of two and use the atanh series."""
    x = F(x)
    require(0 < x <= 3, "log input")
    if x < 1:
        k = 0
        while x < 1:
            k += 1
            x *= 2
        a, b = ln_bounds(x)
        l, h = ln_bounds(2)
        return a - k * h, b - k * l
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**i / i for i in range(1, 161, 2))
    return lo, lo + 2 * z**161 / (161 * (1 - z * z))


def projection():
    """Yu's converse, by a polynomial residual bound on the integral."""
    eps = F(1, 10**30)
    scale = 10**40
    l, h = ln_bounds(2)
    L = F(int(l * scale), scale)
    require(F(2, 3) < L <= l <= h < L + eps, "log 2 enclosure")
    r = F(23750713, 50000000)
    u0, u1 = 1 - 2 * r, F(1, 3)
    # Approximate N and D over the full interval by polynomials of degree 80.
    num = [F(1, 2 * i + 1) for i in range(81)]
    num[0] -= L / 2
    den = [L / 2] + [F(2, 2 * i - 1) for i in range(1, 81)]
    den[1] -= L / 2
    require(3 * u1**81 / (1 - u1) < eps, "series tails")
    mid, rad = (u0 + u1) / 2, (u1 - u0) / 2

    def change(p):
        # z in [-1,1], u = mid + rad*z
        out = [F(0)]
        for a in reversed(p):
            out = mul(out, [mid, rad])
            out[0] += a
        return out[:-1]

    y, g = change(num), change(den)
    v = []
    for i in range(61):
        coeff = (y[i] - sum(v[j] * g[i - j] for j in range(i))) / g[0]
        v.append(F((coeff * scale) // 1, scale))
    residual = mul(v, g)
    for i, a in enumerate(y):
        residual[i] -= a
    err = 3 * (sum(map(abs, residual)) + 2 * eps * (1 + sum(map(abs, v))))
    require(err < F(1, 10**19), "uniform rational approximation")
    integral = 2 * rad * sum(v[i] / (i + 1) for i in range(0, len(v), 2))
    low = F(int((integral - err) * scale), scale)
    high = F(int((integral + err) * scale) + 1, scale)
    require(0 < low < high < 1, "integral range")
    exp_lo = sum(low**i / factorial(i) for i in range(31))
    exp_hi = sum(high**i / factorial(i) for i in range(31)) + F(2, factorial(31))

    def J(u):
        s = sum(u**i / (i * (2 * i - 1)) for i in range(1, 81))
        return F(3, 2) + u / 2 - (s + eps) / L, F(3, 2) + u / 2 - s / (L + eps)

    a0, a1 = ln_bounds(3)
    j0, j1 = J(u1)
    c0, c1 = a0 / (L + eps) - j1, a1 / L - j0
    al, ah = 1 - exp_hi / (1 + c0), 1 - exp_lo / (1 + c1)
    a = F(475931786634, 10**13)
    b = a + F(1, 10**13)
    require(a < al < ah < b < c0 / (1 + c0), "initial section bracket")
    # Use a finer bracket to keep all entropy arguments small rational numbers.
    a = F(int(al * 10**17), 10**17)
    b = F(int(ah * 10**17) + 1, 10**17)
    require(0 < a < al <= ah < b < F(1, 4), "fine bracket")

    def entropy(x):
        low, high = ln_bounds(x)
        other_low, other_high = ln_bounds(1 - x)
        return (
            (-x * high - (1 - x) * other_high) / (L + eps),
            (-x * low - (1 - x) * other_low) / L,
        )

    lo = entropy(a)[0] - entropy(2 * b)[1] / 2 + a + (1 - b) * J(u0)[0]
    hi = entropy(b)[1] - entropy(2 * a)[0] / 2 + b + (1 - a) * J(u0)[1]
    require(F("1.480063425538") < lo <= hi < F("1.480063425539"), "Yu upper")
    l3 = 3 - F(3, 4) * a1 / L
    h3 = 3 - F(3, 4) * a0 / (L + eps)
    require(F("1.811278124459") < l3 <= h3 < F("1.811278124460"), "three-user entropy")
    print("Converse T=2  C_2 < 1.480063425539")
    print("Converse T=3  C_3 <= 3 - (3/4) log_2(3) < 1.811278124460")


def asymmetric():
    # The 12-by-20 example in the 29 November catalog certificate.
    ab = [
        [0, 3, 5, 10, 20, 24, 39, 43, 53, 58, 60, 63],
        [0, 13, 14, 19, 22, 25, 29, 30, 31, 32, 38, 41, 44, 45, 46, 49, 50, 51, 54, 57],
    ]
    require(exhaust(6, ab) == 240, "asymmetric pair")
    rate("Six-bit pair", 6, 240)
    require(exhaust(2, [[0, 3], [0, 1, 2]]) == 6, "length two")
    # Wiman's 20-bit fibers, grouped by the number of split pairs.
    bins = Counter()
    for j in range(11):
        for r in range(j + 1):
            bins[comb(j, r)] += comb(10, j) * 2 ** (10 - j)
    require(sum(s * h for s, h in bins.items()) == 1 << 20 and max(bins) == 252, "fiber sizes")
    l, h = ln_bounds(2)

    def log_int(i):
        k = i.bit_length() - 1
        a, b = ln_bounds(F(i, 1 << k))
        return k + a / h, k + b / l

    lo, hi = log_int(252)
    for i, count in bins.items():
        a, b = log_int(i)
        lo -= F(i * count, 1 << 20) * b
        hi -= F(i * count, 1 << 20) * a
    require(F("0.256399614088") < lo / 20 < hi / 20 < F("0.256399614089"), "Wiman digits")
    print("Corner T=2  R_1 -> 1 with limiting R_2 > 0.256399614088")


def main():
    require(resource.getrlimit(resource.RLIMIT_AS) == (235_000_000,) * 2, "address space")
    old = audit_seeds()
    pair = interval_catalog()
    asymmetric()
    improvements(old, pair)
    projection()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"{checks} checks, 0 failures, peak RSS {rss} KiB")


if __name__ == "__main__":
    main()
