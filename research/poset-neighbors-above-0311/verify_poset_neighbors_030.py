#!/usr/bin/env python3
"""Integer certificates for consecutive expected ranks, with an independent census."""

import resource

resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from math import factorial, lcm

checks = 0


def require(ok, *info):
    global checks
    checks += 1
    if not ok:
        raise ArithmeticError(info)


q = F(311, 1000)


def scalar_checks():
    s = 1 - q
    g = F(789, 1000)
    # Continuous gap and half-integral offsets for ell >= 10.
    y = (1 - q) / (1 + q)
    require(2 * sum(y**k / k for k in (1, 3, 5, 7, 9)) > F(116, 100))
    e_upper = sum(F(1, factorial(i)) for i in range(7)) + F(8, 7 * factorial(7))
    require(q * e_upper < F(85, 100))
    require(F(1, 2) - F(1, 120) > F(49, 100))
    require(
        F(49, 100)
        - F(3, 40)
        + q * F(3, 17)
        - F(51, 100000)
        - F(51, 100) ** 2 * F(1001, 10000)
        > F(43, 100)
    )
    require(
        1 - g < F(3, 10) * g
        and (1 - g) * 34 + 1 + g - F(86, 100) < F(3, 10) * (34 * g + F(1, 4))
    )
    # Opening and delayed comparisons.
    require(4 - 6 * q > 2 and 2 * (4 - 6 * q) > F(3975, 1000))
    require(2 * (1 + 2 * g) > F(4975, 1000))
    require(2 + 3 * g > F(39, 10))
    require(1 / s < F(1452, 1000) and q * q < F(97, 1000))
    require(2 * F(39, 10) - F(1452, 1000) > F(5975, 1000))
    require(s / 2 >= F(344, 1000))
    c0 = F(344, 1000)
    require(F(1, 2) + c0 * q / 2 > F(544, 1000))
    for t, c in [(0, c0), (F(97, 1000), F(283, 1000)), (F(15, 100), F(246, 1000))]:
        require((s * (s - t) / 2 - q * q) / (q + q * q - q * t) >= c)
        if t:
            require(c0 * 2 >= c * (2 + t))
        require(F(115, 100) * (1 + c) * g > 1)
    for k, H, T, t, c, extra in [
        (5, 3900, 0, 0, 344, 200),
        (5, 4515, 1452, 0, 344, 0),
        (6, 4515 + 789, 1452, 97, 283, 0),
        (7, 6300, 1452, 97, 283, 0),
    ]:
        require(H - T >= 2000)
        lower = H + 344 + extra + F(c * (H - T + t), 1000)
        require(F(115, 100) * lower + 430 - F(15 * T, 100) > 1000 * (k + 1) + 975, k)
    require(6300 - 1452 - 2975 + 1000 >= 2000)
    require(1 + 2 * g > F(5, 2) and e_upper < 3)
    # The old last inequality in isolation, evaluated at the new cutoff.
    v = q * s / (1 + q)
    require((s - q - v) * (1 + v / s) < q and 0 < v < s - q)
    require(F(1001, 1000) / 10 == F(1001, 10000))
    require(F(51, 100) * 100 / 1049 < 1)
    third = F(1, 3)
    require(((1 - third) ** 2 / 2 - third**2) / (third + third**2) == F(1, 4))
    lower = F(2)
    for target in (F(17, 6), F(31, 8), F(497, 96)):
        lower = lower * F(5, 4) + third
        require(lower == target)
    require(lower > 5 and lower / 4 + third > 1)
    # Row 18 at deadlines (1,3,1,3), with the inversion cutoff changed to 1/3.
    require(F(5, 15) == third and sum(j * (j - 1) for j in range(2, 7)) == 70)
    require(F(70, 15) == F(14, 3) < F(4975, 1000))
    print("Scalar inequalities passed")


def lj(x, k):
    return (
        F(5, 2) - q * (x + F(5, 2) + 2 / x) if k == 0 else k - q * x * (1 + 1 / x) ** k
    )


def wait():
    for i in range(100, 1000):
        a, b = F(i, 100), F(i + 1, 100)
        ok = False
        for s in (150, 160, 170, 180, 200, 220, 250, 300, 350, 400, 500):
            t = F(s, 1000)
            for j in (i // 100 + 1, i // 100, i // 100 + 2):

                def val(x):
                    return (
                        j
                        + (1 - t) / 2
                        - q * ((x + F(1, 2)) * (1 + 1 / x) ** j - t) / (1 - t)
                    )

                la = val(a)
                lb = val(b)
                if s == 150:
                    ok = min(la, lb) >= F(43, 100)
                else:
                    for k in (0, *range(2, 15)):
                        ok = min(
                            150 * la + (s - 150) * lj(a, k),
                            150 * lb + (s - 150) * lj(b, k),
                        ) >= s * F(43, 100)
                        if ok:
                            break
                if ok:
                    break
            if ok:
                break
        require(ok, i)
    print("Wait grid 900 cells")


def table():
    H = [0] * 1600

    def values(i):
        return [
            2500 - (311 * (i * i + 2500 * i + 2000000) + 1000 * i - 1) // (1000 * i)
        ] + [
            k * 1000
            - (311 * (i + 1000) ** k + 1000 * i ** (k - 1) - 1) // (1000 * i ** (k - 1))
            for k in range(2, 15)
        ]

    prev = values(1000)
    small = 1000
    for i in range(1000, 10000):
        cur = values(i + 1)
        z = max(map(min, prev, cur))
        small = min(small, z)
        require(z >= 789, i, z)
        if z < 1600:
            H[z] = i + 1
        prev = cur
    for i in range(1, len(H)):
        H[i] = max(H[i], H[i - 1])
    require(small == 789 and H[789] >= 1000)
    print("Gap grid", small, H[789:1600:100])
    return H


def ceildiv(a, b):
    return -(-a // b)


def dp(H):
    row = {0: 0}
    total = 0
    for j in range(1, 34):
        nxt = {}
        for T, old in row.items():
            r = T + 250
            for u in range(789, 1000 * j - T + 1, 3):
                w = min(u + 3, 1000 * (j + 1) - T - u) - 430
                a = 20000 * w - 3000 * (u + r)
                cost = 0
                if a > 0:
                    ell = H[u + 2] if u < 1598 else ceildiv(100 * (u + 3), 16)
                    b = 1000 * r - 311 * ell
                    cost = ceildiv(1000000 * a, 20000 * w)
                    if b >= 0:
                        cost = min(cost, ceildiv(311000 * a, a + 3 * b))
                    elif b >= -689000:
                        cost = min(cost, ceildiv(311000000 * (ell - r), 689 * ell))
                    else:
                        cost = min(
                            cost, 311000 + ceildiv(-689000 * b, 1000 * (u + r) - b)
                        )
                if j == 1:
                    cost += 250000 - 37500000 // (u + 3 - 430)
                require(0 <= cost <= 1250000, j, T, u)
                if old + cost > nxt.get(T + u, -1):
                    nxt[T + u] = old + cost
                total += 1
        row = {}
        best = -1
        for t, v in sorted(nxt.items()):
            if v > best:
                row[t] = best = v
        require(
            best == [589572, 847467, 961181, 967967][min(j, 4) - 1] and best < 975000
        )
        if j <= 4 or j == 33:
            print("Displacement", j, best, len(row), total)
    require(total == 7000633)


def ideals(p):
    items = [0]
    for i, mask in enumerate(p):
        items.extend([j | 1 << i for j in items if not mask & ~j])
    return items


def form(p, mode, z):
    n = len(p)
    rank = list(z[:n])
    votes = z[n : 2 * n - 1]
    gap = z[2 * n - 1 : 3 * n - 2]
    bonus = 0
    base = -sum(v * (1000 * (i + 1) + 975) for i, v in enumerate(rank))
    base += 789 * sum(gap) - 311 * sum(votes)
    base = F(base, 1000)
    for i, g in enumerate(gap):
        rank[i] += g
        rank[i + 1] -= g
    if mode != "x":
        weight = z[-1]
        if mode in ("h", "m"):
            c = {4: 3900, 6: 6300}[n] if mode == "m" or n == 6 else 4515
            rank[-1] += weight
            base -= F(c * weight, 1000)
        elif mode == "b":
            bonus = weight
            base -= F(85 * weight, 100)
        elif mode == "d":
            a = F(115, 100)
            u = F(246, 1000)
            v = a * u + F(15, 100)
            rank[-1] += weight * a * (1 + u)
            rank[0] -= weight * v
            rank[1] -= weight * v
            base += weight * (
                a * (F(344, 1000) + u * F(15, 100)) + v + F(43, 100) - F(898, 100)
            )
    scale = lcm(*(x.denominator for x in [base, *rank]))
    return (
        int(base * scale),
        [int(x * scale) for x in rank],
        [x * scale for x in votes],
        bonus * scale,
    )


# Pascal splits in the multivariate binomial basis.
def positive(poly, depth, stats):
    stats[0] += 1
    zero = (0,) * depth
    todo = [poly]
    while todo:
        f = todo.pop()
        require(f.get(zero, 0) > 0, "constant")
        bad = next((k for k, v in f.items() if v < 0), None)
        if bad is None:
            require(all(v >= 0 for v in f.values()))
            stats[1] += 1
            continue
        stats[2] += 1
        require(stats[2] < 50000, "splits")
        i = max(range(depth), key=bad.__getitem__)
        low = {}
        high = f.copy()
        for k, v in f.items():
            if k[i]:
                t = k[:i] + (k[i] - 1,) + k[i + 1 :]
                high[t] = high.get(t, 0) + v
            else:
                low[k] = v
        todo.extend([high, low])


def prefix(p, mode, restriction, z):
    base, ranks, votes, bonus = form(p, mode, z)
    n = len(p)
    full = (1 << n) - 1
    items = ideals(p)
    moves = {}
    remaining = {}
    for j in items:
        options = []
        remaining[j] = sum(a for i, a in enumerate(ranks) if not j >> i & 1)
        for i, m in enumerate(p):
            if (j >> i) & 1 or m & ~j:
                continue
            add = (j.bit_count() + 1) * ranks[i]
            if i and not j >> (i - 1) & 1:
                add += votes[i - 1]
            options.append(
                (j | 1 << i, add, bonus if i == 1 and j in (0, 1, 5, 9) else 0)
            )
        moves[j] = options

    # One unrestricted slot, subtracting the identity except on the first call.
    def advance(vec, first=False):
        w = {}
        for j, (c, b) in vec.items():
            w[j] = (c, b if first else b + c * remaining[j])
        for j in items:
            if j in w:
                c, b = w[j]
                for k, v, h in moves[j]:
                    u, t = w.get(k, (0, 0))
                    w[k] = (u + c, t + b + c * (v + h if first else v))
        if not first:
            for j, (c, b) in vec.items():
                u, t = w[j]
                if c == u and b == t:
                    del w[j]
                else:
                    w[j] = (u - c, t - b)
        return w

    stats = [0, 0, 0]

    def walk(mask, states, depth):
        if mask == full:
            poly = {k: w[full][1] for k, w in states.items() if full in w}
            positive(poly, depth, stats)
            return
        if mask > restriction:
            outputs = {}
            for key, vec in states.items():
                i = 0
                while vec:
                    outputs[key + (i,)] = vec
                    vec = advance(vec)
                    i += 1
                    require(i <= n + 2)
        else:
            outputs = states
        for a, _, _ in moves[mask]:
            nxt = {}
            for key, vec in outputs.items():
                row = {j: v for j, v in vec.items() if not a & ~j}
                if row:
                    nxt[key] = row
            walk(a, nxt, depth + (mask > restriction))

    walk(0, {(): advance({0: (1, base)}, True)}, 0)
    return stats


# Each tuple gives rank, inversion, gap and optional test weights.
# fmt: off
WEIGHTS = [
    (969516, 1466621, 25426581, 36871515, 297061117, 390364244, 247840407, 0, 0, 0),  # 1 (0, 0, 0, 0) x -1
    (0, 7854935, 14228807, 30499228, 321771353, 340597061, 285048617, 0, 0, 0),  # 2 (0, 0, 0, 1) x -1
    (0, 0, 0, 83333, 833333, 0, 83333, 0, 0, 0),  # 3 (0, 0, 0, 2) x -1
    (0, 0, 0, 32328, 362069, 382184, 223420, 0, 0, 0),  # 4 (0, 0, 0, 3) x -1
    (0, 0, 0, 40698, 0, 436047, 523256, 0, 0, 0),  # 5 (0, 1, 0, 0) x -1
    (0, 0, 0, 43509, 0, 495997, 460494, 0, 0, 0),  # 6 (0, 1, 0, 1) x -1
    (0, 0, 0, 38462, 0, 576923, 384615, 0, 0, 0),  # 7 (0, 1, 0, 3) x -1
    (0, 318274, 3266344, 36968210, 273065639, 304702440, 381679094, 0, 0, 0),  # 8 (0, 0, 1, 0) x -1
    (0, 5652866, 5652866, 61923899, 0, 401546418, 525223951, 0, 0, 0),  # 9 (0, 1, 1, 0) x -1
    (0, 0, 0, 76923, 0, 0, 923077, 0, 0, 0),  # 10 (0, 1, 3, 0) x -1
    (0, 0, 0, 0, 0, 384000, 529600, 0, 0, 0, 86400),  # 11 (0, 0, 1, 1) m -1
    (0, 0, 0, 0, 0, 0, 0, 606061, 0, 0, 393939),  # 12 (0, 0, 1, 2) m -1
    (0, 0, 0, 0, 0, 0, 0, 622222, 0, 0, 377778),  # 13 (0, 0, 1, 3) m -1
    (0, 0, 0, 0, 0, 0, 0, 0, 263158, 350877, 385965),  # 14 (0, 1, 1, 1) m -1
    (0, 0, 0, 0, 0, 427686571, 494904156, 0, 0, 2668680, 74740594),  # 15 (0, 1, 1, 3) m -1
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 468750, 531250),  # 16 (0, 1, 3, 1) m -1
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 461538, 538462),  # 17 (0, 1, 3, 3) m -1
    (0, 0, 0, 66667, 933333, 0, 0, 0, 0, 0),  # 18 (0, 0, 1, 2) x 0
    (0, 0, 0, 0, 930233, 0, 0, 0, 0, 0, 69767),  # 19 (0, 0, 1, 3) h 0
    (0, 0, 0, 26316, 505848, 467836, 0, 0, 0, 0),  # 20 (0, 0, 1, 5) x 0
    (0, 0, 0, 0, 509259, 462963, 0, 0, 0, 0, 27778),  # 21 (0, 0, 1, 7) h 0
    (0, 306807, 2792471, 306807, 51758843, 0, 198011239, 264782891, 482040942, 0, 0, 0, 0),  # 22 (0, 0, 1, 1, 1) x 0
    (0, 0, 203236, 5378979, 17398957, 379795985, 238820222, 224526786, 133875835, 0, 0, 0, 0),  # 23 (0, 0, 1, 1, 2) x 0
    (0, 0, 34840, 12410693, 17730961, 14490576, 0, 203850486, 391749348, 264773014, 94960083, 0, 0, 0, 0, 0),  # 24 (0, 0, 1, 1, 3, 1) x 0
    (0, 0, 571614, 3923040, 11002609, 17138591, 347049298, 178716919, 191831929, 148702344, 101063656, 0, 0, 0, 0, 0),  # 25 (0, 0, 1, 1, 3, 2) x 0
    (0, 0, 765485, 7281139, 15509145, 16317821, 0, 165243911, 373126329, 291538239, 130217931, 0, 0, 0, 0, 0),  # 26 (0, 0, 1, 1, 3, 3) x 0
    (0, 0, 0, 1786545, 11846830, 20538513, 0, 167046871, 313779951, 310334695, 174666595, 0, 0, 0, 0, 0),  # 27 (0, 0, 1, 1, 3, 5) x 0
    (0, 0, 0, 155666, 8964391, 20162135, 0, 129636158, 308189215, 326222597, 206669837, 0, 0, 0, 0, 0),  # 28 (0, 0, 1, 1, 3, 7) x 0
    (0, 0, 0, 0, 8649, 61061, 0, 143187, 787102, 0, 0, 0, 0, 0, 0, 0),  # 29 (0, 0, 1, 1, 3, 9) x 0
    (0, 0, 0, 0, 9034, 56672, 0, 149849, 784445, 0, 0, 0, 0, 0, 0, 0),  # 30 (0, 0, 1, 1, 3, 11) x 0
    (0, 0, 0, 0, 0, 53424, 0, 133003, 768965, 0, 44608, 0, 0, 0, 0, 0),  # 31 (0, 0, 1, 1, 3, 13) x 0
    (0, 0, 0, 0, 0, 51620, 0, 144083, 761045, 0, 43253, 0, 0, 0, 0, 0),  # 32 (0, 0, 1, 1, 3, 15) x 0
    (0, 0, 0, 0, 0, 62906, 0, 0, 392272, 544822, 0, 0, 0, 0, 0, 0),  # 33 (0, 0, 1, 1, 3, 19) x 0
    (0, 0, 0, 0, 0, 55449, 0, 0, 417860, 526691, 0, 0, 0, 0, 0, 0),  # 34 (0, 0, 1, 1, 3, 23) x 0
    (0, 0, 0, 0, 0, 69191, 0, 0, 526110, 404700, 0, 0, 0, 0, 0, 0),  # 35 (0, 0, 1, 1, 3, 27) x 0
    (0, 0, 0, 0, 0, 57278, 0, 0, 532843, 409879, 0, 0, 0, 0, 0, 0),  # 36 (0, 0, 1, 1, 3, 31) x 0
    (0, 0, 0, 0, 0, 47656, 0, 225261, 0, 83263, 643819, 0, 0, 0, 0, 0),  # 37 (0, 0, 1, 1, 5, 1) x 0
    (0, 0, 0, 675710, 9969716, 11440407, 360353218, 315242160, 132960685, 107819348, 61538756, 0, 0, 0, 0, 0),  # 38 (0, 0, 1, 1, 5, 2) x 0
    (0, 0, 0, 26986, 10810882, 8544801, 310178489, 291356323, 189135763, 126147086, 63799670, 0, 0, 0, 0, 0),  # 39 (0, 0, 1, 1, 5, 3) x 0
    (0, 0, 0, 0, 0, 35887, 178887, 417236, 0, 54287, 313702, 0, 0, 0, 0, 0),  # 40 (0, 0, 1, 1, 5, 5) x 0
    (0, 0, 0, 0, 0, 31082, 218271, 467152, 0, 46900, 236594, 0, 0, 0, 0, 0),  # 41 (0, 0, 1, 1, 5, 7) x 0
    (0, 0, 0, 0, 5539, 47508, 0, 323787, 623166, 0, 0, 0, 0, 0, 0, 0),  # 42 (0, 0, 1, 1, 5, 9) x 0
    (0, 0, 0, 0, 0, 42523, 0, 330590, 582068, 0, 44820, 0, 0, 0, 0, 0),  # 43 (0, 0, 1, 1, 5, 11) x 0
    (0, 0, 0, 0, 7057, 46254, 0, 315623, 631066, 0, 0, 0, 0, 0, 0, 0),  # 44 (0, 0, 1, 1, 5, 13) x 0
    (0, 0, 0, 0, 0, 45238, 0, 317056, 605987, 0, 31720, 0, 0, 0, 0, 0),  # 45 (0, 0, 1, 1, 5, 15) x 0
    (0, 0, 0, 0, 0, 109690, 0, 581103, 0, 309207, 0, 0, 0, 0, 0, 0),  # 46 (0, 0, 1, 1, 5, 21) x 0
    (0, 0, 0, 0, 0, 99466, 0, 608673, 0, 291862, 0, 0, 0, 0, 0, 0),  # 47 (0, 0, 1, 1, 5, 23) x 0
    (0, 0, 0, 0, 0, 121339, 0, 878661, 0, 0, 0, 0, 0, 0, 0, 0),  # 48 (0, 0, 1, 1, 5, 29) x 0
    (0, 0, 0, 0, 0, 110169, 0, 889831, 0, 0, 0, 0, 0, 0, 0, 0),  # 49 (0, 0, 1, 1, 5, 31) x 0
    (0, 0, 0, 0, 0, 39504, 0, 296308, 0, 74573, 589614, 0, 0, 0, 0, 0),  # 50 (0, 0, 1, 1, 7, 1) x 0
    (0, 0, 0, 421077, 4134845, 12124865, 365929249, 224090685, 208160004, 102982918, 82156357, 0, 0, 0, 0, 0),  # 51 (0, 0, 1, 1, 7, 2) x 0
    (0, 0, 0, 0, 9122, 165304, 0, 2146461, 3111665, 2009994, 2557454, 0, 0, 0, 0, 0),  # 52 (0, 0, 1, 1, 7, 3) x 0
    (0, 0, 0, 0, 0, 29313, 220413, 484153, 0, 45860, 220261, 0, 0, 0, 0, 0),  # 53 (0, 0, 1, 1, 7, 5) x 0
    (0, 0, 0, 0, 0, 46302, 0, 345846, 607852, 0, 0, 0, 0, 0, 0, 0),  # 54 (0, 0, 1, 1, 7, 9) x 0
    (0, 0, 0, 0, 0, 38604, 0, 363154, 598242, 0, 0, 0, 0, 0, 0, 0),  # 55 (0, 0, 1, 1, 7, 11) x 0
    (0, 0, 0, 0, 0, 40313, 0, 311752, 647935, 0, 0, 0, 0, 0, 0, 0),  # 56 (0, 0, 1, 1, 7, 13) x 0
    (0, 0, 0, 0, 0, 42257, 0, 347941, 609802, 0, 0, 0, 0, 0, 0, 0),  # 57 (0, 0, 1, 1, 7, 15) x 0
    (0, 0, 0, 0, 0, 20373, 0, 201297, 441299, 337032, 0, 0, 0, 0, 0, 0),  # 58 (0, 0, 1, 1, 7, 23) x 0
    (0, 0, 0, 0, 0, 27633, 174008, 385499, 412859, 0, 0, 0, 0, 0, 0, 0),  # 59 (0, 0, 1, 1, 7, 31) x 0
    (0, 0, 0, 0, 0, 0, 192528, 491100, 0, 48418, 231993, 0, 0, 0, 0, 0, 35960),  # 60 (0, 0, 1, 1, 7, 7) h 0
    (0, 0, 0, 23842, 4100763, 5535603, 165078559, 335064947, 168314594, 66228394, 35430953, 0, 0, 0, 0, 0, 220222346),  # 61 (0, 0, 1, 1, 7, 7) b 1
    (0, 0, 0, 0, 0, 0, 201672, 493938, 0, 68973, 212103, 0, 0, 0, 0, 0, 23314),  # 62 (0, 0, 1, 1, 7, 7) d 1
    (0, 0, 0, 1295981, 19600052, 4028636, 0, 607660259, 211042686, 145619142, 10753244, 0, 0, 0, 0, 0),  # 63 (0, 0, 1, 1, 7, 7) x 3
]
# fmt: on


# Exhaustive search after stripping forced ends and skipping symmetric pairs.
def orders(n):
    def generate(p, ideals, ties, maxima):
        i = len(p)
        if i == n:
            if not ties and maxima.bit_count() >= 2:
                yield p
            return
        for s in ideals:
            if i >= 1 and s < p[-1]:
                continue
            if (s >> 1) & ~s & ties:
                continue
            tied = (ties & ~(s ^ (s >> 1))) | (
                (1 << (i - 1)) if i and s == p[-1] else 0
            )
            if i + 1 == n and tied:
                continue
            if i == 1 and s:
                continue
            if i + 1 < n:
                extra = tuple(t | 1 << i for t in ideals if not s & ~t)
                nxt = ideals + extra
            else:
                nxt = ()
            yield from generate(p + (s,), nxt, tied, (maxima & ~s) | 1 << i)

    yield from generate((), (0,), 0, 0)


def count_near(p):
    n = len(p)
    full = (1 << n) - 1
    layer = [0]
    forward = {0: 1}
    arcs = []
    for size in range(n):
        later = []
        for j in layer:
            u = forward[j]
            free = full ^ j
            while free:
                bit = free & -free
                free -= bit
                i = bit.bit_length() - 1
                if p[i] & ~j:
                    continue
                k = j | bit
                if k not in forward:
                    later.append(k)
                    forward[k] = 0
                forward[k] += u
                arcs.append((j, k, i, u, size + 1))
        layer = later
    suffix = {full: 1}
    a = [0] * n
    for j, k, i, u, h in reversed(arcs):
        c = suffix[k]
        suffix[j] = suffix.get(j, 0) + c
        a[i] += h * u * c
    e = forward[full]
    require(e == suffix[0] and 2 * sum(a) == e * n * (n + 1), p)
    order = sorted(range(n), key=a.__getitem__)
    if len(set(a)) < n:
        return None
    prev = [0] * n
    for i, j in zip(order, order[1:]):
        prev[j] = 1 << i
    v = [0] * n
    for j, k, i, u, h in arcs:
        if prev[i] and not prev[i] & j:
            v[i] += u * suffix[k]
    return e, max(min(b, e - b) for b in v)


def census(n):
    total = tied = eq = 0
    best = (1, 1)
    word = None
    for p in orders(n):
        total += 1
        data = count_near(p)
        if data is None:
            tied += 1
            continue
        e, b = data
        require(3 * b >= e, p, e, b)
        if 3 * b == e:
            eq += 1
        elif b * best[1] < best[0] * e:
            best, word = (b, e), p
    return total, tied, eq, best, word


CENSUS = [
    (1, 0, 1, (1, 1), None),
    (3, 2, 0, (2, 5), (0, 0, 1, 3)),
    (16, 3, 0, (4, 11), (0, 0, 1, 1, 7)),
    (108, 24, 1, (5, 14), (0, 0, 1, 3, 5, 15)),
    (940, 148, 1, (14, 39), (0, 0, 1, 1, 7, 7, 31)),
    (10504, 1429, 1, (16, 45), (0, 0, 1, 3, 5, 11, 23, 63)),
    (150673, 13637, 2, (30, 85), (0, 0, 1, 3, 5, 11, 21, 43, 127)),
]


def expected_rows():
    # The prefix cases in the order of the proof.
    for t in (0, 1):
        p = (0, t, 0)
        for mask in ideals(p):
            if not mask & 4:
                yield p + (mask,), "x", -1
    for p in [(0, 0, 1), (0, 1, 1), (0, 1, 3)]:
        yield p + (0,), "x", -1
    for p in [(0, 0, 1), (0, 1, 1), (0, 1, 3)]:
        for i in ideals(p):
            if 0 < i < 4:
                yield p + (i,), "m", -1
    for i in (2, 3, 5, 7):
        yield (0, 0, 1, i), "h" if i in (3, 7) else "x", 0
    for i in (1, 2):
        yield (0, 0, 1, 1, i), "x", 0
    for i in (3, 5, 7):
        p = (0, 0, 1, 1, i)
        for j in ideals(p):
            if j and not (i == j == 7):
                yield p + (j,), "x", 0
    p = (0, 0, 1, 1, 7, 7)
    for mode, r in (("h", 0), ("b", 1), ("d", 1), ("x", 3)):
        yield p, mode, r


def prefix_tests():
    cases = list(expected_rows())
    require(len(cases) == len(WEIGHTS) == 63)
    stats = []
    for (p, mode, r), z in zip(cases, WEIGHTS):
        require(len(z) == 3 * len(p) - 2 + (mode != "x") and min(z) >= 0)
        stats.append(prefix(p, mode, r, z))
    for start, end in (
        (0, 7),
        (7, 10),
        (10, 17),
        (17, 21),
        (21, 23),
        (23, 36),
        (36, 49),
        (49, 59),
        (59, 63),
    ):
        sums = tuple(map(sum, zip(*stats[start:end])))
        require(sums[0] + sums[2] == sums[1])
        print("Prefix rows", start + 1, end, "orders, leaves, splits", sums)
    totals = tuple(map(sum, zip(*stats)))
    require(totals == (1549, 3565, 2016))
    print("Prefix totals", totals)


def main():
    scalar_checks()
    wait()
    dp(table())
    prefix_tests()
    require(count_near((0, 0, 1)) == (3, 1))
    for n, reference in enumerate(CENSUS, 3):
        data = census(n)
        require(data == reference, n, data)
        print("Census", n, data)
    print(
        "exact checks",
        checks,
        "failures",
        0,
        "peak RSS (KiB on Linux)",
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    )


if __name__ == "__main__":
    main()
