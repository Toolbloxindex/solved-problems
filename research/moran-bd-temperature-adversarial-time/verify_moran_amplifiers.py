"""Exact certificates for the finite examples and polynomial comparisons."""

import resource
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial, lcm

resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))


def check(ok, message):
    if not ok:
        raise ValueError(message)


def add(*polys):
    result = {}
    for p in polys:
        for i, v in p.items():
            result[i] = result.get(i, 0) + v
    return {i: v for i, v in result.items() if v}


def mul(*polys):
    result = {0: 1}
    for p in polys:
        out = {}
        for i, v in result.items():
            for j, w in p.items():
                out[i + j] = out.get(i + j, 0) + v * w
        result = {i: v for i, v in out.items() if v}
    return result


def times(k, p):
    return {i: k * v for i, v in p.items() if k * v}


def neg(p):
    return times(-1, p)


def poly_det(rows):
    # Partial permutations, with signs from the new inversions.
    terms = {0: {0: 1}}
    for row in rows:
        layer = {}
        for used, old in terms.items():
            for j, entry in enumerate(row):
                bit = 1 << j
                if used & bit or not entry:
                    continue
                p = mul(old, entry)
                if (used >> j).bit_count() & 1:
                    p = neg(p)
                key = used | bit
                layer[key] = add(layer.get(key, {}), p)
        terms = layer
    return terms[(1 << len(rows)) - 1]


def project(p, order):
    return {i // 32: v for i, v in p.items() if i % 32 == order}


def three_sites(reverse):
    # Base 32 digits (from least significant) encode z, x, a, b, c, d.
    z, x, a, b, c, d = ({32**i: 1} for i in range(6))
    one = {0: 1}
    s = add(a, b, c, d)
    r = add(one, x)
    clockwise = [a, add(a, b), add(a, b, c)]
    if reverse:
        clockwise[1], clockwise[2] = clockwise[2], clockwise[1]
    w = [[{} for j in range(3)] for i in range(3)]
    for i, f in enumerate(clockwise):
        w[i][(i + 1) % 3] = f
        w[i][(i + 2) % 3] = add(s, neg(f))
    temp = [add(*col) for col in zip(*w)]
    rows = [[{} for j in range(6)] for i in range(6)]
    rhs = [{}] * 3 + [mul(r, v) for v in temp]
    for i in range(3):
        rows[i][i] = add(mul(r, s), temp[i], mul(z, s, add(r, {0: 2})))
        rows[i + 3][i + 3] = add(mul(r, temp[i]), s, mul(z, s, add(times(2, r), one)))
        for j in range(3):
            if i != j:
                rate = w[i][3 - i - j]
                rows[i][j + 3] = neg(mul(r, rate))
                rows[i + 3][j] = neg(rate)
    aug = [row + [v] for row, v in zip(rows, rhs)]
    det = poly_det(rows)
    uniform = poly_det(aug + [[{0: -1}] * 3 + [{}] * 4])
    heat = poly_det(aug + [[neg(v) for v in temp] + [{}] * 4])
    den, den1 = project(det, 0), project(det, 1)
    f, f1 = project(uniform, 0), project(uniform, 1)
    h = project(heat, 0)
    r, s = project(r, 0), project(s, 0)
    r2 = mul(r, r)
    geom = add(one, r, r2)
    target = times(3, mul(r2, den))
    temperature_gap = add(mul(s, target), neg(mul(geom, h)))
    uniform_gap = add(target, neg(mul(geom, f)))
    time_gap = add(mul(geom, add(mul(f, den1), neg(mul(f1, den)))),
                   neg(times(3, mul(add(geom, r), den, f))))
    for p in (temperature_gap, time_gap if reverse else uniform_gap):
        check(p and min(p.values()) > 0, "negative coefficient at order three")
    for digit in (2, 3):
        check(any(i == 7 * 32**digit for i in temperature_gap), "missing pure power")
    print("order 3", int(reverse), "coefficient counts", len(temperature_gap),
          len(time_gap if reverse else uniform_gap))


def normalize(rows):
    return [[Q(v, sum(row)) for v in row] for row in rows]


def graph(n, edges):
    w = [[0] * n for i in range(n)]
    for i, j, weight in edges:
        w[i][j] = w[j][i] = weight
    return normalize(w)


def complete(n, loops=False):
    return normalize([[int(i != j or loops) for j in range(n)] for i in range(n)])


def path(t):
    return graph(4, [(0, 1, 1 - t), (1, 2, t), (2, 3, 1 - t)])


def barbell():
    edges = [(i, j, 1) for i in range(8) for j in range(i) if i // 4 == j // 4]
    return graph(8, edges + [(0, 4, 1)])


def validate(w, loops):
    n = len(w)
    for i, row in enumerate(w):
        check(len(row) == n and min(row) >= 0 and sum(row) == 1, "invalid row")
        check(row[i] == (Q(1, n) if loops else 0), "invalid diagonal")
        reach = {i}
        for step in range(n):
            reach |= {j for u in reach for j, p in enumerate(w[u]) if p}
        check(len(reach) == n, "connectivity")


def quotient(w, key, loops=False):
    validate(w, loops)
    n = len(w)
    top = (1 << n) - 1
    groups = {}
    for mask in range(1, top):
        groups.setdefault(key(mask), []).append(mask)
    at = {m: i for i, group in enumerate(groups.values()) for m in group}
    d = len(groups)
    at[0], at[top] = d, d + 1
    den = lcm(*(p.denominator for row in w for p in row))
    edges = [(i, j, int(den * p)) for i, row in enumerate(w)
             for j, p in enumerate(row) if p]
    rates = []
    for group in groups.values():
        reference = None
        for mask in group:
            data = [[0] * (d + 2) for bit in range(2)]
            for i, j, rate in edges:
                bit = (mask >> i) & 1
                if bit != (mask >> j) & 1:
                    data[bit][at[mask ^ (1 << j)]] += rate
            item = (mask.bit_count(), data)
            if reference is None:
                reference = item
            check(reference == item, "invalid lumping")
        rates.append(reference)
    temp = [sum(col) for col in zip(*w)]
    return n, den, rates, [at[1 << i] for i in range(n)], temp


def system(chain, r):
    n, den, rates, starts, temp = chain
    matrix, rhs, clock = [], [], []
    for i, (k, (down, up)) in enumerate(rates):
        v = [r.denominator * a + r.numerator * b for a, b in zip(down, up)]
        row = [-x for x in v[:-2]]
        row[i] += sum(v)
        matrix.append(row)
        rhs.append(v[-1])
        clock.append(den * ((n - k) * r.denominator + k * r.numerator))
    return matrix, rhs, clock


def exact(a, b):
    q, remainder = divmod(a, b)
    check(remainder == 0, "nonintegral elimination")
    return q


def linear(matrix, rhs):
    n = len(rhs)
    mult = lcm(*(v.denominator for v in rhs))
    rows = [row + [int(v * mult)] for row, v in zip(matrix, rhs)]
    prev = 1
    for i, pivot in enumerate(rows):
        p = pivot[i]
        check(p > 0, "principal minor")
        for row in rows[i + 1:]:
            m = row[i]
            for j in range(i + 1, n + 1):
                row[j] = exact(p * row[j] - m * pivot[j], prev)
        prev = p
    sol = [0] * n
    for i in reversed(range(n)):
        row = rows[i]
        rest = sum(row[j] * sol[j] for j in range(i + 1, n) if row[j])
        sol[i] = exact(row[n] * prev - rest, row[i])
    common = mult * prev
    for row, v in zip(matrix, rhs):
        lhs = sum(c * x for c, x in zip(row, sol) if c)
        residue = Q(lhs - int(v * common), common)
        check(residue.numerator == 0 and residue.denominator == 1, "nonzero residual")
    return [Q(v, common) for v in sol], prev


def probability(chain, r):
    matrix, rhs, clock = system(chain, r)
    p, det = linear(matrix, rhs)
    return p, det, matrix, clock


def solve(chain, r):
    n, den, rates, starts, temp = chain
    p, det, matrix, clock = probability(chain, r)
    u, det2 = linear(matrix, [c * a for c, a in zip(clock, p)])
    check(det == det2 and 0 < min(p) <= max(p) < 1 and min(u) > 0, "solution")
    single = [p[i] for i in starts]
    uniform = Q(sum(single), n)
    heat = Q(sum(v * t for v, t in zip(single, temp)), n)
    time = Q(sum(u[i] for i in starts), sum(single))
    return uniform, heat, time, single


def example(label, chain, r):
    n = chain[0]
    reference = []
    for flag in (False, True):
        base = quotient(complete(n, flag), int.bit_count, flag)
        a, t, z, v = solve(base, r)
        target = Q(r**(n - 1), sum(r**i for i in range(n)))
        check(a == t == target and v == [a] * n, "complete probability")
        reference.append(z)
    short, long = reference
    check(n * short == (n - 1) * long, "complete time")
    inv = Q(1, r)
    closed = Q(n - 1, r - 1) * sum(
        (Q(1, k) + Q(r, n - k)) * Q(1 - inv**k, 1 - inv**n) * (1 - inv**(n - k))
        for k in range(1, n))
    check(short == closed, "size recurrence")
    a, t, z, v = solve(chain, r)
    print(label, "states", len(chain[2]), "r", r, "K", target, short, long)
    print("uniform", a, "temperature", t, "time", z)
    print("distinct singleton values", *sorted(set(v)))
    check(min(v) < target < a, "uniform comparison")
    if label == "clock":
        check(t < target and short < z < long, "clock example")
        check((a, target) == (Q(9137, 17034), Q(8, 15)), "diamond values")
        check((short, z, long) == (Q(83, 10), Q(8208836713, 830078176), Q(166, 15)),
              "diamond times")
    else:
        check(t > target and z > long, "temperature example")
    if label == "path":
        check(v == [Q(5, 9), Q(879, 1696), Q(879, 1696), Q(5, 9)], "path vector")
        check((a, t) == (Q(16391, 30528), Q(18149, 33920)), "path values")
    if label == "barbell":
        bridge = 2759051762728212316062880522666769862898989
        ordinary = 3399124432761745409261542353190211454088050
        den = 9193829275213557633556968430358561056638821
        check(v == [Q(bridge, den), *([Q(ordinary, den)] * 3)] * 2, "barbell vector")
        check(t == Q(5 * bridge + 11 * ordinary, 16 * den) and target == Q(2187, 6305),
              "barbell values")


def bar_key(m):
    return tuple(sorted(((m >> j & 1, ((m >> j) & 14).bit_count()) for j in (0, 4))))


def path_key(m):
    return min(m, sum(((m >> j) & 1) << (3 - j) for j in range(4)))


def small_examples():
    example("path", quotient(path(Q(1, 10)), path_key), Q(2))
    example("barbell", quotient(barbell(), bar_key), Q(3, 2))
    masks = [72, 112, 176, 65, 134, 134, 11, 52]
    rows = [[(m >> i) & 1 for i in range(8)] for m in masks]
    check(rows == list(map(list, zip(*rows))), "symmetry")
    example("second", reduce_graph(normalize(rows)), Q(3, 2))
    w = normalize([[0, 1, 1], [1, 0, 9999], [1, 9999, 0]])
    a, t, z, v = solve(reduce_graph(w), Q(4))
    b, tb, zb, vb = solve(quotient(complete(3), int.bit_count), Q(4))
    check(a < b == Q(16, 21) and z < zb == Q(25, 7), "fast suppressor")
    check(a == Q(27996290740, 83595135971) and z == Q(5978981859115957668626,
                                                      1755265298320461156405),
          "fast suppressor values")
    print("fast suppressor", a, z)
    diamond = graph(4, [(i, j, 1) for i in range(4) for j in range(i) if (i, j) != (3, 2)])
    chain = reduce_graph(diamond)
    example("clock", chain, Q(2))
    base = quotient(complete(4), int.bit_count)
    comparisons = [[], [], []]
    for x in range(2 * (len(chain[2]) + 3) + 1):
        d, f, g = raw_sums(chain, x + 1)
        a, b, c = raw_sums(base, x + 1)
        comparisons[0].append(a * f - b * d)
        comparisons[1].append(g * a * b - c * d * f)
        comparisons[2].append(4 * c * d * f - 3 * g * a * b)
    for data in comparisons:
        check(positive(data) and data[1] > 0, "diamond coefficient sign")
    print("diamond strict comparisons for all beneficial fitnesses")


def interpolate(points):
    # Newton interpolation, returned in the power basis.
    xs = [x for x, y in points]
    ys = [y for x, y in points]
    result = {}
    basis = {0: 1}
    for k, x in enumerate(xs):
        result = add(result, times(ys[0], basis))
        basis = mul(basis, {0: -x, 1: 1})
        ys = [Q(ys[j + 1] - ys[j], xs[j + k + 1] - xs[j])
              for j in range(len(ys) - 1)]
    return result


def comparison(chain, x):
    r = 1 + x
    n, den, rates, starts, temp = chain
    p, det, matrix, clock = probability(chain, r)
    geom = sum(r**i for i in range(n))
    gap = geom * sum(p[i] * t for i, t in zip(starts, temp)) - n * r**(n - 1)
    return Q(det * gap, (den * r.denominator)**len(rates))


def bar_certificate():
    chain = quotient(barbell(), bar_key)
    degree = len(chain[2]) + chain[0] - 1
    poly = interpolate([(x, comparison(chain, Q(x))) for x in range(degree + 1)])
    signs = [poly[j] > 0 for j in sorted(poly)]
    changes = sum(u != v for u, v in zip(signs, signs[1:]))
    check(changes == 2, "barbell sign changes")
    for x, sign in ((Q(1, 5), -1), (Q(1, 4), 1), (Q(4, 5), 1), (Q(9, 10), -1)):
        check(sign * sum(v * x**i for i, v in poly.items()) > 0, "barbell bracket")
    print("barbell sign changes", changes, "both roots bracketed")


def path_certificate():
    samples = []
    for j in range(1, 11):
        t = Q(j, 11)
        chain = quotient(path(t), path_key)
        p = interpolate([(x, comparison(chain, Q(x))) for x in range(12)])
        samples.append((t, p))
    columns = [interpolate([(t, p.get(i, 0)) for t, p in samples]) for i in range(12)]
    coeff = {}
    for i, p in enumerate(columns):
        for j, v in p.items():
            for h in range(2 * (9 - j) + 1):
                k = i + j + h
                coeff[k] = coeff.get(k, 0) + v * 3**(9 - j) * comb(2 * (9 - j), h)
    check(set(coeff) == set(range(3, 26)) and min(coeff.values()) == 46656, "path sign")
    print("path positive coefficients", len(coeff), "minimum", min(coeff.values()))


def unlabelled(n, directed):
    edges = [(i, j) for i in range(n) for j in range(n) if i < j or (directed and i > j)]
    seen = set()
    for mask in range(1 << len(edges)):
        if mask in seen:
            continue
        w = [[0] * n for i in range(n)]
        for k, (i, j) in enumerate(edges):
            if (mask >> k) & 1:
                w[i][j] = 1
                if not directed:
                    w[j][i] = 1
        for perm in permutations(range(n)):
            seen.add(sum(w[perm[i]][perm[j]] << k for k, (i, j) in enumerate(edges)))
        reach = [sum(v << j for j, v in enumerate(row)) for row in w]
        for j in range(n):
            for i in range(n):
                if (reach[i] >> j) & 1:
                    reach[i] |= reach[j]
        if min(reach) == (1 << n) - 1:
            yield normalize(w)


def raw_sums(chain, r):
    p, det, matrix, clock = probability(chain, r)
    u, det2 = linear(matrix, [c * a for c, a in zip(clock, p)])
    check(det == det2, "time determinant")
    starts = chain[3]
    f = sum(p[i] for i in starts) * det
    g = sum(u[i] for i in starts) * det**2
    check(f.denominator == g.denominator == 1, "Cramer numerator")
    return det, f.numerator, g.numerator


def reduce_graph(w):
    n = len(w)
    autos = [p for p in permutations(range(n))
             if all(w[i][j] == w[p[i]][p[j]] for i in range(n) for j in range(n))]

    def key(m):
        return min(sum(((m >> j) & 1) << p[j] for j in range(n)) for p in autos)

    return quotient(w, key)


def positive(data):
    # Consecutive integer abscissae, clearing all divided difference denominators.
    den = lcm(*(v.denominator for v in data))
    diff = [int(v * den) for v in data]
    total = factorial(len(data) - 1)
    result = {}
    basis = {0: 1}
    for x in range(len(data)):
        result = add(result, times(diff[0] * (total // factorial(x)), basis))
        basis = mul(basis, {0: -x, 1: 1})
        diff = [v - u for u, v in zip(diff, diff[1:])]
    return all(c >= 0 for c in result.values())


def all_fitness(n, directed, expected):
    complete_chain = quotient(complete(n), int.bit_count)
    refs = [raw_sums(complete_chain, 1 + x) for x in range(2 * ((1 << n) + n - 3) + 1)]
    counts = [0] * 3
    for w in unlabelled(n, directed):
        if all(sum(col) == 1 for col in zip(*w)):
            counts[0] += 1
            continue
        chain = reduce_graph(w)
        degree = len(chain[2]) + n - 1
        heat, prob, speed = [], [], []
        for x in range(degree + 1):
            p, det, matrix, clock = probability(chain, 1 + x)
            starts = chain[3]
            f = sum(p[i] for i in starts) * det
            h = sum(p[i] * t for i, t in zip(starts, chain[4])) * det
            dk, fk, gk = refs[x]
            heat.append(fk * det - h * dk)
            prob.append(fk * det - f * dk)
        check(positive(heat), "temperature polynomial")
        if positive(prob):
            counts[1] += 1
            continue
        for x in range(2 * degree + 1):
            dk, fk, gk = refs[x]
            det, f, g = raw_sums(chain, 1 + x)
            speed.append(g * dk * fk - gk * det * f)
        check(positive(speed), "time polynomial")
        counts[2] += 1
    check(counts == expected, "enumeration totals")
    print("all fitness", n, "directed" if directed else "undirected", counts)


def identities():
    # r = 1 + x, y is the excess of a reproductive value over its minimum.
    one, x, y = {0: 1}, {1: 1}, {32: 1}
    r, h = add(one, x), add(one, y)
    denom = add(one, mul(x, h))
    loss = add(denom, neg(one))
    gain = mul(r, add(one, neg(denom)))
    check(loss == mul(x, h), "loss multiplier")
    check(add(gain, mul(denom, x, h)) == mul(x, x, h, y), "drift remainder")
    # Temperature tangent gap after clearing (r + 1)^2 (r + T).
    temp = y
    rp = add(r, one)
    gap = add(mul(r, rp, add(r, temp)), mul(r, r, add(temp, neg(one)), add(r, temp)),
              neg(mul(rp, rp, r, temp)))
    check(gap == mul(r, r, add(temp, neg(one)), add(temp, neg(one))), "tangent identity")
    # The path weight is in (0,1).
    check(add(times(3, mul(r, r)), neg(x)) == {0: 3, 1: 5, 2: 3}, "path parameter")
    print("symbolic identities OK")


def duality():
    # Bits 1 and 2 represent the parent and target, respectively.
    # Check intersection duality for both deterministic maps.
    for seed in range(4):
        for ancestors in range(4):
            moved = (ancestors & 1) | ((ancestors & 2) >> 1)
            enlarged = ancestors | moved
            copied = (seed & 1) * 3
            selected = seed | copied
            check(bool(copied & ancestors) == bool(seed & moved), "copy dual")
            check(bool(selected & ancestors) == bool(seed & enlarged), "selection dual")
    # The unnormalized reference weights on 00, 10, 01, 11 are 1, x, x, x^2.
    net = [{} for j in range(4)]
    for source in (2, 3):
        for target, degree in ((1, 0), (3, 1)):
            flow = {source.bit_count() + degree: 1}
            net[source] = add(net[source], neg(flow))
            net[target] = add(net[target], flow)
    check(net == [{}, {1: 1, 2: 1}, {1: -1, 2: -1}, {}], "reference flux")
    print("intersection duality and local flux OK")


if __name__ == "__main__":
    identities()
    duality()
    small_examples()
    three_sites(False)
    three_sites(True)
    bar_certificate()
    path_certificate()
    all_fitness(4, True, [6, 55, 22])
    all_fitness(5, False, [2, 0, 19])
