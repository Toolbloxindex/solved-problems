"""Finite certificates and small independent tests for ONLINE_MATCHING_RESULTS.md."""
import resource

resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import factorial


checks = 0


def require(condition, detail):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(detail)


def finite_bound(m):
    """The finite first-moment proof. All comparisons use rational arithmetic."""
    require(isinstance(m, int) and m >= 1000, "parameter range")
    n, k = m**8, m**6
    d, e, b = Q(1, m), Q(1, m**2), Q(1, m**4)
    require(0 < k < n and Q(k, n) == e, "reserve")
    sets = 4 * n * (2 * n + 1)
    times = 4 * n * n + 1
    events = sets * (2 * (times + 1) + 2 * (n - k))
    require(2 * events <= 1024 * n**4, "union count")
    r = Q(m**2, 288)
    require((e * n)**2 / (2 * (4 * n) * 6**2) >= r, "free counts")
    require((e * (k + 1))**2 / (2 * (k + 1)) >= r, "reserve counts")
    require(1024 * n**4 * factorial(100) <= b * r**100, "tail")
    require(0 < d - 2 * e < 1, "division")
    eta = 2 * e + (e + b) / (d - 2 * e)
    require(eta <= 2 * d, "prefix bound")
    end_product = d + Q(1, n) + eta + b
    cross = (1 - end_product - 2 * (eta + b)) / 2
    require(0 < cross < 1, "cross fraction")
    upper = 1 - cross / 2 + Q(k, n)
    # Variables are ratio, cross fraction, left sum, right sum, end product.
    # Every row is an upper inequality, with the RHS as the sixth entry.
    rows = (
        (1, Q(1, 2), 0, 0, 0, 1 + Q(k, n)),
        (0, -1, 1, 0, 0, eta + b),
        (0, -1, 0, 1, 0, eta + b),
        (0, 0, -1, -1, -1, -1),
        (0, 0, 0, 0, 1, end_product),
    )
    multipliers = (1,) + (Q(1, 4),) * 4
    require(all(x >= 0 for x in multipliers), "dual signs")
    combined = tuple(sum(w * a for w, a in zip(multipliers, col))
                     for col in zip(*rows))
    require(combined == (1, 0, 0, 0, 0, upper), "dual certificate")
    require(upper == Q(3, 4) + e + (d + Q(1, n) + 3 * (eta + b)) / 4,
            "restoration algebra")
    require(upper < Q(3, 4) + 2 * d, "upper comparison")
    # Ranking uses m by m bins. The bound is on the loss from the two
    # sets of crossing points, with additive L1 discrepancy on each grid.
    cell = Q(n, m * m)
    require(cell == m**6 and m**3 * m**3 == cell, "grid scale")
    twice_cross = (m**2 + 2 * m) * cell + 2 * m**2 * m**3
    lower = 1 - twice_cross / (4 * n)
    require(lower == Q(3, 4) - d / 2 - d**3 / 2, "grid algebra")
    require(lower >= Q(3, 4) - d, "lower comparison")
    return n, upper, lower


def uniform_comparisons():
    # The worst endpoint for each comparison is d=1/1000.
    # Clearing the tail inequality leaves m^164 on the right.
    require(1001**32 < 2 * 1000**32, "intermediate sizes")
    require(2048 * factorial(100) * 288**100 <= 1000**164, "uniform tail")
    d = Q(1, 1000)
    require(2 * d + (1 + d**2) / (1 - 2 * d) <= 2, "uniform eta/d")
    require(d + (1 + d**7 + 3 * (2 + d**3)) / 4 < 2, "uniform error/d")
    require(d**2 <= 1, "uniform Ranking comparison")


def greedy(n, probe, left, right, masks):
    """Map label pairs to role pairs, then scan. Roles below n are hubs."""
    m = 2 * n
    free = [(1 << m) - 1] * 2
    first = [[len(probe)] * n for _ in range(2)]
    cross = [0, 0]
    matches = 0
    history = [tuple(free)]
    for t, (a, b) in enumerate(probe):
        u, v = left[a], right[b]
        if u < n and v < n:
            if (free[1] >> v) & 1:
                first[0][u] = min(first[0][u], t)
            if (free[0] >> u) & 1:
                first[1][v] = min(first[1][v], t)
            exists = True
        elif u < n:
            exists = v == u + n and (masks[0] >> u) & 1
        else:
            exists = u == v + n and (masks[1] >> v) & 1
        if exists and (free[0] >> u) & 1 and (free[1] >> v) & 1:
            free[0] ^= 1 << u
            free[1] ^= 1 << v
            matches += 1
            if u < n and v < n:
                cross[0] |= 1 << u
                cross[1] |= 1 << v
        history.append(tuple(free))
    return matches, first, cross, history


def probe_checks(n, probe, k):
    """Enumerate all labelings. Check conditional chances by orbit counts."""
    m = 2 * n
    positions = {e: t for t, e in enumerate(probe)}
    require(len(positions) == m * m == len(probe), "full probe order")
    mask = (1 << (n - k)) - 1
    full = (1 << n) - 1
    ways = factorial(m)**2
    times = m * m
    opp = [[0] * (times + 1) for _ in range(2)]
    wins = [[0] * times for _ in range(2)]
    predicted = [[0] * times for _ in range(2)]
    total = 0
    for left, right in product(permutations(range(m)), repeat=2):
        labels = (left, right)
        size, first, cross, hist = greedy(n, probe, left, right, (mask, mask))
        orig = greedy(n, probe, left, right, (full, full)) if k else (size,)
        total += orig[0]
        x = cross[0].bit_count()
        require(x == cross[1].bit_count(), "two endpoints")
        require(size <= 2 * n - x and orig[0] <= size + 2 * k, "size bound")
        if not k:
            require(size == 2 * n - x, "perfect bomb identity")
        for s in (0, 1):
            other = 1 - s
            for i, t in enumerate(first[s]):
                opp[s][t] += 1
                a = labels[s].index(i)

                def at(b):
                    return positions[(a, b) if s == 0 else (b, a)]

                # The actual prefix must be empty of free opposite hubs.
                before = hist[t][other]
                for b, j in enumerate(labels[other]):
                    if j < n and at(b) < t:
                        require(not (before >> j) & 1, "empty prefix")
                if i < n - k:
                    slot = labels[other].index(i + n)
                    deadline = at(slot)
                    mm = [mask, mask]
                    mm[s] ^= 1 << i
                    cut_run = greedy(n, probe, left, right, mm)
                    require(cut_run[1][s][i] == t, "private deletion")
                    require(cut_run[0] <= size <= cut_run[0] + 1, "one leaf")
                    slots = [b for b, j in enumerate(labels[other])
                             if j == i + n or j >= m - k]
                    require(len(slots) == k + 1, "conditional fiber")
                    for b in slots:
                        swap = list(labels[other])
                        swap[b], swap[slot] = swap[slot], swap[b]
                        alt = list(labels)
                        alt[other] = tuple(swap)
                        if b != slot:
                            moved = greedy(n, probe, *alt, (mask, mask))
                            require(moved[1][s][i] == t, "reserve invariance")
                    if t < times:
                        predicted[s][t] += sum(at(b) > t for b in slots)
                else:
                    deadline = times
                    if t < times:
                        predicted[s][t] += k + 1
                used = (cross[s] >> i) & 1
                require(used == (t < deadline), "cross indicator")
                if t < times:
                    wins[s][t] += used
                for r, state in enumerate(hist):
                    require(((state[s] >> i) & 1) == (min(t, deadline) >= r),
                            "survival indicator")
    for s in (0, 1):
        require(sum(opp[s]) == n * ways, "opportunity histogram")
        require(predicted[s] == [v * (k + 1) for v in wins[s]],
                "conditional expectation by probe")
    a = b = integ = 0
    den = n * ways
    for da, db in zip(opp[0][:-1], opp[1][:-1]):
        integ += (den - b) * da + (den - a) * db
        a += da
        b += db
        require(integ >= den**2 - (den - a) * (den - b), "product potential")
    return Q(total, ways * m)


def ranking_dp(n):
    """Condition on the priority list, integrate arrivals by subset DP."""
    m = 2 * n
    all_roles = (1 << m) - 1
    hubs = (1 << n) - 1
    adj = [hubs | (1 << (i + n)) for i in range(n)] + [1 << i for i in range(n)]
    # Only the interleaving of hubs and leaves matters after independent
    # renaming of pairs in each of the two directions.
    from itertools import combinations
    total = cases = 0
    for hpos in combinations(range(m), n):
        h, leaf = iter(range(n)), iter(range(n, m))
        order = [next(h) if i in hpos else next(leaf) for i in range(m)]

        @lru_cache(None)
        def value(rem, free):
            if rem == 0:
                return 0
            result = 0
            multiplicity = factorial(rem.bit_count() - 1)
            for i in range(m):
                if (rem >> i) & 1:
                    options = free & adj[i]
                    bit = next((1 << j for j in order if (options >> j) & 1), 0)
                    result += (multiplicity if bit else 0) + value(rem ^ (1 << i),
                                                                    free ^ bit)
            return result

        total += value(all_roles, all_roles)
        value.cache_clear()
        cases += 1
    require(cases * factorial(n)**2 == factorial(m), "symmetry reduction")
    return Q(total, m * cases * factorial(m))


def rank_enumeration(n):
    """Direct online implementation independent of the probe simulator."""
    m = 2 * n
    total = 0
    for arrival, priority in product(permutations(range(m)), repeat=2):
        free = set(priority)
        red, blue = [], []
        for x, u in enumerate(arrival):
            for y, v in enumerate(priority):
                if v in free and ((u < n and v < n) or abs(u - v) == n):
                    free.remove(v)
                    total += 1
                    if u < n and v < n:
                        red.append((x, priority.index(n + u)))
                        blue.append((arrival.index(n + v), y))
                    break
        require(all(x < s or y > t for x, y in red for s, t in blue),
                "Ranking separation")
    return Q(total, factorial(m)**2 * m)


def integral_floor(values, prefix, z, h):
    """Floor of 2 D^2 times the interpolant integral up to z/D."""
    i, r = divmod(z, h)
    if not r:
        return prefix[i]
    return (prefix[i] + 2 * r * values[i] +
            (values[i + 1] - values[i]) * r * r // h)


def barriers(m, h):
    """Generate candidate integer knots. Only the subsequent checks certify them."""
    D = m * h
    center, area = [0], [0]
    low, high = [0], [D // 10**9]
    for i in range(1, m + 1):
        x = i * h
        if i <= 3:
            y = 3 * x // 5
        else:
            c = 8 * (area[-1] + center[-1] * h) - 6 * D * x
            slope = 10 * (D - x) + 8 * h
            y, end = center[-1], min(x - h, center[-1] + 2 * h)
            while y < end:
                mid = (y + end + 1) // 2
                test = slope * mid + c + 5 * integral_floor(center, area, mid, h)
                if test <= 0:
                    y = mid
                else:
                    end = mid - 1
        radius = D * (2 * m)**14 // (10**9 * (2 * m - i)**14)
        area.append(area[-1] + (center[-1] + y) * h)
        center.append(y)
        low.append(0 if i == 1 else max(0, y - radius))
        high.append(y + radius)
    return low, high


def ranking_certificate():
    """Finite three-block Ranking bound, including all interpolation errors."""
    m, h = 100000, 10**10
    D = m * h
    H = 10**14
    n = 3 * H**7
    delta = Q(32, H)
    bad = Q(3 * H**6, n)
    require(n % 3 == 0 and bad == Q(1, H), "grid tail")
    require(1 + 4 * 4 <= 32, "cell discrepancy")
    require(10 * delta < Q(1, m**2), "tolerance margin")
    low, high = barriers(m, h)
    require(len(low) == len(high) == m + 1, "knot counts")
    require(low[0] == low[1] == 0 and 0 < high[0] < high[1], "initial interval")
    sl, su = [0], [0]
    for i in range(1, m + 1):
        l, u = low[i], high[i]
        require(0 <= l < u < i * h, "ordered knots")
        require(0 <= l - low[i - 1] <= 2 * h, "slope L")
        require(0 <= u - high[i - 1] <= 2 * h, "slope U")
        sl.append(sl[-1] + (l + low[i - 1]) * h)
        su.append(su[-1] + (u + high[i - 1]) * h)
    # Knot tests scaled by 10 D^2. The interpolation loss is at most 2/m^2.
    for i in range(m + 1):
        x = i * h
        l, u = low[i], high[i]
        plus = (10 * (D - x) * u + 8 * sl[i]
                + 5 * integral_floor(low, sl, u, h) - 6 * D * x)
        require(plus >= 50 * h**2, "upper residual")
        if i:
            minus = (10 * (D - x) * l + 8 * su[i]
                     + 5 * (1 + integral_floor(high, su, l, h)) - 6 * D * x)
            require(minus <= -50 * h**2, "lower residual")
    sigma = Q(5, 3)
    outer = 1 - Q(su[-1], 2 * D**2) - delta
    inner = Q(sl[-1] - 1 - integral_floor(low, sl, high[-1], h), 2 * D**2) - delta
    require(0 < outer < 1 and 0 < inner < 1, "unmatched counts")
    bound = 1 - (1 - bad) * (outer + sigma * inner) / (2 + sigma)
    require(bound < Q(72355, 100000), "Ranking upper bound")
    return n, bound


def three_block_checks():
    """Exhaust small arrival and priority orders and both greedy scans."""
    for a, b in ((1, 1), (1, 2), (2, 1)):
        size = 2 * a + b
        middle = set(range(a, a + b))

        def scan(rows, cols):
            free = set(cols)
            cut = [min(cols.index(j) for j in middle)]
            matched = {}
            for i in rows:
                for j in cols:
                    if j in free and (i == j or (i < a and j in middle)
                                      or (i in middle and j >= a + b)):
                        free.remove(j)
                        matched[i] = j
                        break
                cut.append(min((cols.index(j) for j in middle & free), default=size))
            return matched, cut

        reverse = {i: (i + a + b if i < a else i - a - b if i >= a + b else i)
                   for i in range(size)}
        for rows, cols in product(permutations(range(size)), repeat=2):
            mat, y = scan(rows, cols)
            rev, z = scan(tuple(reverse[j] for j in cols), tuple(reverse[i] for i in rows))
            require({reverse[v]: reverse[u] for u, v in mat.items()} == rev, "transpose")
            for i in range(a):
                require((mat[i] in middle) == (cols.index(i) > y[rows.index(i)]),
                        "outer decision")
            diag = set()
            for j in middle:
                x, v = rows.index(j), cols.index(j)
                if v >= y[x] and x >= z[v]:
                    diag.add(j)
                require((j in diag) == (mat.get(j) == j), "middle decision")
            for t in range(size + 1):
                demand = sum(i < a and j in middle and rows.index(i) < t
                             for i, j in mat.items())
                capacity = sum(cols.index(j) < y[t] and
                               not (j in diag and rows.index(j) < t) for j in middle)
                require(demand == capacity, "prefix identity")
            missing = sum(cols.index(i) > y[rows.index(i)] for i in range(a))
            missing += sum(cols.index(j) >= y[-1] and rows.index(j) < z[cols.index(j)]
                           for j in middle)
            require(size - len(mat) == missing, "loss identity")


def triangular_comparison():
    """Evaluate Ranking on H_6 by direct enumeration of both orders."""
    n = 6
    covered = 0
    orders = list(permutations(range(n)))
    for rows in orders:
        for cols in orders:
            busy = 0
            for i in rows:
                for j in cols:
                    if i >= j and not (busy >> j) & 1:
                        covered += 1
                        busy |= 1 << j
                        break
    score = Q(covered, n * factorial(n)**2)
    require(score == Q(3869, 4860), "triangular Ranking value")
    return score


def main():
    triangle = triangular_comparison()
    three_block_checks()
    block_n, bound = ranking_certificate()
    uniform_comparisons()
    finite_bound(1000)
    m = 20000
    n, exact, lower = finite_bound(m)
    target = Q(7501, 10000)
    require(exact < target == Q(3, 4) + Q(2, m), "finite certificate")
    require(target < Q(91, 120) < Q(7961, 10000), "literature comparison")
    tiny = list(product(range(2), repeat=2))
    best = max(probe_checks(1, p, 0) for p in permutations(tiny))
    require(best == Q(7, 8), "one-pair optimum")
    edges = list(product(range(4), repeat=2))
    orders = [edges, edges[::-1], sorted(edges, key=lambda p: p[::-1]),
              sorted(edges, key=lambda p: (sum(p) % 4, p[0])),
              sorted(edges, key=lambda p: (p[0] ^ p[1], p[1])),
              sorted(edges, key=lambda p: (max(p), min(p))),
              sorted(edges, key=lambda p: (7 * (4 * p[0] + p[1]) + 3) % 16)]
    require(len(set(map(tuple, orders))) == len(orders), "distinct orders")
    dp = [ranking_dp(i) for i in range(1, 5)]
    for i, p in enumerate(orders):
        for k in (0, 1):
            score = probe_checks(2, p, k)
            if i < 3:
                require(score == dp[1], "row and column scans")
    for i in range(1, 4):
        require(rank_enumeration(i) == dp[i - 1], "permutations vs DP")
    print("Fixed orders, universal competitive ratio upper bound =", Q(3, 4))
    print("Finite bomb n =", n, "per hub class, ratio <", target)
    print("Finite first-moment upper bound =", exact)
    print("Ranking lower bound on this bomb only =", lower)
    print("Ranking exact bomb ratios for n = 1, 2, 3, 4 =", ", ".join(map(str, dp)))
    print("Ranking comparison on H_6 =", triangle)
    print("Three-block ROM Ranking upper bound <", Q(72355, 100000))
    print("Outer class size =", block_n, "exact upper bound =", bound)
    print("Checks =", checks, " failures = 0")
    # Linux ru_maxrss may include a large launcher before exec.
    with open("/proc/self/status", encoding="ascii") as status:
        peak = next(int(line.split()[1]) for line in status if line.startswith("VmHWM:"))
    print("Peak RSS (KiB) =", peak, " ru_maxrss (KiB) =",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()
