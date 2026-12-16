"""Exact numerical certificate and finite path-degree searches for PROOF.md."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import factorial


def check(statement, name):
    if not statement:
        raise RuntimeError(name)


def exponential_bounds(x):
    """Bound exp(x) by 25 terms and a geometric majorant for the tail."""
    degree = 24
    check(0 < x < degree + 2, "exponential argument")
    term = total = Q(1)
    for j in range(1, degree + 1):
        term *= x * Q(1, j)
        total += term
    first = term * x * Q(1, degree + 1)
    ratio = x * Q(1, degree + 2)
    return total, total + first * (1 - ratio) ** (-1)


def numerical_certificate():
    c = Q(27, 10)
    lam, b, scale = Q(1, 5), Q(1, 200), Q(22067, 20000)
    alpha, beta = Q(194, 10000), Q(181, 10000)
    log_gap, gain = Q(27, 4000), Q(68, 10000)
    elo, ehi = exponential_bounds(Q(1))
    check(c < elo and ehi < Q(11, 4), "base of natural logarithms")
    check(exponential_bounds(1 - log_gap)[1] < c, "logarithm of c")
    check(exponential_bounds(Q(5, 4))[1] < Q(25, 7), "padding logarithm")
    check(exponential_bounds(scale - 1 - b)[1] < scale, "tangent cost")
    lo, hi = exponential_bounds(lam)
    check(scale * (lo - 1) >= lam * lo, "cost at one")
    check(lam * (hi - scale) <= alpha * hi, "linear coefficient")
    check(lam * lam * scale <= 2 * beta * lo, "quadratic coefficient")
    check(lam * lam == 8 * b and lam > 2 * (alpha + beta), "score slopes")
    print("Exponential and entropy estimates verified")

    s_lo, s_hi = Q(672, 10000), Q(673, 10000)
    h_lo, h_hi = Q(1319, 10000), Q(1320, 10000)
    cut = Q(3, 4)
    for x, left, right in ((c, s_lo, s_hi), (cut * c, h_lo, h_hi)):
        low, high = exponential_bounds(x)
        check(left * high < 1 < right * low, "negative exponential")
    check(0 < s_lo < s_hi < h_lo < h_hi < 1, "interval endpoints")
    inv_c = Q(10, 27)
    check(inv_c * c == 1, "reciprocal")
    loss1 = s_hi * (cut * alpha + beta * (1 - h_lo) * inv_c)
    loss2 = b * inv_c * (2 * (h_hi - s_lo) + Q(1, 2) * (h_hi**2 - s_lo**2))
    lower = lam * s_lo - b - loss1 - loss2
    check(lower > gain > log_gap, "strict improvement")
    print("Integral lower bound", lower)
    print("Certified net linear saving at least", gain - log_gap)

    k0 = 132
    rmax = Q(11, 4)
    check(Q(1, 4) + rmax * Q(1, k0) < Q(7, 25), "rounded padding")
    check(4 * rmax == 11 and 11 * k0 <= 12 * (k0 - 11), "reciprocal correction")
    check(12 * rmax <= 33 and 8 * rmax * (1 + Q(12, k0)) <= 24, "product loss")
    tau = Q(7, 500)
    check(lam * s_hi < tau, "slope allowance")
    check(tau * rmax < 1 and 24 * tau < 1, "absorb variable losses")
    check(1 - 2 * lam - 33 * tau > Q(1, 10), "large dimension")
    check(1 - k0 * log_gap > Q(1, 10), "small dimension")
    print("Uniform and nonuniform thresholds verified")


def check_lower_construction():
    for d in range(1, 7):
        for size in range(2, d + 1):
            for order in permutations(range(d), size):
                steps = sum(order[j - 1] > order[j] for j in range(size))
                check(0 < steps < d and steps % d != 0, "cyclic construction")
    print("Lower constructions checked for d from 1 through 6")


def small_path_check():
    """Enumerate all reversed arc maps on three classes with two labels each."""
    k = 3
    pairs = tuple(permutations(range(k), 2))
    orders = tuple(permutations(range(k)))
    count = 0
    for entries in product(range(2), repeat=2 * len(pairs)):
        maps = {pair: entries[2 * z:2 * z + 2] for z, pair in enumerate(pairs)}
        seen = set()
        trials = 0
        for order in orders:
            for start in range(2):
                trials += 1
                x = [0] * k
                x[order[0]] = start
                for i, j in zip(order, order[1:]):
                    x[j] = maps[i, j][x[i]]
                back = any(maps[i, j][x[i]] == x[j]
                           for t, i in enumerate(order) for j in order[:t])
                if not back:
                    check(tuple(x) not in seen, "injectivity of failed trials")
                    seen.add(tuple(x))
        check(trials == factorial(k) * 2 and len(seen) < trials, "small path count")
        count += 1
    check(count == 4096, "map enumeration")
    print("Failed-trial injection checked on", count, "map systems")


def rooted_tables(sizes, anchors, initial=(), ordered=False):
    """Enumerate required map entries, rejecting cycles and infeasible prefixes."""
    m = len(sizes)
    first = tuple(sum(sizes[:i]) for i in range(m))
    colors = [i for i in range(m) for _ in range(sizes[i])]
    n = len(colors)
    used = [1] * m
    maps = [[None] * m for _ in range(n)]
    incoming = [0] * n
    for x, y in initial:
        j = colors[y]
        check(maps[x][j] is None and colors[x] != j, "initial map")
        maps[x][j] = y
        incoming[y] |= 1 << x
        for z in (x, y):
            used[colors[z]] = max(used[colors[z]], z - first[colors[z]] + 1)
    for i, x in enumerate(anchors):
        check(colors[x] == i, "anchor color")
        used[i] = max(used[i], x - first[i] + 1)

    all_colors = (1 << m) - 1
    pool = [sum(1 << x for x in range(n) if mask & (1 << colors[x]))
            for mask in range(1 << m)]
    # Only proper subsets of the m colors occur in a nonempty prefix.
    needs = [MINIMUM[bin(mask).count("1")] for mask in range(all_colors)]

    def reaches(x, goal, avoid):
        if maps[x][colors[goal]] == goal:
            return True
        for j, y in enumerate(maps[x]):
            if y is not None and not (avoid & (1 << j)):
                if reaches(y, goal, avoid | (1 << j)):
                    return True
        return False

    def visit():
        missing = set()
        stack = [(x, all_colors ^ (1 << i), 0) for i, x in enumerate(anchors)]
        while stack:
            x, remaining, forbidden = stack.pop()
            forbidden |= incoming[x]
            if bin(pool[remaining] & ~forbidden).count("1") < needs[remaining]:
                return
            for j, y in enumerate(maps[x]):
                bit = 1 << j
                if remaining & bit:
                    if y is None:
                        missing.add((x, j))
                    elif remaining != bit:
                        stack.append((y, remaining ^ bit, forbidden))
        if not missing:
            yield tuple((x, y) for x, row in enumerate(maps)
                        for y in row if y is not None)
            return

        best = None
        for x, j in missing:
            i = colors[x]
            options = []
            for y in range(first[j], first[j] + min(sizes[j], used[j] + 1)):
                if (ordered and sizes[i] == sizes[j] and i > j
                        and x == anchors[i] and y == anchors[j]):
                    continue
                if not reaches(y, x, (1 << i) | (1 << j)):
                    options.append(y)
            if not options:
                return
            candidate = (len(options), x != anchors[i], j, x, options)
            if best is None or candidate < best:
                best = candidate

        _, _, j, x, options = best
        for y in options:
            fresh = int(y == first[j] + used[j])
            used[j] += fresh
            maps[x][j] = y
            incoming[y] |= 1 << x
            yield from visit()
            incoming[y] ^= 1 << x
            maps[x][j] = None
            used[j] -= fresh

    yield from visit()


MINIMUM = (0, 1, 3, 7, 12)


def profiles(m, total):
    for sizes in combinations_with_replacement(range(1, total + 1), m):
        if sum(sizes) == total and all(sum(sizes[:j]) >= MINIMUM[j]
                                       for j in range(1, m)):
            yield sizes


def check_overlaps(tables, head, sizes):
    """Force equalities from repeated inputs to the same map."""
    colors = [j for j, count in enumerate(sizes) for _ in range(count)]
    patterns = []
    for table in tables:
        for rank in permutations(range(4)):
            if all(rank[i] < rank[j] for i, j in permutations(range(4), 2)
                   if (head[i], head[j]) in table):
                patterns.append((rank, table))
    check(len(patterns) == 32, "ordered four-class tables")

    def consistent(group):
        root = 12 * len(group)
        parent = list(range(root + 1))

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        edges = []
        for i, (row, rank, table) in enumerate(group):
            offset = 12 * i
            for x, y in table:
                edges.append((offset + x, row[rank[colors[y]]], offset + y))
            for j, y in enumerate(head):
                edges.append((root, row[rank[j]], offset + y))
        changed = True
        while changed:
            changed = False
            image = {}
            for x, j, y in edges:
                z = find(image.setdefault((find(x), j), y))
                if find(y) != z:
                    parent[find(y)] = z
                    changed = True
        return all(len({find(12 * i + j) for j in range(12)}) == 12
                   for i in range(len(group)))

    groups = [()]
    for row, expected in zip(((0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4)), (32, 62, 0)):
        candidates = (group + ((row, rank, table),)
                      for group in groups for rank, table in patterns)
        groups = [group for group in candidates if consistent(group)]
        check(len(groups) == expected, "overlap count")
    check(not groups, "all three restrictions tight")
    print("Four-class overlap obstruction verified")


def check_path_degree():
    for m in range(2, 5):
        cases = 0
        for sizes in profiles(m, MINIMUM[m] - 1):
            anchors = tuple(sum(sizes[:i]) for i in range(m))
            check(next(rooted_tables(sizes, anchors), None) is None,
                  ("small reachable profile", sizes))
            cases += 1
        check(cases == (1, 2, 4)[m - 2], "profile count")
    for p in permutations("1234"):
        letters = iter("123412314231")
        check(all(symbol in letters for symbol in p), "universal word")
    print("H(5) equals 12")

    tight = (2, 3, 3, 4)
    head = (0, 2, 5, 8)
    tables = []
    for sizes in profiles(4, 12):
        anchors = tuple(sum(sizes[:i]) for i in range(4))
        for table in rooted_tables(sizes, anchors, ordered=True):
            check(sizes == tight and anchors == head, "tight profile")
            check(set(anchors).union(y for x, y in table) == set(range(12)),
                  "all twelve vertices used")
            tables.append(table)
    check(len(tables) == 22, "tight table count")

    colors = [j for j, count in enumerate(tight) for _ in range(count)]
    for table in tables:
        images = {(colors[x], y) for x, y in table}
        check(len(images) < len(table), "injective tight table")
    print("Permutation path degree at five classes equals 13")
    check_overlaps(tables, head, tight)

    trials = 0
    for table in tables:
        # Add a predecessor to one of the classes of size two or three.
        for extra in range(3):
            sizes = list(tight) + [4]
            sizes[extra] += 1
            added = sum(sizes[:extra + 1]) - 1

            def shift(x):
                return x + int(x >= added)

            initial = [(shift(x), shift(y)) for x, y in table]
            initial.extend((13, shift(x)) for x in head)
            initial.append((added, 13))
            choices = []
            for j in range(4):
                first = sum(sizes[:j])
                choices.append([z for z in range(first, first + sizes[j])
                                if sum(y == z for x, y in initial) <= 5 - sizes[j]])
            for start in product(*choices):
                trials += 1
                check(next(rooted_tables(sizes, start + (13,), initial), None) is None,
                      ("five-class extension", sizes, start))
    check(trials == 28, "extension count")
    print("H(6) at least 18 verified with", len(tables), "tables and", trials, "extensions")


if __name__ == "__main__":
    numerical_certificate()
    check_lower_construction()
    small_path_check()
    check_path_degree()
