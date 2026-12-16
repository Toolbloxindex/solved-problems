"""Finite certificates for signed rectangle rank. Python 3.10 or later."""
import resource

resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def indices(mask):
    while mask:
        end = mask & -mask
        yield end.bit_length() - 1
        mask ^= end


def vector(mask, width):
    return tuple((mask >> j) & 1 for j in range(width))


def basis(rows):
    pivots = {}
    chosen = []
    for pos, row in enumerate(rows):
        for i, b in pivots.items():
            if row[i]:
                row = tuple(x * b[i] - y * row[i] for x, y in zip(row, b))
                div = gcd(*row)
                if div > 1:
                    row = tuple(x // div for x in row)
        if any(row):
            pivots[next(i for i, x in enumerate(row) if x)] = row
            chosen.append(pos)
    return chosen


def rank(rows):
    return len(basis(rows))


def matrix_rank(columns):
    n = max(columns).bit_length()
    return rank([vector(x, n) for x in columns])


def transpose(columns):
    return tuple(sorted(sum(((x >> i) & 1) << j for j, x in enumerate(columns))
                        for i in range(max(columns).bit_length())))


def packed(mask):
    return sum(1 << (5 * j) for j in indices(mask))


def sums(values):
    reached = {0}
    for v in values:
        reached.update([w + v for w in reached])
    return reached


def certify(columns, generators):
    """Recover every selector, multiply out, then check the shifted incidence model."""
    require(len(generators) <= 7, "packing width")
    m = max(columns).bit_length()
    require(all(0 < abs(g) < 1 << m for g in generators), "generator masks")
    witnesses = {0: 0}
    for i, g in enumerate(generators):
        step = packed(abs(g)) * (1 if g > 0 else -1)
        witnesses.update({v + step: bits | (1 << i) for v, bits in witnesses.items()})
    selectors = [witnesses[packed(c)] for c in columns]
    q = sum(g < 0 for g in generators)
    for i in range(m):
        for c, sel in zip(columns, selectors):
            total = shifted = 0
            for j, g in enumerate(generators):
                a, b = (abs(g) >> i) & 1, (sel >> j) & 1
                if g > 0:
                    total += a * b
                    shifted += a * b
                else:
                    total -= a * b
                    shifted += 1 - a + a * (1 - b)
            require(total == ((c >> i) & 1) and shifted == total + q, "product")


def upper(columns, limit):
    for negatives in range(3):
        for pool in sorted((transpose(columns), columns), key=len):
            masks = {packed(x): x for x in pool}
            for pos in combinations(sorted(masks, key=int.bit_count), limit - negatives):
                reached = sums(pos)
                missing = masks.keys() - reached
                if negatives == 0 and missing:
                    continue
                for neg in combinations(masks, negatives):
                    if all(any(x + t in reached for t in sums(neg)) for x in missing):
                        certify(pool, [masks[x] for x in pos] + [-masks[x] for x in neg])
                        return negatives
    raise RuntimeError(("no short decomposition", columns))


def literal_columns(k):
    return tuple(sorted([sum(1 << j for j in range(1 << k) if ((j >> i) & 1) == b)
                         for i in range(k) for b in (0, 1)] + [(1 << (1 << k)) - 1]))


def no_dictionary(pool, length, r):
    # Repetition is allowed. All signings are translations by subset sums.
    count = 0
    values = tuple(map(packed, pool))
    for gen in combinations_with_replacement(values, length):
        if len(set(gen)) < r:
            continue
        count += 1
        reached = sums(gen)
        for t in reached:
            if all(t + x in reached for x in values):
                raise ValueError(("unexpected dictionary", gen, t))
    return count


def lower_examples():
    for k, s, expected in [(2, 4, (10, 4)), (3, 6, (161, 336)), (4, 7, (714, 29848))]:
        a = literal_columns(k)
        require(matrix_rank(a) == k + 1, "literal rank")
        counts = tuple(no_dictionary(pool, s - 1, k + 1) for pool in (a, transpose(a)))
        require(counts == expected, counts)
        if k == 4:
            certify(transpose(a), (271, 307, 341, 406, 488, -299, -468))
        else:
            certify(a, a[:-1])
        print("literal", k, "rank", k + 1, "signed", s, "excluded", counts)


def permute(mask, table):
    out = 0
    for j in indices(mask):
        out |= table[j]
    return out


def signature(a):
    return tuple(tuple(sorted(x.bit_count() for x in side)) for side in (a, transpose(a)))


def equivalent(a, b):
    """Called only for equal signatures. Match rows, refining column classes."""
    if a == b:
        return True

    def partition(c):
        return [[x for x in c if x.bit_count() == w] for w in sorted({x.bit_count() for x in c})]

    def split(groups, bit):
        ans = []
        for g in groups:
            ans.extend(([x for x in g if x & bit], [x for x in g if not x & bit]))
        return [g for g in ans if g]

    def pattern(groups, bit):
        return tuple(sum(bool(x & bit) for x in g) for g in groups)

    def visit(left, right, unused, available, mapping):
        if not unused:
            check = sorted(sum(v for u, v in mapping if x & u) for x in a)
            return check == list(b)
        buckets = {}
        for u in unused:
            buckets.setdefault(pattern(left, u), []).append(u)
        key = min(buckets, key=lambda x: len(buckets[x]))
        u = buckets[key][0]
        refined = split(left, u)
        for v in available:
            if pattern(right, v) == key and visit(refined, split(right, v),
                                                  unused - {u}, available - {v},
                                                  mapping + [(u, v)]):
                return True
        return False

    bits = set(1 << j for j in range(max(a).bit_length()))
    return visit(partition(a), partition(b), bits, bits, [])


def configurations(r, bound, size):
    # Rows are nonzero cube vectors. Each linear form has a domain and a one set.
    require((r + 1) ** (r + 1) < ((bound + 1) << r) ** 2, "Cramer bound")
    cube = list(product((0, 1), repeat=r))[1:]

    def spans(a):
        return rank([cube[j] for j in indices(a)]) == r

    tables = [[1 << (sum(w[j] << i for i, j in enumerate(p)) - 1) for w in cube]
              for p in permutations(range(r))]
    domains = {}
    for q in range(1, bound + 1):
        for v in combinations_with_replacement(range(-bound, bound + 1), r):
            if v[-1] < 1 or gcd(q, *v) != 1:
                continue
            vals = [sum(x * y for x, y in zip(w, v)) for w in cube]
            dom = sum(1 << j for j, c in enumerate(vals) if c in (0, q))
            if dom.bit_count() < size or not spans(dom):
                continue
            ones = sum(1 << j for j, c in enumerate(vals) if c == q)
            for table in tables:
                domains.setdefault(permute(dom, table), set()).add(permute(ones, table))

    allows = [0] * len(cube)
    values = []
    for dom, forms in domains.items():
        for ones in forms:
            for j in indices(dom):
                allows[j] |= 1 << len(values)
            values.append(ones)

    def columns(a):
        ok = (1 << len(values)) - 1
        loc = list(indices(a))
        for i in loc:
            ok &= allows[i]
        return tuple(sorted(sum(((values[f] >> j) & 1) << i for i, j in enumerate(loc))
                            for f in indices(ok)))

    queue = []
    seen = set()
    catalog = {}

    def add(a):
        if a in seen:
            return
        seen.add(a)
        if not spans(a):
            return
        c = columns(a)
        group = catalog.setdefault(signature(c), [])
        if any(equivalent(c, b) for b in group):
            return
        require(matrix_rank(c) == r, "closed matrix rank")
        require(len(c) == len(set(c)) and max(c).bit_length() == a.bit_count(), "reduced")
        group.append(c)
        queue.append((a, c))

    add((1 << len(cube)) - 1)
    for a, _ in queue:
        cuts = {a & dom for dom in domains}
        cuts.discard(a)
        removed = []
        for b in sorted(cuts, key=int.bit_count, reverse=True):
            if b.bit_count() < size:
                break
            if all(b & loss for loss in removed):
                removed.append(a ^ b)
                add(b)

    final = {}
    results = []
    for a, c in queue:
        if len(c) < size:
            continue
        if a.bit_count() > len(c):
            c = transpose(c)
        group = final.setdefault(signature(c), [])
        if any(equivalent(c, b) for b in group):
            continue
        if max(c).bit_length() == len(c):
            d = transpose(c)
            if signature(c) == signature(d) and any(equivalent(d, b) for b in group):
                continue
        group.append(c)
        results.append(c)
    return (len(domains), len(values), len(queue), len(results)), results


def enumerate_bounds():
    for r, b, z, s, expected in [(3, 2, 4, 4, (13, 15, 5, 2)),
                                  (4, 3, 6, 6, (231, 249, 27, 14)),
                                  (5, 6, 8, 7, (5863, 6367, 393, 209))]:
        stats, cases = configurations(r, b, z)
        counts = Counter(upper(c, s) for c in cases)
        if r in (3, 4):
            target = literal_columns(r - 1)
            oriented = target if r == 3 else transpose(target)
            special = 0
            for c in cases:
                if signature(c) == signature(oriented) and equivalent(c, oriented):
                    special += 1
                else:
                    upper(c, s - 1)
            require(special == 1, "unique closed extremizer")
            if r == 4:
                for pool in (target, transpose(target)):
                    for j in range(len(pool)):
                        cut = pool[:j] + pool[j + 1:]
                        if cut == target[:-1]:
                            certify(transpose(cut), (7, -11, -21, 25, 63))
                        else:
                            upper(cut, 5)
            else:
                square = target[:-1]
                require(matrix_rank(square) == 3, "four cycle")
                certify(square, square)
                for gen in combinations_with_replacement(target, 3):
                    reached = sums(map(packed, gen))
                    require(not any(all(t + packed(x) in reached for x in square)
                                    for t in reached), "square dictionary")
        print("rank", r, "census", stats, "negative counts", tuple(counts[i] for i in range(3)))
        require(stats == expected, ("census", r, stats))


def inverse_multiple(square):
    n = len(square)
    a = [list(v) + list(vector(1 << i, n)) for i, v in enumerate(square)]
    for j in range(n):
        k = next(i for i in range(j, n) if a[i][j])
        a[j], a[k] = a[k], a[j]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x * a[j][j] - y * a[i][j] for x, y in zip(a[i], a[j])]
                d = gcd(*a[i])
                a[i] = [x // d for x in a[i]]
    common = 1
    for i in range(n):
        common *= abs(a[i][i])
    return common, [[x * (common // a[i][i]) for x in a[i][n:]] for i in range(n)]


def local_gadget():
    normal = (2,) * 7 + (-3,) * 5
    rows = [x for x in product((0, 1), repeat=12) if 2 * sum(x[:7]) == 3 * sum(x[7:])]
    require(len(rows) == 386 and rank(rows) == 11, "block")
    projected = [x[:11] for x in rows]
    selected = basis(projected)
    require(len(selected) == 11, "projection")
    d, inv = inverse_multiple([projected[j] for j in selected])
    coeff = [tuple(sum(x * y for x, y in zip(v, col)) for col in zip(*inv))
             for v in projected]
    for i, j in enumerate(selected):
        require(coeff[j] == tuple(d * x for x in vector(1 << i, 11)), "inverse")
    found = set()
    for code in range(1 << 11):
        support = list(indices(code))
        col = 0
        for i, row in enumerate(coeff):
            y = sum(row[j] for j in support)
            if y not in (0, d):
                break
            if y:
                col |= 1 << i
        else:
            found.add(col)
    actual = {sum(x << i for i, x in enumerate(col)) for col in zip(*rows)}
    require(found == actual | {0} and len(actual) == 12, "allowed local functions")
    require(gcd(*normal) == 1, "primitive")
    for p in (2, 3):
        require(any(x % p for x in normal), "nonzero relation")
        require(all((x % p == 0) == (i < 7 if p == 2 else i >= 7)
                    for i, x in enumerate(normal)), "mandatory coordinates")
    require(4 * 3 ** 5 < 4 ** 5 and 1 + 12 * (2 * 5 + 2 * 6) + 2 * 6 == 277,
            "loss calculation")
    require(sum(c * c for c in (1, 2, 1)) == 6 and 2 * 6 * 4 == 3 * 16,
            "collision bound")
    print("product block", len(rows), "rank", len(selected), "nonzero forms", len(actual))


def lindstrom(h):
    n = (1 << h) - 1
    cols = []
    for s in range(1, n + 1):
        odds = [t for t in range(1, s + 1) if t & s == t and t.bit_count() & 1]
        for j in range(s.bit_count()):
            accept = set(odds[:1 << j])
            c = sum(1 << (x - 1) for x in range(1, n + 1) if x & s in accept)
            for u in range(s, n + 1):
                val = sum((-1) ** (u.bit_count() - t.bit_count()) * ((c >> (t - 1)) & 1)
                          for t in range(1, u + 1) if t & u == t)
                require(abs(val) == ((1 << j) if s == u else 0), "Mobius coefficient")
            cols.append(c)
    require(matrix_rank(cols) == n and len(cols) == h * (1 << (h - 1)), "detecting")
    if h <= 3:
        require(len(sums(map(packed, cols))) == 1 << len(cols), "distinct sums")
    return cols


def tagging():
    # A small instance of the construction with two shared check rows per position.
    base = lindstrom(2)
    for h in (1, 3, 4, 5):
        lindstrom(h)
    m = len(base)
    tags = (1, 2, 3)
    cols = [((c << (3 * i)) | (tag << (9 + 2 * j)))
            for i, tag in enumerate(tags) for j, c in enumerate(base)]
    n = 9 + 2 * m + 1
    both = cols + [((1 << n) - 1) ^ c for c in cols]
    a = matrix_rank(cols)
    require(matrix_rank(both) == a + 1, "complement")
    for j, c in enumerate(cols):
        require(not (c >> (n - 1)), "zero row")
        for t in cols[j + 1:]:
            require(c >> 9 != t >> 9, "distinct tags")
    print("detecting orders 1 to 5, tagged sample", len(cols), "base rank", a)


def full_rank_examples():
    samples = {}

    def add(name, n, columns):
        a = tuple(columns)
        require(len(a) >= n and all(0 <= c < 1 << n for c in a), name)
        require(matrix_rank(a) == n, name)
        for i in range(n):
            selector = sum(((c >> i) & 1) << j for j, c in enumerate(a))
            require(selector != 0, name)
            for j, c in enumerate(a):
                require(((selector >> j) & 1) == ((c >> i) & 1), name)
        samples[name] = n

    def square(name, labels, pred):
        add(name, len(labels), (sum(int(pred(i, j)) << k for k, i in enumerate(labels))
                                for j in labels))

    for r in range(1, 6):
        add("I" + str(r), r, (1 << i for i in range(r)))
    square("reverse", range(8), lambda i, j: i + j == 7)
    square("triangle", range(8), lambda i, j: i <= j)
    square("Sylvester", range(1, 16), lambda i, j: (i & j).bit_count() & 1)
    square("disjoint", range(16), lambda i, j: not i & j)
    pairs = [i for i in range(32) if i.bit_count() == 2]
    square("Kneser", pairs, lambda i, j: not i & j)
    square("Johnson", pairs, lambda i, j: (i & j).bit_count() == 1)
    square("Paley", range(7), lambda i, j: (i - j) % 7 in (1, 2, 4))
    for p in (2, 3):
        pts = [(1, i, j) for i in range(p) for j in range(p)]
        pts += [(0, 1, j) for j in range(p)] + [(0, 0, 1)]
        square("PG" + str(p), pts, lambda a, b: sum(x * y for x, y in zip(a, b)) % p == 0)
    add("RM", 16, (sum((((x & a).bit_count() + b) & 1) << x for x in range(16))
                   for a in range(16) for b in range(2)))
    print("full row ranks", *samples.values())


def tensor_checks():
    for order in range(2, 9):
        n = 1 << order
        odd = [x for x in range(n) if x.bit_count() & 1]
        require(len(odd) == 1 << (order - 1), "parity support")
        for x in range(n):
            require(2 * (x in odd) == 1 - (-1) ** x.bit_count(), "tensor factors")
        require(rank([[0, 1], [1, 0]]) == 2, "tensor slice")
    require(max(abs(a - b) for a, b in product((0, 1), repeat=2)) == 1, "box witness")
    print("tensor parity orders 2 to 8")


def partition_identities():
    for q in range(1, 6):
        labels = list(product(range(2), range(q), range(q)))
        for i, (batch, a, b) in enumerate(labels):
            for j, (other, x, y) in enumerate(labels):
                whole = int(batch == other)
                diagonal = int(i == j)
                hits = 0
                for h in range(6):
                    hits += whole * int(a + h * b == x + h * y)
                    target = (h + 1) * diagonal
                    positive = hits - target
                    require(0 <= positive <= whole, "Boolean off diagonal")
                    require(positive - hits == -target, "negative coefficient")
                    require(whole - positive + hits - whole == target, "positive coefficient")
    print("partition identities, side lengths 1 to 5, magnitudes 1 to 6")


def constants():
    # Integer comparisons used for the entropy and cube bounds.
    require(2 * 4 * 3 < 3 * 9, "entropy constant")
    require(4 ** 4 > 3 ** 5 and 4 * 3 ** 5 < 4 ** 5, "tail estimates")
    require(3 * 5 == 15 and 2 * 15 == 30 and 1 + 3 * 15 == 46, "affine losses")
    require(30 + 46 == 76 and 4 * 76 == 304 and 2 * 20 > 30, "support count")
    require(2 * (104 + 46) * 64 * 16 == 102400 * 3, "tail absorption")
    require(4 * 4 * 3 <= 192, "sign dictionary")
    require(11 * 277 == 3047 and 2 ** 3 == 8 and 2 ** 4 == 16, "parameters")


def main():
    require(resource.getrlimit(resource.RLIMIT_AS) == (235_000_000, 235_000_000), "memory")
    constants()
    local_gadget()
    lower_examples()
    enumerate_bounds()
    tagging()
    full_rank_examples()
    tensor_checks()
    partition_identities()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
