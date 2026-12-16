#!/usr/bin/env python3
"""Integer proof by exhaustion for A_3(15,10) <= 37 and A_3(16,10) <= 111.

Run with Python 3.10+ on Linux. No files, network, solver or packages needed.
Mathematical reductions and the meaning of the census are in paper.pdf.
"""
import resource

CAP = 210_000_000
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
limit = min([CAP] + [v for v in (soft, hard) if v != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


# x is encoded by the 15 positions j + 15*x[j]. A common bit is an agreement.
F = (1 << 15) - 1
FULL = (1 << 45) - 1
ID = (0,) * 15
P = tuple(tuple((a + sign * i) % 3 for i in range(3))
          for sign in (1, -1) for a in range(3))
MUL = tuple(tuple(P.index(tuple(p[j] for j in q)) for q in P) for p in P)
INV = tuple(row.index(0) for row in MUL)


def encode(word):
    return sum(1 << (j + 15 * v) for j, v in enumerate(word))


def triple(labels):
    return tuple(encode(P[p][i] for p in labels) for i in range(3))


def balanced():
    for zeros in combinations(range(15), 5):
        x = sum(1 << i for i in zeros)
        for ones in combinations(bits(F ^ x), 5):
            y = sum(1 << i for i in ones)
            yield x | (y << 15) | ((F ^ x ^ y) << 30)


def fit(words, labels):
    # The three counts sum to 15.
    x, y, _ = triple(labels)
    return [w for w in words if (w & x).bit_count() == (w & y).bit_count() == 5]


def adjacent(seq):
    return sum(1 << j for j in range(14) if seq[j] == seq[j + 1])


def equal_next(x):
    u = x & (x >> 1)
    return (u | (u >> 15) | (u >> 30)) & (F >> 1)


def ordered(x, mask):
    # Sort letters within intervals of interchangeable positions.
    return not (mask & (((x >> 30) & ((x >> 1) | (x >> 16)))
                        | ((x >> 15) & (x >> 1))))


def graph(words):
    """Bit-parallel addition of the 15 agreement indicators for each vertex."""
    all_bits = (1 << len(words)) - 1
    lines = [0] * 45
    for i, x in enumerate(words):
        b = 1 << i
        for j in bits(x):
            lines[j] |= b
    edges, counts = [], []
    for x in words:
        a = b = c = d = 0
        for j in bits(x):
            z = lines[j]
            carry = a & z
            a ^= z
            z = b & carry
            b ^= carry
            d |= c & z  # no overflow past 15
            c ^= z
        low = all_bits & ~(d | c)
        mid = c & ~(d | b)
        edges.append(low | mid)
        counts.append((low & ~(a | b), low & a & ~b, low & b & ~a,
                       low & b & a, mid & ~a, mid & a))
    return edges, counts, lines


def has_clique(edges, vertices, k):
    if vertices.bit_count() < k:
        return False
    if k == 1:
        return True
    # Greedily color as many vertices as possible with k-1 colors.
    rest = vertices
    for _ in range(k - 1):
        pool = rest
        while pool:
            b = pool & -pool
            rest ^= b
            pool ^= b
            pool &= ~edges[b.bit_length() - 1]
        if not rest:
            return False
    # Any k-clique must have a first uncolored vertex.
    while rest:
        b = rest & -rest
        rest ^= b
        vertices ^= b
        if has_clique(edges, vertices & edges[b.bit_length() - 1], k - 1):
            return True
    return False


def self_test():
    for x, y, j in product(range(3), range(3), range(14)):
        letters = [0] * 15
        letters[j], letters[j + 1] = x, y
        w = encode(letters)
        check(ordered(w, 1 << j) == (x <= y), "order")
        check(bool(equal_next(w) & (1 << j)) == (x == y), "equality")
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            e = [0] * n
            for index in bits(mask):
                i, j = pairs[index]
                e[i] |= 1 << j
                e[j] |= 1 << i
            for k in range(1, n + 2):
                slow = any(all(e[i] >> j & 1 for i, j in combinations(t, 2))
                           for t in combinations(range(n), k))
                check(slow == has_clique(e, (1 << n) - 1, k), "clique test")
    words = [encode([0] * h + [1] * (15 - h)) for h in range(16)]
    e, g, _ = graph(words)
    for i, j in product(range(16), repeat=2):
        check((e[i] >> j & 1) == (abs(i - j) >= 10), "edge test")
        for t in range(6):
            check((g[i][t] >> j & 1) == (15 - abs(i - j) == t), "count test")
    check(all(6 * (8 - t - s) + 3 * t + 5 * s > 38
              for t in range(3) for s in range(4)), "component count")


# Two perpendicular triples have 5-a copies of each rotation and a of
# each reflection in their relative list of permutations.
def profile(a):
    return [5 - a] * 3 + [a] * 3


def base(a):
    return tuple(p for p, n in enumerate(profile(a)) for _ in range(n))


def shapes():
    for a, b, small in combinations_with_replacement(range(3), 3):
        for c in (small, 5 - small):
            # Intersection of the two sets of reflection positions.
            if (a + b - c) % 2 == 0 and 0 <= a + b - c <= 2 * a:
                yield a, b, c


def third_lists(a, b, c):
    """Sort the third list independently in each cell of the second."""
    rem, rel = profile(b), profile(c)
    options = [list(combinations_with_replacement(range(6), n)) for n in profile(a)]

    def extend(p, prefix):
        if p == 6:
            yield prefix
            return
        table = MUL[INV[p]]
        for row in options[p]:
            for q in row:
                rem[q] -= 1
                rel[table[q]] -= 1
            if min(rem) >= 0 and min(rel) >= 0:
                yield from extend(p + 1, prefix + row)
            for q in row:
                rem[q] += 1
                rel[table[q]] += 1

    yield from extend(0, ())


# A column is a tuple of 3 or 4 permutations, beginning with the identity.
# Use one byte per column, so the changes of coordinates are table lookups.
def pack(col):
    result = 0
    for p in col[1:]:
        result = 6 * result + p
    return result


def make_key(k):
    cols = [(0,) + u for u in product(range(6), repeat=k - 1)]
    pad = bytes(256 - len(cols))
    # Relabel each triple so the chosen anchor column is all identities.
    anchor = [bytes(pack([MUL[p][INV[r]] for p, r in zip(col, root)])
                    for col in cols) + pad for root in cols]

    def change(col, perm, h):
        t = [MUL[h][MUL[col[i]][INV[h]]] for i in perm]
        return pack([MUL[INV[t[0]]][v] for v in t])

    maps = [bytes(change(col, perm, h) for col in cols) + pad
            for perm in permutations(range(k)) for h in range(6)]

    def key(rows):
        seq = bytes(pack(col) for col in zip(*rows))
        freq = Counter(seq)
        top = max(freq.values())
        # Only equality of keys is used. Completeness of this invariant is unnecessary.
        return min(bytes(sorted(normal.translate(f)))
                   for r in freq if freq[r] == top
                   for normal in (seq.translate(anchor[r]),) for f in maps)

    return key


key3, key4 = make_key(3), make_key(4)


def automorphisms(rows):
    """Yield explicit isometries of the four triples, on the 45 bit positions."""
    tab = list(zip(*rows))
    freq = Counter(tab)
    ref = max(freq, key=freq.get)
    rev = {v: [i for i in range(15) if tab[i] == v] for v in freq}
    for block in rev.values():
        for j, k in zip(block, block[1:]):
            yield [1 << (i + (k - j if i % 15 == j else j - k if i % 15 == k else 0))
                   for i in range(45)]
    for v in freq:
        if freq[v] != freq[ref]:
            continue
        for h, perm in product(range(6), permutations(range(4))):
            # At the anchor h * v[perm[t]] * g[t] = ref[t].
            g = [MUL[INV[v[p]]][MUL[INV[h]][rr]] for p, rr in zip(perm, ref)]
            take = {w: loc[:] for w, loc in rev.items()}
            f = [0] * 45
            for i, col in enumerate(tab):
                left = INV[MUL[col[perm[0]]][g[0]]]
                target = tuple(MUL[left][MUL[col[p]][t]] for p, t in zip(perm, g))
                if not take.get(target):
                    break
                j = take[target].pop()
                for s in range(3):
                    f[i + 15 * s] = 1 << (j + 15 * P[left][s])
            else:
                yield f


def orbit_reps(words, rows):
    pos = {w: i for i, w in enumerate(words)}
    generators = list(automorphisms(rows))
    old = set(w for row in rows for w in triple(row))
    for f in generators:
        check(sorted(f) == [1 << i for i in range(45)], "permutation")
        for j in range(15):
            check(len({(f[j+15*s].bit_length()-1) % 15 for s in range(3)}) == 1, "coordinate triple")
        check({sum(f[t] for t in bits(w)) for w in old} == old, "stabilizer")
    support = [list(bits(w)) for w in words]
    visited = set()
    for i in range(len(words)):
        if i in visited:
            continue
        yield i
        visited.add(i)
        stack = [i]
        while stack:
            t = stack.pop()
            for f in generators:
                j = pos[sum(f[l] for l in support[t])]
                if j not in visited:
                    stack.append(j)
                    visited.add(j)


def pair_check(rows, words, census):
    # Among the remaining 26 words there is a singular component of size
    # at most six. Two vertices in it have at most three agreements.
    e, g, _ = graph(words)
    mask = F >> 1
    for row in rows:
        mask &= adjacent(row)
    for i in orbit_reps(words, rows):
        ties = mask & equal_next(words[i])
        for j in bits(g[i][0] | g[i][1] | g[i][2] | g[i][3]):
            if not ordered(words[j], ties):
                continue
            common = g[i][5] & g[j][5]
            if common.bit_count() >= 20:
                census[3] += 1
                check(not has_clique(e, common, 20), ("pair", rows, i, j))


def restricted_fourth(words, q, mask):
    # The fourth triple has the orientation of the first or the third.
    # Label it by its letters at position zero, fixing the sign there.
    signs = {ID, tuple(3 * ((p // 3) ^ (q[0] // 3)) for p in q)}
    pool = set(words)
    for x in words:
        if not x & 1 or not ordered(x, mask):
            continue
        letters = tuple(((x >> (j + 15)) & 1) + 2 * ((x >> (j + 30)) & 1)
                        for j in range(15))
        for sign in sorted(signs):
            row = tuple(s + v for s, v in zip(sign, letters))
            _, y, z = triple(row)
            if y in pool and z in pool:
                yield row


def general_fourth(words, mask, census):
    e, g, lines = graph(words)
    for i in bits(lines[0]):
        x = words[i]
        if not ordered(x, mask):
            continue
        ties = mask & equal_next(x)
        for j in bits(g[i][0] & lines[15]):
            if ordered(words[j], ties):
                census[2] += 1
                check(not has_clique(e, g[i][5] & g[j][5], 26), ("fourth", i, j))


def quadruples():
    cached_a = None
    for a, b, c in shapes():
        p = base(a)
        if a != cached_a:
            pool = fit(balanced(), p)
            cached_a = a
        seen3, seen4 = set(), set()
        census = [0, 0, 0, 0]
        for q in third_lists(a, b, c):
            census[0] += 1
            k = key3((ID, p, q))
            if k in seen3:
                continue
            seen3.add(k)
            census[1] += 1
            words = fit(pool, q)
            mask = adjacent(p) & adjacent(q)
            if a:
                general_fourth(words, mask, census)
            else:
                for r in restricted_fourth(words, q, mask):
                    rows = (ID, p, q, r)
                    k4 = key4(rows)
                    if k4 in seen4:
                        continue
                    seen4.add(k4)
                    census[2] += 1
                    pair_check(rows, fit(words, r), census)
        print("profile", (a, b, c), tuple(census), flush=True)
        yield (a, b, c), tuple(census)


def star_blocks(t):
    for w in combinations_with_replacement(range(6), 5):
        if all(sum(P[r][i] == 1 for r in w) == sum(P[r][i] == 2 for r in w)
               == (1 if i == t else 2) for i in range(3)):
            yield w


def star_pool():
    def block(k):
        letters = (0,) * k + (1, 2) * ((5 - k) // 2)
        return sorted(set(map(encode, permutations(letters))))

    options = {k: block(k) for k in (1, 3)}
    return [x | (y << 5) | (z << 10)
            for m in sorted(set(permutations((3, 1, 1))))
            for x, y, z in product(*(options[k] for k in m))]


def stars():
    pool = star_pool()
    check(len(pool) == len(set(pool)) == 54000, "star pool")
    census = [0, 0, 0]
    for p, q, r in product(*(star_blocks(t) for t in range(3))):
        census[0] += 1
        row = p + q + r
        words = fit(pool, row)
        check(len(words) == 2535, "first triple")
        e, g, lines = graph(words)
        mask = adjacent(row) & ~((1 << 4) | (1 << 9))
        for i in bits(lines[0]):
            if not ordered(words[i], mask):
                continue
            for j in bits(g[i][0] & lines[15]):
                common = g[i][5] & g[j][5]
                census[1] += 1
                for l in bits(common & lines[0]):
                    for h in bits(g[l][0] & common & lines[15]):
                        census[2] += 1
                        check(not has_clique(e, common & g[l][5] & g[h][5], 24),
                              ("star", row, i, j, l, h))
    print("star", tuple(census), flush=True)
    return tuple(census)


def lp_certificates():
    from fractions import Fraction as Q
    from math import comb

    def kraw(n, j, i):
        return sum((-1)**h * 2**(j-h) * comb(i, h) * comb(n-i, j-h)
                   for h in range(j+1))

    for n, primal, dual, expected in (
        (15, {0: 1, 10: 42, 15: 2}, (30, 16, 2), 45),
        (16, {0: 37, 10: 3864, 14: 600, 15: 224}, (74, 33, 8, 1), Q(4725, 37)),
    ):
        check(all((i == 0 or 10 <= i <= n) and v >= 0 for i, v in primal.items()),
              "LP support")
        for j in range(n+1):
            check(sum(v * kraw(n, j, i) for i, v in primal.items()) >= 0,
                  ("LP primal", n, j))

        def f(i):
            return sum(c * kraw(n, j, i) for j, c in enumerate(dual))

        check(dual[0] > 0 and min(dual) >= 0 and max(f(i) for i in range(10, n+1)) <= 0,
              "LP dual")
        check(Q(sum(primal.values()), primal[0]) == Q(f(0), dual[0]) == expected,
              "LP equality")
        print("Delsarte LP", n, expected, flush=True)

    for n, size, denominator in ((15, 38, 190190), (16, 112, 560560)):
        check(comb(n, 15) * comb(15, 9) == comb(n, 9) * comb(n - 9, 6), "erasures")
        check(Q(size - 37 * 3**(n - 15), size * comb(15, 9)) == Q(1, denominator),
              "channel comparison")


def main():
    self_test()
    lp_certificates()
    star_count = stars()
    counts = dict(quadruples())
    # Reproduction checks only. The searches above never read these numbers.
    check(star_count == (8, 11508, 399784), "star census")
    check(counts == {
        (0, 0, 0): (21, 5, 12, 290195),
        (0, 1, 1): (63, 6, 56, 1053982),
        (0, 2, 2): (105, 9, 114, 3592187),
        (1, 1, 2): (171, 6, 5230, 0),
        (1, 2, 3): (270, 8, 11651, 0),
        (2, 2, 2): (3249, 23, 39347, 0),
    }, "profile census")
    upper = 38 - 1
    check(upper < 39 and 3 * upper < 114, "table comparison")
    print("A_3(15,10) <=", upper, "and A_3(16,10) <=", 3 * upper)
    print("RLIMIT_AS", limit, "bytes, peak RSS", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, "KiB")
    print("0 failures")


if __name__ == "__main__":
    main()
