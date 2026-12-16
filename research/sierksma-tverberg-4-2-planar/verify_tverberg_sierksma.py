"""Exact certificate replay for four-part Tverberg counts. Run with Python 3."""

from collections import Counter
from functools import cmp_to_key, lru_cache
from itertools import combinations, permutations, product


def need(condition, reason):
    if not condition:
        raise RuntimeError(reason)


# Each row gives the two potentials on one eight-letter word.
SEEDS = (
    ("00001111",  0, -34),
    ("00010111",  0, -34),
    ("00011011",  0, -34),
    ("00011100",  0, -51),
    ("00011101",  0, -34),
    ("00011110",  0, -34),
    ("00101010",  0,   9),
    ("00101011",  0, -34),
    ("00101100", -4, -25),
    ("00101101",  0, -34),
    ("00101110",  0, -34),
    ("00110010",  2,   2),
    ("00110011",  0, -34),
    ("00110101",  0, -34),
    ("00110110",  0, -34),
    ("00111001",  0, -17),
    ("00111010",  0, -51),
    ("01001010",  0,   5),
    ("01001101",  0, -34),
    ("01001110",  0, -34),
    ("01010101",  0, -12),
    ("01010110",  0,  -9),
    ("01011001",  2,  -4),
    ("01101001",  4,  14),
)


def flip(word):
    return word.translate(str.maketrans("01", "10"))


def words(n):
    for bits in product("01", repeat=n):
        yield "".join(bits)


def potentials():
    table = {w: (0, 0) for w in words(8)}
    assigned = set()
    for w, p, q in SEEDS:
        for v, sign in ((w, 1), (w[::-1], -1), (flip(w), -1), (flip(w[::-1]), 1)):
            pair = sign * p, sign * q
            need(v in table, "Bad key " + v)
            need(v not in assigned or table[v] == pair, "Conflict at " + v)
            table[v] = pair
            assigned.add(v)
    for w in table:
        negative = tuple(-s for s in table[w])
        need(table[flip(w)] == table[w[::-1]] == negative, "Bad symmetry at " + w)
    return table


POT = potentials()


@lru_cache(maxsize=None)
def birch(w):
    if not w:
        return 1
    total = 0
    for i, j in combinations(range(1, len(w)), 2):
        if w[0] == w[j] != w[i]:
            total += birch(w[1:i] + w[i+1:j] + w[j+1:])
    return total


def point_gain(w):
    """Sum of initial potentials at the nine outgoing ends."""
    p = q = 0
    for i, bit in enumerate(w):
        s = w[i+1:] + flip(w[:i])
        a, b = POT[s if bit == "1" else flip(s)]
        p += a
        q += b
    return p, q


def jump(left, right):
    """Potential just after the crossing minus potential just before."""
    old = POT[left + "10" + right]
    new = POT[left + "01" + right]
    return new[0] - old[0], new[1] - old[1]


def crossing_gain(w, i):
    a, b = w[:i], w[i:]
    u, v = jump(a, b)
    s, t = jump(b, flip(a))
    return u + s, v + t


def local_check(n):
    cost, adjusted, slack = Counter(), Counter(), Counter()
    for w in words(n):
        b = birch(w)
        need(b % 2 == 0, "Odd count for " + w)
        for i in ([None] if n == 9 else range(7)):
            p, q = point_gain(w) if i is None else crossing_gain(w, i)
            x, y = b + p, 9 * b + q
            z = y + 16 * (x // 12) - (34 if i is None else 0)
            need(x >= 0 and z >= 0, "Local inequality failed at " + str((w, i)))
            cost[b] += 1
            adjusted[x] += 1
            slack[z] += 1
    stats = sum(cost.values()), adjusted[0], slack[0]
    need(stats == ((512, 360, 360) if n == 9 else (448, 372, 388)), "Local totals")
    print("word length", n, "cases", stats[0], "zero X", stats[1], "zero slack", stats[2])
    for name, hist in (("B", cost), ("X", adjusted), ("slack", slack)):
        print(" ", name, sorted(hist.items()))


def check_rounding():
    # If T is even and less than 36, then sum of floors is at most two.
    for total in range(0, 36, 2):
        need(9 * total + 16 * (total // 12) < 340, "Rounding failed")
    print("excluded even totals", 18, "maximum left side", 9 * 34 + 16 * 2)


# Independent geometric checks. Vectors from a rational center are scaled
# by a common denominator. A simultaneous sign reversal is harmless.
CLOUD = ((1, 3), (6, -2), (-4, -3), (299, 4), (303, -5), (298, -1),
         (7, 298), (-3, 304), (2, 308), (100, 100))
NA = ((46540, 65275), (63120, 58660), (61520, 16135), (54897, 25964),
      (45600, 0), (41640, 19950), (33040, 14735), (19680, 13580),
      (38000, 52220), (0, 44100))
NA_MOVED = ((48378, 64057),) + NA[1:4] + ((45040, -1704),) + NA[5:]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def sign(x):
    return (x > 0) - (x < 0)


def orient(a, b, c):
    return det(sub(b, a), sub(c, a))


def line(a, b):
    return a[1] - b[1], b[0] - a[0], det(a, b)


def cross3(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2],
            a[0]*b[1] - a[1]*b[0])


def general_position(points):
    sides = tuple(sign(orient(a, b, c)) for a, b, c in combinations(points, 3))
    need(len(sides) == 120 and 0 not in sides, "Collinear sample")
    lines = {e: line(points[e[0]], points[e[1]]) for e in combinations(range(10), 2)}
    checked = 0
    for e, f, g in combinations(lines, 3):
        if len(set(e + f + g)) == 6:
            h = cross3(lines[e], lines[f])
            need(sum(a*b for a, b in zip(h, lines[g])) != 0, "Concurrent sample")
            checked += 1
    need(checked == 3150, "Missing line tests")
    return sides


def angle_word(vectors, axis):
    rays = []
    for v in vectors:
        s = sign(det(axis, v))
        need(s != 0, "Cut hit a ray")
        rays.append(((s*v[0], s*v[1]), "1" if s > 0 else "0"))
    rays.sort(key=cmp_to_key(lambda a, b: -sign(det(a[0], b[0]))))
    return "".join(bit for v, bit in rays), [v for v, bit in rays]


def exact_triangles(vectors, labels):
    """Enumerate partitions by signed areas, independent of angular words."""
    if not vectors:
        yield ()
        return
    a = vectors[0]
    for i, j in combinations(range(1, len(vectors)), 2):
        b, c = vectors[i], vectors[j]
        if sign(det(a, b)) == sign(det(b, c)) == sign(det(c, a)):
            rest = vectors[1:i] + vectors[i+1:j] + vectors[j+1:]
            ids = labels[1:i] + labels[i+1:j] + labels[j+1:]
            for tail in exact_triangles(rest, ids):
                yield ((labels[0], labels[i], labels[j]),) + tail


def geometry(name, points, expected):
    sides = general_position(points)
    indices = range(10)
    edges = list(combinations(indices, 2))
    balance = {e: [0, 0] for e in edges}
    counts = [0, 0, 0, 0]
    floors = 0
    partitions = set()

    def add(i, j, gain):
        edge = balance[tuple(sorted((i, j)))]
        for t in (0, 1):
            edge[t] += gain[t]

    for i, a in enumerate(points):
        vec = [sub(b, a) for j, b in enumerate(points) if j != i]
        axis = next((1, k) for k in range(10) if all(det((1, k), v) for v in vec))
        w, _ = angle_word(vec, axis)
        ids = [t for t in indices if t != i]
        triangles = list(exact_triangles(vec, ids))
        partitions.update(tuple(sorted(((i,),) + tri)) for tri in triangles)
        cost = len(triangles)
        need(cost == birch(w), "Point count differs")
        gains = []
        for j in indices:
            if i != j:
                ray = sub(points[j], a)
                s, _ = angle_word([v for v in vec if v != ray], ray)
                add(i, j, POT[s])
                gains.append(POT[s])
        gain = tuple(map(sum, zip(*gains)))
        need(gain == point_gain(w), "Initial words differ")
        floors += (cost + gain[0]) // 12
        counts[0] += cost
    for (i, j), (k, l) in combinations(edges, 2):
        if len({i, j, k, l}) != 4:
            continue
        counts[1] += 1
        a, b, c, d = (points[t] for t in (i, j, k, l))
        if orient(a, b, c) * orient(a, b, d) > 0 or orient(c, d, a) * orient(c, d, b) > 0:
            continue
        if orient(a, b, c) < 0:
            c, d = d, c
        x, y, h = cross3(line(a, b), line(c, d))
        need(h != 0, "Parallel crossing")
        ids = [t for t in indices if t not in (i, j, k, l)]
        vec = [(h*points[t][0] - x, h*points[t][1] - y) for t in ids]
        w, rays = angle_word(vec, sub(b, a))
        cut = sum(det(v, sub(c, d)) > 0 for v in rays)
        s, other = angle_word(vec, sub(c, d))
        cut2 = sum(det(v, sub(a, b)) > 0 for v in other)
        need(cut + cut2 == 6 and s == w[cut:] + flip(w[:cut]), "Crossing words differ")
        add(i, j, jump(w[:cut], w[cut:]))
        add(k, l, jump(s[:cut2], s[cut2:]))
        triangles = list(exact_triangles(vec, ids))
        partitions.update(tuple(sorted(((i, j), (k, l)) + tri)) for tri in triangles)
        cost = len(triangles)
        need(cost == birch(w), "Crossing count differs")
        floors += (cost + crossing_gain(w, cut)[0]) // 12
        counts[2] += 1
        counts[3] += cost
    need(all(v == [0, 0] for v in balance.values()), "Segment cancellation failed")
    need(counts[1] == 630, "Wrong number of edge pairs")
    total = counts[0] + counts[3]
    print(name, "singletons", counts[0], "crossings", counts[2], "two segments",
          counts[3], "total", total, "sum of floors", floors)
    need(len(partitions) == total == expected, "Unexpected geometric count")
    return sides, matrix_for_partitions(partitions)


def geometry_checks():
    _, a = geometry("cloud", CLOUD, 36)
    s, b = geometry("Na", NA, 50)
    t, c = geometry("Na moved", NA_MOVED, 48)
    need(s == t, "Order types differ")
    need(a == b == c and rank(a) == 32, "Restricted matrices disagree")
    print("equal restricted matrices", 3, "size", len(a), "rank", 32)


# Field elements use the low bit for 1 and the high bit for omega.
FIELD = range(4)


def multiply(a, b):
    # Polynomial multiplication followed by reduction modulo X^2 + X + 1.
    raw = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return raw ^ 7 if raw & 4 else raw


MUL = tuple(tuple(multiply(a, b) for b in FIELD) for a in FIELD)


def rank(rows):
    pivots = {}
    for original in rows:
        row = list(original)
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in pivots:
                inv = MUL[a][a]
                pivots[i] = [MUL[inv][x] for x in row]
                break
            row = [x ^ MUL[a][y] for x, y in zip(row, pivots[i])]
    return len(pivots)


def block(x, y, z):
    p, r = x ^ z, y ^ z
    return p, r, MUL[y][p], MUL[x][r]


def gram(rows, size):
    mat = [[0] * size for _ in range(size)]
    for v in rows:
        need(len(v) == size, "Incorrect vector length")
        nz = [(i, s) for i, s in enumerate(v) if s]
        for i, s in nz:
            for j, t in nz:
                mat[i][j] ^= MUL[s][t]
    return mat


def block_checks():
    for x, y, z, t in product(FIELD, repeat=4):
        a, b, c, d = block(x, y, z)
        need(block(x ^ t, y ^ t, z ^ t) == (a, b, c ^ MUL[t][a], d ^ MUL[t][b]),
             "Wrong translation on the triple")
    mat = gram((block(*v) for v in permutations((1, 2, 3))), 4)
    need(mat == [[int(i + j == 3) for j in FIELD] for i in FIELD], "Triple form")
    # Values of a function in ker L on a translation orbit are affine in t.
    for a, b, c, d in product(FIELD, repeat=4):
        acc = 0
        for t in FIELD:
            acc ^= MUL[a ^ MUL[t][b]][c ^ MUL[t][d]]
        need(not acc, "Orbit product sum")
    print("triple translations", 256, "affine product sums", 256, "triple rank", rank(mat))


def check_operator():
    # A subset indexes the product of those variables. Translation expands it
    # over all submasks. The chosen shift in L is omega, encoded by 2.
    ranks = []
    for m in range(1, 9):
        size = 1 << m
        powers = [1]
        for _ in range(m):
            powers.append(MUL[powers[-1]][2])
        rows = []
        for mask in range(size):
            row = [0] * size
            if mask:
                submask = mask
                while submask:
                    submask = (submask - 1) & mask
                    degree = bin(mask ^ submask).count("1")
                    row[submask] = powers[degree] ^ 2
            rows.append(row)
        r = rank(rows)
        need(size - 2*r == 1 << ((m + 1) // 2), "Wrong homology dimension")
        ranks.append(r)
    print("operator ranks for m from 1 to 8", ranks)


def restricted_values(c):
    # In each of three blocks select one of the pairs (p_i, q_i).
    # In the three formal variables take 1, X, Y, Z, XY + YZ, XY + XZ.
    triples = [block(*c[i:i+3]) for i in (1, 4, 7)]
    result = []
    for choices in product(range(2), repeat=3):
        factors = [(v[j], v[j+2]) for v, j in zip(triples, choices)]
        t = [MUL[MUL[factors[0][i]][factors[1][j]]][factors[2][k]]
             for i, j, k in product(range(2), repeat=3)]
        result.extend((t[0], t[4], t[2], t[1], t[6] ^ t[3], t[6] ^ t[5]))
    return result


def matrix_for_partitions(partitions):
    def evaluations():
        for parts in partitions:
            need(len(parts) == 4 and parts[0][0] == 0, "Invalid rooted partition")
            for perm in permutations((1, 2, 3)):
                c = [None] * 10
                for part, label in zip(parts, (0,) + perm):
                    for i in part:
                        c[i] = label
                yield restricted_values(c)
    return gram(evaluations(), 48)


def main():
    local_check(9)
    local_check(6)
    check_rounding()
    block_checks()
    check_operator()
    geometry_checks()
    print("All checks passed.")


if __name__ == "__main__":
    main()
