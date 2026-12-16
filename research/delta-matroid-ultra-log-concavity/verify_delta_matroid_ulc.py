"""Exact finite checks for the delta-matroid ultra-log-concavity paper."""
import resource

resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product


def need(test, evidence):
    if not test:
        raise ValueError(evidence)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x -= b


def encode(vertices):
    return sum(1 << x for x in set(vertices))


def exchange(n, f):
    """Literal ordered-pair symmetric exchange, including the one-flip option."""
    need(0 < f < 1 << (1 << n), (n, f))
    xs = list(bits(f))
    steps = [tuple(1 << i for i in bits(s)) for s in range(1 << n)]
    for x in xs:
        for y in xs:
            diff = steps[x ^ y]
            for i in diff:
                if not any(f >> (x ^ (i | j)) & 1 for j in diff):
                    raise ValueError(("exchange", n, x, y, i))


@lru_cache(None)
def tables(n):
    size = 1 << n
    low = tuple(encode(x for x in range(size) if not x & (1 << i))
                for i in range(n))
    neighbors = tuple(tuple(1 << (x ^ (1 << i)) for i in range(n))
                      for x in range(size))
    return low, neighbors, tuple(x.bit_count() for x in range(size))


@lru_cache(120000)
def cylinder(n, e, coords):
    low = tables(n)[0]
    c = (1 << (1 << n)) - 1
    for i in bits(coords):
        c &= ~low[i] if e >> i & 1 else low[i]
    return c


def holes(n, f):
    """For each absent vertex, find its feasible directions and cylinder."""
    neighbors = tables(n)[1]
    for e in bits(((1 << (1 << n)) - 1) ^ f):
        m = sum(1 << i for i, t in enumerate(neighbors[e]) if t & f)
        yield 1 << e, cylinder(n, e, m) if m else 0


def check_fast(n, f):
    need(0 < f < 1 << (1 << n), (n, f))
    for e, c in holes(n, f):
        if c & f:
            raise ValueError(("hole", n, f, e))


def profile(n, f):
    """Count distinct projections, indexed by retained coordinate mask."""
    masks = [f]
    for i, low in enumerate(tables(n)[0]):
        shift = 1 << i
        masks += [(x | (x >> shift)) & low for x in masks]
    return tuple(x.bit_count() for x in reversed(masks))


def coefficients(n, b):
    a = [0] * (n + 1)
    for k, count in zip(tables(n)[2], b):
        a[k] += count
    return tuple(a)


def turan(a):
    n = len(a) - 1
    need(a[0] == 1 and min(a) > 0, a)
    for k in range(1, n):
        s = a[k] * a[k]
        t = a[k - 1] * a[k + 1]
        gaps = ((n - k) * s - (n - k + 1) * t,
                k * (2 * n - k) * s - (k + 1) * (2 * n - k + 1) * t,
                k * (n - k) * s - (k + 1) * (n - k + 1) * t)
        if min(gaps) < 0:
            raise ValueError(("Turan", k, a, gaps))


def exact_quotient(a, b):
    q, remainder = divmod(a, b)
    if remainder:
        raise RuntimeError(("inexact elimination", a, b))
    return q


def psd(h):
    """Exact Schur complements, keeping positive scale via Bareiss division."""
    last = 1
    while h:
        a = h[0][0]
        if a < 0:
            return False
        if a == 0:
            if any(h[0]):
                return False
            h = [row[1:] for row in h[1:]]
        else:
            top = h[0][1:]
            h = [[exact_quotient(a * v - row[0] * u, last)
                  for v, u in zip(row[1:], top)]
                 for row in h[1:]]
            last = a
    return True


@lru_cache(None)
def derivative_masks(n):
    return tuple((s, tuple(1 << i for i in bits(s)))
                 for s in range(1 << n) if s.bit_count() >= 2)


def signature(n, b, omitted):
    """All nonzero coordinate derivatives of order n minus two, b positive."""
    full = (1 << n) - 1
    for s, steps in derivative_masks(n):
        base = s if omitted else full ^ s
        m = len(steps)
        w = m * b[base]
        u = [(i, b[base ^ i]) for i in steps]
        if not psd([[(m - 1) * v * t - (w * b[base ^ i ^ j] if i != j else 0)
                     for j, t in u] for i, v in u]):
            return s
    return 0


def orbit(n, f):
    xs = list(bits(f))
    out = set()
    for p in permutations(range(n)):
        moved = [sum(1 << p[i] for i in bits(x)) for x in xs]
        for t in range(1 << n):
            out.add(sum(1 << (x ^ t) for x in moved))
    return out


def joins(n, level, compress):
    """Join valid n-dimensional slices, allowing either slice to be empty."""
    rules = {}
    for f in level:
        forbidden = 0
        test = []
        if f:
            for e, c in holes(n, f):
                if c:
                    test.append((e, c))
                else:
                    forbidden |= e
        rules[f] = forbidden, test
    unseen = set(level)
    for a in level:
        if a not in unseen:
            continue
        group = orbit(n, a) if compress else {a}
        need(group <= unseen, ("orbit", n, a))
        unseen.difference_update(group)
        avoid, test = rules[a]
        for b in level:
            if b & avoid:
                continue
            other, back = rules[b]
            if a & other:
                continue
            if any(b & c and not b & e for e, c in test):
                continue
            if any(a & c and not a & e for e, c in back):
                continue
            yield a, b, len(group)
    need(not unseen, "incomplete orbit traversal")


def census():
    level = [0, 1]
    for n, expected in enumerate((3, 15, 155, 5959, 4980259), 1):
        next_level = []
        profiles = {}
        half = 1 << (n - 1)
        pre = {f: profile(n - 1, f) for f in level}
        reps = 0
        for a, b, mult in joins(n - 1, level, n == 5):
            if n < 5:
                next_level.append(a | (b << half))
            if not (a or b):
                continue
            reps += 1
            key = pre[a | b] + tuple(x + y for x, y in zip(pre[a], pre[b]))
            profiles[key] = profiles.get(key, 0) + mult
        total = sum(profiles.values())
        need(total == expected, (n, total))
        if n <= 3:
            direct = set()
            for f in range(1, 1 << (1 << n)):
                try:
                    exchange(n, f)
                except ValueError:
                    continue
                direct.add(f)
            need(set(next_level) == direct | {0}, ("literal census", n))
        results = set()
        signed = 0
        for key, multiplicity in profiles.items():
            a = coefficients(n, key)
            turan(a)
            if a[-1] == 1 << (a[1] - n):
                signed += multiplicity
            results.add(a)
            if signature(n, key, True) or signature(n, key, False):
                raise ValueError(("census Hessian", n, key))
        need(signed == 3 ** n, ("product families", n, signed))
        print("census", n, total, reps, len(profiles), len(results), signed)
        level = next_level


MORALES = encode([0, 3, 5, 6, 8, 9, 10, 12, 15])
DUCHAMP = encode([0, 3, 5, 6, 8, 11, 13, 14, 15])


def literal_profile(n, f):
    xs = list(bits(f))
    return tuple(len({x & s for x in xs}) for s in range(1 << n))


def verify_case(n, f, expected=None):
    exchange(n, f)
    b = profile(n, f)
    need(b == literal_profile(n, f), ("projection", n, f))
    a = coefficients(n, b)
    if expected is not None:
        need(a == expected, a)
    turan(a)
    need(not signature(n, b, True), ("omissions", n, f))
    return b


def morales_envelope():
    # The excluded four-sets are precisely the seven forbidden transversals.
    bases = set()
    for c in combinations(range(8), 4):
        b = sum(1 << i for i in c)
        pos, neg = b & 15, b >> 4
        if pos ^ neg != 15 or MORALES >> pos & 1:
            bases.add(b)
    need(len(bases) == 63, len(bases))
    image = set()
    for x in bases:
        p, q = x & 15, x >> 4
        fixed = p ^ q
        if fixed == 15:
            image.add(p)
        else:
            need(any(u & fixed == p & fixed and MORALES >> (u ^ (15 ^ fixed)) & 1
                     for u in bits(MORALES)), ("midpoint", x))
        for y in bases:
            for i in bits(x & ~y):
                need(any((x ^ (1 << i) ^ (1 << j)) in bases for j in bits(y & ~x)),
                     ("basis exchange", x, y, i))
    need(encode(image) == MORALES, image)
    need(all(x + y != 7 or x & y for x in bits(MORALES) for y in bits(MORALES)),
         "unexpected decomposition")


def core_examples():
    for name, f, a in (("Morales", MORALES, (1, 8, 24, 32, 9)),
                       ("Duchamp", DUCHAMP, (1, 8, 24, 29, 9))):
        b = verify_case(4, f, a)
        for t in range(16):
            need(verify_case(4, encode(x ^ t for x in bits(f))) == b, t)
        minors = set()
        for flags in product(range(3), repeat=4):
            keep = [i for i in range(4) if not flags[i]]
            fix = 15 ^ sum(1 << i for i in keep)
            plus = sum(1 << i for i in range(4) if flags[i] == 2)
            g = encode(sum(((x >> i) & 1) << j for j, i in enumerate(keep))
                       for x in bits(f) if x & fix == plus)
            if g:
                minors.add((len(keep), g))
        for m, g in sorted(minors):
            verify_case(m, g)
        print(name, a, "distinct nonempty face restrictions", len(minors))
    morales_envelope()


def averaging_test():
    # At q = one half, multiply every coefficient by 2 to the n.
    merges = 0
    for n, f in ((4, DUCHAMP), (4, MORALES), (3, encode([0, 3, 5, 6]))):
        xs = list(bits(f))
        layer = {}
        for t in range(1 << n):
            b = tuple(1 << (n - min(((t ^ x) & s).bit_count() for x in xs))
                      for s in range(1 << n))
            need(not signature(n, b, True), ("fixed signs", f, t))
            layer[t] = b
        for i in range(n):
            new = {}
            e = 1 << i
            for t, b in layer.items():
                if t & e:
                    continue
                c = layer[t | e]
                need(all(b[s] == c[s] for s in range(1 << n) if not s & e),
                     ("common derivative", f, t, i))
                merged = tuple(x + y for x, y in zip(b, c))
                need(not signature(n, merged, True), ("merge", f, t, i))
                new[t] = merged
                merges += 1
            layer = new
    # Every partition type through dimension ten, at both endpoints.
    def partitions(m, cap):
        if not m:
            yield ()
        for x in range(1, min(m, cap) + 1):
            for rest in partitions(m - x, x):
                yield (x,) + rest

    cases = 0
    for m in range(2, 11):
        for sizes in partitions(m, m):
            group = [i for i, size in enumerate(sizes) for _ in range(size)]
            for q in (0, 1):
                h = [[m * (q * (i == j) + (1 - q) * (a == b)) - 1
                      for j, b in enumerate(group)] for i, a in enumerate(group)]
                need(psd(h), ("partition", sizes, q))
                cases += 1
    print("partition matrices", cases, "averaging steps", merges)


def obstructions():
    # The signed form restricts to two disjoint positive directions.
    f = encode([0, 3])
    verify_case(2, f, (1, 4, 2))
    signs = [x | ((3 ^ x) << 2) for x in bits(f)]
    h = [[sum((x >> i & 1) * (x >> j & 1) for x in signs) if i != j else 0
          for j in range(4)] for i in range(4)]
    gram = [[sum(h[i][j] for i in bits(u) for j in bits(v))
             for v in (3, 12)] for u in (3, 12)]
    need(gram == [[2, 0], [0, 2]], gram)
    # The forward unsigned form on ten elements.
    columns = (1, 2, 4, 5, 8, 9, 14, 14, 15, 15)
    independent = []
    for s in range(1024):
        span = {0}
        for i in bits(s):
            span |= {x ^ columns[i] for x in span}
        if len(span) == 1 << s.bit_count():
            independent.append(s)
    f = encode(independent)
    a = (1, 20, 178, 922, 3044, 6602, 9470, 8878, 5227, 1754, 256)
    b = verify_case(10, f, a)
    need(b[1020:] == (111, 156, 182, 256), b[1020:])
    need(signature(10, b, False) == 3, "missing derivative obstruction")
    # Hessian on z, w1, w2 at (1, 1, 1, 10000, ..., 10000).
    h = [[0] * 3 for _ in range(3)]
    for s, c in enumerate(b):
        powers = (10 - s.bit_count(), s & 1, s >> 1 & 1)
        weight = c * 10000 ** ((s >> 2).bit_count())
        for i, u in enumerate(powers):
            for j, v in enumerate(powers):
                h[i][j] += weight * u * (v - (i == j))
    p, q, r = h[0]
    d = h[1][2]
    need(h[1] == [q, 0, d] and h[2] == [r, d, 0] and d > 0, h)
    need(2 * q * r < p * d, h)
    print("signed Gram", gram, "forward profile", b[1020:])
    print("forward Hessian determinant divided by d", 2 * q * r - p * d)


def draw(k):
    # Fixed SplitMix64 stream. Only integer arithmetic is used.
    global state
    mask = (1 << 64) - 1
    state = (state + 0x9E3779B97F4A7C15) & mask
    v = state
    v = ((v ^ (v >> 30)) * 0xBF58476D1CE4E5B9) & mask
    v = ((v ^ (v >> 27)) * 0x94D049BB133111EB) & mask
    return (v ^ (v >> 31)) % k


def matrix_family(n, skew):
    # Pfaffian expansion for alternating matrices. In characteristic two
    # only involutions survive in a symmetric determinant expansion.
    a = [[0] * n for _ in range(n)]
    density = 1 + draw(7)
    for i in range(n):
        if not skew:
            a[i][i] = draw(2)
        for j in range(i + 1, n):
            if draw(8) < density:
                a[i][j] = 1 + draw(100) if skew else 1
                a[j][i] = -a[i][j] if skew else 1
    mod = 101 if skew else 2
    values = [1]
    f = 1
    for s in range(1, 1 << n):
        if skew and s.bit_count() & 1:
            values.append(0)
            continue
        x = s & -s
        i = x.bit_length() - 1
        tail = s ^ x
        value = a[i][i] * values[tail]
        sign = 1
        u = tail
        while u:
            y = u & -u
            value += sign * a[i][y.bit_length() - 1] * values[tail ^ y]
            sign = -sign
            u -= y
        value %= mod
        values.append(value)
        if value:
            f |= 1 << s
    return f


def bouquet(n, nonorientable):
    # Trace the boundary of each subbouquet by pairing its attachment ends.
    word = list(range(n)) * 2
    for i in range(2 * n - 1, 0, -1):
        j = draw(i + 1)
        word[i], word[j] = word[j], word[i]
    twists = 1 + draw((1 << n) - 1) if nonorientable else 0
    arcs = []
    for i in range(n):
        p = 2 * word.index(i)
        q = 2 * word.index(i, (p >> 1) + 1)
        r = 1 ^ (twists >> i & 1)
        arcs.append((p, q + r, p + 1, q + 1 - r))
    ends = 4 * n
    disk = [(i + (1 if i & 1 else -1)) % ends for i in range(ends)]
    match = [i ^ 1 for i in range(ends)]
    f = 1
    for s in range(1, 1 << n):
        i = (s & -s).bit_length() - 1
        p, q, r, t = arcs[i]
        if (s ^ (s >> 1)) >> i & 1:
            match[p], match[q], match[r], match[t] = q, p, t, r
        else:
            match[p], match[q], match[r], match[t] = r, t, p, q
        v, length = disk[match[0]], 2
        while v:
            v = disk[match[v]]
            length += 2
        if length == ends:
            f |= 1 << (s ^ (s >> 1))
    return f


def parity_family(n):
    odd = [s for s in range(1 << n) if s.bit_count() & 1]
    density = 1 + draw(7)
    extra = {s for s in odd if draw(8) < density}
    extra.add(odd[draw(len(odd))])
    return encode(extra) | encode(s ^ 1 for s in odd)


def direct(core, tail):
    return sum(core << (16 * s) for s in bits(tail))


def twist(n, f):
    t = 1 + draw((1 << n) - 1)
    for i in bits(t):
        low = tables(n)[0][i]
        j = 1 << i
        f = ((f & low) << j) | ((f >> j) & low)
    return f


def stress():
    global state
    state = 230501008
    digest = sha256()
    for n in range(5, 11):
        distinct = set()
        vectors = set()
        for sample in range(160):
            tail = matrix_family(n - 4, False)
            cases = [matrix_family(n, True), matrix_family(n, False),
                     bouquet(n, False), bouquet(n, True), parity_family(n),
                     direct(MORALES, tail), direct(DUCHAMP, tail)]
            for f in cases:
                g = twist(n, f)
                check_fast(n, g)
                b = profile(n, g)
                a = coefficients(n, b)
                turan(a)
                distinct.add(g)
                vectors.add(a)
                digest.update(str((n, g, a)).encode("ascii"))
                if sample == 0:
                    need(b == profile(n, f), ("twist", n, g))
                    need(not signature(n, b, True), ("stress omissions", n, g))
                    need(not signature(n, b, False), ("stress forward", n, g))
        print("stress", n, 160 * 7, len(distinct), len(vectors))
    for f, g in product((MORALES, DUCHAMP), repeat=2):
        verify_case(8, direct(f, g))
    need(digest.hexdigest() ==
         "b678e4b24f7ee53cafb7df86cdd8a80bcdd76a4a3953a176e3650802a854ac71",
         "sample transcript changed")
    print("sample SHA256", digest.hexdigest())


if __name__ == "__main__":
    census()
    core_examples()
    averaging_test()
    obstructions()
    stress()
    print("All checks passed.")
