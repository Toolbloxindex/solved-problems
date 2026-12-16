#!/usr/bin/env python3
"""Standalone integer and rational certificates. Run with python3 -I -B."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from itertools import combinations, permutations, product, zip_longest
from math import comb, factorial, isqrt

CHECKS = 0
GENERAL = F(3, 44)
PLANE = F(77, 1000)
UNIT = F(1, 10**8)


def require(ok, detail):
    global CHECKS
    CHECKS += 1
    if not ok:
        raise ArithmeticError(detail)


def root(x):
    return isqrt(int(x * 10**16)) * UNIT


def upper(x):
    return root(x) + UNIT


def plus(*polys):
    return [sum(r) for r in zip_longest(*polys, fillvalue=0)]


def times(*polys):
    out = [1]
    for p in polys:
        v = [0] * (len(out) + len(p) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(p):
                v[i + j] += a * b
        out = v
    return out


def nonnegative(poly, depth=0):
    # Coefficients of (1+t)^n poly(t/(1+t)).
    n = len(poly) - 1
    if all(sum(comb(n-i, k-i)*poly[i] for i in range(k+1)) >= 0
           for k in range(n+1)):
        require(True, "nonnegative polynomial")
        return
    require(depth < 24, ("polynomial", poly))
    left = [a * 2**(n-i) for i, a in enumerate(poly)]
    right = [sum(comb(i, j)*left[i] for i in range(j, n+1)) for j in range(n+1)]
    nonnegative(left, depth+1)
    nonnegative(right, depth+1)


FILTERS = [(F(1207, 1000), F(28033, 100000), F(732, 10000)),
           (F(11547, 10000), F(11547, 60000), F(0)),
           (F(1), F(0), F(0))]
# Harmonic, q denominator, exponent loss coefficients for U and V.
ENVELOPES = [(3, 10, 39, 21), (3, 4, 36, 22),
             (5, 10, 340, 278), (5, 5, 313, 260)]


def filter_proofs():
    for a, b, c in FILTERS:
        p = [0, a+3*b+5*c, 0, -4*b-20*c, 0, 16*c]
        nonnegative(plus([1], p))
        nonnegative(plus([1], times([-1], p)))
    for m, d, loss_u, loss_v in ENVELOPES:
        f = [3, -2] if m == 3 else [5, -20, 4]
        num = times([2*(d-1)], f, f)
        den = times([d], *([[1, 2]]*m))
        # Lower bound for -log(1-s*num/den) divided by s.
        coeff = factorial(16)
        p = [0]
        for j in range(1, 17):
            term = times([0]*(j-1)+[coeff//j], *([num]*j + [den]*(16-j)))
            p = plus(p, term)
        base = times([coeff//d], *([den]*16))
        diff = plus(p, times([-2*m*m*(d-1)], base))
        nonnegative(plus(diff, times([0, d*loss_u], base)))
        nonnegative(plus(times([1, -2, 1], diff), times([0, d*loss_v], base)))


def taylor(x):
    v = F(1)
    for i in range(24, 0, -1):
        v = 1 + v*x/i
    return v


def inverse_b(u):
    v = root(u)
    t = 1-v
    return 1 / ((taylor(t)+2*t**25/factorial(25))*upper(1+2*v))


def tilt_cell(l, u, v):
    y = inverse_b(l)
    errors = []
    for m, d, loss_u, loss_v in ENVELOPES:
        t = 2*m*m*F(d-1, d) - min(loss_u*u, loss_v*v)
        errors.append(1/root(taylor(max(F(0), t))))
    e, f, g, h = errors
    slope = 2+8*u-4*u/(1-u) if u <= F(29, 100) else F(27, 10)
    best_mean = F(0)
    cap = F(1)
    for a, b, c in FILTERS:
        mean = a*root(2)*y - (10*b*e+10*c*g)/root(F(27, 100))
        err = 4*(16*b*f+25*c*h)
        best_mean = max(best_mean, mean)
        if mean <= 0:
            continue
        den = mean**2 - 2*GENERAL*a*y*slope
        if den > 0:
            cap = min(cap, 2*GENERAL*(1+err-a*y)/den)
    return best_mean, cap


# Each endpoint is in thousandths. None means no upper restriction on V.
CAPS = [(100, 292), (120, 312), (140, 320), (160, 330), (180, 338),
        (200, 349), (220, 364), (240, 384), (None, 420)]
MEANS = [(350, 625), (400, 610), (None, 599)]


def tilts():
    filter_proofs()
    require(31*10000 > 40*69**2, "large U forces V above two fifths")
    require(root(F(2))*inverse_b(F(31, 100)) > F(599, 1000), "large U")
    # For U >= 31/100 use the first harmonic and the global slope bound.
    y = inverse_b(F(31, 100))
    require((root(2)**2*y*y-2*GENERAL*y*F(27, 10))*F(420, 1000)
            > 2*GENERAL*(1-y), "large U cap")
    count = 0
    for limit in [100,120,140,160,180,200,220,240,350,400,None]:
        v = F(limit, 1000) if limit else F(10**6)
        bound_x = F(next(a for end, a in CAPS if end is None or
                         (limit is not None and limit <= end)), 1000)
        bound_m = F(next(a for end, a in MEANS if end is None or
                         (limit is not None and limit <= end)), 1000)
        for i in range(310):
            l, u = F(i, 1000), F(i+1, 1000)
            if l > v*(1-l)**2:
                break
            mean, cap = tilt_cell(l, u, v)
            require(mean >= bound_m, ("mean", i, limit, mean))
            require(cap <= bound_x, ("cap", i, limit, cap))
            count += 1
    print("tilt cells", count)


def leverage():
    # The variable in the first test is the scaled first row energy.
    # Prove (1-q)^2 >= (5/4) (3/10-q^2)(1+q)^2.
    nonnegative(plus([40, -80, 40], times([-5], [3, 0, -10], [1, 2, 1])))
    # For two rows use only the last 38/100 units of leverage.
    for i in range(3000):
        left = F(i, 10000)
        right = left + F(1, 10000)
        require(upper(F(8, 7)*upper(2*right)) +
                upper(F(38, 248)*(F(3, 10)-left)) < 1, ("leverage", i))


def row_cost(x):
    lower = 0
    for end, cap in CAPS:
        if x <= F(cap, 1000):
            return x*x*F(lower, 1000)
        lower = end
    raise ArithmeticError("cap already rules out eigenvalue")


def residual_fourth(s, m):
    w = min(s, m)
    return w*w+(s-w)*min(w, s-w)


def moments(target, x, raw, corrected, lo, hi):
    # x bounds the squared spectral radius from below.
    v = 0
    for end, mean in MEANS:
        k = min(corrected, raw-16*x*x*F(v, 1000))
        v = end
        if target*k < F(4641, 10000):
            continue
        r = x*F(mean, 1000)**2/(4*target) if x >= F(27, 100) else F(0)
        if r >= 1 or r*r > target*k:
            continue
        t = max(lo, root(r**3/target)-upper((1-r)*(k-r*r/target)))
        if t > hi:
            continue
        d = 4*k-3*max(0, t)**2
        if d < 0:
            continue
        a = t if t > 0 and 9*t*t >= k else max(hi, 0)
        if d+upper(d)*a >= 2/target:
            return False
    return True


def general_box(l, j, side):
    h, k = l+side, j+side
    if j > h or l+j > 1:
        return True
    z = 1-l-j
    raw = 3+12*min(h, h*h+k*k+residual_fourth(z, k))
    if GENERAL*raw < F(4641, 10000):
        return True
    a, b = root(8*l**3), upper(8*h**3)
    c, d = root(8*j**3), upper(8*k**3)
    e = z*upper(8*min(z, k))
    for pos, second in product((False, True), repeat=2):
        if (pos and l > F(42, 100)) or (second and j > F(42, 100)):
            continue
        cost = (row_cost(l) if pos else 0)+(row_cost(j) if second else 0)
        lo = (a if pos else -b)+(c if second else -d)-e
        hi = (b if pos else -a)+(d if second else -c)+e
        if not moments(GENERAL, l, raw, raw-16*cost, lo, hi):
            return False
    return True


def plane_box(l, j, o, side):
    h, k, i = l+side, j+side, o+side
    if o > k or l+j+o > 1:
        return True
    s = upper(k)+upper(i)-root(l)
    if s < 0 or 1-h-k-i > min(s*s, upper(h)*s):
        return True
    w = 1-l-j-o
    y = min(w, h, s*s)
    raw = 3+12*min(max(h, k), h*h+k*k+i*i+residual_fourth(w, y))
    if PLANE*raw < F(4641, 10000):
        return True
    lo = root(8*l**3)-upper(8*k**3)-upper(8*i**3)
    hi = upper(8*h**3)-root(8*j**3)-root(8*o**3)+w*upper(8*y)
    return moments(PLANE, max(l, j), raw, raw-16*F(3, 10)*l*l, lo, hi)


def cover(case, dim):
    nodes = splits = leaves = depth = 0
    volume = F(0)

    def visit(lower, side, level):
        nonlocal nodes, splits, leaves, depth, volume
        nodes += 1
        depth = max(level, depth)
        if case(*lower, side):
            leaves += 1
            volume += side**dim
            return
        require(level < 16, (case.__name__, lower, side))
        splits += 1
        half = side/2
        for child in product(*[(x, x+half) for x in lower]):
            visit(child, half, level+1)

    visit([F(0)]*dim, F(1), 0)
    require(volume == 1 and leaves == 1+((1 << dim)-1)*splits, "cover")
    print(case.__name__, "boxes", nodes, "leaves", leaves, "depth", depth)


def bits(n):
    while n:
        yield (n & -n).bit_length()-1
        n &= n-1


def mask(indices):
    out = 0
    for i in indices:
        out |= 1 << i
    return out


def fold(x):
    return x if x < 128 else 255 ^ x


def odd(x):
    return x + (1-x.bit_count()%2)*64


def perm_maps():
    for perm in permutations(1 << i for i in range(8)):
        p = [0]
        for b in perm:
            p += [x ^ b for x in p]
        yield p


def verify_design(d):
    require(d and all(0 <= x < 256 and a > 0 and type(a) is int for x, a in d),
            "positive weights")
    for i, j in combinations(range(8), 2):
        k = (1 << i)+(1 << j)
        require(sum(a*(1-2*((k & x).bit_count()%2)) for x, a in d) == 0,
                ("orthogonality", d, i, j))


SPECIAL = (64, 1, 2, 67, 8, 73, 11, 32, 97, 35, 41)


def flats():
    # Project to six bits, then restore odd parity and a zero last bit.
    linear = set()
    for labels in permutations(range(1, 8), 6):
        words = [sum(((x & a).bit_count()%2) << i for i, a in enumerate(labels))
                 for x in range(8)]
        linear.add(mask(words))
    family = sorted({mask(i ^ t for i in bits(w)) for w in linear for t in range(64)})
    require(len(linear) == 30 and len(family) == 240 and family[0] in linear,
            "flat counts")
    for w in family:
        require(w.bit_count() == 8, "eight points")
        verify_design([(odd(i), 1) for i in bits(w)])
    balls = [mask(i ^ t for i in (0, 1, 2, 4, 8, 16, 32, 63)) for t in range(64)]
    cover_masks = [mask(k for k, w in enumerate(family) if w >> i & 1)
                   for i in range(64)]
    cases = 0
    exceptional = set()

    def hit(chosen, blocked, left):
        nonlocal cases
        if not left:
            cases += 1
            if not any(chosen & b == b for b in balls):
                require(chosen.bit_count() == 11, "exception size")
                exceptional.add(mask(odd(i) for i in bits(chosen)))
            return
        free = 11-chosen.bit_count()
        if free == 0:
            return
        counts = sorted(((c & left).bit_count() for c in cover_masks), reverse=True)
        if sum(counts[:free]) < left.bit_count():
            return
        options = min((family[k] & ~blocked for k in bits(left)), key=int.bit_count)
        for i in bits(options):
            blocked |= 1 << i
            hit(chosen | (1 << i), blocked, left & ~cover_masks[i])

    hit(1, family[0], ((1 << len(family))-1) & ~cover_masks[0])
    count = len(exceptional)
    group = []
    for p in perm_maps():
        image = [fold(p[x]) for x in SPECIAL]
        for v in SPECIAL:
            t = image[0] ^ v
            if all(x ^ t in SPECIAL for x in image):
                group.append(tuple(fold(p[x]) ^ t for x in range(128)))
        if exceptional:
            for x in image:
                t = x ^ odd(0)
                exceptional.discard(mask(y ^ t for y in image))
    require(not exceptional and cases > 0, "classification")
    require(len(group) == 720, "stabilizer")
    print("hitting sets", cases, "exceptions before symmetry", count)
    strict_check(family)
    return group


def exception_check(group):
    even = {x for x in range(128) if x.bit_count()%2 == 0}
    core = {x for x in even if x != 106 and x & ~(1+2+8+32+64) == 0}
    require(len(core) == 15, "core size")
    forbidden = set()
    for d in SPECIAL_DESIGNS:
        verify_design(d)
        support = {fold(x) for x, a in d}
        require(support.isdisjoint(SPECIAL), "special support")
        for p in group:
            forbidden.add(mask(p[x] for x in support & even))
    inside = mask(core)
    outside = mask(even-core)
    pairs = [(h & inside, h & outside) for h in forbidden]
    only = [a for a, b in pairs if not b]
    survivors = []
    for k in (6, 5, 4, 3):
        count = 0
        for c in combinations(sorted(core), k):
            s = mask(c)
            if any(a & s == a for a in only):
                continue
            require(k < 6, "six positive core words")
            count += 1
            relevant = [b for a, b in pairs if a & s == a]
            for missing in combinations(sorted(even-core), k-3):
                gap = mask(missing)
                require(any(not b & gap for b in relevant), ("exception", c, missing))
        survivors.append(count)
    print("exceptional case", len(forbidden), "patterns, survivors", survivors)


def triple_classes():
    triples = [x for x in range(256) if x.bit_count() == 3]
    for k in range(4):
        keys = set()
        for c in combinations(triples, k):
            key = min(tuple(sorted(sum(((x >> i) & 1) << j for j, x in enumerate(p))
                                   for i in range(8))) for p in permutations(c))
            if key not in keys:
                keys.add(key)
                yield mask(c), 13+k


def subset_unions(values):
    for i in range(14):
        s = 1 << i
        for start in range(0, 1 << 14, 2*s):
            for j in range(start, start+s):
                values[j+s] |= values[j]
    return values


def allowed_halves():
    # A bit in position b refers to the right half b of a graph.
    size = 1 << 14
    supersets = subset_unions([1 << j for j in reversed(range(size))])
    supersets.reverse()
    large = [mask(b for b in range(size) if b.bit_count() >= k) for k in range(17)]
    return supersets, large


def graph_check():
    classes = list(triple_classes())
    require(len(classes) == 16, "triple classes")
    index = {x: 1 << i for i, x in enumerate(x for x in range(256)
                                             if x.bit_count() == 2)}
    patterns = {}
    seen = (1 << len(classes))-1
    designs = []
    for d in GRAPH_DESIGNS:
        verify_design(d)
        require(all(x.bit_count() in (2, 3) for x, a in d), "graph support")
        designs.append(([x for x, a in d if x.bit_count() == 2],
                        [x for x, a in d if x.bit_count() == 3]))
    for p in perm_maps():
        for edges, triples in designs:
            h = 0
            for x in edges:
                h |= index[p[x]]
            old = patterns.get(h, 0)
            if old == seen:
                continue
            t = mask(p[x] for x in triples)
            patterns[h] = old | mask(i for i, (c, k) in enumerate(classes) if not t & c)
    supersets, large = allowed_halves()
    size = 1 << 14
    for i, (c, k) in enumerate(classes):
        bad = [0]*size
        for h, valid in patterns.items():
            if valid >> i & 1:
                bad[h % size] |= supersets[h >> 14]
        subset_unions(bad)
        for a, b in enumerate(bad):
            require(not (large[max(0, k-a.bit_count())] & ~b), ("graph", c, a))
        del bad
    print("triple classes", len(classes), "edge patterns", len(patterns))


SPECIAL_DESIGNS = [
    [
        (14, 1), (13, 2), (109, 1), (104, 3), (59, 2), (81, 2),
        (38, 2), (61, 2), (94, 3), (52, 2), (103, 2), (3, 2),
        (107, 1), (50, 1), (74, 1), (0, 2), (87, 1), (69, 1),
        (84, 1), (26, 1), (112, 1), (25, 1), (115, 1),
    ],
    [
        (62, 1), (50, 1), (115, 2), (94, 2), (61, 1), (109, 1),
        (81, 1), (93, 1), (100, 1), (69, 1), (82, 1), (7, 2),
        (43, 2), (104, 2), (103, 1), (74, 1), (52, 2), (25, 2),
        (0, 2), (14, 1),
    ],
    [
        (56, 6), (0, 4), (55, 2), (91, 2), (81, 6), (61, 6),
        (50, 2), (96, 6), (37, 2), (25, 2), (52, 1), (94, 7),
        (115, 2), (76, 4), (10, 6), (84, 2), (7, 5), (107, 8),
        (28, 1), (109, 3), (19, 4), (38, 4), (118, 5), (13, 2),
        (47, 1), (69, 3),
    ],
    [
        (70, 1), (107, 2), (81, 1), (52, 1), (0, 1), (40, 1),
        (112, 1), (7, 1), (10, 1), (94, 2), (88, 1), (34, 1),
        (61, 1), (100, 1), (25, 1), (115, 1), (109, 1), (62, 1),
        (55, 1), (19, 1), (13, 1), (69, 1),
    ],
    [
        (10, 2), (94, 5), (59, 4), (103, 3), (62, 1), (13, 3),
        (52, 5), (115, 2), (109, 3), (25, 2), (0, 2), (81, 4),
        (104, 4), (84, 1), (66, 2), (7, 3), (34, 2),
    ],
    [
        (55, 1), (4, 2), (87, 1), (62, 1), (16, 1), (103, 3),
        (37, 1), (79, 1), (66, 2), (34, 2), (105, 2), (104, 2),
        (124, 2), (52, 2), (59, 3), (81, 3), (19, 1), (25, 1),
        (13, 3), (94, 3), (10, 2), (112, 1),
    ],
    [
        (34, 1), (69, 1), (59, 1), (61, 1), (115, 1), (72, 1),
        (81, 1), (25, 1), (109, 1), (7, 2), (94, 2), (52, 1),
        (118, 1), (44, 1), (107, 1), (16, 1), (96, 1), (10, 1),
    ],
    [
        (52, 3), (99, 8), (7, 7), (4, 15), (62, 8), (118, 9),
        (100, 2), (34, 12), (25, 12), (10, 10), (61, 11), (112, 14),
        (109, 11), (37, 5), (47, 4), (69, 6), (94, 16), (107, 11),
        (59, 3), (79, 3), (72, 14), (49, 2), (87, 8), (56, 5),
        (44, 2), (81, 8), (19, 11),
    ],
    [
        (95, 2), (91, 2), (107, 2), (112, 3), (40, 4), (55, 3),
        (103, 1), (94, 2), (92, 3), (113, 2), (77, 2), (62, 3),
        (54, 2), (66, 5), (4, 4), (108, 1), (60, 1), (114, 2),
        (7, 3), (17, 4), (101, 3), (25, 3), (109, 2), (10, 2),
        (43, 3),
    ],
    [
        (34, 1), (94, 1), (104, 1), (63, 1), (89, 1), (83, 1),
        (10, 1), (107, 1), (118, 1), (13, 1), (68, 1), (7, 1),
        (101, 1), (49, 1), (60, 1), (16, 1),
    ],
]


GRAPH_DESIGNS = [
    [
        (38, 1), (161, 1), (138, 1), (12, 1), (192, 1), (69, 1),
        (48, 1), (3, 1), (82, 1), (148, 1), (104, 1), (25, 1),
    ],
    [
        (42, 2), (41, 1), (137, 4), (12, 6), (21, 5), (196, 4),
        (26, 1), (208, 2), (164, 3), (66, 4), (65, 4), (104, 3),
        (88, 2), (146, 4), (152, 3), (84, 1), (48, 6), (161, 4),
        (3, 4), (134, 2), (224, 2), (38, 3), (138, 2),
    ],
    [
        (162, 4), (208, 4), (138, 4), (74, 2), (70, 2), (196, 4),
        (48, 6), (41, 1), (37, 2), (65, 4), (82, 2), (22, 4),
        (3, 4), (84, 1), (152, 3), (164, 3), (25, 2), (38, 1),
        (21, 1), (104, 5), (12, 6), (26, 1), (98, 2), (129, 4),
    ],
    [
        (104, 1), (34, 1), (164, 2), (112, 2), (193, 2), (148, 1),
        (194, 2), (17, 1), (168, 1), (152, 2), (84, 1), (5, 1),
        (33, 1), (18, 1), (76, 2), (9, 1), (10, 1), (6, 1),
    ],
    [
        (146, 10), (162, 10), (208, 12), (138, 12), (74, 10), (70, 6),
        (196, 12), (137, 12), (48, 30), (41, 5), (194, 8), (132, 16),
        (65, 24), (82, 12), (224, 8), (3, 24), (84, 9), (152, 15),
        (164, 3), (161, 16), (38, 21), (21, 15), (104, 25), (12, 26),
        (26, 11), (42, 2), (25, 6),
    ],
    [
        (200, 4), (146, 4), (104, 3), (194, 6), (196, 6), (88, 6),
        (12, 5), (137, 1), (6, 4), (33, 6), (10, 3), (193, 2),
        (67, 6), (145, 9), (112, 9), (224, 2), (34, 6), (152, 2),
        (69, 6), (168, 4), (138, 2), (20, 7), (164, 6), (161, 2),
        (18, 3), (9, 6),
    ],
    [
        (100, 2), (11, 14), (65, 25), (20, 30), (168, 14), (104, 4),
        (152, 6), (56, 15), (196, 19), (194, 10), (17, 2), (112, 30),
        (42, 12), (34, 7), (162, 22), (26, 18), (200, 26), (9, 2),
        (12, 30), (145, 32), (164, 25), (6, 8), (146, 26), (33, 31),
        (66, 25), (88, 9), (137, 18), (134, 2), (7, 16),
    ],
    [
        (161, 21), (69, 2), (18, 8), (193, 25), (162, 8), (97, 6),
        (140, 24), (112, 10), (88, 11), (41, 16), (7, 10), (56, 15),
        (66, 17), (104, 6), (73, 6), (144, 28), (36, 21), (13, 6),
        (138, 16), (21, 20), (72, 10), (19, 12), (68, 15), (34, 13),
        (6, 6), (25, 10), (11, 16), (12, 2),
    ],
    [
        (196, 13), (25, 14), (12, 14), (161, 20), (21, 10), (80, 9),
        (73, 11), (162, 3), (48, 3), (144, 16), (69, 5), (138, 18),
        (34, 7), (7, 14), (140, 8), (11, 4), (67, 5), (35, 6),
        (104, 15), (66, 13), (112, 5), (137, 3), (41, 5), (145, 1),
        (193, 12), (18, 10), (36, 16), (56, 4),
    ],
    [
        (196, 187), (148, 140), (84, 39), (40, 237), (22, 2), (3, 276),
        (140, 264), (192, 147), (160, 69), (17, 72), (72, 139), (138, 18),
        (146, 366), (100, 40), (112, 324), (9, 144), (52, 137), (66, 216),
        (194, 30), (38, 369), (69, 226), (70, 25), (21, 296), (14, 126),
        (24, 236), (164, 69), (161, 369), (193, 45),
    ],
    [
        (224, 1), (193, 6), (12, 1), (96, 4), (138, 8), (72, 1),
        (20, 6), (7, 13), (68, 7), (24, 7), (164, 5), (48, 3),
        (145, 10), (194, 7), (140, 9), (73, 9), (196, 3), (21, 2),
        (25, 1), (33, 4), (34, 8), (40, 5), (82, 6), (11, 5),
        (161, 6), (146, 5), (80, 2),
    ],
]


def graph_representatives():
    edges = [x for x in range(256) if x.bit_count() == 2]
    actions = [tuple(1 << (fold(p[x]) & 63) for x in edges) for p in perm_maps()]
    reps = [()]
    for size in range(1, 7):
        used = set()
        nxt = []
        for g in reps:
            for j in range(28):
                if j in g:
                    continue
                new = g+(j,)
                if mask(fold(edges[k]) & 63 for k in new) in used:
                    continue
                nxt.append(new)
                for action in actions:
                    used.add(sum(action[k] for k in new))
        require(len(used) == comb(28, size), ("edge orbits", size))
        reps = nxt
        if size >= 4:
            yield size, [mask(fold(edges[k]) & 63 for k in g) for g in reps]


def strict_check(family):
    by = [[f for f in family if f >> i & 1] for i in range(64)]
    adjacent = [mask(i ^ t for i in (0, 1, 2, 4, 8, 16, 32, 63)) for t in range(64)]
    far = [i for i in range(1, 64) if i.bit_count() in (3, 4)]
    counts = []
    for k, reps in graph_representatives():
        tried = passed = 0
        for g in reps:
            for r in range(7-k):
                for extra in combinations(far, r):
                    tried += 1
                    s = 1 | g | mask(extra)
                    t = mask(i for i in range(64) if not (s >> i & 1)
                             and all(f & s for f in by[i]))
                    if not all(all(f & t for f in by[i]) for i in bits(s)):
                        continue
                    passed += 1
                    # 0 is most negative, j is second most negative.
                    for j in bits(s ^ 1):
                        forced = 0
                        for b in adjacent:
                            neg, pos = b & s, b & t
                            if not neg:
                                continue
                            if not pos:
                                forced += 1
                            elif (neg.bit_count() >= 2 and neg & (1 | (1 << j))
                                  and pos.bit_count() == 1):
                                i = pos.bit_length()-1
                                if any((f & s).bit_count() == 1 and not (f & 1)
                                       for f in by[i]):
                                    forced += 1
                        require(forced+s.bit_count() > 16, ("strict", s, t, j, forced))
        counts.append((len(reps), tried, passed))
    print("strict parity cases", counts)


def examples():
    # Five signs, with the last fixed.
    for a, b in combinations(range(1, 16), 2):
        words = (0, a, b)
        if all(len({(x & (31 ^ (1 << i))).bit_count()%2 for x in words}) == 2
               for i in range(5)):
            weights = [(a ^ b).bit_count(), a.bit_count(), b.bit_count()]
            require(sorted(min(i, 5-i) for i in weights) == [1, 1, 2],
                    "five-sign obstruction")
    for n, expected in [(2, (2, 0, 2)), (3, (2, 0, 6)), (5, (6, 0, 26))]:
        signs = []
        for v in product((-1, 1), repeat=n):
            if n == 2:
                val = 2*v[0]*v[1]
            elif n == 3:
                val = 3-sum(v)**2
            else:
                s, t = sum(v[:3]), sum(v[3:])
                val = -2*s*s+2*s*t+t*t+4
                # Squared lengths of coordinates with weights 1, 3/2, 9/2.
                x, y, z = s+t, 2*v[0]-v[1]-v[2], v[1]-v[2]
                require(2*x*x+3*y*y+9*z*z == 2*(23+val), "rank three")
            signs.append((val > 0)-(val < 0))
        require(tuple(signs.count(x) for x in (-1, 0, 1)) == expected, n)
    for k, expected in [(2, 4), (4, 20)]:
        vals = [sum(v[:2])*sum(v[2:]) for v in product((-1, 1), repeat=k+2)]
        require(sum(x > 0 for x in vals)*2 == expected == sum(x < 0 for x in vals)*2,
                "rank two")


SIX = [
    ((0, 1, 2, 3, 4, 5, 6), [
        (10, 7, 9, 16, 29, 27, 12, 30),
        (8, 17, 7, 18, 20, 29, 27, 30),
        (10, 17, 7, 18, 9, 20, 31, 12),
    ]),
    ((0, 1, 2, 3, 4, 5, 8), [
        (7, 6, 30, 11, 10, 31, 19, 18),
        (7, 6, 30, 20, 21, 31, 12, 13),
        (13, 25, 30, 24, 11, 10, 31, 12),
        (24, 25, 30, 20, 21, 31, 19, 18),
        (7, 16, 6, 28, 11, 10, 17, 29),
        (7, 16, 6, 26, 17, 12, 27, 13),
        (7, 16, 16, 6, 30, 11, 10, 21, 21, 31, 12, 12, 19, 9, 9, 18),
        (26, 6, 21, 9),
        (7, 28, 9, 18),
        (7, 27, 21, 9),
    ]),
    ((0, 1, 2, 3, 4, 5, 10), [
        (20, 31, 6, 21, 13, 7, 30, 12),
        (11, 8, 17, 31, 6, 13, 26, 28),
        (24, 18, 31, 25, 21, 30, 19, 20),
        (27, 8, 9, 20, 6, 21, 26, 7),
        (17, 27, 16, 26, 6, 13, 12, 7),
        (11, 8, 16, 6, 21, 13, 30, 19),
    ]),
    ((0, 1, 2, 3, 4, 5, 14), [
        (20, 13, 6, 21, 7, 30, 12, 31),
        (10, 24, 13, 25, 11, 30, 12, 31),
        (18, 24, 19, 25, 21, 30, 31, 20),
        (20, 8, 9, 26, 6, 21, 27, 7),
        (26, 17, 27, 16, 13, 6, 12, 7),
        (8, 19, 16, 13, 6, 21, 11, 30),
    ]),
    ((0, 1, 2, 3, 4, 8, 16), [
        (9, 20, 31, 31, 5, 6, 7, 10, 17, 18, 12, 28),
        (9, 31, 31, 5, 6, 11, 10, 17, 18, 12, 24, 28),
        (9, 20, 31, 31, 5, 6, 19, 10, 17, 18, 24, 28),
        (9, 20, 31, 5, 6, 19, 10, 24),
        (31, 5, 6, 11, 17, 18, 12, 24),
        (9, 20, 31, 7, 10, 17, 18, 12),
    ]),
    ((0, 1, 2, 3, 4, 8, 19), [
        (28, 20, 31, 31, 10, 6, 9, 7, 5, 12, 17, 18),
        (28, 28, 16, 31, 31, 10, 10, 6, 9, 9, 7, 27, 5, 12, 17, 18),
        (28, 28, 16, 31, 10, 6, 9, 23, 27, 5, 17, 18),
        (28, 16, 10, 6, 9, 23, 27, 5),
        (28, 16, 31, 10, 6, 9, 7, 27, 5, 12, 17, 18),
        (31, 10, 9, 7, 20, 12, 17, 18),
    ]),
    ((0, 1, 2, 4, 8, 15, 16), [
        (24, 31, 31, 20, 5, 17, 3, 6, 12, 18, 9, 10),
    ]),
    ((0, 1, 2, 4, 7, 8, 16), [
        (24, 31, 31, 20, 5, 17, 3, 6, 12, 18, 9, 10),
    ]),
    ((0, 1, 2, 4, 8, 16, 31), [
        (12, 5, 20, 6, 29, 30, 15, 23),
        (12, 9, 24, 10, 29, 30, 15, 27),
        (30, 20, 17, 24, 18, 29, 23, 27),
        (24, 20, 27, 5, 9, 6, 10, 23),
        (12, 17, 27, 5, 24, 6, 18, 15),
        (12, 17, 23, 10, 9, 20, 18, 15),
    ]),
]


def plane_six():
    coords = (1, 2, 4, 8, 16, 0)
    pairs = [i ^ j for i, j in combinations(coords, 2)]

    def sums(words):
        return {k: sum(1-2*((k & x).bit_count()%2) for x in words) for k in pairs}

    family = set()
    for labels in permutations(range(1, 8), 5):
        row = [sum(((x & a).bit_count()%2) << i for i, a in enumerate(labels))
               for x in range(8)]
        if mask(row) not in family:
            require(not any(sums(row).values()), "six-sign design")
            family.update(mask(x ^ t for x in row) for t in range(32))
    covered = set()
    for j, (s, certificates) in enumerate(SIX):
        if j == 0:
            needed = [8, 16, 24]
        elif j == 1:
            needed = [2, 4, 8, 16, 18, 20, 24, 3, 17, 1]
        elif j in (6, 7):
            needed = [None]
        else:
            needed = [4, 8, 16, 12, 20, 24]
        require(len(needed) == len(certificates), "six-sign count")
        for k, words in zip(needed, certificates):
            require(words and all(0 <= x < 32 and x not in s for x in words), "support")
            out = sums(words)
            if k is not None:
                require(out.pop(k) < 0, "negative coefficient")
            allowed = (6, 10, 12) if j == 1 and k in (3, 17, 1) else ()
            require(all(v == 0 or (v < 0 and i in allowed) for i, v in out.items()),
                    ("six-sign sum", j, k))
        for p in permutations((1, 2, 4, 8, 16, 31)):
            g = [0]
            for b in p[:5]:
                g += [x ^ b for x in g]
            image = [g[x] for x in s]
            covered.update(mask(x ^ y for x in image) for y in image)
    count = 0
    for extra in combinations(range(1, 32), 6):
        w = 1 | mask(extra)
        if all(w & f for f in family):
            require(w in covered, ("uncovered", w))
            count += 1
    print("planar six-sign sets", comb(31, 6), "hitting sets", count)


def main():
    require(resource.getrlimit(resource.RLIMIT_AS) == (235_000_000, 235_000_000),
            "address space")
    examples()
    plane_six()
    tilts()
    leverage()
    cover(general_box, 2)
    cover(plane_box, 3)
    exception_check(flats())
    graph_check()
    print("checks", CHECKS, "failures", 0,
          "peak RSS (KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()
