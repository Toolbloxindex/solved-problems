"""Integer certificates for XOR_FOURIER_GROWTH_RESULTS.md. Python 3.10+."""

from functools import lru_cache
from itertools import product
from math import comb, gcd


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def ratio(num, den):
    g = gcd(num, den)
    a, b = divmod(num, g)[0], divmod(den, g)[0]
    return str(a) if b == 1 else f"{a} over {b}"


def character(s, x):
    return 1 - 2 * ((s & x).bit_count() & 1)


def spectrum(matrix):
    size = len(matrix)
    sums = [sum(matrix[x][x ^ z] for x in range(size)) for z in range(size)]
    values = tuple(sum(a * character(s, z) for z, a in enumerate(sums))
                   for s in range(size))
    for z, a in enumerate(sums):
        require(sum(b * character(s, z) for s, b in enumerate(values)) == size * a,
                "inverse Walsh")
    require(sum(v * v for v in values) == size * sum(a * a for a in sums),
            "Parseval")
    return values


def weight(values, k):
    return sum(abs(v) for i, v in enumerate(values) if i.bit_count() == k)


def all_two():
    full = (1 << 16) - 1
    layers = [{0, full}]
    masks = {sum(1 << (4*x + y) for x in range(4) for y in range(4)
                 if (s >> (x if side == 0 else y)) & 1)
             for side in range(2) for s in range(16)}
    for depth in (1, 2):
        old = layers[-1]
        layers.append({(a & mask) | (b & (full ^ mask))
                       for a, b, mask in product(old, old, masks)})
        require(old <= layers[depth], "depth monotonicity")
    # At depth three Alice can give her two-bit address, then Bob sends the sign.
    layers.append(range(1 << 16))
    records = [set() for _ in layers]
    for code in layers[3]:
        matrix = tuple(tuple(1 - 2 * ((code >> (4*x + y)) & 1) for y in range(4))
                       for x in range(4))
        vals = spectrum(matrix)
        for s in range(4):
            direct = sum(matrix[x][y] * character(s, x) * character(s, y)
                         for x in range(4) for y in range(4))
            require(vals[s] == direct, "direct diagonal")
        for d in range(4):
            if code in layers[d]:
                records[d].add(vals)
    for d, group in enumerate(records):
        maxima = tuple(max(weight(v, k) for v in group) for k in (1, 2))
        require(maxima == ((0, 0) if d < 2 else (16, 16)), "two bit maximum")
        require((len(layers[d]), len(group)) ==
                ((2, 2), (30, 5), (2872, 189), (65536, 625))[d], "counts")
        print("n=2 depth", d, "matrices", len(layers[d]), "spectra", len(group),
              "maxima in sixteenths", maxima)


def subsets(mask):
    low = mask & -mask
    s = (mask - 1) & mask
    while s:
        if s & low:
            yield s
        s = (s - 1) & mask


def optimal(n, k):
    N = 1 << n
    frequencies = [s for s in range(N) if s.bit_count() == k]
    # Group inputs by their character tuples.
    rows = [tuple(character(s, x) for s in frequencies) for x in range(N)]
    types = sorted(set(rows))
    m = len(types)
    require(m <= 8 and all(rows.count(t)*m == N for t in types), "quotient")
    labels = [types.index(t) for t in rows]
    full = (1 << m) - 1
    parts = [tuple(i for i in range(m) if a & (1 << i)) for a in range(full + 1)]
    splits = [tuple(subsets(a)) for a in range(full + 1)]
    best = [-1]*5
    proofs = [None]*5
    orbit = set()
    states = 0
    for signs in product((-1, 1), repeat=len(frequencies)):
        orbit.add(min(tuple(g*a*b for a, b in zip(signs, t))
                      for t in types for g in (-1, 1)))
    for signs in sorted(orbit):
        K = [[sum(s*a*b for s, a, b in zip(signs, x, y)) for y in types]
             for x in types]
        sums = [[sum(K[i][j] for j in js) for i in range(m)] for js in parts]

        @lru_cache(None)
        def solve(a, b, depth):
            total = sum(sums[b][i] for i in parts[a])
            win = (abs(total), (0, 1 if total >= 0 else -1))
            if not depth:
                return win
            if depth == 1:
                for side, u, v in ((1, a, b), (2, b, a)):
                    val = sum(abs(sums[v][i]) for i in parts[u])
                    if val > win[0]:
                        mask = sum(1 << i for i in parts[u] if sums[v][i] >= 0)
                        win = (val, (side, mask, (0, 1), (0, -1)))
                return win
            for side, u in ((1, a), (2, b)):
                if a == b and side == 2:
                    continue
                for c in splits[u]:
                    left = solve(c, b, depth-1) if side == 1 else solve(a, c, depth-1)
                    right = (solve(a ^ c, b, depth-1) if side == 1
                             else solve(a, b ^ c, depth-1))
                    if left[0] + right[0] > win[0]:
                        win = (left[0] + right[0], (side, c, left[1], right[1]))
            return win

        def address(indices):
            if len(indices) == 1:
                i = indices[0]
                mask = sum(1 << j for j in range(m) if K[i][j] >= 0)
                return (2, mask, (0, 1), (0, -1))
            half = len(indices) >> 1
            return (1, sum(1 << j for j in indices[:half]),
                    address(indices[:half]), address(indices[half:]))

        for d in range(5):
            if d >= m.bit_length():
                val = sum(abs(v) for row in K for v in row)
                tree = address(tuple(range(m)))
            else:
                val, tree = solve(full, full, d)
            if val > best[d]:
                best[d] = val
                proofs[d] = tree
        states += solve.cache_info().currsize
        solve.cache_clear()

    def run(tree, x, y, d):
        if tree[0] == 0:
            return tree[1]
        require(d > 0, "tree depth")
        i = labels[x if tree[0] == 1 else y]
        return run(tree[2 if (tree[1] >> i) & 1 else 3], x, y, d-1)

    for depth, tree in enumerate(proofs):
        vals = spectrum([[run(tree, x, y, depth) for y in range(N)] for x in range(N)])
        require(weight(vals, k)*m*m == best[depth]*N*N, "optimal witness")
        if depth == 3 and (n, k) in WITNESSES:
            print("  depth 3 witness", tree, "Walsh numerators", vals)
    print("n,k", n, k, "types", m, "orbits", len(orbit), "states", states,
          "maxima", [ratio(x, m*m) for x in best])
    return best, m, states


WITNESSES = {
    (3, 1): ((81, 168, 2, 4), (170, 85, 212, 178),
             (0, -8, -8, 0, -56, 0, 0, 8)),
    (3, 2): ((1, 2, 4, 8), (14, 13, 11, 7),
             (32, 0, 0, -32, 0, -32, -32, 0)),
    (4, 2): ((129, 80, 34, 12), (126, 175, 221, 243),
             (128, 0, 0, -64, 0, -64, -64, 0, 0, -64, -64, 0, -64, 0, 0, 0))
}


def check_witnesses():
    for (n, k), (cells, replies, target) in WITNESSES.items():
        size = 1 << n
        raw = [tuple(character(s, x) for s in range(size) if s.bit_count() == k)
               for x in range(size)]
        types = sorted(set(raw))
        labels = [types.index(row) for row in raw]
        response = []
        for x in labels:
            active = [mask for c, mask in zip(cells, replies) if (c >> x) & 1]
            require(len(active) == 1, "disjoint Alice partition")
            response.append([2 * ((active[0] >> y) & 1) - 1 for y in labels])
        require(spectrum(response) == target, "specified witness spectrum")
    # Factorization checks for the two-majority family.
    for m in range(1, 512, 2):
        central = m * comb(m-1, (m-1) >> 1)
        direct = sum(comb(m, i)*abs(m-2*i) for i in range(m+1))
        require(2*central == direct, "majority singleton sum")
        require(3*direct*direct >= m*(1 << (2*m)), "majority lower bound")
    print("specified trees", len(WITNESSES), "odd majority block lengths", 256)


def check_constants():
    # c0+c1*t+... is nonnegative on the entire indicated ray if the
    # coefficients after replacing t by base+u are nonnegative.
    rays = []

    def ray(name, base, *coeff):
        shifted = tuple(sum(coeff[i]*comb(i, j)*base**(i-j)
                            for i in range(j, len(coeff))) for j in range(len(coeff)))
        require(min(shifted) >= 0, name)
        rays.append(name)

    # Exponent gaps in (11), branch counts, and each use of a tiny term.
    ray("moment tail", 4, -1, -16, 1024-8)
    ray("merged error", 4, -12, -20, 512)
    ray("stopped error", 4, -8, 32-6)
    ray("scheduled bins", 16, -4, 0, 0, 0, 0, -4, 0, 0, 1)
    ray("quadratic bins", 16, -2, 0, -8, 0, 0, 0, 0, 0, 1)
    # Once divided by the common tiny factor, compare with 2^12 R^20.
    for name, c, e in (("conditional tail", 32, 2), ("complement", 8, 1),
                       ("merged prediction", 64, 12), ("projection", 4, 18),
                       ("output", 8, 13), ("largest bin", 1, 8)):
        require(c <= (1 << 12) and e <= 20, name)
    require(4*5*9**2*2 <= 256**2, "net using exp(1) below three")
    require(8 <= 3**2 and 6+8 <= 14 and 2*(14+2*(8+1)) <= 64,
            "spectrum and potential")
    # M >= 1, L = 8 M. The displayed lower bound forces squared gain >= L^2.
    ray("quadratic cleanup", 1, -2, 0, (16-2)*8**2-2)
    require(6*1024 <= 2**16 and 3*1024 <= 8*2**16, "weighted cleanup")
    require(6*1024+64*64 <= 64*1024, "information recursion")
    require(2*(28*8192+16)+2 <= 2**21, "raw moments")
    # j times 2^(-j) starts at one half and decreases by the next ratio.
    require(2*2 == 2**2 and 3+4 < 8, "forward square function base")
    ray("forward square function induction", 2, -1, 1)
    require(4*2 <= 16 and 8*2*4*2 <= 128 and 8*8 <= 64, "moment factors")
    require(2*128*256 <= 2**16, "dyadic coefficient")
    # Divide (22) by p^2 B P0, with P0 >= 65536 M B.
    require(3*(8*64*8+(8*2+128*32)*2**16) <= 2**15*2**16, "contraction")
    require(4*2**15 == 2**17, "four contractions")
    require(4+96*8**2*2**21+12*2**17*2**16 <= 2**42, "variance")
    require(2**21+1 <= 2**22 and 4*2**22 == 2**24, "absolute value")
    require(64*32*1024 == 2**21 and 2**16*32*1024 == 2**31, "scales")
    # Affine exponent identities in k, stored as constant and slope.
    require((24+16-2+2+31-21, 1+21) == (50, 22), "constant exponent")
    require((3+3-3, 3) == (3, 3) and 50+44+9 == 103, "log powers")
    # Error bounds use decreasing (ln N)^2 over N and N >= 2^40.
    require(100*(4+32+48*100**2*40**2) < 2**40, "promise cutoff")
    require(2*(200-8) > 300 and 100 > 2*(4+1), "advantage")
    cutoff = (1, 0, -3, 2)
    slopes = tuple(i*cutoff[i] for i in range(1, len(cutoff)))
    integral = sum(a*divmod(12, i+1)[0] for i, a in enumerate(cutoff))
    require(cutoff[0] == 1 and sum(cutoff) == 0 and integral == 6 and
            slopes == (0, -6, 6), "smooth cutoff endpoints and monotonicity")
    count = 0
    for m in range(1, 257):
        for i in range(m+1):
            require(comb(2*m, 2*i) <= comb(m, i)*(2*m-1)**i, "two point")
            count += 1
    # In the induction the next factor has numerator 2m-2h-1,
    # denominator 2h+1. Cross-multiplication leaves 4mh.
    # Store coefficients in the basis (1, m, h, mh).
    lhs = (-1, 2, -2, 0)
    rhs = tuple(x*y for y in (1, 2) for x in (-1, 2))
    require(tuple(x-y for x, y in zip(rhs, lhs)) == (0, 0, 0, 4),
            "factor identity coefficients")
    # Coefficients of the sum of pairwise squared differences.
    # This proves the two- and three-term square bounds for arbitrary vectors.
    for length in (2, 3):
        gram = [[0]*length for _ in range(length)]
        for i in range(length):
            for j in range(i):
                row = [int(h == i)-int(h == j) for h in range(length)]
                for a in range(length):
                    for b in range(length):
                        gram[a][b] += row[a]*row[b]
        require(all(gram[i][j] == length*int(i == j)-1 for i in range(length)
                    for j in range(length)), "sum of squares certificate")
    print("polynomial rays", len(rays), "two point coefficients", count)


def all_splits():
    # Exact scaled means, cross covariance, clipped gain, conditional
    # variance and the two factorizations used at a change of speaker.
    unit = 840
    cap = divmod(unit*unit, 4)[0]
    cases = 0
    clipped = 0

    def potential(c):
        opt = min(cap, max(-cap, c))
        return 2*c*opt-opt*opt, opt

    for a_bit in (1, 2, 4):
        for b_bits in (min(j for j in (1, 2, 4) if j != a_bit), 7 ^ a_bit):
            table = {}
            for mask in range(1, 256):
                xs = [x for x in range(8) if mask & (1 << x)]
                n = len(xs)
                scale, rem = divmod(unit, n)
                require(rem == 0, "integer scale")
                a, b, raw = (scale*sum(character(t, x) for x in xs)
                             for t in (a_bit, b_bits, a_bit ^ b_bits))
                c = unit*raw-a*b
                val, opt = potential(c)
                table[mask] = (xs, a, b, raw, c, val, opt)
            for mask, (xs, a, b, raw, c, val, opt) in table.items():
                for left in subsets(mask):
                    cases += 1
                    gain = drift = means = remainder = between = within = 0
                    second = 0
                    for part in (left, mask ^ left):
                        ys, aa, bb, rr, cc, vv, oo = table[part]
                        n = len(ys)
                        m, w = aa-a, bb-b
                        delta = unit*(rr-raw)
                        require(delta == cc-c+aa*w+m*b == cc-c+bb*m+w*a,
                                "raw cross expansion")
                        defect = vv-val-2*opt*(cc-c)
                        require(defect >= (oo-opt)**2, "clipped remainder")
                        if abs(c) <= cap and abs(cc) <= cap:
                            require(defect == (cc-c)**2, "unclipped equality")
                        else:
                            clipped += 1
                        drift += n*(cc-c+m*w)
                        gain += n*(vv-val+2*cap*(aa*aa+bb*bb-a*a-b*b))
                        means += n*(m*m+w*w)
                        remainder += n*defect
                        centered = cc+m*w
                        between += n*(centered-c)**2
                        vals = [(unit*character(a_bit, x)-a)*(unit*character(b_bits, x)-b)
                                for x in ys]
                        require(sum(vals) == n*centered, "conditional projection")
                        within += sum((z-centered)**2 for z in vals)
                        second += sum((z-c)**2 for z in vals)
                    require(drift == 0 and gain >= cap*means+remainder, "potential drift")
                    require(between+within == second, "total variance")
    require(cases == 6*divmod(3**8-2*2**8+1, 2)[0], "split count")
    print("binary split cases", cases, "clipped edges", clipped)


def dyadic():
    count = 0
    for ell in range(1, 13):
        for t in range(1 << ell):
            lefts = []
            for j in range(ell):
                step = 1 << j
                if t & step:
                    mid = (t >> j) << j
                    lefts.append((mid-step, mid))
            cursor = 0
            for start, end in reversed(lefts):
                require(start == cursor and start < end <= t, "left halves")
                cursor = end
            require(cursor == t and len(lefts) <= ell, "prefix")
            count += 1
    print("dyadic prefixes", count)


def martingale_replay():
    # Eight alternating slots. The first is every unordered split and later
    # splits use the transcript. Each leaf is a single input pair.
    scale = 840
    tests = edges = 0
    groups = [tuple(i for i in range(8) if mask & (1 << i)) for mask in range(256)]
    for level in (1, 2):
        chars = [s for s in range(8) if s.bit_count() == level]
        vectors = [tuple(character(s, i) for s in chars) for i in range(8)]
        means = [None]
        for group in groups[1:]:
            unit, rem = divmod(scale, len(group))
            require(rem == 0, "martingale scaling")
            means.append(tuple(unit*sum(vectors[i][j] for i in group) for j in range(3)))
        for signs in product((-1, 1), repeat=3):
            def dot(a, b):
                return sum(x*y*z for x, y, z in zip(a, b, signs))

            def visit(a, b, t, code):
                nonlocal edges
                mass = len(groups[a])*len(groups[b])
                z = dot(means[a], means[b])
                if t == 8:
                    require(mass == 1, "fully refined")
                    return 0, z*z
                own, other = (a, b) if t % 2 == 0 else (b, a)
                side = groups[own]
                if t == 0:
                    left = initial
                elif len(side) == 1:
                    left = own
                else:
                    offset = (code+other+t) % len(side)
                    shift = side[offset:]+side[:offset]
                    left = sum(1 << x for x in shift[:len(side) >> 1])
                drift = here = future = terminal = 0
                for c in (left, own ^ left):
                    if not c:
                        continue
                    edges += 1
                    aa, bb = (c, b) if t % 2 == 0 else (a, c)
                    jump = dot(means[aa], means[bb])-z
                    weight0 = len(groups[c])*len(groups[other])
                    drift += weight0*jump
                    here += weight0*jump*jump
                    qv, second = visit(aa, bb, t+1, 2*code+int(c == left))
                    future += qv
                    terminal += second
                residual = len(groups[other])*sum(
                    (scale*dot(vectors[i], means[other])-z)**2 for i in side)
                require(drift == 0 and here <= residual, "martingale and Jensen")
                require(terminal == mass*z*z+here+future, "variation identity")
                return here+future, terminal

            for initial in subsets(255):
                tests += 1
                qv, second = visit(255, 255, 0, 1)
                require(qv == second == 64*len(chars)*scale**4, "root energy")
    require(tests == 2*8*127, "adaptive case count")
    print("adaptive signed trees", tests, "edges", edges)


def main():
    check_constants()
    all_splits()
    dyadic()
    martingale_replay()
    check_witnesses()
    all_two()
    expected = {(3, 1): (8, 65028, 9, 12), (3, 2): (4, 17, 12, 12),
                (3, 3): (2, 2, 8, 8), (4, 2): (8, 260112, 12, 16)}
    total = 0
    for (n, k), (size, entries, x, y) in expected.items():
        scores, m, states = optimal(n, k)
        require(m == size and states == entries, "optimizer sizes")
        require([8*v for v in scores] == [v*m*m for v in (0, 0, 8, x, y)],
                "support function optimum")
        total += states
    print("cached states", total)
    print("PASS")


if __name__ == "__main__":
    main()
