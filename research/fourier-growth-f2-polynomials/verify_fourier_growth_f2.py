"""Exact finite certificates and independent truth-table replays for PROOF.md."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from collections import Counter

count = Counter()


def check(ok, *info):
    if not ok:
        raise RuntimeError(repr(info))


def fw(values):
    out = list(values)
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2 * step):
            for i in range(start, start + step):
                j = i + step
                out[i], out[j] = out[i] + out[j], out[i] - out[j]
        step *= 2
    check(step == len(out), "transform size")
    return out


def levels(a):
    s = [0] * len(a).bit_length()
    for i, v in enumerate(a):
        s[i.bit_count()] += abs(v)
    check(sum(v * v for v in a) == len(a) ** 2, "energy")
    return s


def degree(values):
    v = [int(x < 0) for x in values]
    h = 1
    while h < len(v):
        for i in range(len(v)):
            if i & h:
                v[i] ^= v[i ^ h]
        h *= 2
    return max([i.bit_count() for i, b in enumerate(v) if b] + [0])


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            t = x.bit_length()
            if t not in basis:
                basis[t] = x
                break
            x ^= basis[t]
    return len(basis)


def constants():
    b, x, c = Q(482843, 100000), Q(13, 60), Q(5731, 1000)
    p, q = 53, 500
    check((1 + Q(2, 1) * Q(b.denominator, b.numerator)) ** 2 <= 2, "ordinary radius")
    check((1 + x) ** 4 <= 2 * (1 + x * x) ** 2, "marked radius")
    check(b * p < q - p, "threshold slope")
    check(c ** q >= (b * Q(q, q-p)) ** (q-p) * Q(q, p) ** p, "sparse threshold")
    check((c*x) ** (2*p) >= (1 + x*x) ** q, "dense threshold")
    check((c - 3) ** 2 < 8 and c > 3, "strict gain")
    check((1+c) * 1000 == 6731 and c < 7, "higher degrees")
    # At w = 53 over 5, use L = w^2 - 6M + 1 and compare L to G.
    w, m = Q(53, 5), Q(715, 64)
    L = w*w - 6*m + 1
    check(L > 3*w and (L-3*w)**2 > 2*w*w-(L-1)*Q(1, 2), "level two")
    check(2*w*w-3*w >= 4 and w*w > 6*m and w > 3, "monotonic domain")
    # Constants in the elementary bounds on residue-conditioned coefficients.
    check(1 + 1 + Q(1, 2) > 2 and Q(5, 2) + Q(1, 6)*Q(4, 3) < 3, "e")
    check(3 * Q(8, 7) < 4 and 4 * (2+Q(1, 3)) * 3 < 32, "short blocks")
    check(1-2*Q(1, 3) >= Q(1, 3) and 4*3 <= 32, "long blocks")
    check(2 * 4 * 129 == 1032 and 1032 * 3 == 3096 and 1032 * 9 == 9288, "block base")
    check(2**4 == 16 and (1-Q(1, 2))**4 == Q(1, 16), "shifted step")
    # Coefficients in a nonnegative indeterminate certify the infinite tails.
    # Convert a polynomial of degree at most d to the Newton basis at 0.
    def positive_tail(f, d):
        a = [f(t) for t in range(d+1)]
        while a:
            check(a[0] >= 0, "negative Newton coefficient", a)
            count["Newton coefficients"] += 1
            a = [v-u for u, v in zip(a, a[1:])]
    positive_tail(lambda t: comb(t+8, 3)-comb(t+10, 2)-(t+10)-1, 3)
    for k, last in ((1, 1), (2, 3), (4, 6)):
        def gap(t):
            r = 2*(t+last)+1
            return 2*(r+2-k)*(r+1-k)-(r+2)*(r+1)
        positive_tail(gap, 2)
    positive_tail(lambda t: 2*(t+1)-(t+2), 1)
    positive_tail(lambda t: (t+2)**2-(t+2)-2, 2)
    # Exact finite inequalities for the quadratic and cubic base witnesses.
    check((1+Q(1, 4))**3 < 2 < (1+Q(1, 3))**3, "AND radius")
    # Cleared polynomial identities. Each is tested on more nodes per
    # indeterminate than its degree, so interpolation suffices.
    for a, v, t in product(range(5), repeat=3):
        check(4*((1-a*a*Q(1, 2))**2-(1-a*a)) == a**4, "square root majorant")
        check((1-a)*(v-1-a) == v-1-a*v+a*a, "graph slack")
        check((v-2*a*t)**2 == v*v-4*v*a*t+4*a*a*t*t, "scale square")
        check(2*(2*a*a-(a*a-6*v)*Q(1, 2)) == 3*a*a+6*v, "endpoint")
        check((v+t)-(a-v-t+1) == 2*v+2*t-a-1, "binomial gap")
        count["polynomial grid nodes"] += 1


def rank_replays():
    # Matrices with two rows and two columns over three bits, affine entries.
    for a, b, c, d in product(range(16), repeat=4):
        r = []
        for i in range(8):
            v = a ^ (b if i & 1 else 0) ^ (c if i & 2 else 0) ^ (d if i & 4 else 0)
            r.append(rank((v & 3, v >> 2)))
        t = fw(r)
        check(sum(abs(t[j]) for j in (1, 2, 4)) <= t[0], "rank", a, b, c, d)
        count["affine matrices"] += 1
    # Rank proof for every nonzero scalar support on a three-bit cube.
    for mask in range(1, 256):
        points = [i for i in range(8) if mask >> i & 1]
        d = degree([1-2*(mask >> i & 1) for i in range(8)])
        for k in range(-d, 4):
            def columns(bound):
                return [sum(int(v & m == m) << j for j, v in enumerate(points))
                        for m in range(8) if m.bit_count() <= bound]
            a, b = columns(k), columns(2-d-k)
            check(all((i & j).bit_count() % 2 == 0 for i in a for j in b), "orthogonality")
            check(sum(v.bit_count() <= k for v in points) <= rank(a)
                  <= len(points)-rank(b), "filtration")
            count["filtration cuts"] += 1


def quadratic():
    for k, m, val in ((1, 1, Q(3, 2)), (2, 3, Q(21, 8)), (4, 6, Q(715, 64))):
        for j in range(m+1):
            h = 2*j
            if (k == 4 and h < 10) or (k == 2 and h < 3):
                size = sum(comb(h, i) for i in range(k+1))
            else:
                size = comb(h+1, k)
            check(Q(size, 1 << j) <= val, "quadratic prefix", k, j)
            count["quadratic prefix cases"] += 1
        check(Q(comb(2*m+1, k), 1 << m) == val, "maximum", k)
    for n, linear, table in (
        (3, 0, [0, 4, 0, -4]),
        (7, 1, [16, 0, -16, 0, 16, 0, -16, 0]),
        (13, 0, [-128, 0, 128, 0, -128, 0, 128, 0, -128, 0, 128, 0, -128, 0]),
    ):
        f = [(-1)**(comb(i.bit_count(), 2) + linear*i.bit_count()) for i in range(1 << n)]
        a = fw(f)
        for i, v in enumerate(a):
            check(v == table[i.bit_count()], "quadratic table", n, i)
            count["quadratic table entries"] += 1
        levels(a)
        print("quadratic", n, table)
    # A two-flat of constant weight two.
    points = [x | ((x ^ 3) << 2) for x in range(4)]
    check(rank([x ^ points[0] for x in points]) == 2
          and all(x.bit_count() == 2 for x in points)
          and len(set(points)) > comb(3, 2), "affine caveat")


def graph(a, d):
    n = len(a).bit_length()-1
    den = 1 << n
    edges = [i for i in range(den) if i.bit_count() == 2]
    weights = [abs(c) for c in a]
    t = [sum(weights[i] for i in edges if i >> j & 1) for j in range(n)]
    w = sum(weights[i] for i in edges)
    energy = sum(weights[i]**2 for i in edges)
    g = sum(x*x for x in t)
    disjoint = sum(weights[i]*weights[j] for i in edges for j in edges if not (i & j))
    check(max(t) <= d*(den-weights[0]) and sum(t) == 2*w, "star")
    check(g <= 6*w*den and w*w == disjoint+g-energy, "intersection count")
    check(64*disjoint <= 6*715*den**2, "fourth level")
    check(2*max(0, g-3*w*den)**2 <= energy*(4*w*w-g), "edge Cauchy")
    count["graph decompositions"] += 1


def cubic():
    tables = {
        287: [4, -4, -4, -4, -8, 0, 0, 0, -8, 0, 0, 0, -4, 4, 4, 4],
        2016: [4, 0, 0, 4, 0, -4, -4, 0, 0, 4, 4, 0, 12, 0, 0, -4],
    }
    hist = [Counter(), Counter()]
    for m in range(1 << 16):
        if m.bit_count() & 1:
            continue
        f = [1-2*(m >> i & 1) for i in range(16)]
        a = fw(f)
        s = levels(a)
        d = degree(f)
        graph(a, d)
        check(d <= 3 and s[1] <= d*(16-s[0]), "cubic first", m)
        check(5*s[2] <= 53*16, "cubic second")
        check(sum(v*1000**i*5731**(4-i) for i, v in enumerate(s)) <= 16*5731**4, "cubic series")
        for i in (0, 1):
            hist[i][s[i+1]] += 1
        if m in tables:
            check(d == 3 and a == tables[m], "cubic table", m)
            print("cubic", m, a)
        count["four-bit phases"] += 1
    check([(max(h), h[max(h)]) for h in hist] == [(24, 480), (32, 312)], "four-bit extrema")
    for n in range(1, 14):
        a = fw([1]*((1 << n)-1)+[-1])
        check(a[0] == (1 << n)-2 and all(v == -2*(-1)**i.bit_count()
              for i, v in enumerate(a) if i), "AND table")
        check(levels(a)[1] == n*((1 << n)-abs(a[0])), "rank equality")
        count["AND table entries"] += len(a)
    # Six disjoint triple products, using a full truth-table transform.
    masks = [7 << (3*j) for j in range(6)]
    f = [(-1)**sum(i & m == m for m in masks) for i in range(1 << 18)]
    a = fw(f)
    for i, val in enumerate(a):
        hits = sum(bool(i & m) for m in masks)
        check(val == 6**(6-hits)*(-2)**hits*(-1)**i.bit_count(), "six triples", i)
        count["six-triple coefficients"] += 1
    mass = Q(levels(a)[2], 1 << 18)
    check(mass == Q(15309, 4096) == 28*Q(3, 4)**7 and mass > Q(21, 8), "triple lower bound")
    check(3*(6+2) == 4*6, "ratio crossing")


def derivative():
    # Exhaust all three-bit phases and all choices of fixed and marked bits.
    for m in range(256):
        f = [1-2*(m >> i & 1) for i in range(8)]
        a = fw(f)
        for fixed in range(8):
            free = [i for i in range(8) if not (i & fixed)]
            pins = [i for i in range(8) if i & fixed == i]
            gram = [[0]*8 for i in range(8)]
            upper = [0]*8
            for z, w, h in product(pins, pins, free):
                g = [f[((i & ~fixed) ^ h) | z]*f[(i & ~fixed) | w] for i in range(8)]
                b = fw(g)
                check(degree(g) <= 2, "degree reduction")
                for D in free:
                    upper[D] += abs(b[D])
                    for u in free:
                        gram[u][D ^ u] += b[D]*(-1)**((u & h).bit_count()+((z ^ w) & fixed).bit_count())
                count["restricted derivatives"] += 1
            for u, v in product(free, repeat=2):
                c = a[u | fixed]*a[v | fixed]*len(pins)
                check(gram[u][v] == c and abs(c) <= upper[u ^ v], "derivative extraction")
                count["extracted products"] += 1
            for marked in free:
                # The sum for exact exterior intersection fixed. Weight x on marked,
                # reciprocal b on exterior. Scale by 60^6 and 482843^6.
                ext = 7 ^ fixed ^ marked
                lhs = 0
                for u, v in product(free, repeat=2):
                    if u & v & ext:
                        continue
                    i = (u & marked).bit_count() + (v & marked).bit_count()
                    j = (u & ext).bit_count() + (v & ext).bit_count()
                    lhs += (abs(a[u | fixed]*a[v | fixed])*13**i*60**(6-i)
                            *100000**j*482843**(6-j))
                t = marked.bit_count()
                check(lhs <= 64 * (60**2+13**2)**t * 60**(6-2*t) * 482843**6, "weighted pairs")
                count["weighted slices"] += 1


def types():
    # All empirical laws on the four binary pairs with denominator up to eight.
    for n in range(1, 9):
        for a in range(n+1):
            for b in range(n-a+1):
                for c in range(n-a-b+1):
                    nums = [a, b, c, n-a-b-c]
                    def mass(v):
                        z = factorial(n)
                        for i, u in enumerate(v):
                            z *= nums[i]**u
                        return Q(z, n**n * factorial(v[0])*factorial(v[1])*factorial(v[2])*factorial(v[3]))
                    mode = mass(nums)
                    check(mode*(n+1)**4 >= 1, "type mass")
                    for i, j in product(range(4), repeat=2):
                        if nums[i] and i != j:
                            v = nums[:]
                            v[i] -= 1
                            v[j] += 1
                            check(mass(v) <= mode, "type transfer")
                    count["type laws"] += 1
    for r in range(17):
        check(sum(comb(r, j)*53**j*447**(r-j) for j in range(r+1)) == 500**r, "thinning")
        check(sum(comb(r, j)*2**j for j in range(r+1)) == 3**r, "unmarked recursion")
    for k in range(1, 33):
        check(sum(comb(k-1, r-1)*r*128**r for r in range(1, k+1))
              <= k*128*129**(k-1), "compositions")
        check(2*k <= 2**k, "absorption")
        count["composition levels"] += 1


def krav(n, w, t):
    return sum((-1)**j * comb(w, j)*comb(n-w, t-j) for j in range(t+1))


def pair_replay(f, table, d):
    # For q=4 the terminal conditional means are the values themselves.
    # At w=1,2 each cell has binomial mass 8 or 4 in integer units.
    mass = [1, 3, 3, 1]
    totals = [0]*9
    for w, cell_mass in ((1, 8), (2, 4)):
        pairs = [(i, j) for i in range(4) for j in range(4) if (i-j) % w == 0]
        # All H values are integral here. K_3 is parity, while K_1,K_2
        # have conditional mean zero even after observing parity.
        vals = [[krav(3, a, t) if t < 3 or w == 1 else 0 for t in (1, 2, 3)]
                for a in range(4)]
        for i, j in pairs:
            for h, l in pairs:
                signs = [f[i, h], f[j, h], f[i, l], f[j, l]]
                check(w*degree(signs) <= d, "paired degree")
                count["paired phases"] += 1
                # Multiply the expected product by 4 times 64 cubed.
                z = ((signs[0]-signs[1]-signs[2]+signs[3])
                     *mass[i]*mass[j]*mass[h]*mass[l]*(8 if cell_mass == 8 else 16)**2)
                for u, v in product(range(3), repeat=2):
                    if w == 1 and u < 2 and v < 2:
                        continue
                    totals[3*u+v] += z*(vals[i][u]-vals[j][u])*(vals[h][v]-vals[l][v])
    for u, v in product(range(3), repeat=2):
        check(totals[3*u+v] == 64*4*64*table[u+1][v+1]*mass[u+1]*mass[v+1],
              "two-scale identity", u, v)
        count["telescoped block sums"] += 1


def blocks():
    tables = {
        116: [[-24, 0, 8, 0], [0, 8, 0, 8], [24, 0, -8, 0], [0, -8, 0, -8]],
        421: [[0, 8, 0, 24], [-8, 0, 8, 0], [0, -8, 0, 8], [40, 0, -8, 0]],
    }
    specs = [(s, t) for s in range(4) for t in range(4) if 0 < s+t <= 3]
    hist = [Counter() for i in range(3)]
    weights = [(i, j) for i in range(4) for j in range(4)]
    for code in range(512):
        f = {(i, j): (-1)**sum((code >> h & 1)*comb(i, s)*comb(j, t)
                               for h, (s, t) in enumerate(specs)) for i, j in weights}
        values = [f[(v & 7).bit_count(), (v >> 3).bit_count()] for v in range(64)]
        a = fw(values)
        s = levels(a)
        d = degree(values)
        check(d <= 3 and s[1] <= d*(64-s[0]), "block degree")
        for l in range(3):
            hist[l][s[l+1]] += 1
        b = [[sum(f[i, j]*krav(3, u, i)*krav(3, v, j) for i, j in weights)
              for v in range(4)] for u in range(4)]
        check(all(val == b[(i & 7).bit_count()][(i >> 3).bit_count()] for i, val in enumerate(a)), "block transform")
        graph(a, d)
        pair_replay(f, b, d)
        if code in tables:
            check(b == tables[code] and d == 3, "block table")
            print("blocks", code, b)
        count["two-block phases"] += 1
        count["block coefficient comparisons"] += len(a)
    check([(max(h), h[max(h)]) for h in hist] == [(96, 18), (168, 4), (208, 4)], "block extrema")
    # Pair two draws independently in each low-bit cell. The formula below
    # uses integer numerators for a common denominator in the two-point identity.
    for n in range(1, 41):
        for w in range(n+1):
            for j in range(n+1):
                check(comb(w, j) % 2 == int(j & w == j), "digits")
                count["digit tests"] += 1
        for t in range(1, min(n, 6)+1):
            weights = [comb(n, i) for i in range(n+1)]
            values = [krav(n, i, t) for i in range(n+1)]
            for q in (2, 4, 8, 16, 32):
                for r in range(min(q, n+1)):
                    cell = list(range(r, n+1, q))
                    size = sum(weights[i] for i in cell)
                    total = sum(weights[i]*values[i] for i in cell)
                    # Check a rational consequence of the exponential envelope.
                    j = divmod(n, q*q)[0]
                    check(abs(total)*5**j <= size*32*(2*q)**t*2**j, "residue", n, q, r, t)
                    h = {i: size*values[i]-total for i in cell}
                    check(sum(weights[i]*h[i] for i in cell) == 0, "centering")
                    for i in cell:
                        check(sum(weights[l]*(h[i]-h[l]) for l in cell) == size*h[i], "pairing")
                    count["nonempty residue cells"] += 1
    for d in (2, 4, 8, 16, 32):
        n = d*d
        vals = [0]*(2*d)
        for i in range(n+1):
            vals[i % (2*d)] += comb(n, i)*(n-2*i)
        signs = [abs(sum(v*(-1)**int((i+a) & d != 0) for i, v in enumerate(vals))) for a in range(2*d)]
        check(16*max(signs) >= d*(1 << n), "shifted witness", d)
        count["tested shifts"] += len(signs)
        print("shift", d, signs.index(max(signs)))


def main():
    constants()
    rank_replays()
    quadratic()
    cubic()
    derivative()
    types()
    blocks()
    for name in sorted(count):
        print(name, count[name])
    print("PASS")


if __name__ == "__main__":
    main()
