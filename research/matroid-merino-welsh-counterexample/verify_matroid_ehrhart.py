#!/usr/bin/env python3
"""Integer certificates for the accompanying matroid note. Standard library only."""
import resource

CAP = 275_000_000
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
cap = min(v for v in (CAP, soft, hard) if v != resource.RLIM_INFINITY)
resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

from itertools import combinations, product, permutations
from math import comb, factorial
from fractions import Fraction


def check(ok, *info):
    if not ok:
        raise AssertionError(info)


def insert(space, x):
    """Reduced binary row basis with high bit first, returning rank gain."""
    for u in space:
        x = min(x, x ^ u)
    if x == 0:
        return space, 0
    row = [min(u, u ^ x) for u in space]
    row[len(row) - x.bit_length()] = x
    return tuple(row), 1


def transfer(space, p, q):
    """Aggregate the four choices at one band position."""
    out = []
    for i, j in product(range(2), repeat=2):
        s, a = insert(space + (0,), i*p)
        s, b = insert(s, j*q)
        sign = (-1)**(a+b)
        target = tuple(u << 1 for u in s[1:])
        alpha = sign * (-1)**i * (-1 if j else 3)
        beta = sign * 3**i * (-1)
        bases = (4**i if a+b == i+j and s[0] else 0)
        out.append((target, alpha, beta, bases))
    return out


def band(n, p=125, q=107, width=6, offset=3):
    """Eliminate rows as they leave the band, retaining all three signed sums."""
    start = tuple((1 << (width-i)) if i < offset else 0 for i in range(width))
    states = {start: (1, 1, 1)}
    cache = {}
    for col in range(n + offset):
        nxt = {}
        lo = max(0, width + 1 - n + col - offset)
        mask = (2 << width) - (1 << lo)
        for sp, (x, y, z) in states.items():
            if col >= n:
                # Final rows have no new columns and must still span for bases.
                moves = [(tuple(u << 1 for u in sp[1:]) + (0,), 1, 1, int(bool(sp[0])))]
            elif mask != (2 << width)-1:
                moves = transfer(sp, p & mask, q & mask)
            else:
                if sp not in cache:
                    cache[sp] = transfer(sp, p, q)
                moves = cache[sp]
            for t, a, b, c in moves:
                X, Y, Z = nxt.get(t, (0, 0, 0))
                nxt[t] = X+a*x, Y+b*y, Z+c*z
        states = nxt
    check(list(states) == [(0,)*width], 'boundary')
    return states[(0,)*width]


def rank(columns):
    piv = {}
    for x in columns:
        while x:
            i = x.bit_length()
            if i not in piv:
                piv[i] = x
                break
            x ^= piv[i]
    return len(piv)


def band_columns(n, p=125, q=107, width=6, offset=3):
    def col(j, mask):
        return sum(1 << (j+i-offset) for i in range(width+1)
                   if mask & (1 << (width-i)) and 0 <= j+i-offset < n)
    P = [col(j, p) for j in range(n)]
    Q = [col(j, q) for j in range(n)]
    return P + P + [x | 1 << (n+j) for j, x in enumerate(Q)] + [
        1 << (n+j) for j in range(n)]


def rank_table(cols):
    # At a leaf, piv contains one independent vector per leading bit.
    piv = {}
    result = bytearray(1 << len(cols))

    def visit(i, mask):
        if i < 0:
            result[mask] = len(piv)
            return
        visit(i-1, mask)
        v = cols[i]
        while v and v.bit_length() in piv:
            v ^= piv[v.bit_length()]
        if v:
            piv[v.bit_length()] = v
        visit(i-1, mask | (1 << i))
        if v:
            del piv[v.bit_length()]
    visit(len(cols)-1, 0)
    return result


def direct(cols):
    ranks = rank_table(cols)
    r = ranks[-1]
    a = b = t = 0
    for m, j in enumerate(ranks):
        z = m.bit_count()
        a += (-1)**(z-j)
        b += (-1)**(r-j)
        t += j == r == z
    return a, b, t


def witness_support():
    n = 40
    columns = band_columns(n)
    base = list(range(n)) + list(range(3*n, 4*n))
    comp = list(range(n, 3*n))
    check(rank(columns[i] for i in base) == rank(columns[i] for i in comp) == 2*n)
    # Fundamental circuits in the basis made of the first and fourth groups.
    adj = [set() for _ in columns]
    supports = []
    for j in comp:
        support = set()
        for i in base:
            if rank(columns[j if k == i else k] for k in base) == 2*n:
                adj[i].add(j)
                adj[j].add(i)
                support.add(i)
        supports.append(support)
    seen = {0}
    todo = [0]
    while todo:
        for i in adj[todo.pop()] - seen:
            seen.add(i)
            todo.append(i)
    check(len(seen) == 4*n)
    for tri in combinations(range(n), 3):
        patterns = [sum(1 << i for i, v in enumerate(tri) if v in s) for s in supports]
        if all(z in patterns for z in (3, 5, 6, 7)):
            return tri, [comp[patterns.index(z)] for z in (3, 5, 6, 7)]
    raise AssertionError('missing Fano minor')


def incidence(edges):
    return [(1 << a) ^ (1 << b) for a, b in edges]


def all_restrictions(cols):
    # Subset zeta transform. Use independent-set counts only at full rank.
    m = len(cols)
    rs = rank_table(cols)
    r = rs[-1]
    aa = [(-1)**(s.bit_count()-j) for s, j in enumerate(rs)]
    bb = [(-1)**(r-j) for j in rs]
    tt = [int(s.bit_count() == r == j) for s, j in enumerate(rs)]
    for k in range(m):
        u = 1 << k
        for hi in range(u, len(rs), 2*u):
            for i in range(hi, hi+u):
                aa[i] += aa[i-u]
                bb[i] += bb[i-u]
                tt[i] += tt[i-u]
    best, count = None, 0
    for s, j in enumerate(rs):
        if j != r or not bb[s]:
            continue
        a, b, t = aa[s], bb[s], tt[s]
        check(a*b >= t*t > 0, 'restriction', s, a, b, t)
        count += 1
        val = (Fraction(a*b, t*t), s)
        if best is None or val < best:
            best = val
    return count, best


def mixed_pairs(cols):
    # Each bit of output chooses series (1) or parallel (0) duplication.
    m = len(cols)
    rs = rank_table(cols)
    r = rs[-1]
    aa = [(-1)**(s.bit_count()-j) for s, j in enumerate(rs)]
    bb = [(-1)**(r-j) for j in rs]
    tt = [int(s.bit_count() == r == j) for s, j in enumerate(rs)]
    for k in range(m):
        u = 1 << k
        for lo in range(0, len(rs), 2*u):
            for i in range(lo, lo+u):
                j = i+u
                aa[i], aa[j] = aa[i]+aa[j], 3*aa[i]+aa[j]
                bb[i], bb[j] = bb[i]+3*bb[j], bb[i]+bb[j]
                tt[i], tt[j] = tt[i]+2*tt[j], 2*tt[i]+tt[j]
    best = None
    for mask, (a, b, t) in enumerate(zip(aa, bb, tt)):
        check(a > 0 and b > 0 and a*b >= t*t > 0, 'pair', mask, a, b, t)
        val = (Fraction(a*b, t*t), mask, a, b, t)
        if best is None or val < best:
            best = val
    check(best is not None, cols)
    return best


def wheel(n):
    return [(i, (i+1) % n) for i in range(n)] + [(n, i) for i in range(n)]


def cubic(n, step):
    return ([(i, (i+1) % n) for i in range(n)] +
            [(n+i, n+(i+step) % n) for i in range(n)] +
            [(i, n+i) for i in range(n)])


def theta(lengths):
    ed = []
    v = 2
    for length in lengths:
        path = [0] + list(range(v, v+length-1)) + [1]
        ed.extend(zip(path, path[1:]))
        v += length-1
    return ed


def searches():
    n_graph = 0
    for n in range(3, 7):
        n_graph += all_restrictions(incidence(combinations(range(n), 2)))[0]
    n_bin, min_bin = all_restrictions(list(range(1, 16)))
    check((n_graph, n_bin, min_bin[0]) == (12232, 24392, Fraction(16, 9)))
    print('Full-rank bridgeless restrictions: graphs, binary, binary min',
          n_graph, n_bin, min_bin)
    k5 = list(combinations(range(5), 2))
    cores = {
        'K4': wheel(3), 'K5': k5, 'K3,3': list(product(range(3), range(3, 6))),
        'W5': wheel(5), 'W6': wheel(6), 'W7': wheel(7),
        'prism': cubic(3, 1), 'cube': cubic(4, 1), 'Petersen': cubic(5, 2),
        'pentagonal prism': cubic(5, 1), 'theta': theta([1, 2, 3, 4]),
        'K5 plus ear': k5 + [(0, 5), (5, 6), (6, 7), (7, 1)],
        'cactus': [(0, i) for i in (1, 3, 5)] +
                  [(i, i+1) for i in (1, 3, 5)] + [(i, 0) for i in (2, 4, 6)]
    }
    winners = [(mixed_pairs(incidence(ed)), name) for name, ed in cores.items()]
    ng = sum(1 << len(e) for e in cores.values())
    check(ng == 111168 and min(winners) ==
          ((Fraction(121104, 42025), 11, 348, 348, 205), 'K4'))
    print('Graph pairings and min', ng, min(winners))
    binary = [list(range(1, 8)), list(range(8, 16)), list(range(1, 16)),
              [1, 2, 4, 8, 16, 7, 14, 28, 25, 19, 31],
              [1, 2, 4, 8, 16, 32, 7, 14, 28, 56, 49, 35, 63]]
    nb = sum(1 << len(x) for x in binary)
    least = min(mixed_pairs(cols) for cols in binary)
    check(nb == 43392 and least[0] == Fraction(239355, 73441))
    print('Binary pairings and min', nb, least)
    heawood = [(i, 7+(i+j) % 7) for i in range(7) for j in (0, 1, 3)]
    for label, edges, values in [
            ('Heawood', heawood, (1134422, 37638, 50421)),
            ('Petersen', cubic(5, 2), (16680, 1920, 2000)),
            ('wheel 9', wheel(9), (19680, 19680, 5776)),
            ('theta', theta([3, 4, 5, 6]), (253890, 14, 342))]:
        a, b, t = direct(incidence(edges))
        check((a, b, t) == values and a*b >= t*t > 0, label)
        print(label, a, b, t)


K4 = list(combinations(range(4), 2))
TRI = [tuple(i for i, e in enumerate(K4) if j not in e) for j in range(4)]
SYM = [tuple(K4.index(tuple(sorted((p[i], p[j])))) for i, j in K4)
       for p in permutations(range(4))]


def shapes(extra, count=6):
    """Positive multiplicities are bundles. Negative ones specify paths."""
    if count == 0:
        yield ()
        return
    for v in range(extra+1):
        for tail in shapes(extra-v, count-1):
            yield (v+1,) + tail
            if v:
                yield (-v-1,) + tail


def convolve(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            out[i+j] += v*w
    return out


def extend_count(shape, t, cache):
    def triple(indices):
        key = tuple(sorted(shape[i] for i in indices))
        if (key, t) not in cache:
            poly = [1]
            for a in key:
                weights = [comb(i+abs(a)-1, abs(a)-1) for i in range(t+1)]
                poly = convolve(poly, weights if a > 0 else weights[::-1])
            cache[key, t] = poly
        return cache[key, t]
    total = 0
    for j, tri in enumerate(TRI):
        a = triple(tri)
        b = triple(i for i in range(6) if i not in tri)
        if j == 0:
            total = sum(v*w for v, w in zip(a, reversed(b)))
        total -= sum(a[i]*b[3*t-i] for i in range(2*t+1, 3*t+1))
    return total


def ehrhart():
    check_count = rank_three = 0
    cache = {}
    for shape in shapes(9):
        if any(tuple(shape[i] for i in p) < shape for p in SYM):
            continue
        d = sum(map(abs, shape))-1
        counts = [extend_count(shape, t, cache) for t in range(d+2)]
        if shape == (1,)*6:
            check(counts[1] == 16)
        f = factorial(d)
        coeffs = [0]*(d+1)
        poly = [1]
        delta = counts
        for i in range(d+1):
            for j, x in enumerate(poly):
                coeffs[j] += x*delta[0]*(f//factorial(i))
            poly = convolve(poly, [-i, 1])
            delta = [y-x for x, y in zip(delta, delta[1:])]
        check(delta == [0] and min(coeffs) > 0, 'Ehrhart', shape, coeffs)
        h = [sum((-1)**j*comb(d+1, j)*counts[i-j] for j in range(i+1))
             for i in range(d+1)]
        peak = h.index(max(h))
        check(h[:peak] == sorted(h[:peak]) and h[peak:] == sorted(h[peak:], reverse=True)
              and min(h) >= 0, 'h*', shape, h)
        if shape == (1,)*6:
            check(coeffs == [120, 428, 630, 490, 210, 42])
            check(h == [1, 10, 20, 10, 1, 0])
            print('K4 Ehrhart x 5!, h*', coeffs, h)
        check_count += 1
        rank_three += min(shape) > 0
    check((check_count, rank_three) == (3723, 306))
    print('K4 extension orbits, purely parallel', check_count, rank_three)


def whitney(lengths):
    # The dual has four parallel classes on a rank-three circuit.
    r = sum(lengths)-3
    W = [0]*(r+1)
    for sizes in product(*(range(v+1) for v in lengths)):
        h = sum(v > 0 for v in sizes)
        if h < 4 and 1 in sizes:
            continue
        j = sum(sizes)-min(3, h)
        m = 1
        for v, w in zip(lengths, sizes):
            m *= comb(v, w)
        W[r-j] += m
    return W


def flat_checks():
    W = whitney([1, 25, 26, 26])
    check(W[72:75] == [49120475, 933425, 17850])
    check(W[73]**2 < W[72]*W[74])
    W = whitney([1, 27, 28, 28])
    check(W[77:81] == [1648585224, 75732840, 1264437, 22275])
    a, b, c = [59**i*W[i]+W[i-1] for i in (78, 79, 80)]
    check(a > b < c)
    print('Published flat examples: both strict violations confirmed')


def layer(k, n):
    # Count by total size in n proper subsets of a k-set.
    F = [comb(k, i) for i in range(k)]
    L = [1]
    for _ in range(n):
        L = convolve(L, F)
    check(sum(L) == (2**k-1)**n)
    return sum(x*x for x in L)


def proof_checks():
    q = Fraction(101, 100)
    check(q < Fraction(3, 2) and q**4 * Fraction(25, 27) < 1)
    check(q**2 * Fraction(16, 9) < 2)
    check(q**4 * 8 < 9 and q**4 * 4 < 6)
    check((q**3 * Fraction(7, 2))**2 < 14)
    check((q**3 * 3)**2 < 12)
    check(q**2 * Fraction(25, 16) < 2)
    for k in range(3, 81):
        # Use (w+k)/(w+2) <= (k+1)/3 and c >= 2.
        # These finite checks complement the successive-ratio arguments.
        check((q**k*(1+k)*Fraction(1, 3))**2*8 < 2**(k+1))
        check((q**k*Fraction(2*k+1, 2))**2 < 2*(2**k-1))
        check((q**k*k)**2 < 2*(2**k-2))
    for j in range(1, 15):
        p = Fraction(1)
        for i in range(1, j+1):
            p *= 1-Fraction(1, 2**i)
        check(p*(1-Fraction(1, 2**j)) >= Fraction(1, 4))
    n = 31
    failure = Fraction(1, 2**n) + sum(
        Fraction(comb(n, i), 2**(i*(n-i))) for i in range(1, n//2+1))
    value = layer(2, n)*(Fraction(1, 4)-failure)
    print('k=2 n=31 guaranteed bases / bound (per million)', value*10**6//8**n)
    check(value > 8**n)
    k, n = 3, 512
    d = (k-1)*n
    check((3*d)**32 <= 2**d)
    # Round up the three failure bounds at the smallest allowed d.
    ratio = Fraction(1, 2**(5*d//96))
    costs = (Fraction(8, 2**(7*d//32)), 8*ratio/(1-ratio),
             Fraction(8, 2**(d*d//288-3*d)))
    check(max(costs) < Fraction(1, 32))
    check(49**n > 8*(d+1)*48**n)
    check(layer(k, n) > 8*48**n)


def main():
    for n in range(1, 6):
        check(direct(band_columns(n)) == band(n), 'direct comparison', n)
    minor = witness_support()
    check(minor == ((0, 1, 2), [82, 80, 85, 81]))
    a, b, t = band(40)
    # Reversing the row and column orders reverses the two seven-bit masks.
    rev = [int(format(x, '07b')[::-1], 2) for x in (125, 107)]
    check((a, b, t) == band(40, *rev), 'reversed elimination')
    check((a, b, t) == (908239640329902488073743944225361574,
                         989832572070242219980330937645740086,
                         1011370321733726261446750158168680501))
    check(max(a, b) < t and a+b < 2*t and a*b < t*t)
    check(a != b, "unequal axial values rule out self-duality")
    cols = band_columns(40)
    check(len(cols) == 160 and rank(cols) == 80)
    check(cols[0] == cols[40] != 0, "parallel pair")
    check(rank(cols[1:40] + cols[41:]) == 80, "complement of parallel pair")
    print('Binary witness: rank 80, 160 elements, connected, complementary bases')
    print('T(2,0), T(0,2), T(1,1)', a, b, t)
    print('Fano minor', minor)
    proof_checks()
    print("Counting bounds certified for 124 and 3072 elements (existence only)")
    searches()
    flat_checks()
    ehrhart()
    print('Address space limit (bytes)', cap)
    print('All checks passed, 0 failures')


if __name__ == '__main__':
    main()
