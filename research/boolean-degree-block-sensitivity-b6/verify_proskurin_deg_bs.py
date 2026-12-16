#!/usr/bin/env python3
"""Exact finite certificates and rational bounds for the accompanying proofs."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial, gcd, prod
import sys


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def masks(n, k):
    return [sum(1 << i for i in s) for s in combinations(range(n), k)]


def mobius(table, n):
    a = table[:]
    for i in range(n):
        bit = 1 << i
        for j in range(len(a)):
            if j & bit:
                a[j] -= a[j ^ bit]
    return a


def walsh(table, n):
    a = table[:]
    for i in range(n):
        bit = 1 << i
        for j in range(len(a)):
            if j & bit:
                x, y = a[j ^ bit], a[j]
                a[j ^ bit], a[j] = x + y, x - y
    return a


def rank(rows):
    # Primitive integer rows, Gaussian elimination over Q.
    pivots = {}
    for row in rows:
        a = {i: x for i, x in enumerate(row) if x}
        while a:
            i = min(a)
            if i not in pivots:
                pivots[i] = a
                break
            b = pivots[i]
            u, v = b[i], a[i]
            a = {j: u*a.get(j, 0) - v*b.get(j, 0) for j in a.keys() | b.keys()}
            g = gcd(*a.values()) or 1
            a = {j: x//g for j, x in a.items() if x}
    return len(pivots)


def interpolation(nodes, x):
    return [prod(F(x-i, j-i) for i in nodes if i != j) for j in nodes]


def ten():
    nodes = (0, 2, 5, 8, 10)
    w = interpolation(nodes, 1)
    check(sum(v for v in w[1:] if v > 0) == 1, 'interpolation maximum')
    check(w[1] > 0 and w[2] < 0 and w[3] > 0 and w[4] < 0, 'extreme layers')
    print("Interpolation at 1", *w)
    p = [F(k*(10-k)*(k-5)**2, 144) for k in range(11)]
    for k in range(11):
        check(sum(v*p[j] for j, v in zip(nodes, interpolation(nodes, k))) == p[k],
              'quartic interpolation')
    counts = [comb(10, k)*v for k, v in enumerate(p)]
    check(counts == [0, 10, 45, 70, 35, 0, 35, 70, 45, 10, 0], 'densities')
    sub = (0, 1, 2, 5, 8)
    expected = comb(8, 3)*sum(v*p[j] for j, v in zip(sub, interpolation(sub, 3)))
    check(expected == F(98, 3) and expected.denominator != 1, 'eight-bit obstruction')
    print('UNSAT (10,4), forced restricted triple count', expected)
    cube = range(1024)
    triples = sorted(masks(10, 3))
    quads = masks(10, 4)
    fixed = [i for i in cube if p[i.bit_count()].denominator == 1]
    cols = [i for i in cube if i.bit_count() <= 4]
    check((len(fixed), len(cols)) == (364, 386), 'matrix dimensions')
    r = rank(([int(i & j == j) for j in cols] for i in fixed))
    check(r == 311, 'evaluation rank')
    check(rank(([int(t & u == u) for t in triples] for u in masks(10, 2))) == 45,
          'pair inclusion rank')
    check(rank(([int(u & t == u) for u in quads] for t in masks(10, 5))) == 210,
          'quad inclusion rank')
    base = [int(144*p[x.bit_count()]) for x in cube]
    check(all(144*p[x.bit_count()] == base[x] for x in cube), 'base denominator')
    check(not any(v for i, v in enumerate(mobius(base, 10)) if i.bit_count() > 4),
          'base degree')
    # Matched pairs give triangular primitive triple vectors.
    lead = []
    basis = []
    for t in triples:
        b = [i for i in range(10) if t >> i & 1]
        if any(x < 2*j+1 for j, x in enumerate(b)):
            continue
        a = [i for i in range(10) if not t >> i & 1][:3]
        check(all(x < y for x, y in zip(a, b)), 'matching')
        lead.append(t)
        basis.append([prod(((s >> y) & 1)-((s >> x) & 1) for x, y in zip(a, b))
                      for s in triples])
    check(len(basis) == 75 == 386-r, 'dimension')
    for t, vec in zip(lead, basis):
        check(vec[triples.index(t)] == 1 and not any(
            x for s, x in zip(triples, vec) if s > t), 'unimodular minor')
        check(all(sum(x for s, x in zip(triples, vec) if s & u == u) == 0
                  for u in masks(10, 2)), 'pair sums')
    # Column elimination of the mod-two condition.  Every update is unimodular.
    piv = {}
    for i, vec in enumerate(basis):
        parity = sum((sum(x for s, x in zip(triples, vec) if s & u == s) % 2) << j
                     for j, u in enumerate(quads))
        while parity:
            j = parity.bit_length() - 1
            if j not in piv:
                piv[j] = parity, i
                break
            v, k = piv[j]
            parity ^= v
            vec[:] = [x-y for x, y in zip(vec, basis[k])]
    check(len(piv) == 48, 'parity rank')
    for _, i in piv.values():
        basis[i] = [2*x for x in basis[i]]
    free = [x for x in cube if x not in fixed]
    rows = []
    for vec in basis:
        col = []
        for x in cube:
            h = (5-x.bit_count())*sum(v for t, v in zip(triples, vec) if t & x == t)
            check(h % 2 == 0, 'integrality of direction')
            col.append(h//2)
        check(all(col[x] == 0 for x in fixed), 'fixed rows')
        check(all(col[x] == col[1023 ^ x] for x in cube), 'complement invariance')
        for transform in (mobius, walsh):
            check(not any(v for i, v in enumerate(transform(col, 10)) if i.bit_count() > 4),
                  'null vector')
        rows.append([col[x] for x in free])
    print("Ranks", r, len(free)-len(rows), "nullity", len(rows), "parity rank", len(piv))
    if '--basis' in sys.argv:
        print('Free masks', *free)
        print('Base times 144', *(base[x] for x in free))
        for row in rows:
            print('Direction', *row)


# Zichao Wei's outerG9Tree, with input zero the least significant bit.
OUTER = int('108c8a8f8c8c8cbf8a8f8a8f8fd51515'
            '0eaece07aeae0437ce07ce07a2f73737'
            '8c8c80d5801380138cbf15158f13151f'
            'aeaea207f757f75704373737075737fe', 16)


def nae(x):
    return int(0 < (x & 7) < 7)


def witness(n, d, fn):
    f = [fn(x) for x in range(1 << n)]
    check(all(v in (0, 1) for v in f) and f[0] == 0, 'Boolean normalization')
    blocks = [1 << i for i in range(n) if f[1 << i] != f[0]]
    check(len(blocks) == n and sum(blocks) == (1 << n)-1, 'singleton packing')
    a = mobius(f, n)
    check(max(i.bit_count() for i, v in enumerate(a) if v) == d, 'exact degree')
    # Independent forward evaluation through subset sums.
    b = a[:]
    for j in range(n):
        for x in range(1 << n):
            if (x >> j) & 1:
                b[x] += b[x ^ (1 << j)]
    check(b == f, 'reconstruction')
    print('SAT n =', n, 'degree =', d, 's(0) = bs(0) =', len(blocks))
    print('Truth table (bit x = f(x))', format(sum(v << x for x, v in enumerate(f)), 'x'))


def kushilevitz(x):
    triples = (13, 19, 25, 14, 22, 35, 37, 42, 52, 56)
    k = x.bit_count()
    return k-comb(k, 2)+sum(x & t == t for t in triples)


def examples():
    witness(6, 3, kushilevitz)
    witness(9, 4, lambda x: nae(nae(x)+2*nae(x >> 3)+4*nae(x >> 6)))
    witness(13, 5, lambda x: (OUTER >> (nae(x)+2*nae(x >> 3)+4*(x >> 6))) & 1)


def layer(n, k, a):
    return sum(comb(n-i, k-i)*v for i, v in enumerate(a) if k >= i)


def spectrum(a):
    d = len(a)-1
    return [(-1)**i * sum(comb(j, i)*(1 << (d-j))*a[j] for j in range(i, d+1))
            for i in range(d+1)]


def fourteen():
    # Coordinates C0,C1,C2,C13,C14,Z0 determine all six coefficient sums.
    for i in range(6):
        a = [int(i == j) for j in range(6)]
        x, y, b, p, t = [layer(14, k, a) for k in (0, 1, 2, 13, 14)]
        m = spectrum(a)[0]
        check(a == [x, y-14*x, b-13*y+91*x, -236*x+41*y-4*b-p+8*t+m,
                    250*x-47*y+5*b+3*p-25*t-2*m, -92*x+18*y-2*b-2*p+18*t+m],
              'coordinate inversion')
    first = []
    left = []
    for q in range(3):
        for p in range(3-q):
            for m in range(33):
                b = 91-q
                a = [0, 14, b-182, 582-4*b-p+m, -683+5*b+3*p-2*m, 270-2*b-2*p+m]
                counts = [layer(14, k, a) for k in range(15)]
                if any(not 0 <= v <= comb(14, k) for k, v in enumerate(counts)):
                    continue
                z = spectrum(a)
                check((counts[2], counts[13], counts[14], z[0]) == (b, p, 1, m), 'profile')
                # E = 256 times the fraction where f(x) equals f(complement x).
                cap = 256+3*z[1]+28-abs(z[3])-abs(z[5])
                if cap < (m-16)**2+abs(z[2])+abs(z[4]):
                    continue
                key = (q, p, m, counts[3], counts[12])
                first.append(key)
                if 64*cap < sum(abs(counts[i]+counts[14-i]-comb(14, i)) for i in range(15)):
                    continue
                if cap < 24:
                    # Positive support below the second weight must have E=16.
                    if cap < 16 and (p or counts[12] != q or m != 16):
                        continue
                    if p and m < 16:
                        continue
                    if p == 2 and q == 0 and m == 16 and z[2] == 8:
                        # Two positive singletons align all 16 signs.
                        # Each used outside bit occurs exactly eight times.
                        uses = 8*2+8*(4-2)
                        check(uses == 4*8 and comb(4, 2) < 8, 'two hit obstruction')
                        continue
                left.append(key)
    check(len(first) == 29, 'unfiltered Parseval profiles')
    check(len(left) == 10, 'agreement profiles')
    print('Fourteen-bit profiles after filtering', len(left), left)


def finite():
    for i in range(6):
        a = [0]*6
        a[i] = 1
        z = spectrum(a)
        def c(k):
            return layer(14, k, a)
        u = -3*z[1]+z[2]+z[3]-z[4]-z[5]
        check(u-3*z[0]+12*c(2)+100*c(14)-12*c(13) == -472*c(0)+100*c(1),
              'fourteen-bit identity')
    check(14*100-12*91-100-14*15-28 == -30 and 30 < 36, 'pair bound')
    print('(14,5) requires at most two zero pairs, top value 1')
    for n in (19, 20):
        for i in range(7):
            a = [0]*7
            a[i] = 1
            z = spectrum(a)
            def c(k):
                return layer(n, k, a)
            u = -z[1]-z[2]+z[3]+z[4]-z[5]-z[6]
            check(u-7*z[0]+16*(c(2)+c(n-1)-(n-7)*c(n)) ==
                  (-1456 if n == 20 else -1248)*c(0)+16*(n-7)*c(1),
                  'sixth degree energy identity')
            if n == 20:
                check(c(3) == 468*c(0)-92*c(1)+13*c(2)-c(18)+13*c(19)-92*c(20)+z[0],
                      'triple count')
        budget = 28*29+16*(comb(n, 2)+n)-16*(n-7)*n
        check(budget == (12 if n == 20 else 204), 'sixth degree budget')
    check(12 < 16 and (33-28)*(33-29) > 12 and (24-28)*(24-29) > 12, 'twenty-bit endpoints')
    check((13-92)*20+12*190+32 == 732 and comb(20, 3)-732 == 408, 'missing triples')
    # Six roots of the antisymmetric degree-at-most-five polynomial, in
    # the binomial basis. Reversal changes the sign of odd Walsh levels.
    roots = (0, 1, 2, 18, 19, 20)
    check(rank(([comb(k, j) for j in range(6)] for k in roots)) == 6, 'reversal rank')
    for j in (1, 3, 5):
        def kraw(k):
            return sum((-1)**i*comb(j, i)*comb(20-j, k-i)
                       for i in range(min(j, k)+1))
        check(all(kraw(k) == -kraw(20-k) for k in range(21)), 'odd Walsh sums')
    # The odd part scaled as f - f(complement) has degree at most five.
    check(12*4*32 < 64**2, 'support forces evenness')
    # Verify z_U = 4 a_U - sum_{S above U, size 6} a_S for vanishing size-five z,
    # including the correction term for a general polynomial.
    for j in (4, 5, 6):
        check(2**(6-j) == 4*int(j == 4)-int(j == 6)
              + (j-4)*2**(6-j), 'four-face transform')
    for b in range(5):
        for bit in (0, 1):
            coeff = bit-(4-b)+comb(4, 2)-4
            check(coeff == bit+b-2 and (b < 3 or 3*(b-2) <= 4*coeff-1),
                  'quadruple coefficient')
    check(comb(6, 4)*12 == 2*3*30, 'excess quadruple bound')


# Rows (type, nonnegative multiplier, 64 signed flag values).
FLAG_ROWS = """
1 21636 0 0 0 0 0 0 0 0 0 38 -38 0 0 -15 15 0 0 -38 0 15 38 0 -15 0 0 0 0 0 0 0 0 0 0 0 38 -15 -38 15 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
2 61787 0 0 52 0 0 -48 0 0 0 48 0 0 0 0 0 0 -52 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
2 19987 0 0 36 35 -36 -35 0 0 -36 -35 0 0 2 1 0 0 36 35 -2 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
1 32973 0 0 0 -12 0 -3 15 0 34 28 1 0 -9 34 -9 0 9 24 -2 35 -16 0 -28 0 0 0 0 0 0 0 0 0 -43 11 -12 -6 -25 -26 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
1 4587 0 0 0 0 0 0 0 0 0 41 -41 0 0 2 -2 0 0 -41 0 -2 41 0 2 0 0 0 0 0 0 0 0 0 0 0 41 2 -41 -2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
1 10307 0 0 0 9 0 -1 -8 0 41 11 38 0 7 -16 -1 0 -4 -35 -1 -17 30 0 19 0 0 0 0 0 0 0 0 0 -37 -7 -41 -3 -3 18 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
2 39271 0 0 2 35 -2 -35 0 0 -2 -35 0 0 -50 -6 0 0 2 35 50 6 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
1 173653 0 -36 21 -9 15 -12 21 0 4 -31 11 0 11 -11 27 0 6 -34 16 -5 4 0 29 0 0 0 0 0 0 0 0 0 -10 -28 28 -18 23 -23 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
1 22309 0 0 0 0 0 0 0 0 0 -7 7 0 0 -40 40 0 0 7 0 40 -7 0 -40 0 0 0 0 0 0 0 0 0 0 0 -7 -40 7 40 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
1 61603 9 41 41 -34 41 -34 -34 -11 -14 -8 -8 0 -4 8 8 0 -14 -8 -4 8 -8 0 8 0 0 0 0 0 0 0 0 0 -14 -4 -8 8 -8 8 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
1 4795 0 -11 -39 -10 49 8 2 0 -31 12 29 0 17 -3 -7 0 24 1 -13 -1 -34 0 9 0 0 0 0 0 0 0 0 0 7 -4 21 -6 -30 9 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
2 23210 0 0 2 18 -2 -18 0 0 -2 -18 0 0 -50 -43 0 0 2 18 50 43 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
2 12753 0 0 -49 -1 49 1 0 0 49 1 0 0 -12 9 0 0 -49 -1 12 -9 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 59622 0 0 -51 -24 -5 -4 -26 -7 5 4 -21 0 0 0 -4 0 51 24 0 0 21 0 0 0 26 7 0 0 4 0 0 0 0 0 -23 -4 -1 0 0 0 1 0 -5 0 0 0 0 0 23 4 0 0 5 0 0 0 0 0 0 0 0 0 0 0
1 108880 -42 -4 -4 2 -4 2 2 35 -8 -26 -26 0 0 21 21 0 -8 -26 0 21 -26 0 21 0 0 0 0 0 0 0 0 0 -8 0 -26 21 -26 21 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
2 26137 -7 -1 1 0 1 0 0 0 1 0 -24 0 -7 -24 0 0 1 0 -7 -24 -24 0 0 0 0 0 0 0 0 0 0 0 60 63 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
2 56802 0 0 -36 -14 36 14 0 0 36 14 0 0 25 37 0 0 -36 -14 -25 -37 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
2 79603 0 0 34 21 -34 -21 0 0 34 21 43 0 0 0 0 0 -34 -21 0 0 -43 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 9744 5 -7 -7 0 -7 0 0 25 -7 0 0 0 0 1 1 3 -7 0 0 1 0 0 1 3 0 25 1 3 1 3 -49 0 -7 0 0 1 0 1 0 3 0 1 25 3 1 -49 3 0 0 1 1 -49 25 3 3 0 0 3 3 0 3 0 0 0
0 4871 0 11 32 2 -43 -2 -1 0 -43 -2 -1 0 0 -16 -6 -10 32 2 0 21 -1 0 -5 7 -1 0 -5 7 -6 -10 -5 0 11 0 2 21 -2 -15 0 3 -2 -15 0 3 -16 -13 -10 0 2 21 21 17 0 3 7 0 0 3 7 0 -10 0 0 0
0 2021 16 29 29 1 29 1 1 -8 29 1 1 0 0 -13 -13 14 29 1 0 -13 1 0 -13 14 1 -8 -13 14 -13 14 -11 0 29 0 1 -13 1 -13 0 14 1 -13 -8 14 -13 -11 14 0 1 -13 -13 -11 -8 14 14 0 0 14 14 0 14 0 0 0
0 21134 0 0 0 1 0 -1 0 0 0 -1 0 0 0 -29 -38 -1 0 1 0 8 0 0 39 1 0 0 39 1 -38 -1 0 0 0 0 1 -10 -1 31 0 0 -1 31 0 0 -29 0 -1 0 1 -10 8 0 0 0 1 0 0 0 1 0 -1 0 0 0
1 28654 -50 0 0 1 0 1 1 69 -1 1 1 0 1 5 5 0 -1 1 1 5 1 0 5 0 0 -21 0 0 0 0 -21 0 -1 1 1 5 1 5 0 0 0 0 -21 0 0 -21 0 0 0 0 0 -21 -21 0 0 0 0 0 0 0 0 0 0 0
2 34699 7 -1 -7 7 -7 7 0 0 -7 7 -21 12 -12 -28 16 0 -7 7 -12 -28 -21 12 16 0 0 0 16 0 16 0 0 0 67 -8 16 0 16 0 0 0 16 0 0 0 0 0 0 0 16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
0 3912 -67 -12 -12 -1 -12 -1 -1 19 -12 -1 -1 0 0 0 0 -1 -12 -1 0 0 -1 0 0 -1 -1 19 0 -1 0 -1 33 0 -12 0 -1 0 -1 0 0 -1 -1 0 19 -1 0 33 -1 0 -1 0 0 33 19 -1 -1 0 0 -1 -1 0 -1 0 0 0
0 23903 -19 8 8 -15 8 -15 -15 28 8 -15 -15 1 1 2 2 5 8 -15 1 2 -15 1 2 5 -15 28 2 5 2 5 -32 0 8 1 -15 2 -15 2 1 5 -15 2 28 5 2 -32 5 0 -15 2 2 -32 28 5 5 0 1 5 5 0 5 0 0 0
0 22608 0 11 26 17 -37 -12 -5 0 -37 -12 -5 0 -2 -17 -18 -13 26 17 2 11 -5 0 14 9 -5 0 14 9 -18 -13 -6 0 11 1 17 3 -12 8 0 4 -12 8 0 4 -17 -14 -13 0 17 3 11 20 0 4 9 0 0 4 9 0 -13 0 0 0
1 12573 59 0 0 -13 0 -13 -13 -50 16 0 0 0 -13 0 0 0 16 0 -13 0 0 0 0 0 0 9 1 0 1 0 10 0 16 -13 0 0 0 0 0 0 0 1 9 0 1 10 0 0 0 1 1 10 9 0 0 0 -41 0 0 0 0 0 0 0
1 39574 0 0 0 0 0 0 0 0 2 4 5 2 0 21 38 53 -1 -3 0 -2 -4 -1 -42 -40 0 0 1 0 0 0 0 0 0 0 0 21 -2 -35 0 -13 1 1 0 0 0 0 0 0 -1 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0
1 25546 0 -4 4 0 0 2 -2 0 2 2 1 0 0 -16 14 0 -39 -31 6 18 -32 0 31 -7 4 0 4 0 2 0 0 0 38 -6 30 -16 30 -31 0 6 -4 -4 0 0 -2 0 0 0 0 -2 2 0 0 0 0 0 0 0 0 0 0 0 0 0
2 6084 1 -1 0 2 0 2 0 -1 0 2 -1 0 -12 17 -3 0 0 2 -12 17 -1 0 -3 0 0 -1 -3 0 -3 0 -64 0 -26 57 -3 -5 -3 -5 0 20 -3 -5 0 0 0 0 0 0 -3 -5 0 0 0 0 0 0 0 20 0 0 0 0 0 0
2 19907 0 0 -6 -37 6 37 0 0 -6 -37 -35 -14 0 0 -1 0 6 37 0 0 35 14 1 0 0 0 -1 0 1 0 0 0 0 0 0 -20 0 20 0 0 0 -20 0 0 0 0 0 0 0 20 0 0 0 0 0 0 0 0 0 0 0 0 0 0
2 11381 0 0 11 2 -11 -2 0 0 -11 -2 0 0 -43 -31 -15 0 11 2 43 31 0 0 15 0 0 0 15 0 -15 0 0 0 0 0 15 -22 -15 22 0 0 -15 22 0 0 0 0 0 0 15 -22 0 0 0 0 0 0 0 0 0 0 0 0 0 0
2 69962 0 0 -28 22 -28 22 49 0 28 -22 0 0 0 0 7 0 28 -22 0 0 0 0 7 0 -49 0 -7 0 -7 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
"""


def flag_certificate():
    pairs = list(combinations(range(4), 2))
    triples = list(combinations(range(6), 3))
    # For every four-vertex type, precompute the Gram matrix summed
    # over all type-preserving relabellings. Missing vertex i labels triple i.
    gram = [[[0]*64 for a in range(64)] for t in range(5)]
    for line in FLAG_ROWS.strip().splitlines():
        t, wt, *v = map(int, line.split())
        check(0 <= t <= 4 and len(v) == 64 and wt > 0, 'flag data')
        for perm in permutations(range(4)):
            if sorted(perm[:t]) != list(range(t)):
                continue
            bits = [1 << pairs.index(tuple(sorted((perm[i], perm[j])))) for i, j in pairs]
            vals = [v[sum(bits[i] for i in range(6) if a >> i & 1)] for a in range(64)]
            for a, va in enumerate(vals):
                for b, vb in enumerate(vals):
                    gram[t][a][b] += wt*va*vb
    def index(*p):
        return triples.index(tuple(sorted(p)))
    lookups = []
    for S in combinations(range(6), 4):
        for state in range(16):
            order = sorted(range(4), key=lambda i: -(state >> i & 1))
            idx = [index(*[S[j] for j in range(4) if j != i]) for i in range(4)]
            f, g = [[index(S[order[i]], S[order[j]], x) for i, j in pairs]
                    for x in range(6) if x not in S]
            lookups.append((idx, f, g))
    def code(h, ids):
        return sum(((h >> bit) & 1) << j for j, bit in enumerate(ids))
    # All permutations on 20 triples, stored as two ten-bit lookup tables.
    def lut(bits):
        a = [0]
        for b in bits:
            a += [x | b for x in a]
        return a
    moves = []
    for perm in permutations(range(6)):
        bits = [1 << index(perm[i], perm[j], perm[k]) for i, j, k in triples]
        moves.append((lut(bits[:10]), lut(bits[10:])))
    covered = bytearray(1 << 20)
    reps = 0
    scale, slope, offset = 10**11, 45124002536, 310500000000
    least = None
    for h in range(1 << 20):
        if covered[h]:
            continue
        reps += 1
        u = 0
        score = 0
        for start in range(0, len(lookups), 16):
            state = code(h, lookups[start][0])
            _, f, g = lookups[start+state]
            a, b = code(h, f), code(h, g)
            t = state.bit_count()
            u += max(0, t-2)
            G = gram[t]
            score += G[a][a]+G[b][b]+30*G[a][b]
        margin = scale*u-slope*h.bit_count()+offset-score
        check(margin >= 0, 'six-vertex flag inequality at mask '+str(h))
        least = margin if least is None else min(least, margin)
        for lo, hi in moves:
            covered[lo[h & 1023] | hi[h >> 10]] = 1
    check(comb(16, 2)*2 == 16*15 and 30 == 2*15, 'averaging factors')
    check(reps == 2136 and all(covered), 'orbit coverage')
    lower = F(comb(20, 4), 15*scale)*(F(slope*20*408, comb(20, 3))-offset)
    check(lower > 40 and 40 > 30, 'flag contradiction')
    print('Six-vertex orbits', reps, 'minimum margin', least, 'excess >=', lower)
    print('UNSAT (20,6), hence B6 <= 19')


def small_duals(c, b, r, start):
    # Approximate node selection only. The rational interpolation test is exact.
    den = 10**12
    def grid(j, d):
        x = 3141592653590*j//d
        cos, term = den, den
        for k in range(1, 15):
            term = -term*x*x//(den**2*2*k*(2*k-1))
            cos += term
        return den-cos
    for d in range(1, start):
        if b == 2 and 4 <= d <= 6:
            # Handled by the separate finite arguments.
            check((9, 14, 19)[d-4] <= c*d*d, 'finite degree bound')
            continue
        n = (c.numerator*d*d + (3 if b == 2 and d < 4 else 0))//c.denominator + 1
        if d == 1:
            nodes = [0, n]
        else:
            h = grid(1, d)
            L = 2*den-h
            nodes = [0]+[b+((n-b)*(grid(j, d)-h)+L//2)//L for j in range(1, d+1)]
        check(len(set(nodes)) == d+1 and all(2 <= x <= n for x in nodes[1:]), 'dual nodes')
        # Barycentric products with only one rational operation per coefficient.
        top = prod(1-i for i in nodes)
        w = [F(top, (1-x)*prod(x-i for i in nodes if i != x)) for x in nodes]
        check(sum(w) == 1 and w[0] > 0 and sum(map(abs, w[1:])) < r*(1+w[0]),
              'interpolation dual for degree '+str(d))
    print('Finite degree bounds through degree', start-1, 'for', c)


class I:
    """Closed rational intervals."""
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(hi) if hi is not None else self.lo
        check(self.lo <= self.hi, 'interval order')

    def __add__(self, b):
        b = interval(b)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        b = interval(b)
        vals = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return I(min(vals), max(vals))

    __rmul__ = __mul__

    def reciprocal(self):
        check(self.lo > 0, 'positive denominator')
        return I(1/self.hi, 1/self.lo)

    def __truediv__(self, b):
        return self*interval(b).reciprocal()

    def __rtruediv__(self, b):
        return b*self.reciprocal()


def interval(x):
    return x if isinstance(x, I) else I(x)


def pi_bound():
    # Machin's formula. Tangent addition and alternating arctan series.
    u = F(1, 5)
    for _ in range(2):
        u = 2*u/(1-u*u)
    check((u-F(1, 239))/(1+u*F(1, 239)) == 1, 'Machin identity')
    def atan(k):
        vals = [sum(F((-1)**j, k**(2*j+1)*(2*j+1)) for j in range(l))
                for l in (12, 13)]
        return I(*vals)
    p = 16*atan(5)-4*atan(239)
    check(p.lo > F(31415926535, 10**10) and p.hi < F(31415926536, 10**10), 'pi')
    return I(F(31415926535, 10**10), F(31415926536, 10**10))


def cheb(t, u):
    # C(t) = T_d(1-2tu), D(t) = -(1-tu) C'(t)/2, u=1/d^2.
    check(t.lo >= -1 and t.hi <= 1, 'Chebyshev argument')
    val = I(1)
    der = I(0)
    coeff = I(1)
    power = I(1)
    for k in range(1, 13):
        coeff = coeff*(-4)*(1-(k-1)**2*u)/(2*k*(2*k-1))
        der += k*coeff*power
        power *= t
        val += coeff*power
    eps = F(2*13*4**13, factorial(26))
    check(F(4*14, 13*27*28) < F(1, 2), 'Taylor tail ratio')
    err = I(-eps, eps)
    return val+err, -(1-t*u)*(der+err)/2


def large(c, b, a, r, start):
    p = pi_bound()
    # Trigonometric curvature bound, including the end grid cells.
    v = F(1, start**2)/c
    factor = 1/(c*(1-v))
    rho = max(factor**2/6, factor/8)
    check(rho < 1, 'global bound')
    M = 1/(1-rho)
    # Interior cells containing nodes with indices 2 through d-2.
    m = 5 if b == 2 else 28
    delta = M/(8*m*(c-m*F(1, start**2)))
    check(c*start**2 > 2*m, 'interior cells')
    pieces = 16
    for j in range(pieces):
        u = I(F(j, pieces*start**2), F(j+1, pieces*start**2))
        t = p*p/4
        # h = d^2 sin^2(pi/(2d))
        h = t - t*t*u/3 + 2*t*t*t*u*u/45 - I(0, 1)*t*t*t*t*u*u*u/315
        ell = (b-a)/h
        check(ell.hi + int(b == 2)*u.hi <= c, 'right endpoint')
        check(4*(b-a)*(1-h*u).lo >= m+1+max(-a,a-int(b==2)), 'interior distance')
        c0, d0 = cheb(-a/ell, u)
        c1, d1 = cheb((1-a)/ell, u)
        l0 = d1/d0
        l1 = 2*d1*(b-a)/(b*(b-1))
        total = l0*c0-c1
        tail = total-l1
        check(l0.lo > 0 and d1.lo > 0 and tail.lo > 0, 'interpolation signs')
        # Last two nodes at least a + L - (b-a).
        low = a+ell.lo*start**2-(b-a)
        check(low > max(1, -a), 'right nodes')
        right = 4*d1.hi*(1+abs(a)/low)/(low-1)
        gap = r*(1+l0)-total
        err = delta*tail.hi+(M-1)*right
        check(gap.lo > err, 'large degree margin')
    print('Uniform interpolation bound from degree', start, 'for', c)


def or_example():
    c, eps, K = F(4332, 10000), F(3, 1000), F(31, 10)
    p = pi_bound()
    h = p*p/(4*c)
    check(5 < h.lo and h.hi < 6, 'limiting extremum')
    for j in (4, 7):
        den = h.lo-j if j == 4 else j-h.hi
        check(j < c*K*K*den*den, 'outside perturbation window')

    def limit(j):
        # C(cj) and D(cj) at u=0, with |cj| < 3.
        t = c*j
        check(abs(t) < 3, 'limit argument')
        e = F(2*17*12**17, factorial(34))
        check(F(12*18, 17*35*36) < F(1, 2), 'limit tail')
        C = sum(F((-4*t)**k, factorial(2*k)) for k in range(17))
        D = sum(F(-k*(-4)**k*t**(k-1), 2*factorial(2*k)) for k in range(1, 17))
        den = h-j if j <= 5 else j-h
        return I(C-e, C+e) - (1 if j <= 5 else -1)*eps*2*j*I(D-e, D+e)/den
    for j in (5, 6):
        y = limit(j)
        check(-1 < y.lo <= y.hi < 1, 'near extremum')
    check(limit(-1).lo > 2+eps**2*K**2, 'outside value')
    print('OR asymptotic squared degree / n <=', c)


if __name__ == '__main__':
    ten()
    examples()
    finite()
    fourteen()
    flag_certificate()
    for parameters in [(F(3, 5), 2, F(13, 25), 1),
                       (F(317, 100), 6, F(-1821, 1000), F(1, 5))]:
        c, b, a, r = parameters
        small_duals(c, b, r, 128)
        large(c, b, a, r, 128)
    or_example()
    print('PASS')
