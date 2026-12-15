#!/usr/bin/env python3
"""Exact counts for the height and width experiments and the proof certificate."""
import resource
CAP = 260_000_000
hard = resource.getrlimit(resource.RLIMIT_AS)[1]
if hard != resource.RLIM_INFINITY:
    CAP = min(CAP, hard)
resource.setrlimit(resource.RLIMIT_AS, (CAP, CAP))

from fractions import Fraction
from itertools import combinations
from random import Random


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def closure(masks):
    pred = []
    for i, mask in enumerate(masks):
        if not 0 <= mask < 1 << i:
            raise ValueError("Non-topological labeling")
        for j in bits(mask):
            mask |= pred[j]
        pred.append(mask)
    return tuple(pred)


def height(p):
    levels = []
    for mask in p:
        levels.append(1 + max((levels[j] for j in bits(mask)), default=0))
    return max(levels, default=0)


def counts(p):
    """Integer ideal DP. Return e, full oriented counts and exact width."""
    n = len(p)
    full = (1 << n) - 1
    forward = {0: 1}
    layer = [0]
    arcs = {}
    width = 0
    for _ in range(n):
        later = []
        for s in layer:
            choices = [i for i in bits(full ^ s) if not p[i] & ~s]
            width = max(width, len(choices))
            arcs[s] = choices
            for i in choices:
                t = s | (1 << i)
                if t not in forward:
                    later.append(t)
                    forward[t] = 0
                forward[t] += forward[s]
        layer = later
    backward = {full: 1}
    before = [[0] * n for _ in range(n)]
    for s in reversed(arcs):
        c = 0
        for i in arcs[s]:
            t = s | (1 << i)
            c += backward[t]
            weight = forward[s] * backward[t]
            for j in bits(full ^ t):
                before[i][j] += weight
        backward[s] = c
    e = forward[full]
    if backward[0] != e:
        raise ArithmeticError(p)
    return e, before, width


def layered(n, p=(), levels=(), ideals=(0,)):
    """All orders up to possible repeats by sorting each rank by down-set."""
    i = len(p)
    if i == n:
        yield p
        return
    for s in ideals:
        k = 1 + max((levels[j] for j in bits(s)), default=0)
        if i and (k, s) < (levels[-1], p[-1]):
            continue
        extra = tuple(t | (1 << i) for t in ideals if s & ~t == 0)
        yield from layered(n, p+(s,), levels+(k,), ideals+extra)


Q = Fraction(29, 100)
S = 1 - Q
G = Fraction(905, 1000)
checks = 0


def check(ok, *info):
    global checks
    checks += 1
    if not ok:
        raise ArithmeticError(info)


def inspect(p, direct=False):
    """Check all directions, ranks, and the witness restricted to neighbors."""
    n = len(p)
    e, a, w = counts(p)
    ranks = [e + sum(row[j] for row in a) for j in range(n)]
    order = sorted(range(n), key=ranks.__getitem__)
    check(sum(ranks) == e*n*(n+1)//2, p)
    scores = []
    for i, j in combinations(range(n), 2):
        check(a[i][j]+a[j][i] == e and (a[j][i] == 0) == bool(p[j] & (1 << i)), p)
        scores.append(min(a[i][j], a[j][i]))
    if w >= 2:
        near = max(min(a[i][j], a[j][i]) for i, j in zip(order, order[1:]))
        check(100*near > 29*e, p, near, e)
    if direct:
        # Enumerate whole extensions by a recursion independent of the DP.
        total = 0
        table = [[0]*n for _ in p]
        first_slot = [0]*n
        windows = [0]*n
        marks = [[0]*n for _ in p]
        eligible = [[0]*n for _ in p]
        first_eligible = [[0]*n for _ in p]
        span = [[[0]*(n+1) for _ in p] for _ in p]
        parents = [list(bits(mask)) for mask in p]

        def extend(seq, used):
            nonlocal total
            if len(seq) == n:
                total += 1
                rank = [0]*n
                for k, y in enumerate(seq, 1):
                    rank[y] = k
                    last = max((rank[v] for v in parents[y]), default=0)
                    windows[y] += k-last
                    first_slot[y] += (k == last+1)
                for i, j in combinations(seq, 2):
                    table[i][j] += 1
                    span[i][j][rank[j]-rank[i]] += 1
                for y in range(n):
                    last = max((rank[v] for v in parents[y]), default=0)
                    for x in range(n):
                        marks[x][y] += max(0, min(rank[x], rank[y])-last)
                        if rank[x] > last:
                            eligible[x][y] += 1
                            first_eligible[x][y] += (rank[y] == last+1)
            else:
                for i in range(n):
                    if not (used >> i) & 1 and (used & p[i]) == p[i]:
                        extend(seq+(i,), used | (1 << i))
        extend((), 0)
        check((e, a) == (total, table), p)
        for y in range(n):
            check(first_slot[y]*windows[y] <= e*e, p, y)
            for x in range(n):
                if not a[x][y] or not a[y][x]:
                    continue
                z = span[x][y]
                b = z[1]
                neg = sum(k*v for k, v in enumerate(span[y][x]))
                check(first_eligible[x][y]*marks[x][y] <= eligible[x][y]*a[y][x], p, x, y)
                check(b <= first_eligible[x][y], p, x, y)
                if p[y] & ~p[x] == 0:
                    check(first_slot[y]*marks[x][y] <= e*a[y][x], p, x, y)
                check(b == span[y][x][1] > 0 and b <= first_slot[y], p, x, y)
                check(b*neg <= a[y][x]**2 and a[y][x]*(z[2]-b) <= b*b, p, x, y)
                check(all(z[k]**2 >= z[k-1]*z[k+1] for k in range(1, n)), p, x, y)
                check(windows[x] <= 2*(ranks[y]-ranks[x])+4*neg-a[x][y], p, x, y)
    scores.sort(reverse=True)
    return Fraction(scores[0], e), e, w, scores


def witnesses():
    for masks, h, w, total, numerator in [
        ((0, 0, 1, 7), 3, 2, 3, 1),
        ((0, 0, 1, 1, 7), 3, 3, 11, 4),
        ((0, 0, 1, 3, 5, 15), 3, 2, 14, 5),
        ((0, 0, 1, 1, 3, 5, 31), 3, 3, 60, 23),
        ((0, 0, 0, 1, 1, 3, 15), 3, 4, 197, 79),
        ((0, 0, 0, 1, 3, 3, 13, 31), 3, 4, 338, 134),
    ]:
        d, e, width, _ = inspect(masks, True)
        check(closure(masks) == masks, masks)
        check((height(masks), width, e, e*d) == (h, w, total, numerator), masks)
    for n in range(8, 17):
        padded = masks+tuple((1 << i)-1 for i in range(8, n))
        check(inspect(padded)[:3] == (Fraction(67, 169), 338, 4), padded)


def census():
    expected = {
        4: ('1/3', '1/2'),
        5: ('4/11', '1/2'),
        6: ('5/14', '1/2'),
        7: ('23/60', '79/197'),
        8: ('67/169', '67/169'),
    }
    for n in range(4, 9):
        x = {}
        tested = [0, 0]
        for p in layered(n):
            h = height(p)
            if h != 3 and n < h + 3:
                continue
            d, e, w, _ = inspect(p, n <= 6)
            for k, cond in enumerate((h == 3, w == 4)):
                if cond:
                    tested[k] += 1
                    x[k] = min(x.get(k, (1,)), (d, e, p))
        check(tuple(str(x[k][0]) for k in (0, 1)) == expected[n], n, x)
        check(tuple(tested) == (
            (9, 1), (68, 21), (554, 318), (5326, 4473), (63120, 63593))[n-4], n, tested)
        print("sweep", n, tested, x, flush=True)


def adversarial(n, mode, rounds=240):
    rng = Random(n + (100 if mode == 'h' else 200))
    if mode == "h":
        layers = [i*3//n for i in range(n)]
        base = [0] * n
        base[layers.index(1)] = 1
        base[-1] = 1 << layers.index(1)
        moves = [(i, 1 << j) for i in range(n) for j in range(i)
                 if layers[i] > layers[j] and not (base[i] >> j) & 1]
    else:
        base = [0]*4 + [1 << (i-4) for i in range(4, n)]
        moves = [(i, 1 << j) for i in range(4, n) for j in range(i) if (i-j)%4]
    best = (1,)
    for k in range(rounds):
        if k % 60 == 0:
            raw = base[:]
            density = rng.randrange(2, 9)
            for i, b in moves:
                if rng.randrange(10) < density:
                    raw[i] |= b
            current = (1,)
        test = raw[:]
        for i, b in rng.sample(moves, rng.randint(1, 3)):
            test[i] ^= b
        p = closure(test)
        d, e, w, scores = inspect(p)
        check((height(p) == 3 if mode == 'h' else w == 4), p)
        key = tuple(Fraction(v, e) for v in scores[:6])
        best = min(best, (d, e, p))
        if key < current or rng.randrange(12) == 0:
            current, raw = key, test
    return best


def experiments():
    census()
    for n in range(9, 17):
        for mode in 'hw':
            print("search", n, mode, adversarial(n, mode), flush=True)


def gap_table():
    """Index by floor(1000*d), entries are upper bounds for 1000*ell."""
    U = 1000
    table = [0] * 4000

    def floor_values(i):
        # Evaluate at ell=i/U. Python // always rounds toward minus infinity.
        out = [(500*i*U - 29*(2*i*i+5*i*U+4*U*U))*U // (200*i*U)]
        for k in range(2, 17):
            out.append(k*U + (-29*(i+U)**k)//(100*i**(k-1)))
        return out

    check(Fraction(5, 2)-Q*Fraction(11, 2) == G)
    right = floor_values(U)
    for i in range(U, 12*U):
        left, right = right, floor_values(i+1)
        low = max(min(a, b) for a, b in zip(left, right))
        check(905 <= low < len(table), i, low)
        table[low] = i+1
    for i in range(1, len(table)):
        table[i] = max(table[i], table[i-1])
    check(table[905] > 0 and table[1000] <= 1600)
    return table


def displacement():
    # log(100/29)>1.23 via six positive terms of 2*atanh(71/129).
    r = Fraction(71, 129)
    check(2*sum(r**i/i for i in range(1, 12, 2)) > Fraction(123, 100))
    check(Fraction(2710, 1000) < 12*Fraction(23, 100))
    def large(j):
        t = (j-1)*G
        d = j-t
        return d+4*Q*d/Fraction(23, 100)-S-t
    check(large(21) < large(20) < 0)
    tab = gap_table()
    check(Q*Fraction(tab[1000], 1000) < S)
    check(Q/S < Fraction(408451, 10**6))
    # Rows 10..19 cannot contribute even using the largest possible gap.
    for j in range(10, 20):
        t = (j-1)*905
        u = 1000*j-t
        check(100*(u+1-t-710)+116*tab[u] <= 0, j)
    row = {905: 408451}
    record = [408451]
    for j in range(2, 10):
        later = {}
        for t, score in row.items():
            for u in range(905, 1000*j-t+1):
                # A,B use the common denominator 100000.
                a = 100*(u+1-t-710) + 116*tab[u]
                b = 100*t - 29*tab[u]
                check(b > 0, j, t, u, b)
                cost = 0 if a <= 0 else (290000*a+a+b-1)//(a+b)
                key = t+u
                later[key] = max(later.get(key, 0), score+cost)
        row = later
        record.append(max(row.values()))
    print("displacement upper bounds in millionths", record, flush=True)
    check(record == [408451, 658100]+[748040]*7 and max(record) < 750000)


def sec73_certificate(N=160):
    """Rigorous box certificate for the repaired 7.3 step.
    f(k,pi,V)=(k-pi-V)(1+V/k), k=1-p0: increasing in k, decreasing in pi and V (V<=k-pi).
    V(k,pi)=q k/((1+pi)(k+pi)) increasing in k, decreasing in pi. Region 0<=pi<=p0<=q."""
    worst = None
    cells = 0
    for i in range(N):
        a0, a1 = Q*i/N, Q*(i+1)/N              # p0 box
        kmin, kmax = 1-a1, 1-a0
        for j in range(i+1):                   # pi box [c0,c1] with c0<=a1
            c0, c1 = Q*j/N, Q*(j+1)/N
            Vmax = Q*kmax/((1+c0)*(kmax+c0))
            u = kmin-c1-Vmax
            lb = u*(1+Vmax/kmin) if u > 0 else Fraction(-1)
            cells += 1
            check(lb > Q, i, j, lb)
            if worst is None or lb < worst: worst = lb
    check(cells == 12880 and worst == Fraction(480146277611, 1508087289550))
    check(Fraction(318380, 10**6) < worst < Fraction(318381, 10**6))
    print("Prefix certificate: 160 x 160 grid,", cells, "cells, lower bound", worst)
    # Regression: two disjoint two-element chains, with minima 0 and 1.
    from itertools import permutations
    lists = [p for p in permutations(range(4))
             if p.index(0) < p.index(2) and p.index(1) < p.index(3)]
    check(len(lists) == 6 and sum(p[0] == 1 for p in lists) == 3)
    check(all(sum(p[:2] == t for p in lists) == 2 for t in ((0, 1), (1, 0))))


def opening():
    f = Fraction
    check(4-6*Q == f('2.26'))
    c = S*S/2-Q*Q
    slope = c/(Q+Q*Q)
    check(slope > f('.448'))
    line = lambda h: h+S/2+f('.448')*h
    check(line(f('2.35')) > f('3.75'))
    check(2+2/f('8.5') < 4-6*Q)
    check(1+G+1/(2*f('2.35')-1)+1/(2*f('3.75')-1) +
          2/((2*f('2.35')-1)*(2*f('3.75')-1)) > f('2.35'))
    check(2*(1+1/(2*f('3.75')-1))+S/2+2*c/Q > f('3.75'))
    check(line(2+2/f('8.5')+G) > f('4.75'))
    check(line(2+2*G) > f('5.75') and G*f('1.448') > 1)
    check(1/S < f('1.409') and 4-6*Q+G == f('3.165'))
    check(2*(4-6*Q) > f('3.75'))
    h = f('3.165')
    check(2*h-f('1.409') > f('4.52'))
    check(h+S/2+f('.448')*(h-f('1.409')) > f('4.30'))
    check(f('4.30')+S/2+f('.448')*(f('4.30')-f('1.409')) > f('5.75'))
    def next_child(x, r):
        return x+(S-r)/2+2*r+((S-r)**2/2-Q**2)*(x-f('1.409'))/(Q+Q**2)
    for r in (0, Q**2):
        check((S-Q**2)*(f('4.30')-f('1.409')) > f('1.5')*(Q+Q**2))
        check(next_child(f('4.52'), r) > f('5.75'))
        check(next_child(f('4.30')+G, r) > f('6.75'))
    check(G*(1+((S-Q**2)**2/2-Q**2)/(Q+Q**2)) > 1)
    check(1-2*Q > Q)
    sec73_certificate()


if __name__ == '__main__':
    displacement()
    opening()
    witnesses()
    experiments()
    print("checks", checks, "failures 0", "peak RSS (Linux KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
