"""Exact finite replay for PROOF.md. All rates in one row use a common denominator."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from fractions import Fraction as Rat

stats = Counter()
context = None


def check(ok, *info):
    if not ok:
        raise RuntimeError((context, info))


def bits(m):
    while m:
        a = m & -m
        yield a
        m ^= a


def subsets(m):
    a = m
    while True:
        yield a
        if not a:
            break
        a = (a - 1) & m


def relation(p):
    return {1 << i: s for i, s in enumerate(p)}


def reverse(d):
    return {i: sum(a for a in d if d[a] & i) for i in d}


def canonical(p):
    d = relation(p)
    u = reverse(d)
    blocks = defaultdict(list)
    for a in d:
        blocks[d[a].bit_count(), -u[a].bit_count()].append(a)
    choices = []
    for _, block in sorted(blocks.items()):
        # Vertices with identical strict lower and upper sets may be kept in order.
        twins = [(a, b) for a, b in combinations(block, 2)
                 if d[a] == d[b] and u[a] == u[b]]
        if len(twins) * 2 == len(block) * (len(block) - 1):
            choices.append([tuple(block)])
        else:
            choices.append([t for t in permutations(block)
                            if all(t.index(a) < t.index(b) for a, b in twins)])
    def code(parts):
        seq = sum(parts, ())
        number = {a: 1 << i for i, a in enumerate(seq)}
        return tuple(sum(number[b] for b in bits(d[a])) for a in seq)
    return min(map(code, product(*choices)))


def ideals(d, m):
    return [s for s in subsets(m) if all(not d[a] & (m ^ s) for a in bits(s))]


def grow(layer):
    return {canonical(p + (s,)) for p in layer
            for s in ideals(relation(p), (1 << len(p)) - 1)}


def order(n, edges):
    p = [0] * n
    for a, b in edges:
        p[b] |= 1 << a
    for i in range(n):
        for j in range(n):
            if p[j] & (1 << i):
                p[j] |= p[i]
    check(all(not s & (1 << i) for i, s in enumerate(p)), 'cycle')
    return tuple(p)


def words(d, m, pre=()):
    if not m:
        yield pre
    for b in bits(m):
        if not d[b] & m:
            yield from words(d, m ^ b, pre + (b,))


class Poset:
    def __init__(self, p):
        self.p = p
        self.n = n = len(p)
        self.m = m = (1 << n) - 1
        self.d = d = relation(p)
        self.u = u = reverse(d)
        self.inc = {a: m ^ (a | d[a] | u[a]) for a in d}
        self.e = e = [1] * (m + 1)
        self.first = first = [{} for _ in range(m + 1)]
        self.last = last = [{} for _ in range(m + 1)]
        self.width = 0
        for s in range(1, m + 1):
            for a in bits(s):
                if not d[a] & s:
                    first[s][a] = e[s ^ a]
                if not u[a] & s:
                    last[s][a] = e[s ^ a]
            self.width = max(self.width, len(first[s]))
            e[s] = sum(first[s].values())
            check(e[s] == sum(last[s].values()) > 0, 'endpoints', s)
        self.cache = {}

    def ranks(self, s, x, rev=False):
        key = s, x, rev
        if key in self.cache:
            return self.cache[key]
        a = [0] * (self.n + 3)
        if rev:
            v = self.ranks(s, x)
            for i in range(1, s.bit_count() + 1):
                a[i] = v[s.bit_count() + 1 - i]
        else:
            for b, w in self.first[s].items():
                if b == x:
                    a[1] = w
                else:
                    t = self.ranks(s ^ b, x)
                    for i in range(1, s.bit_count()):
                        a[i + 1] += t[i]
        lo = 1 + ((self.u if rev else self.d)[x] & s).bit_count()
        hi = s.bit_count() - ((self.d if rev else self.u)[x] & s).bit_count()
        check(sum(a) == self.e[s] and all((v > 0) == (lo <= i <= hi)
              for i, v in enumerate(a)), 'rank support', key)
        self.cache[key] = a
        return a

    def layers(self, s, x):
        out = defaultdict(dict)
        for k in ideals(self.d, self.inc[x] & s):
            i = k | (self.d[x] & s)
            t = s ^ i ^ x
            w = self.e[i] * self.e[t]
            moves = {(a, b): va * vb for a, va in self.last[i].items()
                     for b, vb in self.first[t].items()
                     if self.inc[x] & a and self.inc[x] & b and self.inc[a] & b}
            check(sum(moves.values()) <= w, 'exit')
            out[i.bit_count() + 1][i] = (t, w, moves)
        for r, group in out.items():
            total = sum(v[1] for v in group.values())
            check(total == self.ranks(s, x)[r], 'rank factor')
            seen = set()
            todo = [next(iter(group))]
            while todo:
                i = todo.pop()
                if i in seen:
                    continue
                seen.add(i)
                for (a, b), rate in group[i][2].items():
                    j = i ^ a ^ b
                    check(j in group and group[j][2].get((b, a)) == rate, 'balance')
                    todo.append(j)
            check(len(seen) == len(group), 'connected')
            for upper in (False, True):
                covers = self.u[x] if upper else self.d[x]
                mass = sum(self.e[i if upper else t] * v
                           for i, (t, _, _) in group.items()
                           for a, v in (self.first[t] if upper else self.last[i]).items()
                           if covers & a)
                if upper and r < s.bit_count():
                    nxt = out.get(r + 1, {})
                    low = sum(self.e[t] * v for j, (t, _, _) in nxt.items()
                              for a, v in self.last[j].items() if self.d[x] & a)
                    check(total - mass == self.ranks(s, x)[r + 1] - low,
                          'swap')
                    if nxt:
                        check(total > mass, 'positive swap')
        return out

    def endpoint_tests(self):
        for end, other in ((self.first, self.last), (self.last, self.first)):
            for a in end[self.m]:
                s = self.m ^ a
                for b in bits(s):
                    check(self.n * end[self.m].get(b, 0) * self.e[s] <=
                          (self.n - 1) * end[s].get(b, 0) * self.e[self.m],
                          'same endpoint', a, b)
                    check(self.n * other[self.m].get(b, 0) * self.e[s] >=
                          (self.n - 1) * other[s].get(b, 0) * self.e[self.m],
                          'opposite endpoint', a, b)
                    stats['endpoint pairs'] += 1

    def row(self, x, d, i, j, small, big):
        s, w, lo = small[i]
        t, v, hi = big[j]
        u = t ^ s
        check(t == (s | u) and u.bit_count() == 1 and (i ^ u ^ d) == j, 'nest')
        e = self.e
        for end, m, n, sign in ((self.last, i, j, 1),
                                (self.first, i, j, -1), (self.first, s, t, -1)):
            for a in bits(n & m):
                check(sign * (end[n].get(a, 0) * e[m] -
                              end[m].get(a, 0) * e[n]) >= 0, 'endpoint order')
        def cover(m, end, labels):
            return sum(val for a, val in end[m].items() if labels & a)
        check(cover(j, self.last, self.d[x]) * e[i] >=
              cover(i, self.last, self.d[x]) * e[j], 'lower cover')
        check(cover(t, self.first, self.u[x]) * e[s] <=
              cover(s, self.first, self.u[x]) * e[t], 'upper cover')
        low = {key: val * v for key, val in lo.items()}
        high = {key: val * w for key, val in hi.items()}
        l, h = low.copy(), high.copy()
        gl, gh = Counter(), Counter()
        total = 0

        def take(a, b, weight):
            nonlocal total
            check(weight >= 0, 'budget')
            if not weight:
                return
            ii, jj = i, j
            if a:
                check(l.get(a, 0) >= weight, 'lower capacity', a, b)
                l[a] -= weight
                gl[a] += weight
                ii ^= a[0] ^ a[1]
            if b:
                check(h.get(b, 0) >= weight, 'upper capacity', a, b)
                h[b] -= weight
                gh[b] += weight
                jj ^= b[0] ^ b[1]
            check(ii in small and jj in big and not small[ii][0] & ~big[jj][0],
                  'destination', ii, jj)
            total += weight
            stats['joint jumps'] += 1

        # A move (a,b) removes a from the prefix and inserts b.
        for key in low.keys() & high.keys():
            take(key, key, min(l[key], h[key]))
        for (a, b), z in list(l.items()):
            if a != u and z:
                check(a & j and b & s, 'ordinary low')
                take((a, b), (a, u), z)
                stats['lower excess'] += 1
        for (a, b), z in list(h.items()):
            if b != u and z:
                check(u != d and b & s, 'ordinary high')
                take((u, b), (a, b), z)
                stats['upper excess'] += 1
        for key, z in l.items():
            take(key, None, z)
        for key, z in h.items():
            take(None, key, z)
        check(gl == low and gh == high and total <= 2 * v * w, 'marginals')
        stats['coupled rows'] += 1

    def coupling(self):
        self.endpoint_tests()
        for x in self.d:
            big = self.layers(self.m, x)
            for d in self.first[self.m]:
                if x == d:
                    continue
                small = self.layers(self.m ^ d, x)
                a, b = self.ranks(self.m ^ d, x), self.ranks(self.m, x)
                for k in range(1, self.n + 1):
                    check(a[k] * b[k + 1] >= a[k + 1] * b[k], 'rank MLR')
                    if not a[k] * b[k]:
                        continue
                    for c in bits(self.m ^ x ^ d):
                        left = self.ranks(self.m ^ d ^ c, x)[k-1] if c in self.first[self.m ^ d] else 0
                        right = self.ranks(self.m ^ c, x)[k-1] if c in self.first[self.m] else 0
                        check(left * b[k] >= right * a[k], 'conditional first')
                    before = stats['coupled rows']
                    for i, (s, _, _) in small[k].items():
                        for j, (t, _, _) in big[k].items():
                            if not s & ~t:
                                self.row(x, d, i, j, small[k], big[k])
                    check(stats['coupled rows'] > before, 'empty relation')
                    stats['coupled layers'] += 1


def transport(f, g, h, j):
    # k and k+1 on a growing chain, without and with the extra block
    p = len(f) - 1
    x = [f[p-i] * j[i] for i in range(p+1)]
    y = [g[p-i] * h[i] for i in range(p+1)]
    stats['strip tests'] += 1
    check(sum(x) >= sum(y), 'strip sign', f, g, h, j)
    for i in range(p+1):
        check(f[i]*j[i] >= g[i]*h[i], 'vertical')
        if i < p:
            check(f[i]*g[i+1] >= g[i]*f[i+1], 'horizontal')
            check(f[i]*j[i+1] >= g[i+1]*h[i], 'first')
        if 0 < i < p:
            check(f[i]*f[i] >= f[i-1]*f[i+1], 'chain concavity')
    if not sum(y):
        return
    stats['positive strip tests'] += 1
    a = next((i for i in range(p+1) if f[i]), None)
    check(a is not None, 'empty base')
    b = max(i for i in range(p+1) if f[i])
    check(all(f[a:b+1]), 'base holes')
    # None denotes positive infinity for r only.
    r = [Rat(g[i], f[i]) if f[i] else (Rat(0) if i < a else None)
         for i in range(p+1)]
    t = [Rat(g[i+1], f[i]) if f[i] else Rat(0) for i in range(p)]
    if a:
        check(a < p and t[a], 'left endpoint')
        t[:a] = [t[a]] * a
    for i in range(p+1):
        if i < p:
            check(r[i+1] is None or (r[i] is not None and r[i] <= r[i+1]), 'r order')
            check(g[i+1] == t[i]*f[i] and j[i+1] >= t[i]*h[i], 't lift')
            if i:
                check(t[i-1] >= t[i], 't order')
        if y[i]:
            check(r[i] is not None and r[p-i] != 0, 'ratio endpoints')
            if r[p-i] is not None:
                check(x[i]*r[p-i] >= y[i]*r[i], 'stay limit')
            if i < p:
                check(t[p-i-1] and x[i+1]*t[p-i-1] >= y[i]*t[i], 'step limit')
    cap = 1 + max(f + g + h + j)
    low = Rat(1, cap)
    rr = [Rat(cap) if v is None else v or low for v in r]
    tt = [v or low for v in t]
    u = [Rat(1)]
    for i in range(p):
        u.append(u[i]*Rat(tt[i], rr[i+1]))
    v = [u[i]*u[p-i]*rr[p-i] for i in range(p+1)]
    w = v[::-1]
    incoming = Rat(0)
    cost = Rat(0)
    add = Rat(0)
    for i in range(p+1):
        stay = w[i] - incoming
        step = v[i] - stay
        check(stay >= 0 and step >= 0 and (i < p or not step), 'index flow')
        check(w[i]*rr[p-i] == v[i]*rr[i], 'stay quotient')
        if i < p:
            check(w[i+1]*tt[p-i-1] == v[i]*tt[i], 'step quotient')
        val = max(x[i], y[i]*rr[i]*Rat(1, rr[p-i]),
                  y[i-1]*tt[i-1]*Rat(1, tt[p-i]) if i else 0)
        cost += val
        for src, flow in ((i, stay), (i-1, incoming)):
            if flow:
                gap = Rat(val, w[i]) - Rat(y[src], v[src])
                check(gap >= 0, 'flow payment')
                add += gap*flow
        incoming = step
    check(cost - sum(y) == add, 'exact transport defect')


def line(f, g, h, j):
    p = len(f) - 1
    c = [f[i]*j[p-i]-g[i]*h[p-i] for i in range(1 + p//2)]
    a = [h[i]*g[p-i]-j[i]*f[p-i] for i in range((p+1)//2)]
    m = [max(0, -z) for z in a]
    check(all(v >= 0 for v in c) and m == sorted(m), 'monotone loss')
    check(not any(a[i] < 0 < a[l] for i in range(len(a))
                  for l in range(i+1, len(a))), 'sign order')
    for i, z in enumerate(a):
        check(c[i] >= -z, 'opposite control')
        if z < 0:
            X, Y = f[i]*j[p-i], g[i]*h[p-i]
            W, Z = f[p-i]*j[i], g[p-i]*h[i]
            check(X >= W and Y*W <= X*Z, 'opposite products')
            if i+1 < len(a):
                W1, Z1 = f[p-i-1]*j[i+1], g[p-i-1]*h[i+1]
                check(W1 >= W and W1*Z >= W*Z1, 'loss propagation')
        last = p-i+1
        transport(f[i:last], g[i:last], h[i:last], j[i:last])
        check(sum(c[i:]) >= sum(a[i:]), 'terminal sum')
    if p % 2 == 0:
        m.append(m[-1] if m else 0)
        a.append(0)
    return c, a, m


def strip(left, right):
    c, a, u = line(*left)
    d, b, v = line(*right)
    if any(a[i] < 0 < b[i] for i in range(len(a))):
        c, a, u, d, b, v = d, b, v, c, a, u
    check(not any(a[i] < 0 < b[i] for i in range(len(a))), 'orientation')
    defect = sum(w*y+x*z for w, x, y, z in zip(c, a, d, b))
    rest = sum(w*(y-m)+x*(z+m) for w, x, y, z, m in zip(c, a, d, b, v))
    abel = sum((v[i]-(v[i-1] if i else 0)) * (sum(c[i:])-sum(a[i:]))
               for i in range(len(c)))
    check(defect == rest + abel and rest >= 0 and abel >= 0, 'Abel')
    stats['rectangles'] += 1
    stats['longest strip'] = max(stats['longest strip'], len(left[0])-1)
    return defect


def components(q, r):
    while r:
        mask = 0
        todo = r & -r
        while todo:
            a = todo & -todo
            mask |= a
            todo |= q.inc[a] & r
            todo &= ~mask
        yield mask
        r ^= mask


def forest(q, c):
    return sum((q.inc[a] & c).bit_count() for a in bits(c)) == 2*(c.bit_count()-1)


def uniform(q, c, y):
    side = q.m ^ q.inc[y] ^ y
    return len({(q.d[a] & side, q.u[a] & side) for a in bits(c)}) == 1


def split(q, c):
    a = c & -c
    b = 0
    while (a | b) != c:
        rem = c ^ (a | b)
        for v in bits(rem):
            if q.inc[v] & a:
                b |= v
                break
            if q.inc[v] & b:
                a |= v
                break
        else:
            raise RuntimeError('disconnected')
    check(all(not q.inc[v] & chain for chain in (a, b) for v in bits(chain)), 'color')
    return a, b


def coordinates(q, c, ids):
    a, b = split(q, c)
    coords = {((i & a).bit_count(), (i & b).bit_count()): i for i in ids}
    check(len(coords) == len(ids), 'grid')
    buckets = defaultdict(list)
    for (x, y), (s, t) in combinations(coords, 2):
        buckets[x+s, y+t].append(((x, y), (s, t)))
    for (sx, sy), pairs in buckets.items():
        bad = [(abs(x-s), abs(y-t)) for (x, y), (s, t) in pairs
               if (x-s)*(y-t) < 0]
        if not bad:
            continue
        p, w = map(max, zip(*bad))
        check(min(p, w) == 1, 'overlapping arms')
        low, bottom = (sx-p)//2, (sy-w)//2
        if w == 1:
            grid = [[coords[low+i, bottom+j] for i in range(p+1)] for j in (0, 1)]
        else:
            grid = [[coords[low+j, bottom+i] for i in range(w+1)] for j in (0, 1)]
        yield grid


def edge_test(q, x, r, base, left, right, l, dual):
    # left and right indexed by the subset T on the second side
    pred, succ = (q.u,q.d) if dual else (q.d,q.u)
    v = base & pred[x]
    c = (base | r) ^ (v | x)
    k = c.bit_count()-1
    if k < 1:
        return
    stats['edge expansions'] += 1
    z = q.e[c]
    top = {a for a in bits(c) if not succ[a] & c}
    m = sorted(a for a in top if a & r)
    p = {a:q.e[c ^ a] for a in top}

    def pair(a,b):
        return q.e[c ^ a ^ b]

    def det(i,t):
        return right[i][l]*right[t][l+1]-right[i][l+1]*right[t][l]

    def weight(i,t):
        return left[i][k+1]*left[t][k]-left[i][k]*left[t][k+1]

    for t, w in left.items():
        s = t.bit_count()
        if s <= 2:
            check(w[k+2-s] == q.e[v]*q.e[c ^ t], 'extreme rank')
        check(not any(w[k+3-s:]) if s <= k+2 else not any(w), 'edge support')
    rim = [t for t in left if t.bit_count() == 2]
    near = sum(weight(i,t)*det(i,t) for i in m for t in rim)
    rem = 0
    for i,t in combinations(left,2):
        if {i.bit_count(),t.bit_count()} == {1,2}:
            continue
        term = weight(i,t)*det(i,t)
        if i in m and t in m:
            join = i | t
            check(weight(0,join) >= abs(weight(i,t))
                  and det(0,join) >= abs(det(i,t)), 'diamond')
            stats['diamonds'] += 1
        else:
            check(term >= 0, 'edge remainder')
        rem += term
    check(rem >= 0, 'remaining sum')
    if near and not rem:
        stats['isolated rim sums'] += 1
    total = sum(p[i]*pair(*bits(t))*det(i,t) for i in m for t in rim)
    check(near == q.e[v]**2 * total, 'edge factor')
    full = lambda a,b: sum(left[t][a]*right[t][b] for t in left)
    check(rem+near == full(k+1,l)*full(k,l+1)-full(k,l)*full(k+1,l+1), 'edge expansion')
    unlocked = {}
    for j in m:
        new = [a for a in bits(c ^ j) if a not in top and not succ[a] & (c ^ j)]
        unlocked[j] = [a for a in new if a & r]
        old = [z*pair(j,a)-p[j]*p[a] for a in top if a != j]
        check(all(val >= 0 for val in old)
              and sum(old) + z*sum(pair(j,a) for a in new) == p[j]**2, 'mass identity')
    def local(i,j,b,chain):
        z0 = right[i][l+1]*right[j|b][l]
        w0 = right[i][l]*right[j|b][l+1]
        if z0 <= w0:
            return
        added = (j,) if chain else (j,b)
        m0 = sum(right[v][l] for v in added)
        f0 = right[0][l]
        check(f0 > 0, 'base endpoint')
        for u in added:
            f, g = right[u][l:l+2]
            check(m0*g >= f0*right[j|b][l+1] and m0*f >= f0*right[j|b][l],
                  'added first mass')
            check(f0*right[i|u][l+1] >= f*right[i][l+1]
                  and m0*right[i|u][l+1] >= z0, 'joint comparison')
            for v in added:
                x0 = right[v][l]*right[i|u][l+1]
                y0 = right[v][l+1]*right[i|u][l]
                check(y0*z0 <= x0*w0, 'nested product')

    value = 0
    for i,j,b in combinations(m,3):
        triple = 0
        for a,s,t in ((i,j,b),(j,b,i),(b,i,j)):
            local(a,s,t,False)
            triple += det(a,s | t)
        check(triple >= 0, 'baseline')
        value += p[i]*p[j]*p[b]*triple
        stats['baseline triples'] += 1
    for j in m:
        for b in unlocked[j]:
            check(det(j,j | b) >= 0, 'chain incidence')
            value += z*p[j]*pair(j,b)*det(j,j | b)
    # Extra masses are charged to incidences, leaving a nonnegative remainder.
    for i in m:
        for j in m:
            if i == j:
                continue
            sj = det(j,i | j)
            check(sj >= 0, 'incidence')
            reserve = z*p[j]*pair(i,j)
            for b in unlocked[j]:
                if i == b:
                    raise RuntimeError('unlocked maximal')
                delta = det(i,j | b)
                local(i,j,b,True)
                check(delta+sj >= 0, 'chain bound')
                if delta < 0:
                    stats['negative chain'] += 1
                mass = z*p[i]*pair(j,b)
                reserve -= mass
                value += mass*(delta+sj)
            for b in m:
                if b in (i,j):
                    continue
                mass = p[i]*(z*pair(j,b)-p[j]*p[b])
                reserve -= mass
                if b < j:
                    continue
                delta = det(i,j | b)
                check(delta+sj+det(b,i | b) >= 0, 'two charges')
                if delta < 0:
                    stats['negative independent'] += 1
                value += mass*(delta+sj+det(b,i | b))
            check(reserve >= z*p[j]*pair(i,j)-p[i]*p[j]**2 >= 0, 'reserve')
            value += reserve*sj
    check(value == z*total >= 0, 'edge certificate')


def fixed_case(q, x, y, z, direct, all_k=False):
    r, base, tail = q.inc[y], q.d[y], q.u[y]
    ids = ideals(q.d, r)
    left = {i: q.ranks(base | i, x, True) for i in ids}
    right = {i: q.ranks(tail | (r ^ i), z) for i in ids}
    for l in range(1, q.n-2):
        edge_test(q,x,r,base,{r^t:v for t,v in left.items()},
                  {r^t:v for t,v in right.items()},l,False)
        edge_test(q,z,r,tail,right,left,l,True)
    rectangles = []
    good = True
    thin = all(q.inc[a].bit_count() <= 3 for a in bits(r))
    for c in components(q, r):
        h = q.d[c & -c] & (r ^ c)
        inside = [i for i in ids if i & ~c == h]
        if forest(q, c):
            rectangles.extend(coordinates(q, c, inside))
        elif uniform(q, c, y):
            groups = {}
            for i in inside:
                j = i & c
                t = j.bit_count()
                if t in groups:
                    v = groups[t]
                    for weights, m in ((left, 0), (right, c)):
                        check(all(a*q.e[(v & c)^m] == b*q.e[j^m]
                                  for a, b in zip(weights[i], weights[v])),
                              'homogeneous factors')
                else:
                    groups[t] = i
        else:
            good = False
    check(not thin or good, 'thin recognition')
    stats['chain triples'] += 1
    stats['covered triples'] += int(good)
    stats['thin triples'] += int(thin)
    pairs = list(combinations(ids, 2))
    n = q.n
    tab = [[0]*(n+2) for _ in range(n+2)]
    for i in ids:
        for k, v in enumerate(left[i]):
            if v:
                for l, w in enumerate(right[i]):
                    if w:
                        tab[k][l] += v*w
    if direct is not None:
        check(all(tab[k][l] == direct.get((x,y,z,k,l), 0)
                  for k in range(1, n) for l in range(1, n)), 'word comparison')
    check(sum(map(sum, tab)) == q.e[q.m], 'cut total')
    for k in range(1, n):
        for l in range(1, n-k):
            if not all_k and not tab[k+1][l]*tab[k][l+1] and not tab[k][l]*tab[k+1][l+1]:
                continue
            leftprod = tab[k+1][l]*tab[k][l+1]
            rightprod = tab[k][l]*tab[k+1][l+1]
            check(leftprod >= rightprod, 'CPC', x,y,z,k,l)
            if rightprod:
                a, b = tab[k+2][l], tab[k][l+2]
                check(bool(a) == (k+1 < base.bit_count()+r.bit_count()-
                                   (q.d[x] & base).bit_count()), 'max k')
                check(bool(b) == (l+1 < tail.bit_count()+r.bit_count()-
                                   (q.u[z] & tail).bit_count()), 'max l')
                if not a or not b:
                    stats['boundary'] += 1
                    stats['single'] += int(bool(a or b))
                    check(all((a or not left[i][k+1] or i == r)
                              and (b or not right[i][l+1] or not i) for i in ids), 'forced')
                    if not a and not b:
                        check(not r and leftprod == rightprod, 'double')
            terms = {}
            for i, j in pairs:
                da = left[i][k]*left[j][k+1] - left[i][k+1]*left[j][k]
                db = right[j][l]*right[i][l+1] - right[j][l+1]*right[i][l]
                terms[i,j] = da*db
                if not i & ~j or not j & ~i:
                    check(da*db >= 0, 'comparable')
                if da*db < 0:
                    stats['adverse pairs'] += 1
            check(sum(terms.values()) == leftprod-rightprod, 'cut expansion')
            used = set()
            for row, col in rectangles:
                def mat(w, h, rev):
                    return tuple([w[i][s] for i in rr] for rr in
                                 ((col[::-1], row[::-1]) if rev else (row, col))
                                 for s in (h, h+1))
                amount = strip(mat(left,k,False), mat(right,l,True))
                keys = {(max(i,j),min(i,j)) for i,j in zip(row, reversed(col))}
                check(not keys & used and sum(terms[t] for t in keys) == amount, 'rectangle')
                used.update(keys)
            if good:
                check(all(z >= 0 or t in used for t,z in terms.items()), 'unassigned')
            stats['expanded squares'] += 1


def general_strips(q):
    # The added filter contains an independent chain and an arbitrary nonempty part.
    for block in ideals(q.u, q.m):
        base = q.m ^ block
        if not base:
            continue
        for arm in subsets(block):
            extra = block ^ arm
            if not arm or not extra or any(q.inc[a] & block != extra for a in bits(arm)):
                continue
            seq = sorted(bits(arm), key=lambda a: q.d[a].bit_count())
            sets = [base]
            for a in seq:
                sets.append(sets[-1] | a)
            for x in bits(base):
                r = [[q.ranks(u | c, x, True) for u in sets] for c in (0,extra)]
                for k in range(1, q.n):
                    if any(t[k] for t in r[1]) and any(t[k+1] for t in r[0]):
                        transport(*([t[i] for t in group] for group in r for i in (k,k+1)))
                        stats['extra block cases'] += 1
                        stats['large extra'] += int(extra.bit_count() >= 2)


def table(q):
    counts = defaultdict(int)
    num = 0
    positions = list(combinations(range(q.n), 3))
    for w in words(q.d, q.m):
        num += 1
        for i,j,k in positions:
            counts[w[i],w[j],w[k],j-i,k-j] += 1
    check(num == q.e[q.m], 'word total')
    stats['words'] += num
    return counts


def census(q):
    stats['posets'] += 1
    stats['width at least three'] += int(q.width >= 3)
    q.coupling()
    if q.n < 3:
        return
    direct = table(q)
    general_strips(q)
    n = q.n
    P = [(k,l) for k in range(1,n) for l in range(1,n-k)]
    count = 0
    nontrivial = eq = 0
    for x,y,z in permutations(q.d, 3):
        if q.u[x] & y and q.u[y] & z:
            fixed_case(q,x,y,z,direct)
        for k,l in P:
            f = direct.get((x,y,z,k,l),0)
            a = direct.get((x,y,z,k+1,l),0)
            b = direct.get((x,y,z,k,l+1),0)
            g = direct.get((x,y,z,k+1,l+1),0)
            count += 1
            if a*b < f*g:
                raise RuntimeError(('CPC',q.p,x,y,z,k,l,f,a,b,g))
            if f*g:
                nontrivial += 1
                eq += int(a*b == f*g)
    stats['ordered triples'] += n*(n-1)*(n-2)
    stats['squares'] += count
    stats['positive RHS'] += nontrivial
    stats['positive equality'] += eq
    if q.width >= 3:
        stats['wide squares'] += count
        stats['wide positive'] += nontrivial


def gcpc(k,l):
    # CPP Proposition 7.1, with nonempty internal chains
    u, v, w = k+l, k+l+1, k+l+2
    edges = [(i,i+1) for i in range(u-1)] + [(k-1,u),(u,k+1),(k,v),(k,w)]
    q = Poset(order(w+1,edges))
    check(q.width == 3, 'GCPC width')
    data, swapped = Counter(), Counter()
    x, y, z = 1, 1 << k, 1 << (u-1)
    for word in words(q.d, q.m):
        i,j,h = map(word.index,(x,y,z))
        data[j-i,h-j] += 1
        swapped[i-j,h-i] += 1
    check(sum(data.values()) == q.e[q.m], 'GCPC total')
    f = (data[k,l+2], data[k+1,l], data[k,l+1], data[k+1,l+1])
    check(f == ((l+1)*l, 2*(l-1), 2*l, l*(l-1)), 'GCPC formula', f)
    a, b = -k-1, l+k+1
    check((swapped[a+1,b+1],swapped[a,b],swapped[a+1,b],swapped[a,b+1]) == f
          and f[0]*f[1] > f[2]*f[3], 'signed failure')
    for i,j in list(data):
        check(data[i+1,j]*data[i,j+1] >= data[i,j]*data[i+1,j+1], 'positive control')
    stats['GCPC failures reproduced'] += 1
    stats['GCPC words'] += sum(data.values())


def specials():
    global context
    for k in range(2,6):
        for l in range(3,8):
            context = 'signed', k, l
            gcpc(k,l)
    # A path on nine vertices with nonuniform end attachments
    for size in (5, 9):
        n = size+3
        links = [(0,1),(1,2)]
        links += [(i,j) for i in range(3,n) for j in range(i+2,n)]
        links += [(0,i) for i in range(4,n)] + [(i,2) for i in range(3,n-1)]
        context = 'path', size
        q = Poset(order(n,links))
        check(q.width == 3 and forest(q,q.inc[2]) and not uniform(q,q.inc[2],2)
              and all(q.inc[v].bit_count() <= 3 for v in bits(q.inc[2])), 'path')
        fixed_case(q,1,2,4,table(q),True)

    # A chain with a floating singleton exercises long terminal sums.
    for p in (4,7):
        for style in range(3):
            c = 5+p
            edges = [(0,1),(1,2),(3,1),(1,4)]
            edges += [(i,i+1) for i in range(5,c-1)]
            edges += [[(0,6),(c-2,2),(3,c),(c,4)],
                      [(3,6),(c-3,4),(0,c),(c,2)],
                      [(0,5),(c-1,2),(3,7),(c-2,4)]][style]
            context = 'long', p, style
            q = Poset(order(c+1,edges))
            check(forest(q,q.inc[2]), 'long')
            fixed_case(q,1,2,4,table(q),True)
    edges = [(0,1),(1,2),(3,4),(4,5),(6,7),(7,8),(7,4)]
    # Two adjacent branching centers, each with a chain of leaves.
    q = Poset(order(9,edges+[(0,5),(6,2)]))
    context = 'branch'
    check(forest(q,q.inc[2]), 'branch forest')
    fixed_case(q,1,2,4,table(q),True)


def main():
    global context
    layer = {()}
    for n, wanted in enumerate((1,2,5,16,63,318,2045),1):
        layer = grow(layer)
        check(len(layer) == wanted, 'class count', n, len(layer))
        for p in sorted(layer):
            context = p
            census(Poset(p))
        print('n', n, 'classes', len(layer), 'cumulative squares', stats['squares'], flush=True)
    print('census', dict(sorted(stats.items())), flush=True)
    totals = (stats['squares'], stats['positive RHS'], stats['words'],
              stats['coupled rows'], stats['joint jumps'], stats['strip tests'],
              stats['edge expansions'], stats['single'], stats['wide squares'])
    check(totals == (6847212,406845,227464,291033,879804,443281,94652,10846,6038358),
          'replay totals', totals)
    stats.clear()
    specials()
    check(stats['longest strip'] == 7 and stats['GCPC failures reproduced'] == 20
          and stats['GCPC words'] == 1520 and stats['chain triples'] == 9, 'extra totals')
    print('additional tests', dict(sorted(stats.items())))
    print('All checks passed')


if __name__ == '__main__':
    main()
