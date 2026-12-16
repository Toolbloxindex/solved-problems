"""Exact finite reference implementations and rational certificates. No local inputs."""
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product, permutations
from math import lcm
from random import Random

Z = F(0)
one = F(1)
half = F(1, 2)
a = F(1, 10**10)
q = F(1, 10000)
theta = F(1, 10**20)
delta = F(1, 10**22)
eta = F(1, 10**10)
beta = theta*delta*F(1, 4)
gamma = beta*F(1, 100)
sp = one-2*delta
tiny = F(1, 10**6)
cut = F(1, 8)
five = F(5, 2)
rb = five-F(1, 10**19)
rc = F(10, 3)-F(1, 10**46)
stats = Counter()


def check(ok, *message):
    if not ok:
        raise RuntimeError(message)


def coeff(j):
    return F(9, 5*(j+1))


def constants():
    check(cut+F(7, 8) == 1 and 2*cut < F(7, 8))
    for d in [Z, cut, half, one]:
        price = min(one, F(8, 7)*(d+max(Z, d-cut)))
        check(price <= 2*d and price <= 1+F(8, 7)*min(d, 1-d))
        if d >= cut:
            check(price == F(16*min(d, half)-1, 7))
            check(half*price == F(8, 7)*min(d, half)-F(1, 14))
            check(price+F(8, 7)*(1-d)-1 <= F(8, 7)*min(d, 1-d))
    check(F(8, 7)-1 == F(1, 7) and F(3, 2)*half <= 1)
    check(F(9, 10)*F(2, 3) == F(3, 5))
    check(F(10**6, 10**6+1) >= one-tiny)
    check(F(8, 7)*F(175, 100000) == 20*q)
    check(F(12, 35)*F(7, 8) == F(3, 10))
    check(F(12, 35)*F(6, 7) == 2*F(36, 245))
    check(half*F(3, 10) <= F(2, 5)**2)
    check(1-F(47, 100) == F(53, 100) < F(3, 5))
    check(2*F(51, 100) == F(102, 100))
    check(1-2*delta > half and 1-2*delta+delta <= one)
    check(2*F(11, 10) <= F(5, 2) and F(105, 100) < F(11, 10))
    check(2*q < 1 and F(1, 20)*2 < half)
    check(F(14, 100)*beta-2*beta*F(1, 20) == F(4, 100)*beta)
    for m, target in enumerate([half, F(33, 70), F(16, 35), F(419, 875),
                                F(3, 7), F(2, 7)], 2):
        j = min(m, 4)
        A = F(16-m, 7*m)
        check(m*A*half-1 == F(2-m, 14) <= 0)
        check(1-coeff(j) >= F(2, 5))
        vals = [0, A, min(F(1, j), A)]
        check(max((m-F(1, A))*v-coeff(j)*max(0, j*v-1) for v in vals) == target)
        check(target <= half-(a if m > 2 else Z))
    check(F(8, 7) < F(3, 2)-a)
    # The affine pieces in (3) have minimum slack at endpoints.
    for c in [Z, one]:
        for p in [Z, c, one, F(2)]:
            check((1-p)*half+coeff(2)*max(Z, p-c) >= F(1, 10)*max(abs(p-1), 1-c))
    e = F(43, 100)
    check(F(8, 7)*e < half-q and F(4, 7) < (half-q)*F(115, 100))
    check(F(8, 7)*(1-e) < 1 and F(24, 35)*F(6, 7) < 1)
    check(F(8, 7)*F(6, 7) <= F(8, 7)-F(36, 245))
    for h in [Z, one]:
        for d in [e, 1-e]:
            check((F(8, 7)-F(36, 245)*h)*(1-d) ==
                  1-h*d-(8*d-1)*F(1, 7)*(1-h)-h*(1-d)*F(1, 245))
            check(2*(8*d-1)*F(1, 7)*(1-h)+2*h*(1-d)*F(1, 245)
                  >= F(86, 24500) >= 22*q*F(115, 100))
    check(F(4, 25) >= F(3, 20) and F(1, 2000) > a)
    check(4*tiny <= q and 2*tiny <= q and (8*tiny+2)*2 < 1000)
    check((8*F(1, 10)+2)*2 < 1000 and F(2, 10) < 1)
    check(F(1, 100)-7*a-10*q > 3*20*q)
    check(F(8, 7)*F(51, 200)*half*(F(175, 100000)-q)-2*q-10*a > F(1, 100000))
    check(2*F(1, 200000) <= F(1, 100000) and F(1, 200000) <= 5*q)
    check((16*F(47, 100)-1)*F(51, 700) < F(49, 100)-10*a)
    check(F(3, 5)+F(1, 4)+cut <= 1)
    r = F(10, 11)
    check(sum((r**i)*F(1, 10) for i in range(1, 11)) == 1-r**10)
    check(F(102, 100)+F(51, 100)+20*a+4*(F(1, 100)+5*a)+2*r**10 < F(12, 5))
    check(8+4+2+2*r**10 <= 15)
    u, v = F(1, 10**11), F(2, 10**18)
    check(min(a-2*u-F(25, 2)*v, (F(1, 200000)-5*a)*u-F(25, 2)*v,
              v*F(1, 10)-5*a*u) > (five-rb)*(1+u+v))
    check(2+2*F(5, 6) == F(9, 2)-F(5, 6) == F(11, 3))
    check(4-F(2, 3) == 2+2*F(2, 3) == F(10, 3))
    check(2*F(1, 50) <= F(96, 100)*F(1, 20))
    check(F(1, 200) <= F(1, 4)*F(1, 50))
    check(F(1, 4)*(F(3, 5)-F(1, 4)-201*q-F(1, 100)) > F(7, 100))
    check(2 <= 3*(1-beta) and F(14, 100)*beta-2*beta*F(1, 20) >= gamma)
    check(theta*delta*half >= 2*beta and F(1, 40)*120 == 3)
    check(q-2*delta-2*eta*(12000+2*theta) >= q*half)
    check(F(1, 20)+F(11, 10)*F(1, 98) <= F(8, 100))
    check(1-4*F(8, 100) >= F(3, 5))
    check(F(3, 10)*eta*q-2*theta-40*(F(1, sp)-1) >= 4*beta)
    x = (2-gamma)*F(1, 3)
    check(F(16, 5) <= 2+2*x == 4-x-gamma == F(10, 3)-2*gamma*F(1, 3) <= rc)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def sub(mask):
    k = mask
    while k:
        yield k
        k = (k-1) & mask
    yield 0


def val(w, m):
    return sum((w[i] for i in bits(m)), Z)


def mst(vertices, cost):
    rem = set(vertices)
    first = min(rem)
    rem.remove(first)
    seen = [first]
    edges = []
    while rem:
        c, i, j = min((cost(i, j), i, j) for i in seen for j in rem)
        edges.append((i, j, c))
        rem.remove(j)
        seen.append(j)
    return edges


def midpoints(stops, gap):
    v = sorted({Z, gap} | {x % gap for x in stops})
    return [((x+y)*half, F(y-x, gap)) for x, y in zip(v, v[1:])]


def close(d):
    for row in d:
        for i, x in enumerate(row):
            row[i] = F(x)
    for k in range(len(d)):
        for row in d:
            for j in range(len(d)):
                row[j] = min(row[j], row[k]+d[k][j])
    return d


def packing(weights):
    if not weights:
        return []
    Q = {x: 2*w*F(1, x.bit_count()+1) for x, w in weights.items() if w > 0}
    if not Q:
        return []
    step = F(max(Q.values()), 10*len(Q))
    z = {x: w//step for x, w in Q.items() if w >= step}
    sol = set()
    moves = 0
    families = []
    for k in range(1, min(4, len(z))+1):
        for c in combinations(z, k):
            if all(not x & y for x, y in combinations(c, 2)):
                families.append(c)
    while True:
        for c in families:
            out = {y for y in sol if any(x & y for x in c)}
            if sum(z[x]**2 for x in c) > sum(z[x]**2 for x in out):
                sol.difference_update(out)
                sol.update(c)
                moves += 1
                check(moves <= 100*len(Q)**3)
                break
        else:
            break

    @lru_cache(None)
    def opt(mask):
        return max([Z]+[v+opt(mask ^ x) for x, v in Q.items() if mask & x == x])
    check(sum(weights[x] for x in sol) >= F(9, 10)*opt((1 << max(Q).bit_length())-1))
    stats['packing moves'] += moves
    return sorted(sol)


def pc_arcs(cost, penalties, root):
    """Directed walk comparison by subtraction, suppression and contraction."""
    V = set(penalties)
    if len(V) == 1:
        return []
    b = {i: min([penalties[i]]+[cost[j, i] for j in V-{i}]) for i in V-{root}}
    b[root] = Z
    c = {(i, j): w-b[j] for (i, j), w in cost.items()}
    w = {i: penalties[i]-b[i] for i in V}
    holes = [i for i in V-{root} if not w[i]]
    if holes:
        v = min(holes)
        del w[v]
        new = {}
        for i, j in permutations(w, 2):
            new[i, j] = min(c[i, j], c[i, v]+c[v, j])
        arcs = []
        for i, j in pc_arcs(new, w, root):
            arcs.extend([(i, j)] if new[i, j] == c[i, j] else [(i, v), (v, j)])
    else:
        pred = {i: min(j for j in V-{i} if not c[j, i]) for i in V-{root}}
        for i in sorted(pred):
            path = []
            while i != root and i not in path:
                path.append(i)
                i = pred[i]
            if i != root:
                cycle = set(path[path.index(i):])
                break
        else:
            return [(j, i) for i, j in pred.items()]
        stats['pc contractions'] += 1
        v = min(cycle)
        proj = {i: v if i in cycle else i for i in V}
        arcs = []
        best = {}
        for (i, j), length in c.items():
            pair = proj[i], proj[j]
            if pair[0] != pair[1]:
                best[pair] = min(best.get(pair, (length, i, j)), (length, i, j))
        new = {i: w[i] for i in V-cycle}
        new[v] = sum(w[i] for i in cycle)
        for pair in pc_arcs({x: y[0] for x, y in best.items()}, new, root):
            arcs.append(best[pair][1:])
        if any(j in cycle for i, j in arcs):
            arcs.extend((pred[i], i) for i in cycle)
    tree = []
    reached = {root}
    while True:
        nxt = next(((i, j) for i, j in arcs if i in reached and j not in reached), None)
        if not nxt:
            break
        tree.append(nxt)
        reached.add(nxt[1])
    check(all(i in reached and j in reached for i, j in arcs))
    return tree


class Instance:
    def __init__(self, mat, ends, dem, depots):
        self.c = mat
        self.n = n = len(ends)
        self.R = tuple(depots)
        self.md = len(depots) > 1
        self.A = (1 << n)-1
        self.d = list(map(F, dem))
        self.e = ends
        self.ori = [sorted({e, e[::-1]}) for e in ends]
        self.l = [mat[x][y] for x, y in ends]
        self.rad = [min(row[r] for r in self.R) for row in mat]
        self.h = [self.rad[x]+mat[x][y]+self.rad[y] for x, y in ends]
        self.D = sum(x*y for x, y in zip(self.d, self.h))
        self.small = sum(1 << i for i in range(n) if self.d[i] <= cut)
        self.big = self.A ^ self.small
        self.p = [h*min(one, F(8, 7)*(d+max(0, d-cut))) for h, d in zip(self.h, self.d)]
        check(all(0 <= p <= min(h, 2*d*h) for p, d, h in zip(self.p, self.d, self.h)))
        self.load = [val(self.d, mask) for mask in range(1 << n)]
        self.leg = lru_cache(None)(self._leg)
        self.route = [min((self.leg(r, r, mask), r) for r in self.R) for mask in range(1 << n)]
        self.C = [x[0][0] for x in self.route]
        self.orders = [x[0][1] for x in self.route]
        self.O, self.ref = self.solve()
        self.H = sum(self.high(x) for x in self.ref)
        check(self.D <= self.H <= self.O)
        for m in self.ref:
            self.confirm(m)

    def high(self, m):
        return max([Z]+[self.h[i] for i in bits(m)])

    def _leg(self, x, y, m):
        if not m:
            return self.c[x][y], ()
        choices = []
        for i in bits(m):
            for u, v in self.ori[i]:
                t, path = self.leg(v, y, m ^ (1 << i))
                choices.append((self.c[x][u]+self.l[i]+t, ((i, u, v),)+path))
        return min(choices)

    def confirm(self, m):
        (price, seq), r = self.route[m]
        x = r
        total = Z
        for i, u, v in seq:
            check((u, v) in self.ori[i])
            total += self.c[x][u]+self.c[u][v]
            x = v
        check(total+self.c[x][r] == price and sum(1 << i for i, u, v in seq) == m)

    def solve(self):
        @lru_cache(None)
        def solve(m):
            if not m:
                return Z, ()
            return min((self.C[x]+solve(m ^ x)[0], (x,)+solve(m ^ x)[1])
                       for x in sub(m) if x & (m & -m) and self.load[x] <= 1)
        return solve(self.A)

    def split_opt(self):
        if self.load[self.A] <= 1 and not self.md:
            return self.C[self.A]
        unit = lcm(*(x.denominator for x in self.d))
        @lru_cache(None)
        def opt(left):
            if not any(left):
                return Z
            i = next(i for i, x in enumerate(left) if x)
            return min(self.C[sum(1 << j for j, t in enumerate(take) if t)] +
                       opt(tuple(x-y for x, y in zip(left, take)))
                       for take in product(*(range(v+1) for v in left)) if take[i] and sum(take) <= unit)
        return opt(tuple(int(x*unit) for x in self.d))

    def cost(self, masks, union=None):
        left = self.A if union is None else union
        for m in masks:
            check((left & m) == m and self.load[m] <= 1, 'overload or duplicate', m)
            left ^= m
            self.confirm(m)
        check(left == 0)
        return sum((self.C[x] for x in masks), Z)

    def forest(self):
        def link(i, j):
            if i == -1:
                return min(self.rad[x] for x in self.e[j])
            return min(self.c[u][v] for u in self.e[i] for v in self.e[j])
        tree = mst(range(-1, self.n), link)
        par = {j: i for i, j, c in tree}
        credit = {j: c+self.l[j] for i, j, c in tree}
        check(sum(credit.values()) <= self.O)
        return par, credit, tree

    def treepartition(self):
        par, credit, tree = self.forest()
        bags = {i: [1 << i] for i in range(self.n)}
        sol = []
        for parent, i, c in tree[::-1]:
            group = 0
            for b in sorted(bags[i], key=lambda b: -self.load[b]):
                group |= b
                if self.load[group] >= half:
                    sol.append(group)
                    group = 0
            if group:
                if parent == -1:
                    sol.append(group)
                else:
                    bags[parent].append(group)
        price = self.cost(sol)
        check(price <= 2*sum(credit.values())+2*self.D)
        return price


    def bases(self, clones=False):
        # Each component has one marker endpoint. Contract its mandatory services
        # and solve an MST with exactly one spoke. Generate the Euler walk.
        r = (-1, 0)
        def dist(i, j):
            if i == r:
                return self.rad[self.e[j[0]][j[1]]]
            return self.c[self.e[i[0]][i[1]]][self.e[j[0]][j[1]]]

        @lru_cache(None)
        def side(v, b, m):
            tasks = [v]+list(bits(m))
            labels = {i: [(i, b)] if i == v else [(i, 0), (i, 1)] for i in tasks}
            def closest(i, j):
                return min((dist(x, y), x, y) for x in labels[i] for y in labels[j])
            es = [((i, 0), (i, 1), i) for i in bits(m)]
            for i, j, w in mst(tasks, lambda x, y: closest(x, y)[0]):
                length, x, y = closest(i, j)
                es.append((x, y, -1))
            cost, start = min((dist(r, x), x) for i in tasks for x in labels[i])
            edges = defaultdict(list)
            for x, y, i in es:
                edges[x].append((y, i))
                edges[y].append((x, i))
            def visit(x, p):
                walk, tail = [], None
                for y, i in edges[x]:
                    if y == p:
                        continue
                    inside, path = visit(y, x)
                    if path:
                        tail = [(x, y, i)]+inside
                    else:
                        walk += [(x, y, i)]+inside+[(y, x, i)]
                return walk+(tail or []), tail is not None or x == (v, b)
            trail, found = visit(start, r)
            check(found)
            seq = tuple((i, self.e[i][x[1]], self.e[i][y[1]]) for x, y, i in trail if i >= 0)
            return cost+sum(dist(x, y) for x, y, i in es), seq

        groups = {}
        for v in range(self.n):
            others = self.A ^ (1 << v)
            for x in sub(others):
                for y in sub(others if clones else others ^ x):
                    m = x | y | (1 << v)
                    cost1, seq1 = side(v, 0, x)
                    cost2, seq2 = side(v, 1, y)
                    w = 2*(cost1+cost2+self.l[v])-self.h[v]
                    seq = seq1+((v, *self.e[v]),)+tuple((i, b, z) for i, z, b in seq2[::-1])
                    if (v, m) not in groups or w < groups[v, m][0]:
                        groups[v, m] = w, v, seq
        @lru_cache(None)
        def choose(left, bonus):
            if not left:
                return Z, ()
            options = []
            for (v, m), (w, _, seq) in groups.items():
                if not (m & left & -left) or (not clones and m & left != m):
                    continue
                new = bonus & ~(1 << v)
                t, path = choose(left & ~m, new)
                options.append((w+t-(beta*self.h[v] if bonus != new else Z), ((v, seq),)+path))
            return min(options)
        def basis(bonus=0):
            w, result = choose(self.A, bonus)
            seen = set()
            used = set()
            paths = []
            height = Z
            for v, seq in result:
                charged = v not in used and bool(bonus & (1 << v))
                if charged:
                    height += self.h[v]
                used.add(v)
                route = []
                for i, x, y in seq:
                    if i not in seen:
                        route.append((i, x, y, i == v))
                        seen.add(i)
                    elif i == v:
                        route.append((-1, x, y, True))
                paths.append((v if charged else -1, route))
            check(len(seen) == self.n)
            length = sum(self.length(seq) for _, seq in paths)
            check(height <= length and length-beta*height <= w, 'basis extraction')
            if not bonus:
                check(w <= 2*self.O-self.H)
            return length, height, paths
        return basis

    def length(self, order):
        if not order:
            return Z
        return (self.rad[order[0][1]]+self.rad[order[-1][2]]+
                sum(self.c[u][v] for i, u, v, *extra in order)+
                sum(self.c[x[2]][y[1]] for x, y in zip(order, order[1:])))

    def partition(self, seq, m, reserve=0):
        # Single walk. The finite adapter optimizes each resulting route exactly.
        D = self.d
        large = sum(1 << i for i in bits(m) if D[i] > half and not reserve)
        selected = [(i, u, v) for i, u, v, *rest in seq if i >= 0 and (m ^ large) >> i & 1]
        fixed = [1 << i for i in bits(large)]
        gap = F(1, 4) if reserve else F(7, 8)
        ends = [Z]
        for i, x, y in selected:
            ends.append(ends[-1]+(D[i] if not reserve or self.small >> i & 1 else Z))
        stops = ends+[x-cut for x in ends]
        avg = Z
        best = None
        for shift, prob in midpoints(stops, gap):
            groups = fixed[:]
            acc = 0
            h = shift
            for k, (i, u, v) in enumerate(selected):
                if h < ends[k+1]:
                    if not reserve and h < ends[k+1]-cut and acc:
                        groups.append(acc)
                        acc = 0
                    groups.append(acc | (1 << i))
                    h += gap
                    acc = 0
                else:
                    acc |= 1 << i
            if acc:
                groups.append(acc)
            value = self.cost(groups, m)
            avg += prob*value
            if best is None or value < best[0]:
                best = value, groups
        cap = (4*sum(D[i]*self.h[i] for i in bits(m & self.small)) if reserve else val(self.p, m))
        check(avg <= (1+self.md)*self.length(seq)+cap, 'grid')
        return best[1]

    def finish(self, partial, walk):
        left = self.A ^ sum(partial)
        for marker, seq in walk:
            used = sum(1 << i for i, *rest in seq if i >= 0) & left
            partial += self.partition(seq, used)
            left ^= used
        return self.cost(partial)

    def routeinfo(self, m):
        L, H = self.C[m], self.high(m)
        ns = sorted(bits(self.big & m), key=lambda i: -self.d[i])
        j = min(4, len(ns))
        S = sum(1 << i for i in ns[:j])
        P = val(self.p, S)
        score = val(self.p, m)-(coeff(j)*max(0, P-self.C[S]) if j >= 2 else Z)
        slack = H+half*L-score
        kind = 'N'
        if j == 2:
            u = H+P*half-val(self.p, m)
            check(u >= sum(F(8, 7)*self.d[i]*(H-self.h[i]) for i in bits(m & self.small)))
            check(slack >= u+F(1, 10)*max(abs(P-L), L-self.C[S]))
            if L and slack <= a*L:
                kind = 'E' if H <= F(51, 100)*L else 'M'
                if kind == 'E':
                    check(all(F(47, 100) < self.d[i] < F(53, 100) for i in ns))
        if j != 1:
            check(slack >= (a*L if kind == 'N' else Z))
        special = j == 1 and L and slack <= q*L
        if special:
            check(F(43, 100) < self.d[ns[0]] < F(57, 100))
            stats['special routes'] += 1
        stats['route '+kind] += 1
        return kind, special, slack

    def candidates(self, S, small, cutoff):
        # Exact finite leg oracle with the specified mandatory skeleton.
        allowed = sum(1 << i for i in bits(small) if self.h[i] >= cutoff)
        for B in sub(allowed):
            if self.load[S | B] > 1:
                continue
            best = None
            for order in permutations(bits(S)):
                for orient in product(*(self.ori[i] for i in order)):
                    for r in self.R:
                        legs = list(zip([r]+[x[1] for x in orient], [x[0] for x in orient]+[r]))
                        direct = val(self.l, S)+sum(self.c[x][y] for x, y in legs)
                        for x, y in legs:
                            c, seq = self.leg(x, y, B)
                            length = direct+c-self.c[x][y]
                            check(c >= self.c[x][y] and self.C[S | B] <= length)
                            if best is None or length < best:
                                best = length
            stats['leg tests'] += 1
            yield B, best

    def baseline(self, walk, info, N):
        stores = {}
        updates = 0
        while True:
            busy = sum(B for B, score, saving in stores.values())
            for i in bits(self.big):
                if self.d[i] <= F(43, 100) or not self.h[i]:
                    continue
                B, old, s = stores.get(i, (0, Z, Z))
                available = self.small ^ busy ^ B
                score, group = max((self.p[i]+F(3, 5)*val(self.p, b)-cost, b)
                                   for b, cost in self.candidates(1 << i, available, F(6, 7)*self.h[i]))
                if score > old+F(1, 1000)*self.h[i]:
                    saving = score+F(2, 5)*val(self.p, group)
                    check(0 <= score <= saving <= self.p[i])
                    stores[i] = group, score, saving
                    updates += 1
                    check(updates < self.n*1000)
                    break
            else:
                break
        for m, (kind, special, slack) in info.items():
            if special:
                i = next(bits(m & self.big))
                B, score, s = stores.get(i, (0, Z, Z))
                check(score >= -2*slack-F(3, 10)*val(self.p, (busy ^ B) & m)+self.C[m]*F(1, 1000))
        pp = self.p[:]
        for i, (B, score, s) in stores.items():
            pp[i] -= s
        weights = {S: val(pp, S)-self.C[S] for S in sub(self.big)
                   if 2 <= S.bit_count() <= 4 and self.load[S] <= 1}
        chosen = packing(weights)
        lost = sum(chosen)
        partial = chosen+[B | (1 << i) for i, (B, _, _) in stores.items() if not lost >> i & 1]
        prepaid = sum(self.C[S] for S in partial)+val(self.p, self.A ^ sum(partial))
        check(prepaid <= sum(self.C[S] for S in chosen)+val(pp, self.A ^ lost))
        check(prepaid <= self.H+half*self.O-a*N)
        return self.finish(partial, walk)

    def pair_greedy(self, walk, info):
        left = self.A
        partial = []
        while True:
            best = Z, 0
            for S in sub(left & self.big):
                if S.bit_count() != 2 or self.load[S] > 1:
                    continue
                for t in set(self.h):
                    for b, cost in self.candidates(S, left & self.small, half*t):
                        best = max(best, (val(self.p, S)+half*val(self.p, b)-cost, S | b))
            score, group = best
            for m, (kind, special, slack) in info.items():
                if kind == 'M' and not (m & self.big & ~left) and val(self.p, m & ~left) < F(1, 1000)*self.C[m]:
                    check(score >= F(1, 100000)*self.C[m])
            if score <= 0:
                break
            partial.append(group)
            left ^= group
        return self.finish(partial, walk)


    def reserved(self, E):
        par, credit, tree = self.forest()
        elig = sum(1 << i for i in bits(self.big) if F(2, 5) <= self.d[i] <= F(3, 5))
        other = self.A ^ elig
        w = [2*credit[i] for i in range(self.n)]
        W = val(w, other)
        K = (F(51, 100)+20*a)*E+2*(self.O-E)
        r = self.R[0]
        pts = {r} | {u for edge in self.e for u in edge}
        n = len(self.c)
        travel = {(x, y): 2*self.c[x][y] for x, y in permutations(pts, 2)}
        slots = [(i, u) for i in bits(elig) for u in self.e[i]]+[(-1, r)]*self.n

        @lru_cache(None)
        def option(x, free, prizes):
            best = Z, 0, Z
            for y in [r] if free else sorted(pts):
                weights = {z: Z for z in pts}
                weights.update({n+i: prizes[i] for i in bits(other)})
                if y != x:
                    weights[y] = 2*self.c[x][y]+sum(prizes)+1
                inf = sum(weights.values())+sum(travel.values())+2*sum(self.l)+1
                graph = {(i, j): travel.get((i, j), inf) for i, j in permutations(weights, 2)}
                for i in bits(other):
                    for z in self.e[i]:
                        graph[z, n+i] = 2*self.l[i]
                        graph[n+i, z] = Z
                tree = pc_arcs(graph, weights, x)
                reached = {x} | {j for i, j in tree}
                check(y in reached)
                mask = sum(1 << i for i in bits(other) if n+i in reached)
                charged = sum(graph[i, j] for i, j in tree)
                actual = self.leg(x, y, mask)[0]
                check(actual <= charged-self.c[x][y])
                gain = val(prizes, mask)
                for S in sub(other):
                    check(charged-gain <= 2*self.leg(x, y, S)[0]-val(prizes, S), 'pc oracle')
                extra = actual+self.rad[y]-self.rad[x]
                check(extra >= 0)
                best = max(best, (gain-extra, mask, extra))
                stats['pc calls'] += 1
            return best[1:]

        options = [[] for _ in slots]
        freq = [[0]*self.n for _ in slots]
        def miss(i, omit=-1):
            t = one
            for j, row in enumerate(freq):
                if j != omit:
                    t *= F(10-row[i], 10)
            return t
        def value():
            return W-sum(w[i]*miss(i) for i in bits(other))
        costs = Z
        for t in range(10):
            b = F(10, 11)**(10-t)
            start = value()
            inc = Z
            for j, (i, x) in enumerate(slots):
                prizes = tuple(b*w[h]*miss(h, j) if (other >> h) & 1 else Z for h in range(self.n))
                m, c = option(x, i < 0, prizes)
                options[j].append((m, c))
                for h in bits(m):
                    freq[j][h] += 1
                inc += F(c, 10)
            costs += inc
            check(b*(value()-start)-inc >= F(1, 10)*(b*(W-value())-K))
        guarantee = (1-F(10, 11)**10)*W-K
        check(value()-costs >= guarantee)
        chosen = []
        for j, opts in enumerate(options):
            _, m, c = max((sum(w[i]*miss(i, j) for i in bits(m))-c, m, c) for m, c in opts)
            freq[j] = [10*((m >> i) & 1) for i in range(self.n)]
            chosen.append((m, c))
        check(value()-sum(c for m, c in chosen) >= guarantee)
        groups = {i: 1 << i for i in bits(elig)}
        groups[-1] = 0
        owner = {i: i for i in groups}
        for j, (m, c) in enumerate(chosen):
            v = slots[j][0]
            key = v if v >= 0 else -2-j
            groups.setdefault(key, 0)
            for i in bits(m):
                if i not in owner:
                    groups[key] |= 1 << i
                    owner[i] = key
        for p, i, cost in tree:
            if i not in owner:
                owner[i] = owner[p]
                groups[owner[p]] |= 1 << i
        check(sum(self.C[m] for m in groups.values()) <= val(self.h, elig)+K+F(10, 11)**10*W)
        sol = [1 << i for i in bits(self.big & other)]
        for m in groups.values():
            sol += self.partition(self.orders[m], m & (elig | self.small), True)
        result = self.cost(sol)
        check(result <= F(12, 5)*E+15*(self.O-E))
        return result

    def unsplit(self):
        walkcost, _, walk = self.bases()()
        info = {m: self.routeinfo(m) for m in self.ref}
        E, M, N = (sum(self.C[m] for m, w in info.items() if w[0] == k) for k in 'EMN')
        first = self.baseline(walk, info, N)
        if self.md:
            check(first <= F(9, 2)*self.O-self.H)
            check(min(first, self.treepartition()) <= F(11, 3)*self.O)
            stats['multi whole'] += 1
        else:
            check(first <= five*self.O-a*N)
            second = self.pair_greedy(walk, info)
            check(second <= five*self.O+2*N+5*a*(E+M)-F(M, 200000))
            third = self.reserved(E)
            check(min(first, second, third) <= rb*self.O)
            stats['single whole'] += 1

    def clusters(self):
        left = {i for i in range(self.n) if self.h[i] and self.d[i] < q}
        groups = [[i] for i in range(self.n) if self.h[i] and self.d[i] >= q]
        while left:
            for i in sorted(left):
                g = [i]
                for j in sorted(left-{i}):
                    if self.c[self.e[i][0]][self.e[j][0]] <= F(self.h[i], 50):
                        g.append(j)
                        if sum(self.d[x] for x in g) >= q:
                            break
                if sum(self.d[x] for x in g) >= q:
                    groups.append(g)
                    left.difference_update(g)
                    break
            else:
                break
        return {i: tuple(g) for g in groups for i in g}

    def splitcost(self, segments, unit):
        served = [Z]*self.n
        masks = []
        for seg in segments:
            check(sum(x for i, x in seg) <= one)
            m = 0
            for i, t in seg:
                check(t > 0)
                m |= 1 << i
                served[i] += t
            masks.append(m)
            self.confirm(m)
        check(served == self.d)
        tot = sum(self.C[m] for m in masks)
        if unit:
            capacity = min(self.n, int(F(1, self.d[0])))
            use = [0]*len(masks)
            def match(i):
                if i == self.n:
                    return True
                for j, m in enumerate(masks):
                    if (m >> i) & 1 and use[j].bit_count() < capacity:
                        use[j] |= 1 << i
                        if match(i+1):
                            return True
                        use[j] ^= 1 << i
                return False
            check(match(0) and self.cost(use) <= tot)
            return self.cost(use)
        return tot

    def partitions(self, paths, cluster, unit):
        T = sum(self.length(seq) for v, seq in paths)
        rich = poor = Z
        allparts = []
        outside = []
        centers = {}
        for v, seq in paths:
            data = [(i, x) for i, x, y, mk in seq]
            allparts.append(data)
            if v >= 0:
                k = next(k for k, s in enumerate(seq) if s[-1])
                lo = max([-1]+[j for j in range(k) if 2*self.rad[data[j][1]] < theta*self.h[v]])
                hi = min([len(data)]+[j for j in range(k+1, len(data)) if 2*self.rad[data[j][1]] < theta*self.h[v]])
                middle = [(i, self.d[i]) for i, x in data[lo+1:hi] if i >= 0 and self.h[i]]
                if (sum(t for i, t in middle) < delta and
                        sum(t*self.h[i] for i, t in middle) < delta*self.h[v]):
                    centers[v] = middle
                    poor += self.h[v]
                    outside += [data[:lo+1], data[hi:]]
                    continue
                rich += self.h[v]
            outside.append(data)
        zero = [[(i, self.d[i])] for i in range(self.n) if not self.h[i]]
        results = []
        for method, (pieces, gap) in enumerate([(allparts, one), (outside, sp)]):
            stops = [Z]
            coords = []
            blocks = []
            for j, part in enumerate(pieces):
                pos = travel = Z
                last = None
                run = []
                start = None
                seq = []
                for i, x in part:
                    if last is not None:
                        travel += self.c[last][x]
                    last = x
                    if i < 0 or not self.h[i]:
                        continue
                    if not run or travel-start > F(self.h[run[0][0]], 100):
                        run = []
                        start = travel
                        runsum = Z
                    seq.append((i, pos, pos+self.d[i]))
                    if not run:
                        run.append((i, pos))
                    left = self.d[i]
                    while left:
                        if not runsum:
                            blocks.append([j, pos, pos, set()])
                        v = min(1-runsum, left)
                        pos += v
                        blocks[-1][2] = pos
                        blocks[-1][3].add(i)
                        runsum = (runsum+v) % 1
                        left -= v
                        stops.append(pos)
                coords.append(seq)
            pairs = []
            if method:
                good = [(j, x, y, g) for j, x, y, g in blocks if y-x >= eta]
                def best(vs, taken):
                    if not vs:
                        return Z, []
                    v = vs[0]
                    take = best(vs[1:], taken)
                    for t, (j, x, y, g) in enumerate(good):
                        if t not in taken and g.intersection(cluster[v]):
                            z, ls = best(vs[1:], taken | {t})
                            take = max(take, (z+self.h[v], ls+[(v, j, x, y)]))
                    return take
                score, pairs = best(sorted(centers), set())
                check(score >= (q-2*delta)*poor-2*eta*(100*T+2*theta*poor))
            avg = Z
            choices = []
            for off, prob in midpoints(stops, gap):
                sol = zero[:]
                used = set()
                for j, seq in enumerate(coords):
                    mark = off
                    group = []
                    for i, x, y in seq:
                        while mark < y:
                            group.append((i, mark-x))
                            sol.append(group)
                            group = []
                            for v, b, l, u in pairs:
                                if j == b and l < mark < u and v not in used:
                                    check(self.c[self.e[v][0]][self.e[i][0]] <= F(8, 100)*self.h[v])
                                    used.add(v)
                                    group.extend(centers[v])
                                    stats['marker joins'] += 1
                            x = mark
                            mark += gap
                        if y > x:
                            group.append((i, y-x))
                    if group:
                        sol.append(group)
                if method:
                    sol += [b for v, b in centers.items() if v not in used]
                charge = self.splitcost(sol, unit)
                choices.append(charge)
                avg += prob*charge
            if method:
                check(avg <= 2*T+F(self.D, sp)+2*theta*poor-F(3, 5)*eta*score)
            else:
                check(avg <= 2*T+self.D-theta*delta*rich)
            results.append(min(choices))
        return min(results)

    def split(self, unit=False):
        opt = self.O if unit else self.split_opt()
        check(self.D <= opt <= self.O)
        T, _, paths = self.bases()()
        check(T <= 2*opt-self.D)
        if not self.md:
            routes = []
            for marker, seq in paths:
                stops = [Z]
                for i, *_ in seq:
                    stops.append(stops[-1]+self.d[i])
                best = None
                for off, prob in midpoints(stops, one):
                    t = off
                    sol = []
                    cur = []
                    for j, (i, *_) in enumerate(seq):
                        x, y = stops[j:j+2]
                        if x < t < y:
                            cur.append((i, t-x))
                            sol.append(cur)
                            cur = []
                            x = t
                            t += 1
                        cur.append((i, y-x))
                    sol.append(cur)
                    price = sum(self.C[sum(1 << i for i, u in seg)] for seg in sol)
                    if best is None or price < best[0]:
                        best = price, sol
                routes += best[1]
            check(self.splitcost(routes, unit) <= 2*opt)
            stats['single unit' if unit else 'single split'] += 1
            return
        tree = self.treepartition()
        check(tree <= 2*opt+2*self.D)
        cluster = self.clusters()
        basis = self.bases(True)
        groups = sorted(set(cluster.values()))
        best = tree
        modified = []
        cache = {}
        for sample in product(*[(-1,)+g for g in groups]):
            bonus = sum(1 << x for x in sample if x >= 0)
            T, height, paths = basis(bonus)
            modified.append(T-beta*height)
            key = tuple((v, tuple(seq)) for v, seq in paths)
            if key not in cache:
                cache[key] = self.partitions(paths, cluster, unit)
            best = min(best, cache[key])
        if self.D >= F(3, 5)*opt:
            check(min(modified) <= 2*opt-self.D-7*beta*F(opt, 100))
            check(best <= 4*opt-self.D-gamma*opt)
        check(best <= rc*opt)
        stats['multi unit' if unit else 'multi split'] += 1


def examples(count):
    rng = Random(77465)
    for rep in range(count):
        family = rep % 8
        md = (rep//8) % 3 == 1
        carp = (rep//8) % 3 == 2
        n = 3+rep % 3
        R = (0, 1) if md else (0,)
        offset = len(R)
        size = offset+n*(1+carp)
        mat = [[0 if x == y else 10000 for x in range(size)] for y in range(size)]
        for i in range(1, size):
            if family in [0, 1]:
                j = 0 if i == 1 else 1
                dist = 100 if j == 0 else (0 if not family else rng.randrange(3))
                if md and i == 1:
                    dist = 5
            elif family == 2:
                j, dist = 0, rng.randrange(1, 21)
            elif family == 3:
                j, dist = rng.randrange(i), rng.randrange(12)
            elif family == 4:
                j, dist = i-1, 1
            else:
                j, dist = i-1, rng.randrange(1, 21)
                for k in range(i-1):
                    mat[i][k] = mat[k][i] = rng.randrange(1, 30)
            mat[j][i] = mat[i][j] = dist
        if family == 4:
            mat[size-1][0] = mat[0][size-1] = 1
        ends = [(i+offset, i+offset+(n if carp else 0)) for i in range(n)]
        dem = [rng.choice([cut, F(1, 4), F(1, 3), half, F(5001, 10000), F(1), tiny]) for i in range(n)]
        if family in [0, 1]:
            dem = [half]+[cut]*(n-1)
        if family == 2:
            dem = [half, half]+[tiny]*(n-2)
        if family == 4:
            dem = [F(1, 10**20)]*n
        if family == 6:
            dem = [F(1, 3)]*n
        I = Instance(close(mat), ends, dem, R)
        I.unsplit()
        stats['family '+str(family)] += 1
        if carp:
            stats['arc inputs'] += 1
        if not carp:
            equal = [F(1, [1, 2, 3, 10**20][rep % 4])]*n
            J = Instance(mat, ends, equal, R)
            J.split(True)
            demands = [F(rng.randrange(1, 4), 3) for i in range(n)]
            J = Instance(mat, ends, demands, R)
            J.split()
        if rep % 12 == 0:
            import gc
            gc.collect()
    for arc in [0, 1]:
        for d in [[half]+[cut]*4, [F(9, 32)]*2+[cut]*3+[F(1, 16)], [one], [half, half]]:
            n = len(d)
            for radius in [0, 10]:
                mat = [[F(radius if (not i) != (not j) else 0) for i in range(2*n+1)] for j in range(2*n+1)]
                I = Instance(mat, [(i+1, 1+i+arc*n) for i in range(n)], d, (0,))
                I.unsplit()
    J = Instance(close([[0, 10, 5, 5], [10, 0, 5, 5], [5, 5, 0, 0], [5, 5, 0, 0]]),
                 [(2, 2), (3, 3)], [half, half], (0, 1))
    J.partitions([(0, [(-1, 2, 2, True)]), (-1, [(0, 2, 2, False), (1, 3, 3, False)])], J.clusters(), True)



def aff(x, y, f=one):
    return x[0]+y[0]*f, x[1]+y[1]*f


def grow(mat, weights, pins, lam, sign):
    # Pairs store value at lam and directional derivative.
    n = len(mat)
    parts = {1 << i: (lam*weights[i], sign*weights[i]) for i in range(n)}
    zero = (Z, Z)
    slack = {(i, j): (mat[i][j], Z) for i, j in combinations(range(n), 2)}
    tree = set()
    exhausted = set()
    log = []
    end = []
    def require_nonnegative(x):
        check(x >= zero)
        if x[1] < 0:
            end.append(lam+F(x[0], -x[1]))
    while len(parts) > 1:
        who = {v: m for m in parts for v in bits(m)}
        rate = {m: (one if m & pins or parts[m] > zero else F(1, 10*n)) for m in parts}
        edges = {p: rate[who[p[0]]]+rate[who[p[1]]] for p in slack if who[p[0]] != who[p[1]]}
        times = {p: (F(slack[p][0], v), F(slack[p][1], v)) for p, v in edges.items()}
        events = [(t, p) for p, t in times.items()]
        events += [(parts[m], (n, m)) for m in parts if not m & pins and rate[m] == 1]
        dt, (i, j) = min(events)
        for t, _ in events:
            require_nonnegative(aff(t, dt, -1))
        require_nonnegative(dt)
        if dt > zero:
            exhausted.update(m for m in parts if rate[m] < 1)
        if dt[0]:
            log.append((dt[0], rate))
        for p, v in edges.items():
            slack[p] = aff(slack[p], dt, -v)
        for m in list(parts):
            if not m & pins and rate[m] == 1:
                parts[m] = aff(parts[m], dt, -1)
                require_nonnegative(parts[m])
        if i < n:
            tree.add((i, j))
            x, y = who[i], who[j]
            parts[x | y] = aff(parts.pop(x), parts.pop(y))
    return tree, exhausted, log, min(end) if end else None


def inside(tree, mask):
    return {(i, j) for i, j in tree if (mask >> i) & (mask >> j) & 1}


def prune(tree, family, keep):
    mask = keep
    for i, j in tree:
        mask |= (1 << i) | (1 << j)
    while True:
        t = inside(tree, mask)
        for m in sorted(family):
            if m & keep:
                continue
            if sum(((m >> i) ^ (m >> j)) & 1 for i, j in t) == 1:
                mask &= ~m
                break
        else:
            check(len(t) == mask.bit_count()-1)
            return mask


def pieces(mat, tree, J, U, w, k, pins):
    target = k-val(w, J)
    limit = target*F(1, 20)
    packs = []
    adj = defaultdict(list)
    for i, j in inside(tree, U)-inside(tree, J):
        adj[i].append(j)
        adj[j].append(i)
    def visit(i, parent):
        pending = []
        if not (J >> i & 1) and w[i]:
            if w[i] > limit:
                packs.append((Z, 1 << i, {i}))
            else:
                pending.append((Z, 1 << i, {i}))
        for j in adj[i]:
            if j != parent:
                cost, m, nodes = visit(j, i)
                if m:
                    pending.append((cost+mat[i][j], m, nodes | {i}))
        c, mask, nodes = Z, 0, {i}
        for z, m, S in pending:
            c += z
            mask |= m
            nodes |= S
            if val(w, mask) >= limit:
                packs.append((c, mask, nodes))
                c, mask, nodes = Z, 0, {i}
        return c, mask, nodes
    # Residues meeting J already connect there.
    c, mask, nodes = Z, 0, set(bits(J))
    for i in bits(J):
        v, m, visited = visit(i, -1)
        c += v
        mask |= m
        if val(w, mask) >= limit:
            packs.append((c, mask, nodes))
            c, mask = Z, 0
    if mask:
        packs.append((c, mask, nodes))
    check(val(w, U ^ J) == sum(val(w, m) for _, m, _ in packs))
    extra = Z
    result = J
    count = 0
    for c, m, nodes in sorted(packs, key=lambda x: F(x[0], val(w, x[1]))):
        if val(w, result) >= k or (c and val(w, result | m) > k):
            break
        result |= m
        extra += c
        if not nodes.intersection(bits(J)):
            extra += min(mat[i][j] for i in nodes for j in bits(pins))
        count += 1
    check(count <= 22 and val(w, result) >= F(9, 10)*k)
    return extra


def test_quota(mat, w, pins, k):
    n = len(w)
    b = max(max(row) for row in mat)
    original = (1 << n)-1
    def cost(t):
        return sum((mat[i][j] for i, j in t), Z)
    @lru_cache(None)
    def walk(i, m):
        if not m:
            return Z
        return min(mat[i][j]+walk(j, m ^ (1 << j)) for j in bits(m))
    start = min(bits(pins))
    P = min(walk(start, m ^ (1 << start)) for m in sub(original)
            if (m & pins) == pins and val(w, m) >= k)
    lam = Z
    for iteration in range(500):
        t, ex, log, end = grow(mat, w, pins, lam, 1)
        current = prune(t, ex, pins)
        if val(w, current) >= k:
            break
        check(end is not None and end > lam)
        lam = end
    else:
        raise RuntimeError('quota traces')
    stats['quota transitions'] += 1
    common = set()
    dead = set()
    Y = Z
    for dt, rates in log:
        Y += dt*sum(x == one for x in rates.values())
        common.update(rates)
        dead.update(S for S, v in rates.items() if v != one)
    check(2*Y <= P+2*b+2*lam*(sum(w)-k))
    check(sum(dt for dt, rates in log) <= b)
    if not lam:
        check(cost(inside(t, current)) <= P+3*b)
        return
    tree, oldex, oldlog, _ = grow(mat, w, pins, lam, -1)
    J = prune(tree, oldex, pins)
    check(val(w, J) < k)
    for S in common:
        check(len(inside(tree, S)) == S.bit_count()-1)
    for i, j in tree | t:
        check(mat[i][j] == sum(dt*v for dt, rates in log for S, v in rates.items()
                               if ((S >> i) ^ (S >> j)) & 1))

    def try_step(J, extra):
        U = prune(tree, dead, J | extra)
        c = cost(inside(tree, J))
        check(c <= P+3*b+2*lam*(val(w, J)-k))
        check(cost(inside(tree, U))-c <= 2*lam*val(w, U ^ J)+3*b)
        if val(w, U) >= k:
            check(c+pieces(mat, tree, J, U, w, k, pins) <= P+28*b)
            stats['quota interpolations'] += 1
            return True
        return False

    if try_step(J, 0):
        return
    while t-tree:
        J = prune(tree, dead, pins)
        edge = min(t-tree)
        mask = sum(1 << x for x in edge)
        if try_step(J, mask):
            return
        for e in sorted(tree-t):
            new = (tree-{e}) | {edge}
            if not all(len(inside(new, S)) == S.bit_count()-1 for S in common):
                continue
            reach = 1
            for _ in range(n):
                for i, j in new:
                    z = (1 << i) | (1 << j)
                    if z & reach:
                        reach |= z
            if reach == original:
                tree = new
                break
        else:
            raise RuntimeError('laminar swap')
    raise RuntimeError('lost high tree')


def tools_tests():
    rng = Random(11281)
    for b in range(1, 4):
        B = 1 << b
        for z in range(1, B):
            hist = Counter()
            for word in range(1 << (2*b-1)):
                v = sum((sum((word >> (b-1+i-j)) & 1 for j in bits(z)) % 2) << i for i in range(b))
                hist[v] += 1
            check(len(hist) == B and len(set(hist.values())) == 1)
    for n in range(3, 8):
        for trial in range(22):
            points = [rng.randrange(10) for _ in range(n)]
            mat = close([[abs(i-j) for j in points] for i in points])
            pins = 1 if trial % 2 else 3
            w = [F(0 if pins >> i & 1 else rng.randrange(1, 6)) for i in range(n)]
            test_quota(mat, w, pins, F(rng.randrange(1, int(sum(w))+1)))
    # Round partial service edges against the exact knapsack optimum.
    for _ in range(100):
        lengths = [F(rng.randrange(1, 10)) for i in range(6)]
        d = [F(rng.randrange(1, 100))*tiny*F(1, 100) for i in range(6)]
        nlab = 10**6
        labels = [rng.randrange(nlab) for i in d]
        frac = [F(x, nlab+1) for x in labels]
        budget = sum(c*z for c, z in zip(lengths, frac))
        remaining = budget
        gain = Z
        for i in sorted(range(6), key=lambda i: F(lengths[i], d[i])):
            if remaining < lengths[i]:
                break
            gain += d[i]
            remaining -= lengths[i]
        opt = max(val(d, mask) for mask in sub(63) if val(lengths, mask) <= budget)
        check(gain <= opt <= gain+tiny)
        check(gain+2*tiny >= sum(F(x, nlab)*p for p, x in zip(d, labels)))
    for n in range(5, 9):
        for trial in range(4):
            weights = {x: F(rng.randrange(1, 1000), rng.randrange(1, 10))
                       for x in rng.sample([j for j in range(1 << n) if 2 <= j.bit_count() <= 4], 13)}
            packing(weights)


def edge_cases():
    # Near-antipodal nonsmall pair with tiny service on the connecting geodesic.
    for arc in (0, 1):
        for t in range(1, 11):
            eps = F(t, 10**15)
            xy = [0, -10, 10, 2, 4, 6, 8]
            mat = [[F(abs(x-y)) for y in xy] for x in xy]
            for j in range(1, len(xy)):
                mat[0][j] = mat[j][0] = mat[0][j]+eps
            inst = Instance(mat, [(1, 1), (2, 2), (3, 3+arc), (5, 5+arc)],
                            [half-eps, half-eps, eps, eps], (0,))
            inst.unsplit()
    # More independent, small mixed families with no degree or positivity assumption.
    rng = Random(7833)
    for h in range(120):
        n = 3
        mat = [[Z]*8 for _ in range(8)]
        for i in range(8):
            for j in range(i):
                mat[i][j] = mat[j][i] = F(rng.randrange(0, 100), rng.randrange(1, 10))
        close(mat)
        I = Instance(mat, [(2, 3), (4, 5), (6, 7)],
                     [rng.choice([cut, half, F(1, 3), one, tiny]) for i in range(n)], (0,))
        I.unsplit()
        stats['arc inputs'] += 1
        J = Instance(mat, [(i, i) for i in range(2, 5)],
                     [rng.choice([F(1, 4), half, F(3, 4), one]) for i in range(n)], (0, 1))
        J.unsplit()
        J.split()
        J = Instance(mat, [(i, i) for i in range(2, 5)], [F(1, h+1)]*3, (0, 1))
        J.split(True)
    for k in (1, 2, 5, 10**30):
        mat = [[F(int(i != j)) for i in range(5)] for j in range(5)]
        I = Instance(mat, [(1, 2), (2, 3), (3, 4), (4, 0)], [F(1, k)]*4, (0,))
        T, _, paths = I.bases()()
        # Boundary cuts for whole unit edges via a uniform integer offset.
        scores = []
        for off in range(1, min(k, I.n)+1):
            sol = []
            for v, seq in paths:
                load, m = off, 0
                for i, x, y, mark in seq:
                    m |= 1 << i
                    load -= 1
                    if not load:
                        sol.append(m)
                        m, load = 0, k
                if m:
                    sol.append(m)
            scores.append(I.cost(sol))
        check(min(scores) <= T+I.D <= 2*I.O)
    check(stats['route E'] and stats['route M'] and stats['special routes'] and stats['marker joins'])


if __name__ == '__main__':
    constants()
    tools_tests()
    examples(240)
    edge_cases()
    print('Exact rational certificates passed')
    for key in sorted(stats):
        print(key, stats[key])
    print('All checks passed')

