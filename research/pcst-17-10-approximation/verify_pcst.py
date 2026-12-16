"""Finite certificate and small-instance tests for PCST_RESULTS.md."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as F
from itertools import combinations

checks = 0


def require(ok, message="certificate failure"):
    global checks
    checks += 1
    if not ok:
        raise ArithmeticError(message)


A = F(1699, 1000)
P = F(1387, 1000)
P0 = F(13863, 10000)
SIGMA = 1 + F(2, 10000)
EPS = F(1, 5000)
FINAL = F(17, 10)
N = 512
G = tuple(F(x, 100000) for x in
          (4438, 4047, 3717, 3430, 3176, 2947, 2738, 2544, 8188))
H = tuple(F(x, 100000) for x in
          (1216, 1366, 1509, 1646, 1778, 1906, 2030, 2152, 7272))
g, h = sum(G), sum(H)
s = 1 - g - h
t = 1 - s/A
M = tuple(2*x + 2*P*y for x, y in zip(G, H))
Q = tuple(m/(m+2*x) for m, x in zip(M, G))
rows = tuple(zip(G, H, M, Q))
LGRID = tuple(t + j*s/(N*A) for j in range(N))
B = sum(P*s/(N*z) for z in LGRID)
R = 2*g/B


def constants():
    require(resource.getrlimit(resource.RLIMIT_AS) == (235_000_000,)*2)
    # ln 4 via twice the atanh series for ln 2.
    x = F(1, 3)
    terms = 9
    lo = 4*sum(x**(2*i+1)/(2*i+1) for i in range(terms))
    hi = lo + 4*x**(2*terms+1)/((2*terms+1)*(1-x*x))
    require(F(138629, 100000) < lo < hi < P0)
    require(0 < EPS < 1 and P0*SIGMA <= P*(1-EPS))
    require(A + F(1, 1000) == FINAL < F(8997, 5000))
    # Ahmadi et al., Section 3.2, with a rational Steiner factor.
    a, b = F(8997, 5000), F(313, 250)
    u, v, w = F(385, 1000), F(187, 1000), F(428, 1000)
    require(u+v+w == 1 and min(u, v, w) > 0)
    ca = (2-a)*u+(P0-a)*v
    cc = (2-a*b)*u+(2*P0-a*b)*v
    for value in (ca, ca+b*v+(b-a)*w, (2-2*a)*u+(2*P0+b-2*a)*v+b*w,
                  cc, cc+b*v+(b-a*b)*w):
        require(value < 0, "published mixture")
    require(min(ca, ca+b*v+(b-a)*w, (2-2*a)*u+(2*P0+b-2*a)*v+b*w,
                cc) > -F(1, 5000))
    # Bracket the idealized single threshold ratio. exp(-x) alternates.
    def exp_sum(y, n):
        total = term = F(1)
        for i in range(1, n+1):
            term *= -y/i
            total += term
        return total
    require(0 < 1/hi < 1/lo < 1)
    require(F(1945, 1000) < 1/(1-exp_sum(1/lo, 13)))
    require(1/(1-exp_sum(1/hi, 14)) < F(1946, 1000))
    require(len(G) == len(H) == len(rows) == 9)
    require((g, h, s) == (F(1409, 4000), F(167, 800), F(439, 1000)))
    require(0 < t < 1 and A*(1-t) == s)
    require(0 < R <= 1 and R*B == 2*g)
    require(F(70463, 100000) < B < F(70464, 100000))
    require(2*g+P*h+B < A)
    for j, left in enumerate(LGRID):
        right = LGRID[j+1] if j+1 < N else F(1)
        require(t <= left < right <= 1 and A*(right-left) == s/N)
    for i, (x, y, m, q) in enumerate(rows):
        require(x > 0 and y > 0 and 0 < q < t)
        require(not i or Q[i-1] < q)
        require(m*(1-q) == 2*x*q)
        require(m < R*P*A*t*x/g, "high score charge")
    # Both one-sided values at every discontinuity. Check entire affine pieces.
    breaks = (F(0),) + Q + (t,)
    for j, (left, right) in enumerate(zip(breaks, breaks[1:])):
        active = rows[j:]
        for z in (left, right):
            for x, y, m, q in active:
                require(m*(1-z)-2*x*z >= 0)
            gap = A*(1-z)-s-sum(y+(m*(1-z)-2*x*z)/2
                                for x, y, m, q in active)
            require(gap >= 0, "low score charge")
            if right != t:
                require(gap > F(6, 10000))
    # Norm bound, distance decrease per bad step and number of steps.
    require(2*A + 2*P*h + 4*g + B < 10)
    step = F(1, 200000)
    require(2*step*F(1, 2000)-100*step**2 == F(1, 400000000))
    print("Exact factors  Steiner", P, " query", A, " PCST", FINAL)
    print("Threshold coefficient  70463/100000 < B < 70464/100000")


def subsets(items):
    a = tuple(sorted(items))
    for k in range(len(a)+1):
        for u in combinations(a, k):
            yield frozenset(u)


def parts(vertices, pairs):
    blocks = {v: frozenset([v]) for v in vertices}
    for v, w in pairs:
        block = blocks[v] | blocks[w]
        for j in block:
            blocks[j] = block
    return blocks


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), F(0))


class Graph:
    def __init__(self, name, edges, penalties):
        self.name = name
        self.pi = tuple(map(F, penalties))
        self.n = len(self.pi)
        self.V = frozenset(range(self.n))
        self.E = tuple((u, v, F(c)) for u, v, c in edges)
        self.trees = []
        for e in subsets(range(len(edges))):
            vs = frozenset(j for i in e for j in self.E[i][:2])
            if not vs:
                continue
            if len(e)+1 == len(vs) and self.components(e)[min(vs)] == vs:
                self.trees.append((self.cost(e), e, vs))
        self.trees.sort(key=lambda t: (t[0], sorted(t[1])))
        self.rooted = [(F(0), frozenset(), frozenset([0]))] + [
            a for a in self.trees if 0 in a[2]]
        self.opt = min(c+self.pen(v) for c, e, v in self.rooted)
        self.cache = {}

    def components(self, edges):
        return parts(self.V, (self.E[i][:2] for i in edges))

    def cost(self, edges):
        return sum((self.E[i][2] for i in edges), F(0))

    def pen(self, vs):
        return sum((self.pi[v] for v in self.V-vs), F(0))

    def value(self, edges):
        return self.cost(edges)+self.pen(self.components(edges)[0])

    def trim(self, es, U):
        # Minimal subtree for U intersected with this rooted tree.
        O = self.components(es)[0]
        kept = {e for e in es if not (O & U) <= self.components(es-{e})[0]}
        return self.cost(kept)

    def lp(self, primal, dual, expected, directed=False):
        # Primal given by nonzero (tail,head,amount) and served nonroots.
        # Dual rows are (set, charged vertex, amount).
        arcs, served = primal
        weights = {(u, v): c for u, v, c in self.E}
        weights.update({(v, u): c for u, v, c in self.E})
        cost = self.pen(frozenset(served))
        for u, v, x in arcs:
            require(x >= 0 and (u, v) in weights)
            cost += weights[u, v]*x
        for S in subsets(self.V-{0}):
            cap = sum(x for u, v, x in arcs if
                      (u in S and v not in S if directed else (u in S) != (v in S)))
            require(cap >= int(bool(S & set(served))), "primal cut")
        for S, j, y in dual:
            require(j in S and 0 not in S and set(S) <= self.V and y >= 0)
        for v in self.V-{0}:
            require(sum(y for S, j, y in dual if j == v) <= self.pi[v])
        for (u, v), c in weights.items():
            load = sum(y for S, j, y in dual if
                       (u in S and v not in S if directed else (u in S) != (v in S)))
            require(load <= c, "dual edge")
        require(cost == expected == sum(y for S, j, y in dual), "LP mismatch")

    def gw(self, mandatory, z, free=frozenset()):
        # Free vertices simulate added zero-cost links to root.
        funds = [None if j in mandatory or j == 0 else p/2
                 for j, p in enumerate(self.pi)]
        extra = [(0, j, F(0)) for j in sorted(free-{0})]
        edges = extra+list(self.E)
        load = [F(0)]*len(edges)
        tree, dead, log = set(), set(), []
        y = [F(0)]*self.n

        def components():
            return parts(self.V, (edges[i][:2] for i in sorted(tree)))

        while True:
            blocks = components()
            if blocks[0] == self.V:
                break
            crossing = [i for i, (u, v, _) in enumerate(edges) if blocks[u] != blocks[v]]
            tight = [i for i in crossing if load[i] == edges[i][2]]
            if tight:
                tree.add(tight[0])
                continue
            pay = {}
            for S in set(blocks.values()):
                live = [j for j in S if funds[j] is None or funds[j] > 0]
                if not live:
                    dead.add(S)
                else:
                    pay[S] = 0 if 0 in S else max(live, key=lambda j: (z[j], -j))
            rates = {i: sum(blocks[j] in pay for j in edges[i][:2]) for i in crossing}
            dt = min([(edges[i][2]-load[i])/r for i, r in rates.items() if r]
                     + [funds[j] for j in pay.values() if funds[j] is not None])
            require(type(dt) is F and dt > 0, "growth event")
            for S, j in pay.items():
                if j == 0:
                    continue
                log.append((S, j, dt))
                y[j] += dt
                if funds[j] is not None:
                    funds[j] -= dt
            for i, rate in rates.items():
                load[i] += dt*rate
                require(load[i] <= edges[i][2])
        for S, j, dt in log:
            if S & mandatory:
                require(j in mandatory and z[j] == max(z[k] for k in S & mandatory))
        while True:
            for S in sorted(dead, key=lambda v: (len(v), sorted(v))):
                if sum((edges[i][0] in S) != (edges[i][1] in S) for i in tree) == 1:
                    tree = {i for i in tree if not S.intersection(edges[i][:2])}
                    break
            else:
                break
        vs = components()[0]
        require(mandatory <= vs and 0 in vs)
        cost = sum((edges[i][2] for i in tree), F(0))
        require(cost <= 2*sum(y[j] for j in vs))
        for v in self.V-vs:
            require(2*y[v] == self.pi[v])
        require(cost+self.pen(vs) <= 2*sum(y))
        return cost, vs, tuple(y), log

    def steiner(self, L):
        """Price-producing local search with exhaustive small components."""
        if L in self.cache:
            return self.cache[L]
        if len(L) == 1:
            return F(0), tuple([F(0)]*self.n), self.pen(L)
        choices = {}
        for K in subsets(L):
            if len(K) < 2:
                continue
            c, es, _ = next(tree for tree in self.trees if K <= tree[2])
            choices[K] = c, es
        # A link is a terminal pair. Each physical edge copy has a set of links.
        links = set()
        copies = []
        for v in sorted(L-{0}):
            link = (0, v)
            links.add(link)
            copies.extend((e, {link}) for e in choices[frozenset(link)][1])

        def potential():
            return sum(self.E[e][2]*sum(F(1, j) for j in range(1, len(W)+1))
                       for e, W in copies)

        while True:
            W = self.cost([e for e, _ in copies])
            price = {link: sum((self.E[e][2]/len(C) for e, C in copies if link in C),
                               F(0)) for link in links}
            require(sum(price.values()) == W)
            require(len(links) == len(L)-1 and parts(L, links)[0] == L)
            delta = EPS*W/len(L)
            for K, (c, es) in choices.items():
                used = [(min(K), v) for v in sorted(K-{min(K)})]
                drop = set()
                for u, v in sorted(links, key=lambda a: (price[a], a)):
                    if v in parts(L, used)[u]:
                        drop.add((u, v))
                    else:
                        used.append((u, v))
                if sum(price[l] for l in drop) > P0*c+delta:
                    break
            else:
                break
            old = potential()
            copies = [(e, C-drop) for e, C in copies if C-drop]
            links -= drop
            # Exhaustively minimize the new component's harmonic potential.
            def options():
                for new in combinations(combinations(sorted(K), 2), len(K)-1):
                    if parts(K, new)[min(K)] != K:
                        continue
                    extra = []
                    phi = F(0)
                    for e in es:
                        blocks = self.components(es-{e})
                        C = {(u, v) for u, v in new if blocks[u] != blocks[v]}
                        if C:
                            extra.append((e, C))
                            phi += self.E[e][2]*sum(F(1, j) for j in range(1, len(C)+1))
                    yield phi, new, extra
            phi, new, extra = min(options(), key=lambda o: o[0])
            require(phi <= P0*c)
            copies.extend(extra)
            links.update(new)
            require(potential() < old-delta)
        clipped = {l: max(F(0), w-delta) for l, w in price.items()}
        lam = [F(0)]*self.n
        previous = F(0)
        for level in sorted(set(clipped.values())):
            blocks = parts(L, [l for l in links if clipped[l] < level])
            for group in set(blocks.values()):
                if 0 not in group:
                    lam[min(group)] += (level-previous)/(P0*SIGMA)
            previous = level
        for K, (c, es) in choices.items():
            previous = mass = F(0)
            for level in sorted(set(clipped.values())):
                blocks = parts(L, [l for l in links if clipped[l] < level])
                mass += (level-previous)*(len({blocks[v] for v in K})-1)
                previous = level
            require(mass <= P0*c, "clipped drop")
        for cost, es, vs in self.rooted:
            require(sum(lam[j] for j in vs) <= self.trim(es, L), "subset price")
        answer = set()
        for e in sorted(set(e for e, C in copies)):
            u, v, _ = self.E[e]
            if v not in self.components(answer)[u]:
                answer.add(e)
        require(L <= self.components(answer)[0])
        require(self.cost(answer) <= W <= P*sum(lam))
        result = self.cost(answer), tuple(lam), self.value(answer)
        self.cache[L] = result
        return result

    def query(self, z):
        require(z[0] == 1 and all(0 <= j <= 1 for j in z))
        val = F(0)
        candidates = []
        base = A*sum(self.pi)
        normal = [-A*x for x in self.pi]
        # Integrate each constant terminal set and its fixed grid price.
        intervals = {}
        points = sorted(set(LGRID) | {v for v in z if v >= t} | {F(1)})
        j = 0
        for left, right in zip(points, points[1:]):
            if j+1 < N and left == LGRID[j+1]:
                j += 1
            L = frozenset(i for i, v in enumerate(z) if v >= right)
            mass = A*(right-left)
            b = P*mass/LGRID[j]
            intervals[L] = intervals.get(L, F(0)) + b
            c, lam, pc = self.steiner(L)
            require(mass*c <= b*dot(lam, z))
            val += mass*(c+self.pen(L))
            candidates.append(pc)
            for v in self.V:
                normal[v] += b*lam[v]
        require(sum(intervals.values()) == B)
        for x, y, m, q in rows:
            L = frozenset(i for i, v in enumerate(z) if v > q)
            c, vs, pay, log = self.gw(L, z)
            w, lam, pc = self.steiner(L)
            candidates.extend((c+self.pen(vs), pc))
            val += x*(c+self.pen(vs)) + y*(w+self.pen(L))
            base += y*w-2*P*y*sum(pay)
            for v in self.V:
                refund = sum(R*x/g*b for U, b in intervals.items() if v not in U)
                normal[v] += pay[v]*(m+refund)
            for cost, es, O in self.rooted:
                cp, vp, yp, _ = self.gw(L, z, O)
                require(all(yp[i] <= pay[i] for i in self.V))
                require(all(yp[i] == 0 for i in O))
                require(w <= P*(cost+cp), "attachment")
                for U in intervals:
                    removable = F(0)
                    for S, payer, d in log:
                        if payer not in O or payer in U:
                            continue
                        require(not S & U, "growth priority")
                        crossing = sum((self.E[e][0] in S) != (self.E[e][1] in S)
                                       for e in es)
                        require(crossing > 0)
                        if crossing == 1:
                            removable += d
                    prices = self.steiner(U)[1]
                    require(removable <= cost-self.trim(es, U), "released edges")
                    require(sum(prices[v] for v in O)+removable <= cost, "trim")
                    second = sum(pay[v] for v in O if v not in U)
                    require(sum(pay[v]+prices[v] for v in O)+second <= 2*cost,
                            "joint charge")
        bound = base + dot(z, normal)
        require(self.opt <= min(candidates) <= val <= bound, "query majorization")
        for cost, es, O in self.rooted:
            require(base+sum(normal[v] for v in O) <= A*(cost+self.pen(O)),
                    "affine certificate")
        return min(candidates), tuple(normal)

    def projected_round(self, scores, upper):
        # The input graph here already has the reduced edge and penalty bounds.
        require(upper > 0 and max(self.pi) <= 2*upper)
        require(all(c <= upper for u, v, c in self.E))
        value, normal = self.query(scores)
        step = F(1, 200000*self.n**3)/upper
        norm2 = dot(normal, normal)
        require(norm2 <= 100*self.n**3*upper**2)
        after = (F(1),) + tuple(
            max(F(0), min(F(1), z-step*d))
            for z, d in zip(scores[1:], normal[1:]))
        for cost, es, vs in self.rooted:
            o = tuple(int(j in vs) for j in range(self.n))
            diff = tuple(z-v for z, v in zip(scores, o))
            old = dot(diff, diff)
            new = sum((z-v)**2 for z, v in zip(after, o))
            require(new <= old-2*step*dot(diff, normal)+step**2*norm2)
            require(dot(diff, normal) >= value-A*(cost+self.pen(vs)))
        return value, after


def graph_tests():
    half = F(1, 2)
    cases = []
    for n in (3, 4):
        edges = [(i, (i+1) % n, 1) for i in range(n)]
        graph = Graph("cycle"+str(n), edges, [0]+[3]*(n-1))
        graph.lp(([(u, v, half) for u, v, c in edges], graph.V),
                 [(graph.V-{0}, 1, half)]+[({v}, v, half) for v in range(1, n)],
                 n*half)
        graph.lp(([(v, v-1, 1) for v in range(1, n)], graph.V),
                 [({v}, v, 1) for v in range(1, n)], n-1, True)
        cases.append((graph, n-1, n-1, n*half))
    star = [(0, 1, 1), (1, 2, 1), (1, 3, 1), (1, 4, 1)]
    for p in (F(6), F(6, 5)):
        graph = Graph("star"+str(p), star, [0, 0, p, p, p])
        whole = graph.V-{0}
        dual = [({j}, j, 1) for j in (2, 3, 4)]
        if p > 2:
            dual.append((whole, 2, 1))
            primal = ([(v, u, 1) for u, v, c in star], graph.V)
            opt = F(4)
        else:
            dual.extend((whole, j, p-1) for j in (2, 3, 4))
            primal = ([], {0})
            opt = F(18, 5)
        for directed in (False, True):
            graph.lp(primal, dual, opt, directed)
        cases.append((graph, opt, opt, opt))
    path = Graph("path", [(0, 1, 2), (1, 2, 3), (2, 3, 2)], [0, 6, 1, half])
    for directed in (False, True):
        path.lp(([(1, 0, 1)], {0, 1}),
                [({1, 2, 3}, 1, 2), ({2, 3}, 2, 1), ({3}, 3, half)],
                F(7, 2), directed)
    cases.append((path, F(7, 2), F(7, 2), F(7, 2)))
    zero = Graph("zero", [(0, 1, 0), (1, 2, 3)], [0, 5, 0])
    for directed in (False, True):
        zero.lp(([(1, 0, 1)], {0, 1}), [], F(0), directed)
    cases.append((zero, 0, 0, 0))
    # A finite-budget run alone misses a beneficial three-leaf star.
    more = Graph("star3/2", star, [0, 0]+[F(3, 2)]*3)
    for directed in (False, True):
        more.lp(([(v, u, 1) for u, v, c in star], more.V),
                [({j}, j, 1) for j in (2, 3, 4)]
                + [(more.V-{0}, j, F(1, 3)) for j in (2, 3, 4)], 4, directed)
    cases.append((more, 4, F(9, 2), 4))
    for graph, opt, gw, cut in cases:
        require(graph.opt == opt, graph.name+" OPT")
        z = (F(1),)+(F(0),)*(graph.n-1)
        c, vs, pay, log = graph.gw({0}, z)
        require(c+graph.pen(vs) == gw, graph.name+" GW")
        best = gw
        # Two actual score updates and the all-ones query, with early
        # termination certified by the directed cut dual from this case.
        if gw:
            scores = z
            for _ in range(2):
                cost, scores = graph.projected_round(scores, gw)
                best = min(best, cost)
            best = min(best, graph.query((F(1),)*graph.n)[0])
        require(best == opt, graph.name+" algorithm cost")
        probes = [F(0), F(1), t, Q[0], Q[4], Q[-1], F(4, 5), F(9, 10)]
        for k in range(len(probes)):
            scores = (F(1),)+tuple(probes[(k+v) % len(probes)]
                                    for v in range(graph.n-1))
            query_cost, normal = graph.query(scores)
            best = min(best, query_cost)
        for v in (F(0), F(1)):
            scores = (F(1),)+(v,)*(graph.n-1)
            query_cost, normal = graph.query(scores)
            best = min(best, query_cost)
        require(best == opt, graph.name+" candidate cost")
        print(graph.name, " OPT", opt, " cut", cut, " directed", opt,
              " GW", gw, " best", best)


if __name__ == "__main__":
    constants()
    graph_tests()
    print(checks, "checks, 0 failures, peak RSS",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, "KiB")
