#!/usr/bin/env python3
"""Exact finite tests for PROOF.md. All graph sets use integer bit masks."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
from random import Random

checks, events = Counter(), Counter()
case = "parameters"


def check(ok, label, *details):
    checks[label] += 1
    if not ok:
        raise ArithmeticError((case, label, details))


h, a, b, p = F(95, 1000), F(906, 10000), F(96, 1000), F(5, 100)
K = (1 << 190)+1
rho, mu, cap = F(18, 100), F(45, 100), F(155, 1000)
ratio, beta = F(39, 20), F(4, 5)
multiplier = 1+2/beta
weights = [18680, 9340, 5604, 3736, 3353, 2515, 1027, 2494, 96, 2251,
           1124, 963, 835, 730, 0, 1217, 0, 974, 509, 462, 0, 809, 356,
           329, 0, 587, 0, 509]
w = {r: F(x, 1000000) for r, x in enumerate(weights, 2)}
COST = b + sum(w.values())


def compensation(q):
    return ratio*q*sum(w[r] for r in w if q <= r)


def margin(q):
    return (2*a*(q-1) - (b+p)*q + compensation(q)
            - sum(w[r]*min(q, r*(r-1)) for r in w))


def parameters():
    check(h > 0 and h-h*h/2+h**3/6-h**4/24 >= a > 0, "Taylor")
    check(h*F(96, 95) == b and K == 2**190+1 and 1+F(2,190) == F(96,95), "restriction")
    check(all(x >= 0 for x in w.values()) and max(w) == 29, "weights")
    check(sum((r//2)*x for r, x in w.items()) == F(173688, 1000000) <= rho,
          "packing mixture")
    check(COST == F(1545, 10000) <= cap, "cost mixture")
    for q in range(2, 814):
        check(margin(q) >= F(174, 1000000)*q, "profile margin", q)
        check(compensation(q) <= F(4999995, 20000000) <= F(1, 4), "miss", q)
    check(max(compensation(q) for q in range(2,813))*20000000 == 4999995
          and min(margin(q)/q for q in range(2,813))*20000000 == 3480,
          "exact extrema")
    check(multiplier == F(7,2) and multiplier*mu+ratio*rho == F(1926,1000)
          and multiplier*cap == F(5425,10000)
          and multiplier*cap+(2+beta)/2 == F(19425,10000), "final coefficients")
    check(812 == 29*28 and 2*a-b-p >= F(174, 1000000), "tail slope")
    check(2*a <= F(1, 4) and F(1, 2)-p == mu, "mixed components")
    check(2*COST <= mu and multiplier*mu+ratio*rho <= 2-p, "multiple cuts")
    check(multiplier*cap + (2+beta)/2 <= 2-p and multiplier*cap <= 2-p, "budget and slack")
    check(2-p == ratio < F(1994, 1000) < 2-F(1, 10**11),
          "ratio")
    check(gcd(ratio.numerator, ratio.denominator) == 1, "reduced")


def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m -= u


def union(items):
    result = 0
    for x in items:
        result |= x
    return result


def sub(m, n):
    return not (m & ~n)


def meets_both(U, A):
    return bool(U & A and A & ~U)


class Partition:
    def __init__(self, n):
        self.at = [1 << i for i in range(n)]

    def join(self, mask):
        A = union(self.at[i] for i in bits(mask))
        for i in bits(A):
            self.at[i] = A

    def parts(self):
        return sorted(set(self.at))


def brute(n, ends, costs, demands):
    # Enumerate all acyclic edge subsets, pruning by the best integral cost.
    best, sol = sum(costs)+1, None
    def visit(i, at, val, S):
        nonlocal best, sol
        if val >= best:
            return
        if all(at[u] == at[v] for u, v in demands):
            best, sol = val, S
            return
        if i == len(ends):
            return
        visit(i+1, at, val, S)
        u, v = ends[i]
        if at[u] != at[v]:
            visit(i+1, [at[u] if x == at[v] else x for x in at],
                  val+costs[i], S | (1 << i))
    visit(0, list(range(n)), 0, 0)
    return sol


def run(name, n, edges, demands, depth=0):
    global case
    case = name
    if depth == 0:
        events["inputs"] += 1
    else:
        events["recursive calls"] += 1
        events["depth"] = max(depth, events["depth"])
    demands = sorted(set((min(u,v), max(u,v)) for u,v in demands if u != v))
    den = lcm(*(F(z).denominator for _, _, z in edges))
    costs = [int(F(z)*den) for _, _, z in edges]
    ends = [(u, v) for u, v, _ in edges]
    em = [(1 << u) | (1 << v) for u, v in ends]
    dm = [(1 << u) | (1 << v) for u, v in demands]
    full = (1 << len(edges))-1
    terminals = union(dm)

    def partition(E, links=()):
        d = Partition(n)
        for A in links:
            d.join(A)
        for i in bits(E):
            d.join(em[i])
        return d

    def feasible(E, links=()):
        d = partition(E, links)
        return all(d.at[u] == d.at[v] for u, v in demands)

    def cost(E):
        return sum(costs[i] for i in bits(E))

    @lru_cache(None)
    def sep(U):
        return sum(1 << i for i, A in enumerate(dm) if meets_both(U, A))

    @lru_cache(None)
    def cut(U):
        return sum(1 << i for i, A in enumerate(em) if meets_both(U, A))

    O = brute(n, ends, costs, demands)
    check(feasible(full) == (O is not None), "feasibility detection")
    if O is None:
        events["infeasible"] += 1
        return
    opt = cost(O)
    check(feasible(O) and all(not feasible(O ^ (1 << i)) for i in bits(O)),
          "minimal optimum")
    optpart = partition(O)
    trees = {T: sum(1 << i for i in bits(O) if em[i] & T)
             for T in optpart.parts() if T & terminals}
    owner = [optpart.at[u] for u,v in demands]
    if len(trees) > 1:
        events["multiple trees"] += 1
    check(sum(cost(L) for L in trees.values()) == opt, "tree costs")

    def trim(E, A):
        while True:
            for i in bits(E):
                # An edge is in the hull iff it separates the marked vertices.
                B = partition(E ^ (1 << i)).at[ends[i][0]]
                if not meets_both(B, A):
                    E ^= 1 << i
                    break
            else:
                return E

    order = sorted(range(len(edges)), key=lambda i: (costs[i], i))

    @lru_cache(None)
    def steiner(A):
        # Exponential small-instance oracle. Kruskal on every vertex superset.
        check(A != 0, "nonempty connector")
        first = next(bits(A))
        other = partition(full).at[first] & ~A
        best = (sum(costs)+1, 0)
        B = other
        while True:
            V = A | B
            D, E = Partition(n), 0
            for i in order:
                u, v = ends[i]
                if sub(em[i], V) and D.at[u] != D.at[v]:
                    D.join(em[i])
                    E |= 1 << i
            if sub(A, D.at[first]):
                best = min(best, (cost(E), E))
            if not B:
                break
            B = (B-1) & other
        check(sub(A, partition(best[1]).at[first]), "connector spans")
        return best

    def restriction(E, S):
        # Also test the proof with tiny depth periods that force real splits.
        adj = [[] for _ in range(n)]
        for i in bits(E):
            u,v = ends[i]
            adj[u].append((v, costs[i]))
            adj[v].append((u, costs[i]))

        def binary(u, parent):
            children = []
            if S & (1 << u):
                children.append((0, 1 << u))
            for v, price in adj[u]:
                if v != parent:
                    extra, child = binary(v, u)
                    children.append((price+extra, child))
            while len(children) > 2:
                side = tuple(children[-2:])
                children[-2:] = [(0,side)]
            if len(children) == 1:
                return children[0]
            return 0, tuple(children)

        rootcost, root = binary(next(bits(S)), -1)
        check(rootcost == 0, "root normalization")
        tags, paths = {}, set()

        def trace(node, key):
            if isinstance(node, int):
                return node, 0, set()
            branch = []
            for side,(price, subnode) in enumerate(node):
                childkey = key+(side,)
                tag, dist, route = trace(subnode, childkey)
                branch.append((tag, dist+price, route | {childkey}))
            tag, dist, route = branch[1]
            check(paths.isdisjoint(route), "disjoint tag paths")
            paths.update(route)
            tags[key] = (tag,dist)
            return branch[0]

        trace(root, ())
        check(sum(v for _,v in tags.values()) <= cost(E), "tag cost")
        for period in (1, 2, 190):
            totals = [0]*period
            for key,(_,price) in tags.items():
                if key:
                    totals[len(key)%period] += price
            residue = totals.index(min(totals))
            check(period*totals[residue] <= cost(E), "depth averaging")
            pieces = []

            def split(node, key):
                if isinstance(node, int):
                    return node, 0
                A, val = 0, 0
                for side,(price,subnode) in enumerate(node):
                    T, added = split(subnode, key+(side,))
                    A |= T
                    val += price+added
                if key and len(key)%period == residue:
                    tag, price = tags[key]
                    pieces.append((A | tag, val+price))
                    return tag, price
                return A, val

            pieces.append(split(root, ()))
            linked = Partition(n)
            for U,val in pieces:
                check(U.bit_count() <= (1 << period)+1 and steiner(U)[0] <= val,
                      "piece price and size")
                linked.join(U)
            check(sum(val for U,val in pieces) == cost(E)+2*totals[residue]
                  and linked.at[next(bits(S))] == S, "piece tree")
            for _,parts,_,_ in history:
                projected = Partition(n)
                for U in parts:
                    projected.join(U)
                before = union(projected.at[u] for u in bits(S))
                for U,val in pieces:
                    projected.join(U)
                check(projected.at[next(bits(S))] == before, "piece projection")
            if len(pieces) > 1:
                events["forced split"] += 1

    def greedy(L, rows):
        # Include growing nonseparating blocks so every live terminal projects.
        candidates = []
        for j in range(2, min(K, L.bit_count())+1):
            for S in combinations(bits(L), j):
                A = sum(1 << i for i in S)
                val, E = steiner(A)
                candidates.append((A, val, E))
        rowparts = [Partition(n) for _ in rows]
        masks = [union(labels) for dt,labels in rows]
        for d, (dt, labels) in zip(rowparts, rows):
            for U in labels:
                d.join(U)
        scale = lcm(*(dt.denominator for dt,_ in rows))
        mult = [int(dt*2*scale) for dt,_ in rows]

        def marginal(A):
            return sum(m*max(0, len({d.at[i] for i in bits(A & M)})-1)
                       for m,d,M in zip(mult,rowparts,masks))

        choices, value, spend = [], 0, 0
        trace = []
        previous = {}
        while True:
            winner, top, price = None, 0, 1
            for A, val, E in candidates:
                add = marginal(A)
                check(0 <= add <= previous.get(A,add), "diminishing returns")
                previous[A] = add
                if add and (winner is None or add*price > top*val):
                    winner, top, price = (A, val, E), add, val
            if winner is None or top <= price*scale:
                break
            trace.append((F(value, scale), F(top, scale), price))
            value += top
            spend += price
            choices.append(winner)
            for d, M in zip(rowparts, masks):
                d.join(winner[0] & M)
        gain = F(value, scale)
        check(gain >= spend, "greedy profit")
        return gain-spend, choices, trace

    def tuples(rows):
        opts, individual = [], []
        for j, (dt, labels) in enumerate(rows):
            active = list(labels)
            graph = Partition(n)
            for U in active:
                graph.join(U)
            open_set = union(labels.values())
            for i in bits(open_set):
                graph.join(dm[i])
            blocks = [B for B in graph.parts() if B & union(active)]
            for k in range(1, min(14, len(blocks))+1):
                for group in combinations(blocks, k):
                    A = union(group)
                    Ulist = [U for U in active if U & A]
                    t = len(Ulist)
                    if t > 29:
                        continue
                    check(2*k <= t and not sep(A), "closed blocks")
                    H = union(labels[U] for U in Ulist)
                    if k == 1:
                        individual.append((j,H))
                    if k > 1:
                        events["unions"] += 1
                    R = 0
                    types = []
                    for U,V in combinations(Ulist, 2):
                        Huv = labels[U] & labels[V]
                        if Huv:
                            types.append(Huv)
                            R |= dm[next(bits(Huv))]
                    check(union(types) == H and R.bit_count() <= t*(t-1),
                          "representatives")
                    if len(types) < H.bit_count():
                        events["multiple demands per type"] += 1
                    val, E = steiner(R)
                    covered = [(dt2,U) for dt2, later in rows[j:]
                               for U,D in later.items() if sub(D,H)]
                    for _, U in covered:
                        check(all(not meets_both(U,V) for V in Ulist)
                              and all(not meets_both(sep(U),ty) for ty in types),
                              "coverage signatures")
                    profit = ratio*sum((x for x,U in covered),F(0))-val
                    opts.append((t,H,R,E,covered,profit,j))
        # Meeting scopes from a block onward must be pairwise conflicting.
        for j,H in individual:
            following = [x[1] for x in opts if x[6] >= j and x[1] & H]
            for i,earlier in enumerate(following):
                check(all(sub(later & H, earlier) for later in following[i+1:]),
                      "surviving block")
        return opts

    def pack(opts, r):
        # Local ratio in chronological order, then reverse insertion.
        ids = [i for i,x in enumerate(opts) if x[0] <= r]
        residual = [x[5] for x in opts]
        stack = []
        for i in ids:
            val = residual[i]
            if val <= 0:
                continue
            stack.append(i)
            for j in ids:
                if j >= i and opts[i][1] & opts[j][1]:
                    residual[j] -= val
        chosen, used = [], 0
        for i in reversed(stack):
            if not used & opts[i][1]:
                chosen.append(opts[i])
                used |= opts[i][1]
        A = sum((x[5] for x in chosen), F(0))
        check(A >= 0 and used.bit_count() == sum(x[1].bit_count() for x in chosen),
              "disjoint packing")
        # Independent exact check of the approximation on small conflict graphs.
        if len(ids) <= 36:
            table = {0: F(0)}
            for i in ids:
                H, val = opts[i][1], opts[i][5]
                if val > 0:
                    for mask,v in list(table.items()):
                        if not mask & H:
                            table[mask | H] = max(table.get(mask | H,0), v+val)
            check(max(table.values()) <= (r//2)*A, "packing optimum")
        return A, chosen

    history, scores, deaths = [], {}, []
    # Each record consists of duration, partition, growing sets, separating sets.
    def profile(L):
        Y, B = F(0), F(0)
        rows, allrows = [], []
        for dt, parts, growing, labels in history:
            check(sub(L, union(growing)), "continuous activity")
            lab = {U:D for U,D in labels.items() if U & L}
            for U,D in lab.items():
                check(all(sub(dm[i], L) for i in bits(D)), "no outside demands")
            allrows.append((dt, [U for U in parts if U & L]))
            if lab:
                rows.append((dt, lab))
            Y += dt*len(lab)
            B += dt*sum(1 for U in growing if U & L and U not in labels)
        if L not in scores:
            G, gchoice, trace = greedy(L, allrows)
            opts = tuples(rows)
            packs = {}
            previous = None
            for r in w:
                if previous is None or any(x[0] == r for x in opts):
                    previous = pack(opts, r)
                packs[r] = previous
            A, achoice = max(packs.values(), key=lambda x:x[0])
            scores[L] = (G+rho*A, Y, G, A, rows, gchoice, achoice, opts, packs, trace)
        check(scores[L][1] == Y, "stable test")
        return Y,B,scores[L][0]

    def grow():
        d = partition(0)
        live = terminals
        left = [F(x) for x in costs]
        edge_order, intervals = [], []
        while True:
            for i,(u,v) in enumerate(ends):
                if not left[i] and d.at[u] != d.at[v]:
                    edge_order.append(i)
                    d.join(em[i])
            parts = d.parts()
            labels = {U:sep(U) for U in parts if sep(U)}
            growing = set(labels)
            limits = []
            for U in parts:
                L = live & U
                if U in growing:
                    check(L and all((dm[i] & U) & live for i in bits(labels[U])),
                          "live endpoints")
                elif L:
                    Y,B,P = profile(L)
                    if p*Y > P+beta*B:
                        growing.add(U)
                        limits.append((p*Y-P)/beta-B)
                    else:
                        live ^= L
                        deaths.append(L)
            if not growing:
                break
            rates = [int(d.at[u] in growing)+int(d.at[v] in growing)
                     if d.at[u] != d.at[v] else 0 for u,v in ends]
            limits.extend(x/r for x,r in zip(left,rates) if r)
            dt = min(limits)
            if any(r and x == dt*r for x,r in zip(left,rates)) and any(
                    U not in labels and (p*scores[live & U][1]-scores[live & U][0])/beta
                    -profile(live & U)[1] == dt for U in growing):
                events["limit tie"] += 1
            check(dt > 0, "positive phase")
            left = [x-dt*r for x,r in zip(left,rates)]
            check(min(left,default=0) >= 0, "edge capacity")
            intervals.append((dt,parts,growing,labels))
            history.append(intervals[-1])
            check(len(intervals) <= 2*n, "event count")
            check(4000**len(intervals) % dt.denominator == 0, "phase denominator")
        check(feasible(sum(1 << i for i in edge_order)), "tight feasibility")
        return edge_order, intervals, left

    def replay(edge_order, links, intervals, claimed_gain):
        d, accepted = partition(0, links), []
        for i in edge_order:
            u,v = ends[i]
            if d.at[u] != d.at[v]:
                d.join(em[i])
                accepted.append(i)
        E = sum(1 << i for i in accepted)
        for i in reversed(accepted):
            if feasible(E ^ (1 << i),links):
                E ^= 1 << i
        check(feasible(E, links), "reverse deletion")
        account, volume, achieved = F(0),F(0),F(0)
        for dt,parts,growing,labels in intervals:
            d = partition(0,links)
            for U in parts:
                d.join(U)
            coarse = d.parts()
            active = {d.at[next(bits(U))] for U in growing}
            degree = {A:(cut(A)&E).bit_count() for A in coarse}
            check(all(degree[A] != 1 for A in coarse if A not in active),
                  "inactive degree")
            lhs = sum((cut(U)&E).bit_count() for U in growing)
            check(lhs <= sum(degree[A] for A in active) <= 2*len(active),
                  "degree sum")
            account += lhs*dt
            volume += len(growing)*dt
            achieved += 2*(len(growing)-len(active))*dt
        check(account == cost(E) <= 2*volume-achieved and achieved == claimed_gain,
              "replay accounting")
        return E

    seq, _, left = grow()
    Y = sum((dt*len(labels) for dt,_,_,labels in history), F(0))
    B = sum((dt*(len(growing)-len(labels)) for dt,_,growing,labels in history), F(0))
    D = Z = F(0)
    R = sum((left[i] for i in bits(O)), F(0))
    for i,c in enumerate(costs):
        load = sum(
            dt for dt,_,active,_ in history for U in active if meets_both(U, em[i]))
        check(load+left[i] == c and (i not in seq or load == c), "edge identity")
    for dt,_,active,labels in history:
        for U in active:
            deg = (cut(U)&O).bit_count()
            if U in labels:
                check(deg >= 1, "separating cut")
                D += (deg-1)*dt
            else:
                check(deg != 1, "closed cut")
                Z += deg*dt
    check(Y+D+Z+R == opt, "optimum decomposition")
    check(union(deaths) == terminals and sum(L.bit_count() for L in deaths)
          == terminals.bit_count(), "death partition")
    check(sum(scores[L][1] for L in deaths) == Y, "separating histories")
    P = sum((scores[L][0] for L in deaths), F(0))
    check(P+beta*B >= p*Y and beta*B <= p*Y, "stopping inequality")
    G = sum((scores[L][2] for L in deaths), F(0))
    A = sum((scores[L][3] for L in deaths), F(0))
    glist = [x for L in deaths for x in scores[L][5]]
    alist = [x for L in deaths for x in scores[L][6]]
    links = [x[0] for x in glist]
    FG = replay(seq,links,history,G+sum(x[1] for x in glist)) | union(x[2] for x in glist)
    check(feasible(FG) and cost(FG) <= 2*(Y+B)-G, "greedy solution")
    if glist:
        events["greedy buys"] += 1

    def deletion(items):
        H = union(x[1] for x in items)
        check(H.bit_count() == sum(x[1].bit_count() for x in items), "no conflict")
        paid, saved, bad, remove = 0, F(0), F(0), 0
        for t,scope,reps,E,covered,profit,j in items:
            paid += cost(E)
            for dt,U in covered:
                saved += dt
                crossing = O & cut(U)
                if crossing.bit_count() == 1:
                    remove |= crossing
                else:
                    bad += dt
        contractions = [x[2] for x in items]
        check(bad <= D and cost(remove) >= saved-bad, "deletion charge")
        check(feasible(O & ~remove,contractions), "residual witness")
        check(ratio*saved-paid == sum(x[5] for x in items), "packing value")
        return contractions,remove

    links, removed = deletion(alist)
    if A > 0:
        quotient = partition(0, links)
        mapping = {U:i for i,U in enumerate(quotient.parts())}
        new = [mapping[U] for U in quotient.at]
        check(len(mapping) < n, "strict contraction")
        # Keep edge indices, including loops, to lift the recursive solution.
        smaller = [(new[u],new[v],c) for (u,v),c in zip(ends,costs)]
        residual, opt2 = run(name+"/quotient",len(mapping),smaller,
                             [(new[u],new[v]) for u,v in demands],depth+1)
        case = name
        check(cost(residual) <= ratio*opt2 <= ratio*cost(O & ~removed),
              "recursive approximation")
        FA = residual | union(x[3] for x in alist)
        check(feasible(FA) and cost(FA) <= ratio*opt-A+ratio*D, "packing solution")
        events["packing buys"] += 1
        charge = cost(FA)
        answer = min((FG,FA),key=cost)
    else:
        # No recursive candidate. Its algebraic upper bound is at least ratio*opt.
        answer = FG
        charge = ratio*(opt+D)
    # The following audit uses O only after the algorithm has finished.
    toll = {}
    for T,E in trees.items():
        d0 = z0 = F(0)
        slack = sum((left[i] for i in bits(E)), F(0))
        for dt,_,active,labels in history:
            for U in active:
                k = (cut(U)&E).bit_count()
                if U in labels:
                    d0 += max(0,k-1)*dt
                    if k == 1:
                        check(any(owner[i] == T for i in bits(sep(U))),
                              "unique edge use")
                else:
                    z0 += k*dt
        toll[T] = d0,z0,slack

    local = {}
    for L,(score,y,g,profit,rows,choices,ach,opts,packs,trace) in scores.items():
        ts = {T for T in trees if T & L}
        hull = {T: trim(trees[T],T & L) for T in ts}
        Ecost = {T: 2*toll[T][0]+toll[T][1]+toll[T][2] for T in ts}
        qrows, badrows = [], []
        mix, ideal, gain, missed = F(0),F(0),F(0),F(0)
        for dt,labels in rows:
            d = Partition(n)
            for U in labels:
                d.join(U)
            for T in ts:
                d.join(L & T & union(labels))
            rank = len(labels)-len({d.at[next(bits(U))] for U in labels})
            gain += 2*rank*dt
            relevant = {T:[U for U,H in labels.items()
                           if any(owner[i] == T for i in bits(H))] for T in ts}
            qs = {T:len(us) for T,us in relevant.items()}
            check(1 not in qs.values(), "paired incidence")
            qrows.append(qs)
            bad = {T for T in ts if any(any(owner[i] != T for i in bits(labels[U]))
                                         for U in relevant[T])}
            badrows.append(bad)
            excess = sum(qs.values())-len(labels)
            mix += excess*dt
            if excess:
                events["mixed rows"] += 1
            r0 = sum(max(0,q-1) for q in qs.values())
            inc = Partition(n)
            for U in labels:
                inc.join(U)
            for us in relevant.values():
                inc.join(union(us))
            groups = {inc.at[next(bits(U))] for U in labels}
            check(rank >= len(labels)-len(groups), "incidence rank")
            for B0 in groups:
                members = {T for T,us in relevant.items() if union(us)&B0}
                ell = len(members)
                count = sum(bool(U&B0) for U in labels)
                z = sum(qs[T] for T in members)-count
                check(z >= ell-1 and (ell == 1) == members.isdisjoint(bad),
                      "mixed structure")
                if ell > 1:
                    check(2*a*(z-ell+1)+sum(compensation(qs[T]) for T in members)
                          -p*z <= mu*z, "mixed charge")
            loss = sum(compensation(qs[T]) for T in bad)
            check(2*a*(r0-rank)+loss-p*excess <= mu*excess, "row charge")
            ideal += 2*r0*dt
            missed += dt*loss
        check(a*(ideal-gain)+missed-p*mix <= mu*mix, "integrated rank loss")
        for T in ts:
            bound = sum(dt*q[T] for (dt,_),q in zip(rows,qrows))
            restriction(hull[T], T & L)
            check(cost(hull[T]) <= bound+Ecost[T], "hull cost")
            check((T & L).bit_count() <= K and steiner(T & L)[0] <= cost(hull[T]),
                  "restricted witness")
        actual_gain = F(0)
        for dt, parts, growing, labels in history:
            blocks = [U for U in parts if U & L]
            if len(blocks) <= 1:
                break
            check(all(U in growing for U in blocks), "all labels active")
            if any(U not in labels for U in blocks):
                events["budget articulation"] += 1
            con = Partition(n)
            for U in blocks:
                con.join(U)
            for T in ts:
                con.join(T & L)
            actual_gain += 2*dt*(len(blocks)-len({con.at[i] for i in bits(L)}))
        check(actual_gain >= gain, "full rank dominates")
        price = sum(steiner(T & L)[0] for T in ts)
        for val,add,bill in trace:
            check(add*price >= bill*(actual_gain-val), "greedy slope")
        check(g >= a*actual_gain-h*price and g >= a*gain-b*sum(map(cost,hull.values())),
              "greedy comparison")
        # Earliest good tuples for each tree. Check every distinct packing.
        audited, prior = set(), set()
        for r,(actual,selected) in packs.items():
            if id(selected) not in audited:
                deletion(selected)
                audited.add(id(selected))
            comparison = []
            bound = F(0)
            for T in ts:
                first = None
                duration,upper = F(0),Ecost[T]
                for j,((dt,labels),q,bad) in enumerate(zip(rows,qrows,badrows)):
                    upper += dt*min(q[T], r*(r-1))
                    if T not in bad and 2 <= q[T] <= r:
                        if first is None:
                            first = j
                        duration += dt*q[T]
                bound += ratio*duration-upper
                if first is None:
                    continue
                labels = rows[first][1]
                scope = sum(1 << i for i in bits(union(labels.values())) if owner[i] == T)
                obj = next(x for x in opts if x[6] == first and x[1] == scope)
                comparison.append(obj)
                t,_,Rset,E,covered,val,_ = obj
                check(t <= r and sub(Rset, T & L) and sum(x for x,U in covered) >= duration,
                      "witness coverage")
                if (T,first) not in prior:
                    prior.add((T,first))
                    upper0 = Ecost[T]+sum(dt*min(q[T],t*(t-1))
                                         for (dt,_),q in zip(rows,qrows))
                    check(cost(E) <= cost(trim(trees[T],Rset)) <= upper0,
                          "capped connector cost")
            check((r//2)*actual >= sum(x[5] for x in comparison) >= bound,
                  "packing comparator")
        d0 = mix+sum(toll[T][0] for T in ts)
        other = sum(toll[T][1]+toll[T][2] for T in ts)
        check(score >= p*y-mu*d0-cap*other, "local certificate")
        local[L] = (ts,d0,other)

    # Free of optimum crossings versus crossed extension intervals.
    live, records, unpaid = terminals, [], F(0)
    byclass = {L:F(0) for L in deaths}
    for dt,_,growing,labels in history:
        live &= union(growing)
        for U in growing:
            L = live & U
            final = next(J for J in deaths if sub(L,J))
            if U not in labels:
                byclass[final] += dt
                if not cut(U)&O:
                    records.append((L,U,dt))
                    unpaid += dt
                else:
                    events["crossed extension"] += 1
    if unpaid:
        events["uncrossed extension"] += 1
    check(all(scores[L][0]+beta*byclass[L] >= p*scores[L][1] for L in deaths),
          "individual stopping tests")
    maximal = {L for L,U,dt in records if not any(L != J and sub(L,J)
                                                  for J,V,s in records)}
    taken = set()
    dsum = osum = counted = F(0)
    for L in sorted(maximal):
        ts,dd,other = local[L]
        check(taken.isdisjoint(ts), "disjoint tree charges")
        taken.update(ts)
        dsum += dd
        osum += other
        amount = sum(dt for J,U,dt in records if sub(J,L))
        counted += amount
        check(beta*amount <= p*scores[L][1]-scores[L][0] <= mu*dd+cap*other,
              "maximal closed history")
    check(dsum <= D and osum <= Z+R and counted == unpaid, "no double counting")
    check(B-unpaid <= Z/2 and beta*unpaid <= mu*D+cap*(Z+R), "total extensions")
    check(P == G+rho*A, "score identity")
    check(cost(FG)+rho*charge <= 2*(Y+B)-P+rho*ratio*(opt+D)
          <= (2-p)*Y+(2+beta)*B+rho*ratio*(opt+D)
          <= (1+rho)*ratio*opt, "weighted combination")
    for i in bits(answer):
        if feasible(answer ^ (1 << i)):
            answer ^= 1 << i
    check(n-len(partition(answer).parts()) == answer.bit_count(), "acyclic output")
    check(feasible(answer) and cost(answer) <= ratio*opt, "approximation")
    if depth == 0:
        events["feasible"] += 1
        if opt:
            events["max ratio"] = max(events["max ratio"], F(cost(answer),opt))
    return answer,opt


def suite():
    run("empty",0,[],[])
    run("trivial",3,[(0,1,1)],[(0,0)])
    run("infeasible",4,[(0,1,0),(2,3,1)],[(1,3)])
    run("parallel",5,[(0,1,7),(0,1,0),(1,2,0),(1,2,0),(4,4,0),
                      (2,3,F(1,3)),(3,4,F(7,11)),(0,4,9)],[(0,1),(1,2),(4,0),(3,2)])
    run("zero optimum",3,[(0,1,0),(1,2,0),(2,0,0)],[(1,2),(2,0)])
    run("disconnected",8,[(0,1,9),(1,2,1),(2,3,4),(0,3,2),(4,6,2),
                          (5,6,2),(7,6,2)],[(0,1),(2,3),(4,5),(5,7)])
    run("inactive bridge",6,[(0,1,3),(1,2,2),(2,3,3),(3,4,40),(4,5,0)],
        [(0,4),(1,2),(3,5)])
    run("nonmetric",5,[(0,1,77),(0,2,3),(1,2,3),(1,4,2),(3,4,1),(0,3,41)],
        [(1,0),(0,1),(1,3),(0,4)])
    run("overlapping",7,[(i,i+1,F(2*i+1,7+i)) for i in range(6)]+[(0,6,2)],
        [(0,2),(2,5),(5,6),(1,4),(1,3)])
    for k in range(3,10):
        cycle = [(i,(i+1)%k,1) for i in range(k)]
        run("cycle "+str(k),k,cycle,[(u,v) for u,v,c in cycle])
        run("spider "+str(k),k+1,[(i,k,1) for i in range(k)],
            [(0,i) for i in range(1,k)])
    for k in range(2,5):
        # The long demand follows a chain of matched pairs under the tie order.
        edges = [(i,i+1,1) for i in range(2*k+1)]+[(0,2*k+1,2)]
        run("matching chain "+str(k),2*k+2,edges,
            [(0,2*k+1)]+[(2*i+1,2*i+2) for i in range(k)])
        run("caterpillar "+str(k),3*k,[(i,i+1,2) for i in range(k-1)]
            +[(i,k+2*i+j,1+j) for i in range(k) for j in range(2)],
            [(k+i,3*k-1-i) for i in range(k)])
    chain = [(i,i+1,1) for i in range(7)]
    pairs = [(i,i+1) for i in range(7)]
    for price in (F(101,100),F(27,25),2):
        run("extension "+str(price),10,chain+[(8,0,price),(7,9,price)],
            pairs+[(8,9)])
    run("nested close",10,chain+[(8,0,F(101,100)),(7,9,F(101,100)),
                                  (8,9,F(103,100))],pairs+[(8,9)])
    run("representative chains",8,[(0,1,1),(1,2,1),(2,3,1),(4,5,1),(5,6,1),
                                   (6,7,1),(3,4,8),(2,5,17)],
        [(0,7),(1,6),(2,5),(3,4)])
    run("matched exact ties",8,[(0,1,0),(2,3,0),(4,5,0),(6,7,0),
                                (1,2,1),(3,4,1),(5,6,1),(7,0,1)],
        [(0,2),(1,3),(4,6),(5,7)])
    run("merger at the limit",10,chain+[(8,0,F(57,50)),(7,9,F(57,50))],
        pairs+[(8,9)])
    run("large denominators",6,[(i,i+1,F(10**22+i,10**18+3**i)) for i in range(5)]
        +[(0,5,10**5)],[(0,4),(2,5)])
    rng = Random(19770223)
    for j in range(480):
        n = rng.randrange(3,9)
        allpairs = list(combinations(range(n),2))
        rng.shuffle(allpairs)
        edges = [(u,v,F(rng.randrange(0 if j%3 == 0 else 1,9),
                         rng.choice([1,2,3,5]) if j%2 else 1))
                 for u,v in allpairs[:rng.randrange(n-1,min(len(allpairs),12)+1)]]
        if j%5 == 0:
            edges.append((*rng.choice(allpairs),1))
        rng.shuffle(allpairs)
        demands = allpairs[:rng.randrange(1,n)]
        if j%3 == 1:
            demands = [(i,i+1) for i in range(0,n-1,2)]
        run("random "+str(j),n,edges,demands)


if __name__ == "__main__":
    parameters()
    suite()
    for key in ["crossed extension", "uncrossed extension", "mixed rows",
                "multiple trees", "greedy buys", "packing buys", "infeasible", "budget articulation", "forced split",
                "unions", "multiple demands per type", "limit tie"]:
        check(events[key] > 0, "test coverage", key)
    print("Exact parameter checks for", ratio, "|", events["inputs"], "instances |",
          events["feasible"], "feasible |", events["infeasible"], "infeasible")
    print(events["recursive calls"], "recursive calls, maximum depth", events["depth"])
    print("Largest observed ratio", events["max ratio"])
    print(events["forced split"], "forced tree splits |", events["limit tie"],
          "ties between growth limits and mergers")
    print("Extension counts", events["crossed extension"], "crossed,",
          events["uncrossed extension"], "instances with uncrossed growth")
    print(sum(checks.values()), "checks across", len(checks), "categories | 0 failures")
