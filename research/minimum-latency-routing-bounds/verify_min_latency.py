"""Exact coefficient certificates and finite tests for PROOF.md."""
import ast
from fractions import Fraction as F
from itertools import permutations, product, combinations
from pathlib import Path


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def ratio(num, den):
    check(den > 0, "positive denominator")
    return F(num, den)


def decimal_upper(x, places=10):
    factor = 10 ** places
    integer = -((-x.numerator * factor) // x.denominator)
    whole, part = divmod(integer, factor)
    return str(whole) + "." + str(part).zfill(places)


def log_bounds(x):
    # log(x) = 2 atanh(z), omitted denominators are at least 2N+1.
    check(x > 1, "log domain")
    z = ratio(x - 1, x + 1)
    check(0 < z < 1, "positive series")
    power = z
    lower = F(0)
    count = 52
    for j in range(count):
        lower += ratio(2 * power, 2 * j + 1)
        power *= z * z
    error = ratio(2 * power, (2 * count + 1) * (1 - z * z))
    check(0 < error < F(1, 10**23), "log precision")
    return lower, lower + error


def root_test(x, constant, side):
    lo, hi = log_bounds(x)
    check((x * hi < x + constant) if side < 0 else
          (x * lo > x + constant), "root bracket")


def files():
    for name in ("paper.tex", "PROOF.md", "AUDIT_REPORT.md", "verify_min_latency.py"):
        path = Path(__file__).with_name(name)
        if name != "verify_min_latency.py" and not path.exists():
            continue
        body = path.read_text(encoding="utf-8")
        check(chr(8212) not in body and "-" * 3 not in body, "typography " + name)
        if name.endswith(".py"):
            for node in ast.walk(ast.parse(body)):
                check(not isinstance(node, (ast.Assert, ast.Div)), "syntax")
                if isinstance(node, ast.Constant):
                    check(type(node.value).__name__ not in ("float", "complex"),
                          "exact literals")
                if isinstance(node, ast.Name):
                    check(node.id != "float", "no conversion")


real_loss = 1 + F(1, 10**9)
h = F(1000001, 1000000)
c = F(35911, 10000)
mu_lower = F(35911214766686221, 10**16)
one = F(35911, 10000)
several = F(71815, 10000)
depots = F(8164, 1000)
gap = F(298, 100)


def lincomb(terms):
    check(len({len(t) for w, t in terms}) == 1, "linear widths")
    return tuple(sum(w * t[j] for w, t in terms)
                 for j in range(len(terms[0][1])))


def single():
    d = F(13, 1000)
    d0 = F(12999, 1000000)
    e = F(1301, 100000)
    alpha, beta = 2 * e, F(1, 20)
    b = beta - alpha
    check(1 < h < c < 4 and c**3 < 100 and c*c > h, "time ranges")
    check(4 * F(1, 4000000) == h - 1, "tree interpolation loss")
    check(0 < d0 <= ratio(h * d, h) < 1, "difference discount")
    check(0 < h - ratio(1 - d, h) <= e and 0 < alpha < beta < 1,
          "open walk overrun")
    check(1 - beta + 2 * e == 1 - b <= h - b and 1 - alpha + 2 * e <= h,
          "inner savings and outer threshold")
    # Skip saving as coefficients on the three residual counts.
    skip = lincomb([(1, (1, 1, 0)), (c, (0, 1, 1)), (-c, (1, 0, 1))])
    check(skip == (1 - c, 1 + c, 0), "skip pairing")
    check(lincomb([(1 + c, (1, -1)), (1, skip[:2])]) == (2, 0),
          "drop lower bound")
    # The two-draw identities hold on the entire cumulative simplex.
    # Multiaffine polynomials in a,b,t are represented by exponent triples.
    # (1-b)(1-t+a) + b(1-t) = (1-t) + a(1-b).
    for a, m, t in product((0, 1), repeat=3):
        check((1-m)*(1-t+a) + m*(1-t) == (1-t) + a*(1-m), "suffix")
        check(t*(1-m) == t-m + m*(1-t), "adjacent gain")
    # Combine the nonnegative slacks in Sections 4.1 and 4.2.
    # Coordinates X,W,S,G,Q,N(alpha),N(beta),sum t R(ct).
    rows = [
        (1, -h, 0, 0, 0, 0, 0, 0),
        (2, 0, -h, 0, 0, 0, 0, 0),
        (2, h*c*(1+c), 0, 0, -d0, 0, 0, 0),
        (1, e, 0, -b, 0, e, 0, 0),
        (0, 0, ratio(1, c+1), 1, 1, 0, 1, -ratio(2, c+1))
    ]
    weights = (ratio(e, b*h) + ratio(c*(1+c), d0),
               ratio(1, h*(1+c)), ratio(1, d0), ratio(1, b), 1)
    check(min(weights) > 0, "dual signs")
    total = lincomb(list(zip(weights, rows)))
    coefficient = (ratio(1+ratio(e, h), b) + ratio(2, h*(c+1))
                   + ratio(2+c*(1+c), d0))
    check(total == (coefficient, 0, 0, 0, 0, ratio(e, b), 1, -ratio(2, c+1)),
          "cancellation")
    reduction = (ratio(2, c*(c+1)) - ratio(beta, 1-beta)
                 - ratio(e*alpha, b*(1-alpha)))
    check(reduction > 0 and coefficient > 0, "strict gain")
    lower, upper = log_bounds(c)
    bound = ratio(h * (h*(c+1) - ratio(reduction, coefficient)), lower)
    check(0 < bound < bound*real_loss < one < F(35911214, 10**7) < mu_lower, "one vehicle")
    check(ratio(reduction, coefficient*upper) > F(28, 10**6), "gain size")
    check(bound <= F(35910997279, 10**10), "one vehicle display")
    print("One vehicle upper", decimal_upper(bound), "<", one)


eta, surcharge, gamma = F(1, 100), F(1, 50), F(1, 220)


def price(m):
    return 1 + m - gamma * min(1, m)


def fleet():
    # Normalized triangle weight integral for the two outer half windows.
    quarter = 2 * F(1, 2) * F(1, 2) * F(1, 2)
    check(quarter == F(1, 4), "window mass")
    check(0 < gamma <= min(eta*F(1, 2), ratio(surcharge*quarter, 1+surcharge)),
          "cut gain")
    M = 1 + eta * surcharge
    D = 1 + M
    saving = F(1, 1800)
    cap = max(F(1, 4), M*F(1, 4))
    check(cap + F(1, 4) < 1 and gamma < 1, "low point")
    check(F(9, 10) - F(1, 2) == F(2, 5), "separated values")
    cases = (M - F(9, 10), gamma * F(1, 8),
             (1-cap)*(1-gamma)*F(2, 5)*F(1, 20),
             D-F(3, 2)-(F(3, 2)+c*D)*F(1, 20))
    check(min(cases) >= saving > 0, "all mixture cases")
    bound = ratio(h*(D*(c+1)-saving*c), log_bounds(c)[0])
    check(0 < bound < bound*real_loss < several < F(718224, 100000) < 2*mu_lower, "common depot")
    check(bound <= F(71814078428, 10**10), "fleet display")
    print("Common depot upper", decimal_upper(bound), "<", several)


def multiple():
    growth = F(163, 100)
    xi = F(100002, 100000)
    # First two terms of the binomial sum bound the phase mesh.
    check(1 + 100000 * F(1, 100000) > growth > 1, "binomial bound")
    check(1 + F(1, 100000) + F(1, 1000000) <= xi, "phase coupling")
    upper = log_bounds(growth)[1]
    check(0 < upper < 1, "integrable probability tail")
    exponent = ratio(1, upper)
    check(1 + ratio(1, exponent-1) == ratio(1, 1-upper), "tail integral")
    check(1 + ratio(2, growth-1) == ratio(growth+1, growth-1), "stage cost")
    bound = ratio(h*h*xi*(growth+1), (growth-1)*(1-upper))
    check(0 < bound < bound*real_loss < depots < F(84965, 10000), "many depots")
    check(bound <= F(81629485297, 10**10), "multi display")
    print("Multiple depots upper", decimal_upper(bound), "<", depots)


def stroll():
    probs = tuple(F(x, 84) for x in (31, 4, 18, 31))
    check(sum(probs) == 1 and sum(probs[2:]) == probs[0]+probs[2] == F(49, 84),
          "tail stationarity")
    # Coordinates are length, radius, intersection and discovery position.
    forward = (0, 0, 0, 1)
    reverse = (1, 1, 0, -1)
    costs = [(forward, reverse, (0, 0, 1, 1), (0, 0, -1, 1)),
             (forward, reverse, (0, 0, 1, -1), (2, 0, -1, -1)),
             ((1, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (2, 0, -1, 0))]
    late, early, full = [lincomb(list(zip(probs, t))) for t in costs]
    check(tuple(84*x for x in late) == (4, 4, -13, 76), "late client")
    check(tuple(84*x for x in early) == (66, 4, -13, -22), "early client")
    check(tuple(84*x for x in full) == (115, 4, -13, 0), "duration")
    check(late[0]+late[-1] == F(80, 84) > early[0], "late bound")
    check(full[0]-F(80, 84) == F(35, 84), "survivor")
    check(F(49, 84)-full[2] == F(62, 84), "backtracking")
    lines = ((F(80, 84), F(35, 84)), (1, F(22, 84)))
    check(lincomb([(1, lines[0]), (1, (full[1], full[2]))]) == lines[1],
          "radius extrema")
    H = F(295, 84)
    for left, right in lines:
        check(F(13, 4)*left+right == H and F(80, 84) <= left <= 1
              and F(22, 84) <= right <= F(35, 84), "residual geometry")
    check(ratio(F(62, 84)*2*F(119, 84), H) < F(51, 84) == F(22+80, 168),
          "retain credit")
    bound = ratio(H, log_bounds(F(13, 4))[0])
    check(0 < bound < gap < F(303, 100), "one vehicle LP gap")
    check(bound <= F(29795867093, 10**10), "gap display")
    print("One vehicle LP2P gap upper", decimal_upper(bound), "<", gap)


def metric(size, edges):
    d = [[0 if a == b else 10**9 for b in range(size)] for a in range(size)]
    for a, b, w in edges:
        d[a][b] = d[b][a] = w
    for k, a, b in product(range(size), repeat=3):
        d[a][b] = min(d[a][b], d[a][k] + d[k][b])
    for a, b, k in product(range(size), repeat=3):
        check(0 <= d[a][b] == d[b][a] < 10**9 and
              d[a][b] <= d[a][k]+d[k][b], "metric closure")
    return d


def length(d, walk):
    return sum(d[u][v] for u, v in zip(walk, walk[1:]))


def split_test():
    # A branch near the outer sphere and an extra metric shortcut.
    edges = [(0, 1, 990), (1, 2, 8), (1, 3, 10), (1, 4, 5), (0, 5, 800)]
    d = metric(6, edges + [(2, 3, 11), (4, 5, 500)])
    cycle = (0, 1, 2, 1, 3, 1, 4, 1, 0, 5, 0)
    radius = d[0]
    budget = 1000
    low = (1-eta)*budget

    def high(a, b):
        left, right = sorted((radius[a], radius[b]))
        if right < low:
            return 0
        if left >= low:
            return d[a][b]
        return d[a][b]*ratio(right-low, right-left)

    pos = {}
    total = F(0)
    for a, b in zip(cycle, cycle[1:]):
        if a:
            pos.setdefault(a, total)
        total += d[a][b] + surcharge * high(a, b)
    for count in range(1, 6):
        for path in permutations(pos, count):
            walk = (0,) + path
            if length(d, walk) <= budget:
                check(sum(high(a, b) for a, b in zip(walk, walk[1:])) <= eta*budget,
                      "prefix high length")
    for k in (1, 2, 3, 5, 9):
        J = ratio(total, k)
        m = ratio(J, 2*budget)
        cuts = sorted({F(0), J} | {x % J for x in pos.values()})
        own = dict.fromkeys(pos, F(0))
        avg = F(0)
        mass = F(0)
        for a, b in zip(cuts, cuts[1:]):
            prob = ratio(b-a, J)
            mass += prob
            mid = (a+b)*F(1, 2)
            cells = [[] for _ in range(k)]
            for v, x in pos.items():
                arc = (x-mid) % total
                cells[arc // J].append((arc, v))
            for cell in cells:
                clients = tuple(v for x, v in sorted(cell))
                walk = (0,) + clients + (0,)
                route = length(d, walk)
                avg += prob*ratio(route, 2*k)
                for i, v in enumerate(clients, 1):
                    times = length(d, walk[:i+1])+length(d, walk[i:][::-1])
                    check(times == route, "forward and backward")
                    own[v] += prob*ratio(times, 2)
        check(mass == 1 and max(avg, *own.values()) <= budget*price(m),
              "shifted cuts")
    # The open tree walk on a star exactly loses its depth saving upon return.
    star = metric(5, [(0, j, 7) for j in range(1, 5)])
    opened = (0, 1, 0, 2, 0, 3, 0, 4)
    check(length(star, opened) == 2*28-7 and
          star[4][1] == star[4][0]+star[0][1], "star barrier")
    print("Metric split tests passed for five fleet sizes")



def tree_oracle_test():
    # The full set of anchors is guessed on a short path, plus two
    # optional clients by the end. At the common critical price the
    # optional cluster exhausts exactly when its edge becomes tight.
    rho = F(1, 4000000)
    d = metric(4, [(0, 1, 1), (1, 2, rho), (2, 3, rho*F(1, 2))])
    rewards = (0, 0, 2, 1)
    target = 1

    def trace(lam):
        clusters = [{v} for v in range(4)]
        cash = [lam*w for w in rewards]
        edges = list(combinations(range(4), 2))
        load = dict.fromkeys(edges, F(0))
        inactive, tree = [], []
        Y = F(0)
        while len(clusters) > 1:
            owner = {v: i for i, block in enumerate(clusters) for v in block}
            crossed = [(a, b) for a, b in edges if owner[a] != owner[b]]
            tight = [e for e in crossed if load[e] == d[e[0]][e[1]]]
            if tight:
                a, b = tight[0]
                tree.append((a, b))
                left, right = owner[a], owner[b]
                clusters[left].update(clusters[right])
                del clusters[right]
                continue
            active, payers = set(), []
            for i, block in enumerate(clusters):
                if block.intersection({0, 1}):
                    active.add(i)
                else:
                    paid = [v for v in sorted(block) if cash[v] > 0]
                    if paid:
                        active.add(i)
                        payers.append(paid[0])
                    else:
                        inactive.append(frozenset(block))
            rate = {(a, b): int(owner[a] in active)+int(owner[b] in active)
                    for a, b in crossed}
            step = min([cash[v] for v in payers] +
                       [ratio(d[a][b]-load[a, b], rate[a, b])
                        for a, b in crossed if rate[a, b]])
            check(step > 0, "positive trace step")
            Y += step*(len(active)-1)
            for v in payers:
                cash[v] -= step
            for e in crossed:
                load[e] += step*rate[e]
                check(load[e] <= d[e[0]][e[1]], "load constraint")
        S = set(range(4))
        for _ in range(4):
            for block in inactive:
                if sum((a in block) != (b in block) for a, b in tree
                       if a in S and b in S) == 1:
                    S.difference_update(block)
        cost = sum(d[a][b] for a, b in tree if a in S and b in S)
        missing = sum(rewards[v] for v in range(4) if v not in S)
        check(cost <= 2*(Y-lam*missing), "pruning bound")
        return S, Y, tree

    # Growth through time rho/4 has two paying singletons. After merger
    # the cluster must stay active through rho/2, using 3*rho/4 total.
    critical = rho*F(1, 4)
    small, _, _ = trace(critical-rho*F(1, 100))
    large, Y, tree = trace(critical)
    check(small == {0, 1} and large == {0, 1, 2, 3}, "growth bracket")
    cost = sum(d[a][b] for a, b in tree if a != 3 and b != 3)
    lower = 2*(Y-critical*(sum(rewards)-target))
    best = min(length(d, (0,)+seq+(1,)) for k in (1, 2)
               for seq in permutations((2, 3), k)
               if sum(rewards[v] for v in seq) >= target)
    check(cost <= lower + 4*rho and lower <= best and cost <= h*best,
          "weighted overshoot")
    print("Weighted growth, tight cut, closure and overshoot passed")


def lp_tests():
    # Admissible distribution of two full routes. Project to full
    # and difference snapshots and then independently redraw them.
    d = metric(6, [(0, 1, 1), (1, 2, 1), (0, 3, 4), (3, 4, 3),
                   (0, 5, 12), (4, 5, 6)])
    tours = ((0, 1, 2, 3, 4, 5), (0, 3, 4, 1, 2, 5))
    weights = (F(2, 5), F(3, 5))
    times = (F(1), c, c*c, c**3, c**4)
    clients = tuple(range(1, 6))
    arrivals = [{v: length(d, order[:i+1]) for i, v in enumerate(order)}
                for order in tours]
    full = []
    near = []
    for t in times:
        stage, classes = [], []
        for order, visit in zip(tours, arrivals):
            path = tuple(v for v in order if visit[v] <= t)
            u = path[-1]
            is_near = visit[u]-d[0][u] > F(13, 1000)*t
            if not is_near:
                virtual = max(0, F(987, 1000)*t-d[0][u])
                check(visit[u]+virtual <= t, "far completion")
            stage.append(set(path)-{0})
            classes.append(is_near)
        full.append(stage)
        near.append(classes)
    check(any(any(row) for row in near) and any(not all(row) for row in near),
          "both snapshot modes")
    y = [{v: sum(w for w, S in zip(weights, stage) if v in S) for v in clients}
         for stage in full]
    check(all(y[-1][v] == 1 for v in clients), "coverage at horizon")
    for j in range(2, len(times)):
        a, t = times[j-2], times[j]
        b = j-1
        check(t == c*c*a, "pair scale")
        suffix = []
        for l, order in enumerate(tours):
            u = [v for v in order if arrivals[l][v] <= a][-1]
            nodes = tuple(v for v in order if a < arrivals[l][v] <= t)
            budget = t - int(near[j-2][l])*F(13, 1000)*a
            path = (0, u)+nodes if nodes else (0,)
            check(length(d, path) <= budget, "suffix route")
            suffix.append(set(nodes))
        for v in clients:
            success = sum(w for w, S in zip(weights, suffix) if v in S)
            check(success == y[j][v]-y[j-2][v], "LP difference row")
            miss = sum(weights[l]*weights[r] for l, r in product(range(2), repeat=2)
                       if v not in full[b][l] and v not in suffix[r])
            check(miss <= 1-y[j][v]+y[j-2][v]*(1-y[b][v]), "miss under redraw")
            base = sum(weights[l]*weights[r] for l, r in product(range(2), repeat=2)
                       if v not in full[b][l] and v not in full[j][r])
            check(base == 1-y[j][v]-y[b][v]*(1-y[j][v]), "full redraw")
    # Two distinct depots with fractional responsibility for one client.
    line = metric(3, [(0, 1, 1), (1, 2, 1)])
    stages = (1, 2, 4)
    increments = ((F(1, 4), F(1, 4), 0), (0, F(1, 6), F(1, 3)))
    check(sum(map(sum, increments)) == 1, "multi LP partition")
    for depot, inc in zip((0, 2), increments):
        for s, w in zip(stages, inc):
            check(w == 0 or line[depot][1] <= s, "depot feasibility")
    for stop in (1, 2, 4, 8, 16):
        pooled = F(1)
        for inc in increments:
            p = sum(inc)
            misses, step_misses = F(1), F(0)
            for j, s in enumerate(stages):
                if s <= stop:
                    misses *= 1-sum(inc[:j+1])
                count = sum(s <= q <= stop for q in stages)
                step_misses += ratio(inc[j], p)*(1-p)**count
            check(misses <= step_misses, "common jump domination")
            pooled *= misses
        check(0 <= pooled <= 1, "joint miss range")
    # Exact lattice counts for rational fractional log endpoints.
    for den in range(2, 10):
        for start in range(den):
            for stop in range(start, start+4*den):
                counts = [sum(start <= off+j*den < stop for j in range(6))
                          for off in range(den)]
                m, remainder = divmod(stop-start, den)
                check(set(counts) <= {m, m+1} and counts.count(m+1) == remainder,
                      "phase translation")
                for p in (F(1, 4), F(1, 2), F(1)):
                    avg = ratio(sum((1-p)**n for n in counts), den)
                    check(avg == (1-p)**m*(1-ratio(remainder, den)*p), "jump factor")
    print("LP snapshot, virtual end, independent redraw and phase tests passed")


def test_stroll_sequence(d, paths, targets):
    clients = set(range(1, len(d)))
    prepared = list(paths)
    S = [length(d, path) for path in paths]
    H = [F(295, 84)*i for i in targets]
    check(all(S[j] <= S[j+1] for j in range(len(S)-1)), "ordered costs")
    cuts, retained = 0, 0
    for j in range(len(S)-2, -1, -1):
        path = paths[j]
        end = max(i for i, v in enumerate(path) if v in prepared[j+1])
        a = length(d, path[end:])
        m = len(path)-end-1
        if (F(35, 84)*S[j]+S[j+1])*m <= H[j]*a*F(1, 2):
            prepared[j] = path[:end+1]
            cuts += int(m > 0)
        else:
            retained += int(m > 0)
    prev = (0,)
    actual = F(0)
    waiting = clients.copy()
    for path in prepared:
        end = max(i for i, v in enumerate(prev) if v in path)
        offset = path.index(prev[end])
        back = prev[end:][::-1]
        variants = (path, (0,)+path[::-1], back+path[:offset][::-1]+path,
                    back+path[offset+1:]+path[::-1])
        for walk, mass in zip(variants, (31, 4, 18, 31)):
            for v in waiting:
                stop = walk.index(v)+1 if v in walk else len(walk)
                actual += F(mass, 84)*length(d, walk[:stop])
        waiting.difference_update(path)
        prev = path
    check(not waiting and actual <= sum(a*b for a, b in zip(S, H)), "stroll bound")
    return cuts, retained


def gap_tests():
    d = metric(8, [(0, 1, 10), (0, 2, 11), (2, 3, 1), (3, 4, 1),
                   (4, 5, 1), (5, 6, 1), (6, 7, 1)])
    target = F(6)
    lower = target*F(4, 13)
    # First quota chooses node 1. Second chooses the denser branch.
    paths = [(0, 1), (0, 2, 3, 4, 5, 6, 7), (0, 2, 3, 4, 5, 6, 7, 1)]
    targets = (target, lower, lower*F(4, 13))
    cuts, kept = test_stroll_sequence(d, paths, targets)
    check(cuts == 1, "trim case")
    d2 = metric(8, [(0, 1, 1), (0, 2, 11), (2, 3, 1), (3, 4, 1),
                    (4, 5, 1), (5, 6, 1), (6, 7, 1)])
    _, kept = test_stroll_sequence(d2, paths, targets)
    check(kept == 1, "retain case")
    total = 0
    for spacings in product((1, 3), repeat=5):
        d = metric(6, [(0, i, w) for i, w in enumerate(spacings, 1)]
                   + [(1, 2, 1), (3, 4, 1)])
        vertices = tuple(range(1, 6))
        best = [(0,)]
        for size in range(1, 6):
            best.append(min(((0,)+p for p in permutations(vertices, size)),
                            key=lambda p: length(d, p)))
        bound = sum(length(d, p) for p in best)
        optimum = min(sum(length(d, (0,)+p[:k]) for k in range(1, 6))
                      for p in permutations(vertices))
        check(bound <= optimum <= gap*bound, "exact quota integral")
        for initial in (F(5), F(9), F(12)):
            targets = [initial]
            while targets[-1] >= 1:
                targets.append(targets[-1]*F(4, 13))
            sequence = [best[max(0, 5 - (x.numerator // x.denominator))] for x in targets]
            test_stroll_sequence(d, sequence, targets)
            total += 1
    print("Stroll trim, retain and", total, "enumerated sequences passed")


def main():
    files()
    check(max(one, several, depots) < 9 and 2*9 < 32, "metric cap")
    root_test(mu_lower, 1, -1)
    root_test(mu_lower+F(1, 10**16), 1, 1)
    root_test(F(30339, 10000), F(1, 3), -1)
    root_test(F(3034, 1000), F(1, 3), 1)
    single()
    fleet()
    multiple()
    stroll()
    split_test()
    tree_oracle_test()
    lp_tests()
    gap_tests()
    print("Exact rational certificates and finite checks passed")


if __name__ == "__main__":
    main()

