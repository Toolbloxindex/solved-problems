#!/usr/bin/env python3
"""Exact arithmetic certificates for edge-arrival matching schemes."""
import resource
resource.setrlimit(resource.RLIMIT_AS, (235_000_000, 235_000_000))

from fractions import Fraction as Q
from math import comb, factorial, lcm

checks = 0


def require(condition, info="check failed"):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(info)


def plus(a, b):
    c = [0] * max(len(a), len(b))
    for p in (a, b):
        for i, v in enumerate(p):
            c[i] += v
    return c


def scale(a, k):
    return [k * x for x in a]


def times(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return c


def powers(a, n):
    out = [[1]]
    for _ in range(n):
        out.append(times(out[-1], a))
    return out


def series(a, n):
    p = []
    for i, q in enumerate(powers(a, n)):
        p = plus(p, scale(q, Q(1, factorial(i))))
    return p


def integral(p, j=0):
    return sum(Q(x, i + 1 + j) for i, x in enumerate(p))


def denom(rows):
    return lcm(*(x.denominator for p in rows for x in p))


def integers(p, d):
    return [x.numerator * (d // x.denominator) for x in p]


def bernstein(p, n):
    # Output coefficient i is multiplied by binomial(n,i).
    if len(p) > n + 1:
        raise ArithmeticError("degree overflow")
    return [sum(x * comb(n-j, i-j) for j, x in enumerate(p[:i+1]))
            for i in range(n+1)]


def nonnegative(p, degree, label):
    for i, v in enumerate(bernstein(p, degree)):
        require(v >= 0, (label, i, v))


GENERAL = ([1, Q(-3, 5), Q(13, 200), Q(33, 200)], Q(23, 100), Q(486, 1000))
TRIANGLE_FREE = ([Q((-1)**i, factorial(i+1)) for i in range(6)],
                 Q(3, 10), Q(492, 1000))
N, J = 14, 9


def single_variable(a, k, goal):
    w = series([0, -2, 2*k], 13)
    W = integral(w)
    D = integral(times(w, [0, 2, -2*k]))
    B = W + D - goal
    nonnegative(plus(w, [Q(-1, 10)]), 26, "density")
    require(W > 0 and B >= Q(31, 50)*W, "exponential compensation")
    nonnegative(a, 10, "attenuation positive")
    nonnegative(plus([1], scale(a, -1)), 10, "attenuation at most one")
    cap = [Q((-1)**i, factorial(i+1)) for i in range(6)]
    nonnegative(plus(cap, scale(a, -1)), 30, "no-attempt inequality")
    nonnegative(plus([Q(16, 25)], [0]+scale(a, -1)), 20, "geometric tail")
    comp = plus(times(a, series([0, Q(31, 50)], 8)), [-1])
    nonnegative(comp, 1200, "test edge")
    # m[i] = integral_0^1 t^i (2 integral_t^1 w) dt.
    m = [2*integral(w, i+1)/(i+1) for i in range(N+J+2)]
    return B, m


def hazard_rows(a, general):
    # Powers of b, in the Bernstein basis in S = (2s-1)^2.
    # Row h of order n represents the weighted sum of x^n a(x)^(n+1).
    raw = []
    for n, p in enumerate(powers(a, N+1)[1:]):
        raw.append([0]*n + scale(p, Q(25, 9) if n == N else 1))
    L = max(map(len, raw))
    ns = L//2 if general else 0
    u = []
    for j in range(L):
        if general:
            # s^(j+1) + (1-s)^(j+1)
            u.append(bernstein([Q(comb(j+1, 2*i), 2**j)
                                for i in range((j+1)//2+1)], ns))
        else:
            u.append([1])
    d1, d2 = denom(raw), denom(u)
    ur = [integers(p, d2) for p in u]
    hs = [integers(p, d1) for p in raw]
    return d1*d2, [[[x*ur[j][h] for j, x in enumerate(p)] for p in hs]
                   for h in range(ns+1)]


def blocker_rows(a, m, nr):
    # Coefficients in b and r, where y=(1-b)r.  kappa=1+(1-b)(1-2r).
    # First expand in d=1-b, then substitute b. Keep the Bernstein
    # coefficients in r scaled by binomial(nr,i).
    length = J+len(a)+1
    polys = []
    for n in range(N+1):
        p = [[0] for _ in range(length)]
        p[0] = [m[n]]
        for j in range(J+1):
            t = Q((-1)**(j+1), factorial(j+1)) * m[n+j+1]
            for i in range(j+1):
                q = [t * comb(j, i) * comb(i, v) * (-2)**v for v in range(i+1)]
                for h, ah in enumerate(a):
                    ix = 1+h+i
                    p[ix] = plus(p[ix], [0]*h + scale(q, ah))
        polys.append(p)
    d = denom(p for rows in polys for p in rows)
    out = [[] for _ in range(nr+1)]
    for p in polys:
        mat = [bernstein(integers(row, d), nr) for row in p]
        for i, v in enumerate(zip(*mat)):
            out[i].append([(-1)**j * sum(v[h]*comb(h, j) for h in range(j, length))
                           for j in range(length)])
    return d, out


def check_box(spec, general, nr, nb):
    a, k, goal = spec
    B, m = single_variable(a, k, goal)
    dh, hazard = hazard_rows(a, general)
    dr, blocker = blocker_rows(a, m, nr)
    ns = len(hazard)-1
    # Precompute the change-of-basis matrix for b.
    rows = [[comb(nb-j, i-j) for j in range(i+1)] for i in range(nb+1)]
    for h, hp in enumerate(hazard):
        for i, rp in enumerate(blocker):
            p = []
            for u, v in zip(hp, rp, strict=True):
                p = plus(p, times(u, v))
            require(len(p) <= nb+1, "b degree")
            p = scale(p, -B.denominator)
            p[0] += B.numerator * dh * dr * comb(ns, h) * comb(nr, i)
            for j, row in enumerate(rows):
                val = sum(t*x for t, x in zip(row, p))
                require(val >= 0, ("box", general, h, i, j))
    print("RCRS", "general" if general else "triangle-free", ">=", goal,
          "Bernstein degrees", (ns, nr, nb))


def midpoint_split(row):
    # de Casteljau at 1/2, both child rows rescaled by 2^degree.
    n = len(row)-1
    left, right = [], []
    while row:
        left.append(row[0] << (len(row)-1))
        right.append(row[-1] << (len(row)-1))
        row = [a+b for a, b in zip(row, row[1:])]
    if len(left) != n+1:
        raise ArithmeticError("subdivision")
    return left, right[::-1]


def prove_patch(net, depth=0):
    minimum = min(map(min, net))
    if minimum >= 0:
        for row in net:
            for coeff in row:
                require(coeff >= 0, "negative leaf coefficient")
        return 1, depth
    require(depth < 28, "unresolved Bernstein box")
    halves = [midpoint_split(row) for row in net]
    a, d = prove_patch(list(zip(*(p[0] for p in halves))), depth+1)
    b, e = prove_patch(list(zip(*(p[1] for p in halves))), depth+1)
    return a+b, max(d, e)


def patch_certificate(poly):
    # Power basis to ordinary tensor Bernstein coefficients, scaled by a
    # single positive integer (necessary before subdivision).
    n = max(i for i, j in poly)
    m = max(j for i, j in poly)
    den = denom([poly.values()])
    p = [integers([poly.get((i, j), 0) for j in range(m+1)], den)
         for i in range(n+1)]
    c = list(zip(*(bernstein(row, m) for row in p)))
    v = [bernstein(row, n) for row in c]
    norm = lcm(*(comb(n, i) for i in range(n+1)), *(comb(m, j) for j in range(m+1)))
    net = [[x * (norm//comb(m, j)) * (norm//comb(n, i)) for i, x in enumerate(row)]
           for j, row in enumerate(v)]
    return prove_patch(net)


def adversarial_upper():
    h = [Q(x, 10**6) for x in (1958763, -8510327, 21853202, -32976689,
                              26371698, -8541760)]
    phi = [Q(x, 10**6) for x in (0, 11732, 397606, 100994, -721953, 622281)]
    tau = Q(1, 10000)
    nonnegative(h, 5, "nonnegative weights")
    H = integral(h)
    L = H-integral(h, 1)
    require(0 < L < H < 1)
    require(sum(map(abs, phi)) < 2)
    require(sum(i*abs(p) for i, p in enumerate(phi)) < 8)

    # Potential in r,d with x=1-r and y=1-exp(-rd).
    # Approximate phi(y) by expanding phi(1-u) first.
    g = []
    for p, q in zip(phi, powers([1, -1], 5), strict=True):
        g = plus(g, scale(q, p))
    R, T = 26, 10
    err = sum(abs(a)*Q(i**(R+1), factorial(R+1)) for i, a in enumerate(g))
    err += (1+H) * Q(1, factorial(T+1))
    require(err < Q(1, 10**6))
    poly = {(0, 0): tau-err}

    def add(i, j, z):
        poly[i, j] = poly.get((i, j), 0) + z

    for i, a in enumerate(g):
        add(i, 0, a)
        for j in range(R+1):
            add(j, j, -a*Q((-i)**j, factorial(j)))
    for j in range(1, T+1):
        a = Q((-1)**(j+1), factorial(j))
        add(j, j, -a)
        add(j+1, j, a)
        for i, b in enumerate(h):
            add(j, i+j+1, b * Q((-1)**(j+1)*factorial(i), factorial(i+j+1)))
    leaves, depth = patch_certificate(poly)

    K = 1000003
    for i in range(2, 1001):
        require(K % i != 0, "prime modulus")
    require(1001**2 > K)
    u = Q(1, K)
    # Finite errors for K transitions after the initial layer of edges.
    error = 3*u + u*u + u + H*u + (1+8+3*H)*(u+2*u*u) + 4*u
    bound = Q(193, 500)
    require((3-L)*bound > 1+tau+error)
    print("OCRS bipartite (also general) <", bound, "on the finite instance",
          "potential leaves", leaves, "maximum depth", depth)


def triangle_certificate():
    s = Q(379, 1000)
    coarse, fine = Q(1, 7), Q(113, 1000)
    cap = Q(41, 50)
    b = 1-2*s
    base = (1-s)**2 - coarse*b*b
    require(0 < s < Q(1, 2) and base > 0)
    require(Q(1, 2)/(3+Q(1, 2)) <= coarse)
    require(1-3*s/2 > 0 and s*(1-s/2) <= cap*base)
    require(cap**2/2 <= fine*(1+2*cap+cap**2/2))
    require((1-s)**2 - fine*b*b >= s)
    print("Stationary OCRS triangle-free >=", s)


def exponential_bounds(x, n=20):
    require(-2 <= x <= 2)
    t = sum(x**i/Q(factorial(i)) for i in range(n+1))
    v = abs(x)**(n+1)/factorial(n+1)/(1-abs(x)/(n+2))
    return t-v, t+v


def literature_checks():
    # Theorem 3 and 4 constants of MacRury, Ma and Grammel, v2.
    l, u = exponential_bounds(Q(1))
    for den, num, neg, lo, hi in [
        (lambda e: 4*e**2, lambda e: e**2+e**4+20*e, lambda e: 4*e**3+22,
         474035344, 474035345),
        (lambda e: 2*e**6, lambda e: e**6+e**4, lambda e: 42+4*e**2,
         478982568, 478982569)]:
        require(Q(lo, 10**9) < (num(l)-neg(u))/den(u))
        require((num(u)-neg(l))/den(l) < Q(hi, 10**9))
    for general, a, b in [(True, 389538053, 389538054), (False, 392935318, 392935319)]:
        def lhs(c, side):
            t = 2-1/c if general else c-1
            return 1-2*c-c*exponential_bounds(t)[side]
        require(lhs(Q(a, 10**9), 1) > 0 and lhs(Q(b, 10**9), 0) < 0)


def edge_mask(u, v):
    return (1 << u) | (1 << v)


def is_triangle_free(edges):
    return all((f ^ g) not in edges for i, f in enumerate(edges)
               for g in edges[:i] if f & g)


def complete(n, edges, xs):
    out = list(edges) + [e << n for e in edges]
    p = list(xs)*2
    for v in range(n):
        d = 1-sum(x for e, x in zip(edges, xs) if e & (1 << v))
        require(0 <= d <= 1)
        if d:
            out.append(edge_mask(v, v+n))
            p.append(d)
    require(len(set(out)) == len(out))
    for v in range(2*n):
        require(sum(x for e, x in zip(out, p) if e & (1 << v)) == 1)
    require(is_triangle_free(out) == is_triangle_free(edges))
    return out, p


def proposals(xs, a):
    return [x*sum(c*x**j for j, c in enumerate(a)) for x in xs]


def ordered_dp(edges, p):
    # Independent check on raw graphs via the next uniformly random edge.
    from functools import lru_cache

    @lru_cache(None)
    def visit(remaining, taken):
        if not remaining:
            return (Q(0),)*len(edges)
        vals = [Q(0)]*len(edges)
        for i, e in enumerate(edges):
            if remaining & (1 << i):
                rest = remaining ^ (1 << i)
                q = Q(0) if taken & e else p[i]
                vals[i] += q
                for j, v in enumerate(visit(rest, taken)):
                    vals[j] += (1-q)*v
                if q:
                    for j, v in enumerate(visit(rest, taken | e)):
                        vals[j] += q*v
        return tuple(v/remaining.bit_count() for v in vals)

    answer = visit((1 << len(edges))-1, 0)
    visit.cache_clear()
    return list(answer)


def time_dp(n, edges, p):
    # First proposal among free vertices after t, unnormalized.
    cache = {}

    def visit(mask):
        if mask in cache:
            return cache[mask]
        ids = [i for i, e in enumerate(edges) if (mask & e) == e]
        out = {i: [] for i in ids}
        for i in ids:
            incident, all_others = [p[i]], [p[i]]
            for j in ids:
                if i != j:
                    term = [1, -p[j]]
                    all_others = times(all_others, term)
                    if edges[i] & edges[j]:
                        incident = times(incident, term)
            out[i] = plus(out[i], all_others)
            for j, v in visit(mask ^ edges[i]).items():
                out[j] = plus(out[j], times(incident, v))
        for i, v in out.items():
            out[i] = [integral(v)]+[-Q(x, j+1) for j, x in enumerate(v)]
        cache[mask] = out
        return out

    ans = visit((1 << n)-1)
    return [ans[i][0] for i in range(len(edges))]


def gibbs_check(n, edges):
    # Choose rational activities first and derive the input from the marginals.
    delta = max(sum(bool((1 << v) & e) for e in edges) for v in range(n))
    w = Q(1, 2*delta)
    target = Q(379, 1000) if is_triangle_free(edges) else Q(733, 2000)
    mu = {0: Q(1)}
    for i, e in enumerate(edges):
        for state, mass in list(mu.items()):
            if all(not (e & f) or not (state & (1 << j))
                   for j, f in enumerate(edges)):
                mu[state | (1 << i)] = mass*w
    Z = sum(mu.values())
    mu = {s: v/Z for s, v in mu.items()}
    xs = [sum(v for s, v in mu.items() if s & (1 << i))/target
          for i in range(len(edges))]
    for j in range(n):
        require(sum(x for e, x in zip(edges, xs) if e & (1 << j)) <= 1)
    for i, x in enumerate(xs):
        bit = 1 << i
        coin = w/((1+w)*x)
        require(0 <= coin <= 1)
        dist = {s: Q(0) for s in mu}
        for state, mass in mu.items():
            base = state & ~bit
            prob = x*coin if (base | bit) in mu else Q(0)
            dist[base] += (1-prob)*mass
            if prob:
                dist[base | bit] += prob*mass
        require(dist == mu, "Gibbs update")


def examples():
    from itertools import combinations
    for name, n, pairs, d in [
        ("P3", 3, [(0, 1), (1, 2)], 2),
        ("P4", 4, [(0, 1), (1, 2), (2, 3)], 2),
        ("K3", 3, list(combinations(range(3), 2)), 2),
        ("C4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2),
        ("K4", 4, list(combinations(range(4), 2)), 3),
        ("K2,2", 4, [(i, j) for i in range(2) for j in (2, 3)], 3),
        ("K2,3", 5, [(i, j) for i in range(2) for j in (2, 3, 4)], 3),
        ("K2", 2, [(0, 1)], 1)]:
        edges = [edge_mask(i, j) for i, j in pairs]
        xs = [Q(1, d)]*len(edges)
        if name == "P4":
            xs = [Q(9, 10), Q(1, 10), Q(4, 5)]
        ext, probs = complete(n, edges, xs)
        gibbs_check(n, edges)
        for spec in (GENERAL, TRIANGLE_FREE):
            if spec == TRIANGLE_FREE and not is_triangle_free(edges):
                continue
            a, _, goal = spec
            p = proposals(xs, a)
            require(ordered_dp(edges, p) == time_dp(n, edges, p), name)
            final = time_dp(2*n, ext, proposals(probs, a))
            for v, x in zip(final, probs, strict=True):
                require(goal*x <= v <= x, name)
        print(name, "exact state checks passed")


def peak_rss():
    # Linux ru_maxrss may include a large launcher's memory before exec.
    try:
        with open("/proc/self/status", "r", encoding="ascii") as status:
            for line in status:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1])
    except OSError:
        pass
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss


def main():
    literature_checks()
    triangle_certificate()
    examples()
    adversarial_upper()
    check_box(GENERAL, True, 40, 85)
    check_box(TRIANGLE_FREE, False, 120, 110)
    print(checks, "checks, 0 failures, peak RSS (KiB)", peak_rss())


if __name__ == "__main__":
    main()
