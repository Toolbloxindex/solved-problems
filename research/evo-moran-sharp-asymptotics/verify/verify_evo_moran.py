#!/usr/bin/env python3
"""Exact certificates for RESULT.md. Python 3.10+, standard library only.

Run with no arguments to check all orders 20 through 500 and the small graphs.
All Markov calculations use integers, polynomial identities and Fraction.
For the large graphs, check the exact kernels on all count vectors and
certify rational enclosures and interval comparisons with the clique.
Use --csv and --amp-csv to write the order-by-order certificates.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, pairwise, permutations
from math import comb, factorial, gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("Run without -O so that verification checks execute.")


# Integer and rational linear algebra


def solve(rows, rhs):
    """Sparse exact solve. Rows are integer dictionaries. Check the answer too."""
    n = len(rows)
    assert len(rhs) == n
    # Eliminate a vertex of least current degree first to keep the rows sparse.
    links = [set(row) - {i} for i, row in enumerate(rows)]
    todo = set(range(n))
    order = []
    while todo:
        j = min(todo, key=lambda x: (len(links[x]), x))
        order.append(j)
        todo.remove(j)
        current = links[j] & todo
        for i in current:
            links[i].update(current)
            links[i].discard(j)
            links[i].discard(i)
    position = {j: i for i, j in enumerate(order)}
    mat = [{position[j]: a for j, a in rows[i].items()} for i in order]
    for j, i in enumerate(order):
        mat[j][n] = rhs[i]
    # The systems here have positive pivots (absorbing chains or positive Gram matrices).
    # GCD reduction after each pivot avoids large intermediate denominators.
    for j in range(n):
        pivot = mat[j]
        p = pivot[j]
        assert p > 0
        for i in range(j + 1, n):
            row = mat[i]
            q = row.get(j, 0)
            if not q:
                continue
            g = gcd(p, q)
            a, b = p // g, q // g
            for k, v in row.items():
                row[k] = a * v
            for k, v in pivot.items():
                row[k] = row.get(k, 0) - b * v
            del row[j]
            g = gcd(*row.values())
            assert g
            mat[i] = {k: v // g for k, v in row.items() if v}
    # Use one common denominator throughout back substitution. Increase
    # it only by the minimal factor needed to keep the new numerator integral.
    den, x = 1, [0] * n
    for j in reversed(range(n)):
        row = mat[j]
        z = den * row.get(n, 0) - sum(v * x[k] for k, v in row.items() if j < k < n)
        common = gcd(z, row[j])
        x[j] = z // common
        factor = row[j] // common
        if factor > 1:
            den *= factor
            for k in range(j + 1, n):
                x[k] *= factor
    x = [x[position[i]] for i in range(n)]
    for row, b in zip(rows, rhs):
        assert sum(v * x[k] for k, v in row.items()) == b * den
    return [F(v, den) for v in x]


# Section 3. Suppressor graphs


def base(h, B, C):
    q = B * C
    return q**h + sum(q ** (h + 1) // B**i for i in range(h + 1)) + B * C ** (h + 1)


def parameters(n):
    """Fitness-independent sequence from (11)."""
    h = 2
    assert n >= base(2, 2, 1)
    while base(h + 1, h ** (h + 1), h) <= n:
        h += 1
    C = h - 1
    lo = max(2, C**h)
    hi = 2 * lo
    while base(h, hi, C) <= n:
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if base(h, mid, C) <= n:
            lo = mid
        else:
            hi = mid
    B = lo
    L = (B * C) ** (h + 1) + n - base(h, B, C)
    return h, B, C, L


def graph(h, B, C, L):
    """Construct the actual simple graph from (5) and (6), without lumping."""
    q = B * C
    assert h >= 1 and B >= 2 and C >= 1 and L >= q ** (h + 1)
    sizes = [q**h, L] + [q ** (h + 1) // B**i for i in range(1, h + 1)]
    sizes.append(sizes[-1])
    layers = []
    start = 0
    for s in sizes:
        layers.append(range(start, start + s))
        start += s
    adj = [set() for _ in range(start)]

    def edge(v, u):
        assert v != u and u not in adj[v] and v not in adj[u]
        adj[v].add(u)
        adj[u].add(v)

    for v in layers[0]:
        for u in layers[1]:
            edge(v, u)
    for i in range(h):
        left, right = layers[i + 1 : i + 3]
        f = (q ** (h - i - 1) if i + 1 < h else B) // B
        for x, v in enumerate(left):
            for j in range(f):
                edge(v, right[(f * x + j) % len(right)])
    for v, u in zip(layers[-2], layers[-1]):
        edge(v, u)

    assert start == base(h, B, C) + L - q ** (h + 1)
    for left, right in pairwise(layers):
        assert all(any(v in left for v in adj[u]) for u in right)
    return layers, adj


def twin_blocks(n):
    """Independent twin blocks for the exact order-n kernel, 20 <= n <= 500.

    Kinds 0..4 are the hub, bulk, first parent, second parent and leaf layers.
    The two indices (branch, group) describe the two levels of stars.
    """
    h, B, C, L = parameters(n)
    assert h == 2 and C == 1
    (hub, bulk, parent, branch, leaf), adj = graph(h, B, C, L)
    assert len(adj) == n and len(parent) == B * B
    blocks = [tuple(hub)]
    name = [(0, -1, -1)]
    for j, v in enumerate(parent):
        blocks.append(tuple(bulk[j :: B * B]))
        name.append((1, j % B, j))
        blocks.append((v,))
        name.append((2, j % B, j))
    for j, (v, u) in enumerate(zip(branch, leaf)):
        blocks.extend([(v,), (u,)])
        name.extend([(3, j, -1), (4, j, -1)])
    who = {v: i for i, group in enumerate(blocks) for v in group}
    assert sorted(who) == list(range(n)) and sum(map(len, blocks)) == n
    size = list(map(len, blocks))
    near = []
    deg = []
    for i, group in enumerate(blocks):
        neighbors = adj[group[0]]
        assert all(adj[v] == neighbors for v in group)
        link = sorted({who[v] for v in neighbors})
        assert i not in link
        assert {u for k in link for u in blocks[k]} == neighbors
        near.append(link)
        deg.append(len(neighbors))
    assert all(i in near[k] for i, link in enumerate(near) for k in link)
    # A branch profile records the multiset of sizes of its bulk groups.
    profiles = [
        tuple(sorted(size[i] for i, (kind, b, _) in enumerate(name) if kind == 1 and b == j))
        for j in range(B)
    ]
    kind_id = []
    for kind, b, j in name:
        kind_id.append((kind, profiles[b] if b >= 0 else (), size[2 * j + 1] if j >= 0 else 0))
    if n == 20:
        count = 1
        for c in size:
            count *= c + 1
        assert count == 103680 and sum(map(len, adj)) == 2 * 46
        assert [len(adj[v]) for v in range(20)] == [8] * 4 + [5] * 8 + [3] * 6 + [1] * 2
    return size, near, deg, name, kind_id


# Section 8. Pair chain, symbolic score and full count-state kernel


def pair_certificate(blocks, depth=None):
    """Solve the exact two-lineage Poisson equation for the neutral derivative."""
    size, near, deg, name, typ = blocks
    m = len(size)
    n = sum(size)
    unit = lcm(*deg)
    rates = [unit // d for d in deg]
    temp = [sum(size[j] * rates[j] for j in adj) for adj in near]
    ids = {}
    key = [[-1] * m for _ in range(m)]
    pairs = []
    mult = Counter()
    for i in range(m):
        for j in range(i, m):
            num = size[i] * size[j] if i != j else comb(size[i], 2)
            if not num:
                continue
            # Distinct vertices in blocks i, j. Identify all relabelings
            # preserving branch and group incidence.
            a, b = sorted((typ[i], typ[j]))
            sig = (a, b, name[i][1] == name[j][1], name[i][2] == name[j][2])
            label = ids.setdefault(sig, len(ids))
            key[i][j] = key[j][i] = label
            pairs.append((i, j, label))
            mult[label] += num
    assert sum(mult.values()) == comb(n, 2)
    rows = [None] * len(ids)
    rhs = [None] * len(ids)
    for i, j, label in pairs:
        row = {label: temp[i] + temp[j]}
        for v, u in ((i, j), (j, i)):
            for k in near[v]:
                # Jump to the other lineage itself is killing (coalescence).
                count = size[k] - (k == u)
                if count:
                    dest = key[k][u]
                    assert dest >= 0
                    row[dest] = row.get(dest, 0) - count * rates[k]
        goal = unit if j in near[i] else 0
        if rows[label] is None:
            rows[label], rhs[label] = row, goal
        else:
            # Check strong lumpability for every pair of twin blocks.
            assert rows[label] == row and rhs[label] == goal
    if depth is not None:
        compare_pair_classes(*depth, ids, rows, unit)
    z = solve(rows, rhs)
    assert min(z) > 0
    # K_i = sum_{u != v} z_{vu}/d_u for any v in block i.
    # Use one common denominator to keep all sums integral.
    den = lcm(*(v.denominator for v in z))
    ints = [v.numerator * (den // v.denominator) for v in z]
    kz = [0] * m
    for i, j, label in pairs:
        kz[i] += (size[j] - (i == j)) * rates[j] * ints[label]
        if i != j:
            kz[j] += size[i] * rates[i] * ints[label]
    W0 = sum(s * r for s, r in zip(size, rates))
    slope = F(sum(s * r * k for s, r, k in zip(size, rates, kz)), n * unit * W0 * den)
    return len(z), slope, F(max(kz), unit * den)


def det(matrix):
    """Integer determinant with fraction-free Bareiss elimination."""
    a = [list(row) for row in matrix]
    n = len(a)
    sign, old = 1, 1
    for j in range(n - 1):
        if not a[j][j]:
            k = next((k for k in range(j + 1, n) if a[k][j]), None)
            if k is None:
                return 0
            a[j], a[k] = a[k], a[j]
            sign = -sign
        row = a[j]
        p = row[j]
        for i in range(j + 1, n):
            curr = a[i]
            q = curr[j]
            for k in range(j + 1, n):
                curr[k], rem = divmod(p * curr[k] - q * row[k], old)
                assert rem == 0
        old = p
    return sign * a[-1][-1]


def interpolate(values):
    """Integer polynomial, low coefficients first, from its values at 0,1,..."""
    p, basis = [0] * len(values), [1]
    fact = 1
    for k in range(len(values)):
        a, rem = divmod(values[0], fact)
        assert rem == 0
        for j, v in enumerate(basis):
            p[j] += a * v
        values = [b - a for a, b in pairwise(values)]
        basis = [a - k * b for a, b in zip([0] + basis, basis + [0])]
        fact *= k + 1
    return p


def poly_value(p, r):
    ans = 0
    for a in reversed(p):
        ans = ans * r + a
    return ans


def basic_matrix(blocks):
    """Exact type quotient of the single-walk equation t = r P t up to Z."""
    size, near, deg, _name, typ = blocks
    types = sorted(set(typ))
    normal = [t for t in types if t[0] != 4]
    labels = [normal.index(t) if t[0] != 4 else len(normal) for t in typ]
    m = len(normal)
    d = lcm(*deg)
    rates = [None] * m
    for i, adj in enumerate(near):
        a = labels[i]
        if a == m:
            assert deg[i] == 1
            continue
        row = [0] * (m + 1)
        for j in adj:
            row[labels[j]] += size[j] * (d // deg[j])
        g = gcd(*row)
        row = [v // g for v in row]
        if rates[a] is not None:
            assert rates[a] == row
        rates[a] = row
    return labels, rates


def symbolic_labels(blocks, q, r):
    """Cramer polynomials over Z[r] with a coefficient-by-coefficient check."""
    labels, rates = basic_matrix(blocks)
    m = len(rates)
    values = [[] for _ in range(m + 1)]
    for x in range(m + 1):
        a = [[(i == j) * sum(row) - x * row[j] for j in range(m)] for i, row in enumerate(rates)]
        values[m].append(det(a))
        for j in range(m):
            saved = [row[j] for row in a]
            for i, row in enumerate(a):
                row[j] = x * rates[i][m]
            values[j].append(det(a))
            for i, row in enumerate(a):
                row[j] = saved[i]
    p = [interpolate(v) for v in values]
    assert p[m][0] > 0
    # Degree <= m by multilinearity of the determinant. Check degree m+1 too
    # after substitution, including the boundary numerator p[m] for a leaf.
    for i, row in enumerate(rates):
        for k in range(m + 2):
            left = sum(row) * p[i][k] if k <= m else 0
            right = sum(v * f[k - 1] for v, f in zip(row, p)) if k else 0
            assert left == right
    assert all(sum(f) == sum(p[m]) > 0 for f in p)

    def evaluate(x):
        values = [poly_value(f, x) for f in p]
        assert all(v > 0 for v in values)
        t = [values[j] / values[m] for j in labels]
        assert all(isinstance(v, F) and v >= 1 for v in t)
        return t

    return evaluate(q), evaluate(r)


def check_mixed_paths(blocks, q, Q, labels_1, labels_2):
    """Sections 7.6 and 7.7 with two concrete fitnesses and score types.

    Aggregate conductance between types. Positivity, row balance, the
    switch charge and the path cost inequality are checked separately.
    """
    size, near, degree, name, typ = blocks
    lam = (1 + 1 / q) / 2
    assert 1 < lam * q < q < Q
    types = sorted(set(typ))
    pos = [types.index(t) for t in typ]
    m = len(types)
    d, count, t, u = [None] * m, [0] * m, [None] * m, [None] * m
    conductance = Counter()
    for i, a in enumerate(pos):
        low, high = (labels_1[i], labels_2[i]) if name[i][0] != 4 else (F(0), F(0))
        if d[a] is not None:
            assert (d[a], t[a], u[a]) == (degree[i], low, high)
        d[a], t[a], u[a] = degree[i], low, high
        count[a] += size[i]
        for j in near[i]:
            conductance[a, pos[j]] += F(size[i] * size[j], degree[i] * degree[j])
    assert all(v == conductance[b, a] for (a, b), v in conductance.items())
    data = []
    weights = (lam, F(1), F(1, 2), F(49999, 100000), F(50001, 100000))
    for weight in weights:
        ratio = {
            (a, b): weight * q * t[b] / t[a] + (1 - weight) * Q * u[b] / u[a]
            for a, b in conductance
            if t[a]
        }
        live = {(a, b): conductance[a, b] * (1 - y) for (a, b), y in ratio.items() if y < 1}
        B = [F(0)] * m
        score = [F(0)] * m
        for (a, b), value in ratio.items():
            score[a] += conductance[a, b] * (1 - value)
            if value < 1:
                assert t[a] > weight * q * t[b]
                B[a] += live[a, b]
            if t[b]:
                assert value * ratio[b, a] >= (weight * q + (1 - weight) * Q) ** 2
        assert min(score) >= 0
        data.append((ratio, live, B))
    limit = sum(F(c, deg) * max(1, x) for c, deg, x in zip(count, d, t))
    # Do not divide by the starting mass until the end. Equivalently
    # every bound is multiplied by B_*.
    for switch in (1, 2):
        mass = [B0 if tag[0] == 1 else F(0) for B0, tag in zip(data[0][2], types)]
        assert sum(mass) > 0
        changed = 0
        for step in range(1, m + 1):
            ratio, live, B = data[int(step > switch)]
            nxt, _, next_B = data[int(step >= switch)]
            arrival = [F(0)] * m
            cost = F(0)
            for (a, b), v in live.items():
                carried = mass[a] * v / B[a]
                assert 0 <= carried <= v
                cost += carried * d[a] * max(1, t[b]) / d[b]
                if not t[b]:
                    continue
                G = (nxt[b, a] - 1) / (1 - ratio[a, b])
                p = lam * q if step == switch else (q if step > switch else lam * q + (1 - lam) * Q)
                # Equivalent for G>1 to G >= (p+sqrt(p^2-1))^2.
                assert G > 1 and (G + 1) ** 2 >= 4 * p * p * G
                arrival[b] += carried * G
                if carried and step == switch:
                    changed += 1
            assert cost <= limit and all(x <= y for x, y in zip(arrival, next_B))
            mass = arrival
            if not any(mass):
                break
        assert changed and not any(mass)
    return adaptive_paths(data[2:], weights[2:], q, Q, d, t, u, types, limit)


def adaptive_paths(data, weights, p, P, d, t, u, types, limit):
    """Check a changing mixture and the per-history bound of Section 7.7.

    This is a finite test of the identities. Truncation uses a factor of
    two, and the next weight depends on the truncated product so far.
    """
    factor = F(100, 97)
    charges = []
    for weight, (s, live, _) in zip(weights, data):
        charge = {}
        for (v, w), out in live.items():
            if not t[w]:
                continue
            G = (s[w, v] - 1) / (1 - s[v, w])
            a, b = t[v] / t[w], u[v] / u[w]
            effective = weight * p + (1 - weight) * P
            assert G > 1 and (1 + G) ** 2 >= 4 * effective**2 * G
            assert weight * p * (a + G / a) + (1 - weight) * P * (b + G / b) == G + 1
            charge[v, w] = min(2, G)
        charges.append(charge)
        for ns, _, nB in data:
            arrivals = Counter()
            for (v, w), G in charge.items():
                assert s[w, v] - 1 <= factor * (ns[w, v] - 1)
                arrivals[w] += live[v, w] * G
            assert all(value <= factor * nB[w] for w, value in arrivals.items())
    # Keep path probabilities multiplied by the initial normalization.
    prob = Counter()
    for v, (tag, initial) in enumerate(zip(types, data[0][2])):
        if tag[0] == 1 and initial:
            prob[(0,), v, F(1)] = initial
    norm = sum(prob.values())
    assert norm > 0
    stopped = F(0)
    split = False
    for step in range(1, len(types) + 1):
        next_prob = Counter()
        edge_mass = Counter()
        costs = Counter()
        for (history, v, prod), mass in prob.items():
            j = history[-1]
            _, live, B = data[j]
            assert B[v] > 0 and len(history) == step
            for (a, w), out in live.items():
                if a != v:
                    continue
                push = mass * out / B[v]
                edge_mass[history, v, w] += prod * push
                costs[history] += prod * push * d[v] * max(1, t[w]) / d[w]
                if not t[w]:
                    stopped += push
                    continue
                updated = prod * charges[j][v, w]
                choice = 1 if updated < F(19, 10) else 2
                next_prob[history + (choice,), w, updated] += push
        for (history, v, w), value in edge_mass.items():
            assert value <= factor ** (step - 1) * data[history[-1]][1][v, w]
        assert max(costs.values()) <= factor ** (step - 1) * limit
        prob = next_prob
        assert stopped + sum(prob.values()) == norm
        if not prob:
            break
        if len({history for history, _, _ in prob}) > 1:
            split = True
    assert stopped == norm and not prob
    return split


def kernel_certificate(blocks, t, r):
    """Verify all transient Bellman residuals by sparse polynomial identities.

    x_i counts mutant twins in block i. After multiplying transition
    probabilities by total fitness and unit=lcm(degrees), each oriented
    block edge i->j contributes
       r * rate_i * x_i * (size_j-x_j)    to increasing x_j,
           rate_i * (size_i-x_i) * x_j    to decreasing x_j.
    The two same-type products are the holding contributions. The tests
    below compare every coefficient (linear, quadratic) at 1 and at r.
    The kernel and residuals for fixed t are affine in fitness, so this
    checks the whole interval symbolically as well as at the rational r.
    """
    size, near, deg, name, _ = blocks
    unit = lcm(*deg)
    rate = [unit // d for d in deg]
    den = lcm(*(v.denominator for v in t))
    ints = [v.numerator * (den // v.denominator) for v in t]
    # w0 is the per-vertex score with denominator unit*den.
    w0 = [u * a for u, a in zip(ints, rate)]
    for i, (k, _, _) in enumerate(name):
        if k == 4:
            assert w0[i] == unit * den
        assert sum(size[j] for j in near[i]) == deg[i]

    for fitness in (F(1), r):
        a, b = fitness.numerator, fitness.denominator
        constant, linear, quadratic = 0, [0] * len(size), Counter()
        drift, internal = [0] * len(size), Counter()
        for i, adj in enumerate(near):
            for j in adj:
                up, down = a * rate[i], b * rate[i]
                # Birth to a different type, with the factor b*unit removed
                # from denominators. Each quadratic monomial is x_i*x_j.
                ij = (min(i, j), max(i, j))
                linear[i] += up * size[j]
                linear[j] += down * size[i]
                quadratic[ij] -= up + down
                drift[i] += up * size[j] * w0[j]
                drift[j] -= down * size[i] * w0[j]
                internal[ij] += down * w0[j] - up * w0[j]
                # Holding steps, both mutants or both residents.
                constant += down * size[i] * size[j]
                linear[i] -= down * size[j]
                linear[j] -= down * size[i]
                quadratic[ij] += up + down
        assert constant == b * unit * sum(size)
        assert linear == [(a - b) * unit] * len(size)
        assert not any(quadratic.values())
        for i, adj in enumerate(near):
            # Independent cut formula for the negative linear part.
            single = sum(size[j] * rate[i] * rate[j] * (b * ints[i] - a * ints[j]) for j in adj)
            assert drift[i] == -single
            if name[i][0] != 4:
                assert single >= 0
                if fitness == r:
                    assert single == 0
            for j in adj:
                if i < j:
                    value = -(a - b) * rate[i] * rate[j] * (ints[i] + ints[j])
                    assert internal[i, j] == value <= 0
    return F(sum(v * s for v, s in zip(w0, size)), den * unit * sum(size))


# Sections 1 and 8. Small graphs and independent forward solves


def adjacency(n, edges):
    a = [set() for _ in range(n)]
    for i, j in edges:
        assert i != j
        a[i].add(j)
        a[j].add(i)
    return a


def connected_graphs(n):
    """Cover every labeled simple graph exactly once up to isomorphism."""
    edges = list(combinations(range(n), 2))
    loc = {e: k for k, e in enumerate(edges)}
    seen = set()
    for mask in range(1 << len(edges)):
        if mask in seen or mask.bit_count() < n - 1:
            continue
        selected = [e for k, e in enumerate(edges) if mask >> k & 1]
        a = adjacency(n, selected)
        reach = {0}
        for _ in range(n - 1):
            reach |= {u for i in reach for u in a[i]}
        if len(reach) != n:
            continue
        automorphisms = []
        for perm in permutations(range(n)):
            image = sum(1 << loc[tuple(sorted((perm[i], perm[j])))] for i, j in selected)
            seen.add(image)
            if image == mask:
                automorphisms.append(perm)
        yield a, automorphisms


def bd_small(a, autos):
    """Integer coefficients of the complete absorbing system, using orbits."""
    n = len(a)
    full = (1 << n) - 1
    transient = []
    where = {}
    for mask in range(1, full):
        if mask in where:
            continue
        k = len(transient)
        transient.append(mask)
        for perm in autos:
            image = sum(1 << perm[i] for i in range(n) if mask >> i & 1)
            assert where.setdefault(image, k) == k
        assert mask in where
    unit = lcm(*map(len, a))
    m = len(transient)
    # Column m stores the RHS due to jumps to the all-mutant state.
    mats = [[[0] * (m + 1) for _ in range(m)] for _ in range(2)]
    for i, mask in enumerate(transient):
        for v, adj in enumerate(a):
            mutant = mask >> v & 1
            row = mats[mutant][i]
            w = unit // len(adj)
            for u in adj:
                if mask >> u & 1 == mutant:
                    continue
                dest = mask ^ (1 << u)
                row[i] += w
                if dest == full:
                    row[m] += w
                elif dest:
                    row[where[dest]] -= w
    starts = [0] * m
    for v in range(n):
        starts[where[1 << v]] += 1
    return mats, starts


def evaluate_system(mats, r):
    # Return the integer augmented matrix scaled by the denominator.
    return [[r.denominator * x + r.numerator * y for x, y in zip(a, b)] for a, b in zip(*mats)]


def fixation_small(mats, starts, r):
    aug = evaluate_system(mats, r)
    x = solve(
        [{k: v for k, v in enumerate(row[:-1]) if v} for row in aug], [row[-1] for row in aug]
    )
    return sum(c * y for c, y in zip(starts, x)) / sum(starts)


def convolve(a, b):
    p = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            p[i + j] += u * v
    return p


def clique_checks():
    """Compare the symbolic Bd and dB birth-death ratios and their sums."""
    for n in range(2, 501):
        # z=1/r. Sum (n-1)*z^j + j*(z^(j-1)-z^j), no division
        # and a zero coefficient on the formal negative power at j=0.
        db = [n - 1] * n
        for j in range(1, n):
            db[j - 1] += j
            db[j] -= j
        assert db == [n] * (n - 1) + [0]
        # At neutrality the Bd denominator is sum z^j. Differentiate it
        # through z=1/r at r=1 to get the clique slope.
        assert F(sum(range(n)), n * n) == F(n - 1, 2 * n)
    print("Clique polynomial identities for Bd and dB: 499 PASS")


def small_certificate(verbose=False):
    """Recheck the known minimum, including uniqueness at order six."""
    counts = []
    for n in range(2, 7):
        total = 0
        below = []
        for adj, autos in connected_graphs(n):
            total += 1
            mats, starts = bd_small(adj, autos)
            # One fitness suffices to exclude a graph from being universal.
            r = F(1000)
            p = fixation_small(mats, starts, r)
            if p < (1 - 1 / r) / (1 - 1 / r**n):
                below.append((adj, mats, starts))
        counts.append(total)
        if n < 6:
            assert not below
    assert counts == [1, 2, 6, 21, 112] and len(below) == 1
    adj, mats, starts = below[0]
    core = {i for i in range(6) if len(adj[i]) == 4}
    extra = set(range(6)) - core
    assert len(core) == 4 and all(core - {i} <= adj[i] for i in core)
    a, b = sorted(extra)
    assert a in adj[b] and len(adj[a]) == len(adj[b]) == 3
    assert (adj[a] & core) | (adj[b] & core) == core

    # x=r-1. If A h = b, then det([[A,b],[-starts,0]]) =
    # det(A) * starts.h. Both determinants have degree at most m.
    m = len(starts)
    assert m == 19
    bottom = [-v for v in starts] + [0]
    den, num = [], []
    for x in range(m + 1):
        a = evaluate_system(mats, x + 1)
        den.append(6 * det([row[:-1] for row in a]))
        num.append(det(a + [bottom]))
    D, P = interpolate(den), interpolate(num)
    assert D[0] > 0 and min(D) >= 0
    p5 = [comb(5, j) for j in range(6)]
    series = [comb(6, j + 1) for j in range(6)]
    diff = [u - v for u, v in zip(convolve(D, p5), convolve(P, series))]
    assert diff[0] == 0 and all(v >= 0 for v in diff) and diff[1] > 0
    # A separate exact rational solve away from the interpolation nodes.
    assert F(poly_value(P, F(2, 3)), poly_value(D, F(2, 3))) == fixation_small(
        mats, starts, F(5, 3)
    )
    if verbose:
        print("ell_6 gap coefficients in ascending powers of r-1, common gcd removed")
        print([x // gcd(*diff) for x in diff])
    print("Small graphs:", counts, "minimum 6, unique ell_6, exact polynomial PASS")


def derivative_crosscheck():
    """Compare the pair method with the full neutral Dirichlet derivative."""
    tested = 0
    for n in range(2, 6):
        for adj, autos in connected_graphs(n):
            mats, starts = bd_small(adj, autos)
            aug = evaluate_system(mats, F(1))
            rows = [{k: v for k, v in enumerate(row[:-1]) if v} for row in aug]
            h = solve(rows, [row[-1] for row in aug])
            assert sum(v * c for v, c in zip(h, starts)) == 1
            rhs = [row[-1] - sum(a * v for a, v in zip(row[:-1], h)) for row in mats[1]]
            unit = lcm(*(v.denominator for v in rhs))
            grad = solve(rows, [int(v * unit) for v in rhs])
            direct = sum(v * c for v, c in zip(grad, starts)) / (n * unit)
            # Distinct names give the uncompressed pair chain.
            tags = [(k, 0, 0) for k in range(n)]
            data = [1] * n, adj, list(map(len, adj)), tags, tags
            _, g, K = pair_certificate(data)
            assert direct == g
            s = F(1, 100)
            rho = fixation_small(mats, starts, 1 + s)
            lo, hi = pair_bounds(n, g, K, s)
            assert lo <= rho <= hi
            tested += 1
    assert tested == 30
    print("Pair derivative vs. independent full absorbing systems: 30 PASS")


# Section 8. Nonneutral two-sided certificates


def pair_bounds(n, slope, K, s):
    lower = F(1, n) + s * slope / (1 + s * K)
    upper = F(1, n) + s * slope / (1 - s * K) if s * K < 1 else F(1)
    return lower, upper


def ancestor_matrix(blocks, s, cap):
    """Truncated ancestral chain on nonempty sets with at most cap marks."""
    size, near, deg, name, typ = blocks
    nblock = len(size)
    unit = lcm(*deg)
    rates = [unit // d for d in deg]
    ids = {}
    states = []
    raw = {}

    def locate(A):
        A = tuple(sorted(A))
        if A in raw:
            return raw[A]
        # Preserve multiset structure. Each branch has a fixed profile
        # and a multiset of marked groups of each size.
        hubs = 0
        data = {}
        for i in A:
            kind, branch, group = name[i]
            if not kind:
                hubs += 1
                continue
            if branch not in data:
                data[branch] = (typ[i][1], [], {})
            profile, above, groups = data[branch]
            if group < 0:
                above.append(kind)
            else:
                groups.setdefault(group, []).append((typ[i][2], kind))
        part = []
        for profile, above, groups in data.values():
            sets = tuple(sorted(tuple(sorted(g)) for g in groups.values()))
            part.append((profile, tuple(sorted(above)), sets))
        key = (hubs, tuple(sorted(part)))
        if key not in ids:
            ids[key] = len(states)
            states.append(A)
        q = ids[key]
        raw[A] = q
        return q

    for i in range(nblock):
        locate((i,))

    rows = []
    for source, A in enumerate(states):
        row = Counter()
        for p, i in enumerate(A):
            rest = A[:p] + A[p + 1 :]
            for j in near[i]:
                inside = A.count(j)
                outside = size[j] - inside
                unit_j = rates[j]
                if inside:
                    row[locate(rest)] += s.denominator * inside * unit_j
                if outside:
                    row[locate(rest + (j,))] += s.denominator * outside * unit_j
                    if len(A) < cap:
                        row[locate(A + (j,))] += s.numerator * outside * unit_j
        row.pop(source, None)
        assert row
        rows.append(dict(row))
    return states, rows, unit * s.denominator


def certificate_weights(rows, group=9, pause=4, cycles=10, seed=None):
    """Find nonnegative integer test weights. No convergence is assumed.

    Use integer relaxation and extrapolation to find weights with a small
    balance defect. The proof uses the residual recomputed in ancestor_bound
    or dual_curve. Any trial weights meeting those tests give valid bounds.
    """
    n = len(rows)
    out = [sum(row.values()) for row in rows]
    inc = [[] for _ in rows]
    for i, row in enumerate(rows):
        for j, r in row.items():
            inc[j].append((i, r))
    v = [10**30] + [0] * (n - 1) if seed is None else list(seed)
    data = [(i, out[i], inc[i]) for i in reversed(range(n))]
    for cycle in range(cycles):
        columns = []
        steps = []
        for j in range(group):
            prev = v.copy()
            for _ in range(pause):
                for i, d, src in data:
                    z = 0
                    for k, w in src:
                        z += v[k] * w
                    v[i] = z // d
            columns.append(v.copy())
            steps.append([a - b for a, b in zip(v, prev)])
        # Integral least-squares extrapolation in a small Krylov space.
        G = [{} for _ in steps]
        for i, x in enumerate(steps):
            for j in range(i + 1):
                G[i][j] = G[j][i] = sum(a * b for a, b in zip(x, steps[j])) + (i == j)
        q = solve(G, [1] * group)
        den = lcm(*(x.denominator for x in q))
        weights = [int(x * den) for x in q]
        wsum = sum(weights)
        assert wsum > 0
        v = [max(0, sum(a * b for a, b in zip(weights, row)) // wsum) for row in zip(*columns)]
        e = sum(abs(sum(v[j] * w for j, w in src) - v[i] * d) for i, d, src in data)
        crit = 10**22 * e // sum(out[i] * w for i, w in enumerate(v))
        if crit < 10**5:
            break
    return v


def ancestor_bound(blocks, s, cap, reuse=None):
    """Two-sided bound from the exact capped ancestral-chain residual."""
    size, _near, deg, _name, typ = blocks
    n = sum(size)
    W = sum(F(c, d) for c, d in zip(size, deg))
    states, rows, scale = ancestor_matrix(blocks, s, cap)
    weights = certificate_weights(rows)
    if reuse is not None:
        # dual_curve uses this same kernel and pointwise trial at t=1.
        reuse[cap] = (states, rows, scale, weights)
    norm = sum(weights)
    assert norm > 0 and min(weights) >= 0
    res = [0] * len(states)
    pop = Counter()
    end = Counter()
    for c, t in zip(size, typ):
        pop[t] += c
    for i, (w, A, row) in enumerate(zip(weights, states, rows)):
        for j, r in row.items():
            res[j] += r * w
            res[i] -= r * w
        if len(A) == cap:
            for a in A:
                end[typ[a]] += w
    assert sum(res) == 0
    # W*d_v rescales a marginal branch weight relative to neutral drift.
    C = W * max(F(d * end[t], pop[t] * norm) for d, t in zip(deg, typ))
    # Every mixed state has D >= 1/(W*max(deg)^2).
    E = W * max(deg) ** 2 * sum(max(0, x) for x in res) / (s * norm * scale)
    avg = F(sum(len(a) * w for a, w in zip(states, weights)), norm)
    lo = (avg + E) / (n * (1 + E))
    hi = (avg - C - E) / (n * (1 - C - E)) if C + E < 1 else F(1)
    assert 0 < lo <= hi <= 1
    return lo, hi, C, E, len(states)


def clique_curve(n):
    """C/D = (n*rho_clique(1+t/1000)-1)/t in integer power coefficients."""
    D = [n * 1000 ** (n - 1)]
    for i in range(1, n):
        value, rem = divmod(D[-1] * (n - i), 1000 * (i + 1))
        assert not rem
        D.append(value)
    C = [(i + 1) * D[i + 1] for i in range(n - 1)] + [0]
    assert D[-1] == 1 and 2000 * C[0] == (n - 1) * D[0]
    return C, D


def pair_interval(n, g, K, sign):
    """Strict comparison throughout [0,1] after cancelling neutrality.

    If all the coefficient prefix sums are positive, the polynomial is
    positive on this interval by summation by parts.
    """
    assert K < 1000
    C, D = clique_curve(n)
    scale = lcm(g.denominator, K.denominator)
    u = sign * 1000 * scale
    v = sign * n * int(scale * g)
    w = int(scale * K)
    total = 0
    for i, (c, d) in enumerate(zip(C, D)):
        # sign*(C-n*g*D/1000)-K*t*C/1000, scaled by 1000*scale.
        total += u * c - v * d - (w * C[i - 1] if i else 0)
        if total <= 0:
            return False
    return True


def positive_bernstein(poly):
    """Sign certificate for (1+x)^m times poly(x/(1+x))."""
    deg = len(poly) - 1
    den = lcm(*(x.denominator for x in poly))
    coeff = [int(v * den) for v in poly]
    transformed = [
        sum(coeff[i] * comb(deg - i, j - i) for i in range(j + 1)) for j in range(deg + 1)
    ]
    assert transformed[0] == coeff[0] and transformed[-1] == sum(coeff)
    return min(transformed) > 0


def dual_curve(blocks, cap, J, sign, endpoint):
    """Integer Bernstein controls for a trial law polynomial in t."""
    s = F(1, 1000)
    size, _near, degree, _names, typ = blocks
    n = sum(size)
    states, rows, scale, last = endpoint
    # The generator is (M0+t(M1-M0))/scale. M1 at t=1.
    assert all(len(states[v]) <= len(states[i]) + 1 for i, row in enumerate(rows) for v in row)
    M0 = [
        {j: q for j, q in row.items() if len(states[j]) <= len(states[i])}
        for i, row in enumerate(rows)
    ]
    # At t=0 use the stationary single-mark law.
    deg = {a: d for d, a in zip(degree, typ)}
    pop = Counter()
    for c, a in zip(size, typ):
        pop[a] += c
    d = lcm(*degree)
    W = sum(F(c, x) for c, x in zip(size, degree))
    neutral = [10**28 * (d // degree[A[0]]) * pop[typ[A[0]]] if len(A) == 1 else 0 for A in states]
    base = sum(neutral)
    assert base == 10**28 * d * W
    series = [neutral]
    for j in range(1, J + 1):
        if j == J:
            # This is the same cap and fitness as the pointwise certificate.
            w = last
        else:
            # Only a selective addition increases the number of marks.
            m = [{v: a * (J if v in N else j) for v, a in R.items()} for R, N in zip(rows, M0)]
            # Extrapolate at the next node from the previous trial vectors.
            # Only the later residual bounds are used in the proof.
            fac = [(-1) ** (j - 1 - i) * comb(j, i) for i in range(j)]
            seed = [max(0, sum(x * y for x, y in zip(fac, values))) for values in zip(*series)]
            if len(m) > 1000:
                w = certificate_weights(m, group=13, pause=3, seed=seed)
            else:
                w = certificate_weights(m, seed=seed)
        total = sum(w)
        assert total > 0 and min(w) >= 0
        y = [a * base // total for a in w]
        y[0] += base - sum(y)
        series.append(y)
    # Transform the Lagrange interpolant at j/J to Bernstein controls.
    trans = []
    den = factorial(J)
    norm = base * den * den
    for j in range(J + 1):
        c = [(-1) ** (J - j) * comb(J, j)]
        for k in range(J + 1):
            if k != j:
                c = convolve(c, [-k, J - k])
        trans.append([a * (den // comb(J, i)) for i, a in enumerate(c)])
    ctrl = [[sum(x * y for x, y in zip(row, col)) for col in zip(*series)] for row in zip(*trans)]
    assert all(sum(a) == norm for a in ctrl)
    # Cross-check every entry of the polynomial at all trial nodes.
    for j in range(J + 1):
        b = [comb(J, i) * j**i * (J - j) ** (J - i) for i in range(J + 1)]
        assert all(
            sum(x * y for x, y in zip(b, col)) == w * den * den * J**J
            for col, w in zip(zip(*ctrl), series[j])
        )

    def residual(m, w):
        ans = [0] * len(w)
        for i, row in enumerate(m):
            for dst, a in row.items():
                z = w[i] * a
                ans[i] -= z
                ans[dst] += z
        assert sum(ans) == 0
        return ans

    assert not any(residual(M0, ctrl[0]))
    err = F(0)
    cpos = cneg = F(0)
    X = [0] * J
    for j in range(J + 1):
        w = ctrl[j]
        # Bernstein control j of the residual divided by t, scaled by j+1.
        rem = [a * (j + 1) for a in residual(rows, w)]
        if j < J:
            for k, u in enumerate(residual(M0, ctrl[j + 1])):
                rem[k] += (J - j) * u
        err = max(err, F(sum(a for a in rem if a > 0), (j + 1) * norm * scale))
        pos = Counter()
        neg = Counter()
        val = 0
        for A, weight in zip(states, w):
            val += (len(A) - 1) * weight
            if len(A) == cap:
                for v in A:
                    if weight > 0:
                        pos[typ[v]] += weight
                    if weight < 0:
                        neg[typ[v]] -= weight
        # Controls for the signed cap terms, after factoring out t.
        for a, count in pop.items():
            if not j:
                assert pos[a] == neg[a] == 0
                continue
            cpos = max(cpos, W * deg[a] * pos[a] * J / (count * norm * j))
            cneg = max(cneg, W * deg[a] * neg[a] * J / (count * norm * j))
        if not j:
            assert not val
        else:
            for l in range(J - j + 1):
                X[j - 1 + l] += val * comb(J, j) * comb(J - j, l) * (-1) ** l
    # Because the control test is linear, these bounds cover all real t.
    E = err * W * max(degree) ** 2 / s
    # Compare n*rho minus one, divided by t.
    C, D = clique_curve(n)
    assert sign in (1, -1)
    cap_error = cpos if sign == 1 else cneg
    penalty = E + cap_error
    assert 0 <= penalty < 1 and E + max(cpos, cneg) < 1 and C[-1] == 0
    gap = [
        (sign - E) * norm * c - cap_error * norm * prev - sign * x
        for c, prev, x in zip(C + [0] * (J - 1), [0] + C + [0] * (J - 2), convolve(D, X))
    ]
    assert positive_bernstein(gap)
    return cap, J, cpos, cneg, E


def check_order(n):
    h, B, C, L = parameters(n)
    assert (h, C) == (2, 1) and L == n - 2 * B * B - 2 * B
    blocks = twin_blocks(n)
    size, _near, deg, name, _ = blocks
    r = F(101, 100)
    q = F(1001, 1000)
    t0, t = symbolic_labels(blocks, q, r)
    split = check_mixed_paths(blocks, q, r, t0, t)
    raw = kernel_certificate(blocks, t, r)
    parent_score = min(x / d for x, d, tag in zip(t, deg, name) if tag[0] == 3)
    # A first leaf conversion from a non-leaf start has a mutant parent too.
    sharp = (B + (n * raw - B) / (1 + parent_score)) / n
    assert B == sum(c for c, tag in zip(size, name) if tag[0] == 4)
    assert 0 < sharp <= raw < 1
    count, slope, K = pair_certificate(blocks, (B, L))
    check_branch_rows(blocks, B, L)
    s = r - 1
    low, high = pair_bounds(n, slope, K, s)
    high = min(high, sharp)
    W = sum(F(c, d) for c, d in zip(size, deg))
    low = max(low, (1 - 1 / r) * W / n)
    assert F(1, n) < low <= high <= F(18 * B, 5 * n) < 1 and low >= F(B, 5 * n)
    assert B**3 <= n < 8 * B**3 and W >= 3 * B
    # Section 10. Apply monotonicity and the pair bound to the same increment.
    assert n * slope + K * (n * high - 1) <= 410 * B
    # Cubing avoids irrational roots in the n^(-2/3) bounds.
    assert (16 * low) ** 3 * n**2 >= 3**3 and high**3 * n**2 <= 3**3

    small = F(1, 1000)
    lo, hi = pair_bounds(n, slope, K, small)
    assert F(1, n) < lo <= hi < 1
    assert K < 120
    # Compare n*rho-1 to the limit curve on all of 0 < s <= 1/1000.
    zeta = F(3307, 63) * B
    gain_lo = n * slope / ((1 + small * K) * zeta * (F(1, 2) + small * zeta / 12))
    gain_hi = 2 * n * slope / ((1 - small * K) * zeta)
    assert F(9, 50) <= gain_lo <= gain_hi <= F(81, 100)
    clique = (1 - 1 / (1 + small)) / (1 - 1 / (1 + small) ** n)
    assert (lo <= clique <= hi) == (80 <= n <= 103)
    cap, ancestors = 0, 0
    reuse = {}
    if lo <= clique <= hi:
        for cap in (3, 4):
            bottom, top, Ccap, error, ancestors = ancestor_bound(blocks, small, cap, reuse)
            lo, hi = max(bottom, lo), min(top, hi)
            assert lo <= hi and error < F(1, 10**8) and Ccap + error < 1
            if cap == 3:
                assert (lo <= clique <= hi) == (n == 92)
            # Resolve the closest two orders to a strict margin of 10 ppm.
            if hi < clique * F(99999, 100000) or lo > clique * F(100001, 100000):
                break
    assert (cap == 4) == (n in (92, 93))
    if n in (92, 93):
        interval = integer_bracket(lo / clique - 1, hi / clique - 1)
        assert interval == {92: (-19, -12), 93: (91, 98)}[n]
        assert ancestors == {92: 4305, 93: 1609}[n]
    suppresses = 51 <= n <= 92 or 104 <= n
    assert (hi < clique) == suppresses == (slope < F(n - 1, 2 * n))
    assert (lo > clique) == (not suppresses)
    assert 40 * hi < 41 * lo and (8 * hi) ** 3 * n**2 <= 3**3 and n <= 8**3
    # Certify the same relative sign throughout the open-closed interval.
    assert slope != F(n - 1, 2 * n)
    sign = 1 if slope < F(n - 1, 2 * n) else -1
    easy = pair_interval(n, slope, K, sign)
    assert easy == (not (80 <= n <= 103))
    if easy:
        interval = (0, 0, F(0), F(0), F(0))
    else:
        curve_cap = 4 if n == 92 else 3
        J = 7 if n in (91, 93) else 5
        interval = dual_curve(blocks, curve_cap, J, sign, reuse[curve_cap])
    return (
        n,
        B,
        L,
        len(size),
        count,
        raw,
        sharp,
        slope,
        K,
        low,
        high,
        lo,
        hi,
        clique,
        slope < F(n - 1, 2 * n),
        hi < clique,
        lo > clique,
        cap,
        ancestors,
        split,
        *interval,
        gain_lo,
        gain_hi,
    )


# Sections 3 and 7. Exact checks at orders far beyond enumeration


def check_fitness_two():
    """Equation (11a), with exact coefficient signs for the whole family."""

    # For B=5+x, x>=0, the inequalities on the three pressure ratios
    # reduce to 3Q-9, 2B^2-10B+1, and B+3 being nonnegative, respectively.
    # Check the final score bound after clearing positive denominators.
    def poly_at(B):
        Q = 12 * B
        M = 1728 * B
        return (
            3 * Q - 9,
            2 * B * B - 10 * B + 1,
            B + 3,
            13 * 5 * M * Q - 12 * 120 * (B + 1),
            12 * B * B + 13 * B + 24 - 370,
            4 * Q**3 - 3 * base(2, B, 12),
        )

    for col in zip(*(poly_at(B) for B in range(5, 9))):
        assert min(interpolate(list(col))) >= 0
    assert 8**3 * 4 <= 3 * 9**3
    for B in (*range(5, 501), 10**4, 10**20):
        Q = 12 * B
        M = 1728 * B
        n = base(2, B, 12)
        sizes = [Q**2, Q**3, Q**3 // B, M, M]
        deg = [Q**3, Q**2 + 12, Q + 1, B + 1, 1]
        labels = [120, 60, 20, 5, 1]
        assert n == sum(sizes) and n == M * (B * B + B + 2) + M * B // 12
        back = [0, Q * Q, Q, B, 1]
        for i in range(4):
            fwd = deg[i] - back[i]
            assert sizes[i] * fwd == sizes[i + 1] * back[i + 1]
            up = F(fwd, deg[i + 1]) * (labels[i] - 2 * labels[i + 1])
            down = F(back[i], deg[i - 1]) * (2 * labels[i - 1] - labels[i]) if i else F(0)
            assert up >= down
        cost = sum(F(s * t, d) for s, t, d in zip(sizes, labels, deg))
        upper = (M + (cost - M) / (1 + F(5, B + 1))) / n
        lo, hi = F(M, 2 * n), F(37 * M, 12 * n)
        assert lo <= upper <= hi < F(1, 10)
        assert lo**3 * n**2 >= 64**3 and hi**3 * n**2 <= 444**3
        if B == 5:
            assert n == 280080 and hi == F(37, 389) == 1 - 1 / F(389, 352)
    print("Explicit depth-two bounds at fitness 2: PASS")


def check_layers():
    """Integer checks at very large orders where hypothesis (7) holds.

    Only need the extremal neighbor counts of each layer, never a graph
    of exponential size. Check (1) at the unfavorable ends of all ranges.
    """
    tested = 0
    for h in list(range(1, 17)) + [24, 32, 65, 80]:
        for r in (F(5, 4), F(2), F(7, 2)):
            C = 16 * r * r
            assert C.denominator == 1
            C = int(C)
            B = C**h
            q = B * C
            s0 = q ** (h + 1)
            assert B >= 8 * (h + 1)
            assert base(h, B + 1, C) - base(h, B, C) <= s0
            back = [q ** (h - i) for i in range(h)] + [B, 1]
            fwd = [x // B for x in back[1 : h + 1]] + [1, 0]
            assert all(fwd[i] * B == back[i + 1] for i in range(h))
            # The first and last tests below use one and two copies of bulk.
            # Bounds for the intermediate cases use degree intervals.
            for copies in (1, 2):
                size = [s0] + [s0 // B**i for i in range(1, h + 1)]
                size[0] *= copies
                size.append(size[-1])
                lo = [a + f for a, f in zip(back, fwd)]
                hi = list(lo)
                hi[1] += (copies - 1) * back[1]
                for i in range(h + 1):
                    assert 0 < fwd[i] <= size[i + 1]
                    assert size[i] * fwd[i] == size[i + 1] * (hi[i + 1] - fwd[i + 1])
                t = [(2 * r) ** (h + 1 - i) for i in range(h + 2)]
                assert r * t[0] <= (2 * r) ** (h + 2)
                for i in range(h + 1):
                    neg = F(hi[i] - fwd[i], lo[i - 1] if i else s0)
                    pos = F(fwd[i], hi[i + 1])
                    assert 4 * pos >= C * neg
                    assert pos * (1 - r / (2 * r)) >= neg * (2 * r * r - 1)
                # lo gives a lower bound for each degree. Replace its
                # denominators by the powers from the proof for an upper sum.
                upper = (2 * r) ** (h + 2) / q + sum(
                    t[i] * F(size[i], back[i]) for i in range(h + 2)
                )
                assert upper <= 4 * r * B * C ** (h + 1)
                tested += 1
    print("Large-order layered certificates:", tested, "PASS")


def check_prescribed_powers():
    """Section 3, replicated layers with the same hubs. Use only large integers."""
    count = 0
    for h, num, den in ((1, 1, 4), (2, 1, 2), (2, 3, 5), (4, 3, 4), (10, 9, 10)):
        assert num * (h + 1) < den * h
        m = 256 * h * den
        n = 2**m
        B = 2 ** (256 * num)
        assert B ** (h * den) == n**num
        for r in (F(5, 4), F(2), F(7, 2)):
            for C in (ceil(16 * r * r), m):
                Q = B * C
                core = Q**h
                P = base(h, B, C) - core
                j, extra = divmod(n - core, P)
                bulk = Q ** (h + 1)
                assert bulk <= P <= 3 * bulk and j >= 3 and extra < 3 * bulk
                assert B >= 2 and C >= 16 * r * r
                total = j * bulk + extra
                tail = [bulk // B**i for i in range(1, h + 1)]
                M = tail[-1]
                assert M * B**h == bulk and (sum(tail) + M) * j + total + core == n
                back = [Q ** (h - i) for i in range(h)] + [B, 1]
                fwd = [a // B for a in back[1 : h + 1]] + [1, 0]
                edges = total * (core + fwd[0]) + j * sum(s * f for s, f in zip(tail, fwd[1:]))
                assert n * core <= 6 * edges and edges <= 3 * n * core
                assert n <= 8 * j * M * B**h and j * M * B**h <= n
                b = 2 * r
                cost = core * b ** (h + 2) / total + total * b ** (h + 1) / core
                cost += j * sum(s * b ** (h + 1 - i) / back[i] for i, s in enumerate(tail + [M], 1))
                assert cost <= 4 * r * j * M
                # Check all copies through the worst possible pressure ratios.
                lo = [x + y for x, y in zip(back, fwd)]
                hi = list(lo)
                hi[1] += back[1]
                for i in range(h + 1):
                    neg = F(hi[i] - fwd[i], lo[i - 1] if i else total)
                    pos = F(fwd[i], hi[i + 1])
                    assert 4 * pos >= C * neg and pos * (1 - r / b) >= neg * (r * b - 1)
                count += 1
    assert count == 30
    print("Prescribed powers and edge bounds:", count, "PASS")


def ceil(q):
    return -(-q // 1)


def grid_ratio(u, h):
    """Ceiling of h^4 * (u + sqrt(u^2-1)), divided back by h^4."""
    assert isinstance(u, F) and u > 1
    # Compare by monotonicity of x+1/x for x>=1.
    p, d = u.numerator * h**4, u.denominator
    k = (p + isqrt(p * p - d * d * h**8)) // d
    k += k * k * d - 2 * p * k + d * h**8 < 0
    x, y = F(k, h**4), F(k - 1, h**4)
    assert x > 1 and x + 1 / x >= 2 * u and (y <= 1 or y + 1 / y < 2 * u)
    return x


def grid_cap(r, R, h):
    """Ceiling on the same grid of the smaller root Gamma_r(a)=A_R(0)^2."""
    assert R > r > 1
    unit = h**4

    def past_root(k):
        x = F(k, unit)
        if x <= r:
            return False
        if x + 1 / x >= 2 * r:
            return True
        G = (r * x - 1) / (1 - r / x)
        # G>1. Gamma decreases to the left of A_r(0).
        assert G > 1
        return (G + 1) ** 2 <= 4 * R * R * G

    low, high = (unit * r) // 1, int(unit * grid_ratio(r, h))
    while low + 1 < high:
        mid = (low + high) // 2
        if past_root(mid):
            high = mid
        else:
            low = mid
    assert not past_root(low) and past_root(high)
    return F(high, unit)


def sharp_parameters(r, h, higher=None):
    """Section 7 on the exact rational grid. Produce (ratios, G, b, M, N)."""
    assert isinstance(r, F) and r > 1 and h >= 6
    top = grid_ratio(higher if higher else r, h)
    cap = grid_cap(r, higher, h) if higher else top
    a = [None]
    for j in range(1, h + 1):
        u = r - F(j - 1, 2 * h) * (r - 1 / r)
        a.append(min(cap, grid_ratio(u, h)))
    a[0] = a[1]
    a.append(a[-1])
    G = [F(1)]
    threshold = (higher * top - 1) / (1 - higher / top) if higher else F(0)
    prod = top ** (2 * h)
    for i in range(h + 1):
        assert a[i] >= a[i + 1] > r
        gamma = (r * a[i + 1] - 1) / (1 - r / a[i + 1])
        ratio = (r * a[i] - 1) / (1 - r / a[i + 1])
        G.append(G[i] * F(h + 1, h) * max(threshold, ratio))
        assert G[i + 1] > G[i] and gamma > r
        if i < h:
            prod *= a[i + 1]
    M = ceil(max(G[h + 1] * h**12, prod))
    tau = [F(1)] * (h + 2)
    for i in reversed(range(h + 1)):
        tau[i] = a[i + 1] * tau[i + 1]
    b = []
    prod = F(1)
    for i in range(h):
        k = h**8 if i >= h - 2 else 1
        b.append(max(F(h**4), M / (tau[i] * G[i + 1] * k)))
        prod *= b[-1]
    running = F(1)
    for i in range(h + 1):
        ratio = (r * a[i] - 1) / (1 - r / a[i + 1])
        running *= max(F(1), threshold / ratio)
        if i == 0:
            continue
        a0 = a[i]
        gamma = (r * a0 - 1) / (1 - r / a0)
        assert gamma * (1 - r / a0) == r * a0 - 1 and gamma > r
        running *= gamma
        assert G[i + 1] == (F(h + 1, h) ** (i + 1) * (r * a[0] - 1) * running / (1 - r / a[i + 1]))
    return a, G, b, M, M * prod


def sharp_check(r, data, n, higher=None):
    """Check all vertices using the exact minimum and maximum cyclic loads."""
    a, G, b, M, ref = data
    h = len(b)
    rem = n / ref
    assert rem >= 1
    low, d = 0, 1
    while d ** (h + 1) < rem:
        low, d = d, d * 2
    while low + 1 < d:
        mid = (low + d) // 2
        if mid ** (h + 1) < rem:
            low = mid
        else:
            d = mid
    assert (d - 1) ** (h + 1) < rem <= d ** (h + 1)
    end_size = M * min(d, rem // 1)
    assert M <= end_size <= M * d
    rem = rem * M / end_size
    assert 1 <= rem <= d**h
    size = [None] * (h + 2)
    size[h] = size[h + 1] = end_size
    product = F(end_size)
    for i in reversed(range(h)):
        factor = min(d, rem)
        assert 1 <= factor <= d
        rem /= factor
        product *= b[i] * factor
        size[i] = product // 1
    assert product == n and rem == 1
    p = [size[i + 1] / G[i + 1] for i in range(h + 1)]
    hubs = p[0] // 1
    size[0] = n - hubs - sum(size[1:])
    assert min(size) >= 1 and hubs > 0
    fwd = []
    lower, upper = [hubs], [hubs]
    for i in range(h):
        f = (p[i + 1] * size[i + 1]) // size[i]
        assert 1 <= f <= size[i + 1]
        fwd.append(f)
        incoming = F(size[i] * f, size[i + 1])
        lower.append(incoming // 1)
        upper.append(ceil(incoming))
    fwd.extend([1, 0])
    lower.append(1)
    upper.append(1)
    assert min(lower) >= 1
    dmin = [x + y for x, y in zip(lower, fwd)]
    dmax = [x + y for x, y in zip(upper, fwd)]
    t = F(1)
    if higher:
        top = grid_ratio(higher, h)
        second = end_size
    cost = end_size
    for i in reversed(range(h + 1)):
        minus = F(upper[i], dmin[i - 1] if i else size[0])
        plus = F(fwd[i], dmax[i + 1])
        assert (1 - r / a[i + 1]) * plus >= (r * a[i] - 1) * minus
        if higher:
            assert (1 - higher / top) * plus >= (higher * top - 1) * minus
            second += ceil(top ** (h + 1 - i) * size[i] / dmin[i])
        t *= a[i + 1]
        cost += ceil(t * size[i] / dmin[i])
    assert a[0] >= r
    cost += ceil(t * a[0] * hubs / size[0])
    assert cost <= 3 * d * h * M
    if higher:
        assert top > higher
        second += ceil(top ** (h + 2) * hubs / size[0])
        assert second <= top ** (h + 2) * cost
        return cost, second
    return cost


def verify_sharp_construction():
    """Large integer orders on three parts of each depth interval."""
    tested = 0
    for r in (F(1001, 1000), F(101, 100), F(21, 20), F(5, 4), F(3, 2), F(2), F(7, 2), F(10)):
        for h in (6, 8, 12, 16, 24, 32):
            data = sharp_parameters(r, h)
            low = ceil(data[-1])
            high = ceil(sharp_parameters(r, h + 1)[-1]) - 1
            assert 0 < low < high
            for n in (low, isqrt(low * high), high):
                score = sharp_check(r, data, n)
                assert F(score, n) < 1 - 1 / r
                tested += 1
    print("Sharp construction, layer pressure and path identities:", tested, "PASS")


def verify_two_fitness():
    """The capped ratios from Section 7.5, pressure tests at both fitnesses."""
    grid = (F(1001, 1000), F(101, 100), F(21, 20), F(5, 4), F(3, 2), F(2), F(7, 2), F(10))
    tested = 0
    for r, R in combinations(grid, 2):
        for h in (6, 12, 24):
            data = sharp_parameters(r, h, R)
            low = ceil(data[-1])
            high = ceil(sharp_parameters(r, h + 1, R)[-1]) - 1
            assert 0 < low < high
            pivot = ceil(2 * data[-1])
            assert low < pivot - 1 < pivot < high
            for n in (low, pivot - 1, pivot, isqrt(low * high), high):
                score, second = sharp_check(r, data, n, R)
                assert F(score, n) < 1 - 1 / r and F(second, n) < 1 - 1 / R
                tested += 1
    print("Two-fitness layer checks:", tested, "PASS")


# Sections 6 and 8. Independent joint and labeled-state checks


def rational_system(matrix, rhs):
    """Clear denominators independently in each equation, then solve."""
    rows, values = [], []
    for row, b in zip(matrix, rhs):
        den = lcm(b.denominator, *(v.denominator for v in row))
        rows.append({j: int(den * v) for j, v in enumerate(row) if v})
        values.append(int(den * b))
    return solve(rows, values)


def marked_graph_example(adj, outside, cap):
    """Independent tiny-state check of (20) to (24), with toy cutoffs.

    H excludes one vertex. This makes the empty subset of secondary marks
    attainable from every state by coalescing onto the excluded vertex.
    """
    r = F(2)
    q = F(11, 10)
    eta = 1 - q / r
    n = len(adj)
    d = list(map(len, adj))
    H = [v for v in range(n) if v != outside]
    h = len(H)
    theta = [sum(F(1, d[u]) for u in adj[v]) for v in range(n)]
    C = [a / b for a, b in zip(theta, d)]
    P = [[F(int(u in adj[v]), d[u]) / theta[v] for u in range(n)] for v in range(n)]
    assert all(sum(row) == 1 for row in P)
    # Enumerate cap sets, using Cramer's rule to find a valid solution.
    for mask in range(1 << h):
        rhs = [cap if mask >> i & 1 else 1 for i in range(h)]
        eq = [
            [int(i == j) - (0 if mask >> i & 1 else q * P[v][u]) for j, u in enumerate(H)]
            for i, v in enumerate(H)
        ]
        den = lcm(*(x.denominator for row in eq for x in row))
        M = [[int(den * x) for x in row] for row in eq]
        D = det(M)
        if not D:
            continue
        T = [F(0)] * n
        for j, u in enumerate(H):
            model = [row.copy() for row in M]
            for i, b in enumerate(rhs):
                model[i][j] = den * b
            T[u] = F(det(model), D)
        PT = [sum(x * t for x, t in zip(row, T)) for row in P]
        if all(T[v] == min(cap, 1 + q * PT[v]) and T[v] >= 1 for v in H):
            break
    else:
        raise AssertionError("no cap solution")
    beta = [(T[v] - 1) / PT[v] if T[v] == cap else q for v in range(n)]
    assert all(0 <= beta[v] <= q and T[v] == 1 + beta[v] * PT[v] for v in H)
    states = [(frozenset([outside]), frozenset())]
    for A0 in range(1, 1 << n):
        A = frozenset(i for i in range(n) if A0 >> i & 1)
        if A == states[0][0]:
            continue
        for j in range(1 << h):
            Y = frozenset(H[i] for i in range(h) if j >> i & 1)
            if Y <= A:
                states.append((A, Y))
    loc = {s: i for i, s in enumerate(states)}
    assert len(loc) == len(states)

    def thin(A):
        return A if len(A) <= 2 else frozenset()

    Q = []
    X = [sum((T[v] for v in Y), F(0)) for A, Y in states]
    for i, (A, Y) in enumerate(states):
        row = Counter()
        B = thin(A)
        for u, neighbors in enumerate(adj):
            for v in neighbors:
                when = v in H and u in H
                p = (beta[v] / r * (v in Y | B) + eta * (v in B)) if when else F(0)
                assert 0 <= p <= 1
                for neutral, rate in ((True, F(1)), (False, r - 1)):
                    A2 = A if v not in A else ((A - {v} if neutral else A) | {u})
                    Y2 = Y - {v} if neutral else Y
                    row[loc[(A2, Y2)]] += rate * (1 - p) / d[u]
                    if p:
                        row[loc[(A2, Y2 | {u})]] += rate * p / d[u]
        assert sum(row.values()) == r * n
        row[i] -= r * n
        Q.append(row)
        gain = sum(rate * (X[j] - X[i]) for j, rate in row.items())
        assert gain <= -sum(theta[v] for v in Y) + r * sum(theta[v] * PT[v] for v in B if v in H)
    indices = range(1, len(Q))
    mass = [F(1)] + rational_system(
        [[-Q[j][i] for j in indices] for i in indices], [Q[0][i] for i in indices]
    )
    norm = sum(mass)
    mu = [w / norm for w in mass]
    assert min(mu) >= 0 and sum(mu) == 1
    assert all(sum(w * row[i] for w, row in zip(mu, Q)) == 0 for i in range(len(Q)))
    assert (
        sum(
            mu[i] * a * (2 * X[i] * (X[j] - X[i]) + (X[j] - X[i]) ** 2)
            for i, row in enumerate(Q)
            for j, a in row.items()
        )
        == 0
    )

    # Compare every fixation value recovered from the joint law with
    # a direct all-configurations solve, independent of the arrow routine.
    mats, _starts = bd_small(adj, [tuple(range(n))])
    aug = evaluate_system(mats, r)
    fixation = (
        [F(0)] + rational_system([row[:-1] for row in aug], [row[-1] for row in aug]) + [F(1)]
    )
    for mask, rho in enumerate(fixation):
        S = {v for v in range(n) if mask >> v & 1}
        assert sum(w for w, (A, Y) in zip(mu, states) if A & S) == rho
    assert sum(w * len(A) for w, (A, Y) in zip(mu, states)) == sum(
        fixation[1 << v] for v in range(n)
    )

    y, z, w, e = [[F(0)] * n for _ in range(4)]
    for p, (A, Y) in zip(mu, states):
        B = thin(A)
        for v in H:
            w[v] += d[v] * p * (v in B)
            z[v] += d[v] * p * (v in B | Y)
            if v in Y:
                y[v] += d[v] * p
                for u in H:
                    if u in adj[v]:
                        e[v] += p * (beta[u] * (u in Y | B) + r * eta * (u in B)) / theta[v]
    M = [[(u == v) - P[v][u] * beta[u] for u in H] for v in H]
    Re = rational_system(M, [e[v] for v in H])
    assert min(Re) >= 0
    assert sum(C[v] * x for v, x in zip(H, Re)) == sum(C[v] * T[v] * e[v] for v in H)
    Z = [F(0)] * n
    for v, val in zip(H, Re):
        Z[v] = z[v] + val
    small = min(w[v] for v in H)
    assert small > 0
    for v in H:
        assert y[v] + e[v] == sum(P[v][u] * (beta[u] * z[u] + r * eta * w[u]) for u in H)
        assert Z[v] >= sum(P[v][u] * beta[u] * Z[u] for u in H)
        assert Z[v] >= r * eta * small * PT[v]
    t = [Z[v] / small if v in H and T[v] < cap else F(0) for v in range(n)]
    assert all(not t[v] or (t[v] >= 1 and t[v] >= q * sum(P[v][u] * t[u] for u in H)) for v in H)
    return t, q


def path_test(adj, t, q):
    """Enumerate all paths and starting sets for the deterministic inequalities."""
    n = len(adj)
    d = list(map(len, adj))
    support = [v for v in range(n) if t[v]]
    flow = {
        (v, u): (1 - q * t[u] / t[v]) / (d[v] * d[u])
        for v in support
        for u in adj[v]
        if t[v] > q * t[u]
    }
    B = [sum((flow.get((v, u), F(0)) for u in adj[v]), F(0)) for v in range(n)]

    def gamma(v, u):
        a = t[v] / t[u]
        return (q * a - 1) / (1 - q / a)

    for u in support:
        assert B[u] >= sum(x * gamma(v, u) for (v, w), x in flow.items() if u == w)
    tested = 0
    degree_cost = sum(max(F(1), y) / dv for y, dv in zip(t, d))
    for mask in range(1, 1 << len(support)):
        S = [v for i, v in enumerate(support) if mask >> i & 1]
        start = sum(B[v] for v in S)
        if not start:
            continue
        prob, ret, cost = F(0), F(0), F(0)
        edges = Counter()
        paths = [(v, B[v] / start, F(1)) for v in S if B[v]]
        while paths:
            v, p, mult = paths.pop()
            assert B[v] > 0
            for u in adj[v]:
                if (v, u) not in flow:
                    continue
                a = p * flow[v, u] / B[v]
                edges[v, u] += a * mult
                cost += a * mult * d[v] * max(1, t[u]) / d[u]
                if not t[u] or u in S:
                    prob += a
                    if u in S:
                        ret += a * mult * gamma(v, u)
                else:
                    paths.append((u, a, mult * gamma(v, u)))
        assert prob == 1 and ret <= 1 and cost * start <= degree_cost
        assert all(start * x <= flow[e] for e, x in edges.items())
        tested += 1
    return tested


def stationarity_checks():
    """Toy checks for the proof mechanisms, with locally chosen cutoffs."""
    cases = paths = 0
    for n in range(2, 5):
        for adj, autos in connected_graphs(n):
            for v in range(n):
                for cap in (3, 12):
                    t, q = marked_graph_example(adj, v, cap)
                    paths += path_test(adj, t, q)
                    cases += 1
    assert (cases, paths) == (64, 229)
    print("Joint ancestral balances:", cases, "path systems:", paths, "PASS")


def ancestral_orbit_check():
    """Test the compressed dual rows independently against labeled sets at n=20."""
    s = F(1, 1000)
    n = 20
    blocks = twin_blocks(n)
    size, near, deg, name, _typ = blocks
    _, adj = graph(*parameters(n))
    ids = list(range(n))
    # Rebuild the block-to-vertex map independently from graph labels.
    who = [0] * n
    for v in range(4, 12):
        who[v] = 1 + 2 * ((v - 4) % 4)
    for v in range(12, 16):
        who[v] = 2 + 2 * (v - 12)
    for v in range(16, 18):
        who[v] = 9 + 2 * (v - 16)
        who[v + 2] = 10 + 2 * (v - 16)
    assert all(len(adj[v]) == deg[who[v]] for v in ids)
    assert Counter(who) == Counter(dict(enumerate(size)))
    assert all({who[u] for u in adj[v]} == set(near[who[v]]) for v in ids)

    # At n=20, the two branches can be exchanged, and the two groups
    # below each can be exchanged. Enumerate these 8 block permutations.
    perms = []
    for swaps in range(8):

        def new_block(i, swaps=swaps):
            kind, br, gp = name[i]
            if kind == 0:
                return i
            newbr = br ^ (swaps & 1)
            if gp < 0:
                return 9 + 2 * newbr + (kind - 3)
            newgp = newbr + 2 * ((gp // 2) ^ ((swaps >> (br + 1)) & 1))
            return 2 * newgp + kind

        image = tuple(new_block(i) for i in range(len(size)))
        assert all(
            size[image[i]] == size[i] and sorted(image[u] for u in link) == near[image[i]]
            for i, link in enumerate(near)
        )
        perms.append(image)

    def canonical(indices):
        return min(tuple(sorted(p[i] for i in indices)) for p in perms)

    tested = 0
    for cap in (3, 4):
        states, rows, scale = ancestor_matrix(blocks, s, cap)
        index = {canonical(A): i for i, A in enumerate(states)}
        assert len(index) == len(states)
        orbit = {}
        for length in range(1, cap + 1):
            for A in combinations(ids, length):
                orbit[frozenset(A)] = index[canonical(tuple(who[v] for v in A))]
        assert set(orbit.values()) == set(range(len(rows)))
        for A, src in orbit.items():
            row = Counter()
            for v in A:
                for u in adj[v]:
                    rate = scale // len(adj[u])
                    assert rate * len(adj[u]) == scale and rate % s.denominator == 0
                    row[orbit[A - {v} | {u}]] += rate
                    if len(A) < cap:
                        row[orbit[A | {u}]] += rate * s.numerator // s.denominator
            row.pop(src, None)
            assert dict(row) == rows[src]
            tested += 1
    assert tested == 7545
    print("Compressed vs. labeled ancestral rows:", tested, "PASS")


def finite_system_crosscheck():
    """Compare direct fixation, time and dual checks at small orders."""
    cases = 0
    for n in range(2, 6):
        for adj, autos in connected_graphs(n):
            # One independent branch name per vertex, no compression.
            tags = [(3, v, -1) for v in range(n)]
            data = ([1] * n, adj, list(map(len, adj)), tags, [(3, (v,), 0) for v in range(n)])
            mats, starts = bd_small(adj, [tuple(range(n))])
            s = F(1, 100)
            rho = fixation_small(mats, starts, 1 + s)
            for cap in (2, 3):
                lo, hi, _, _, _ = ancestor_bound(data, s, cap)
                assert lo <= rho <= hi
            # At cap n, the normalized, nonempty stationary law solves
            # the full dual, so it must have mean size exactly n*rho.
            states, rows, _scale = ancestor_matrix(data, s, n)
            assert len(states) == (1 << n) - 1
            aug = [
                [-row.get(i, 0) if j != i else sum(row.values()) for j, row in enumerate(rows)]
                for i in range(len(rows))
            ]
            w = [F(1)] + rational_system([a[1:] for a in aug[1:]], [-a[0] for a in aug[1:]])
            assert all(sum(x * y for x, y in zip(row, w)) == 0 for row in aug)
            assert min(w) > 0 and sum(x * len(A) for x, A in zip(w, states)) == n * rho * sum(w)
            # Direct expected times with the denominator for every holding step.
            r = F(4)
            system = evaluate_system(mats, r)
            fk = [row[:-1] for row in system]
            h = rational_system(fk, [row[-1] for row in system])
            mult = lcm(*map(len, adj))
            unit = [mult * (n + 3 * mask.bit_count()) for mask in range(1, (1 << n) - 1)]
            absorption = rational_system(fk, unit)
            fixed = rational_system(fk, [x * y for x, y in zip(h, unit)])
            p = sum(v * x for v, x in zip(starts, h)) / n
            A = sum(v * x for v, x in zip(starts, absorption)) / n
            Ftime = sum(v * x for v, x in zip(starts, fixed)) / (n * p)
            assert A >= p * Ftime and Ftime >= n - 1
            theta = sorted(sum(F(1, len(adj[u])) for u in row) for row in adj)
            for l, t in enumerate(theta, 1):
                # Verify (39) by exact enclosing logarithms where it is positive.
                if l * p > 1:
                    assert Ftime * log_bounds(1 + r * t / n)[0] >= log_bounds(l * p)[1]
            cases += 1
    assert cases == 30
    print("Complete dual vs. forward chains and time checks:", cases, "PASS")


# Section 9. Fast strong amplifiers


def gate_permutations(k, b):
    if b < 5:
        return [[(v + i) % k for v in range(k)] for i in range(1, b + 1)]
    m = isqrt(k)
    base = m * m
    shifts = [list(range(k)) for _ in range(5)]
    for v in range(base):
        x, y = divmod(v, m)
        shifts[0][v] = ((x + 1) % m) * m + y
        shifts[1][v] = x * m + (y + 1) % m
        shifts[2][v] = ((x + 3 * y) % m) * m + y
        shifts[3][v] = x * m + (y + 3 * x) % m
    for v in range(k - base):
        shifts[4][v], shifts[4][base + v] = base + v, v
    out = [shifts[i % 5] for i in range(b)]
    assert all(sorted(perm) == list(range(k)) for perm in out)
    return out


def gate_expansion(k, b):
    """Certify the actual permutations by a rational spectral test.

    L is the Laplacian counting one undirected edge for every directed arc.
    Test c*L-b*I on the mean-zero subspace, adding an all-ones matrix.
    """
    assert k > b
    lap = [[0] * k for _ in range(k)]
    for perm in gate_permutations(k, b):
        for v, u in enumerate(perm):
            lap[u][u] += 1
            lap[v][v] += 1
            lap[u][v] -= 1
            lap[v][u] -= 1
    assert all(sum(row) == 0 for row in lap)
    for c in (1, 2, 4, 8, 16):
        # On constants J has eigenvalue k > b.
        M = [[c * x + 1 - b * (i == j) for j, x in enumerate(row)] for i, row in enumerate(lap)]
        previous = 1
        for j in range(k):
            p = M[j][j]
            if p <= 0:
                break
            for i in range(j + 1, k):
                row, q = M[i], M[i][j]
                for h in range(j + 1, k):
                    row[h], rem = divmod(p * row[h] - q * M[j][h], previous)
                    assert rem == 0
            previous = p
        else:
            return c
    raise AssertionError((k, b))


def amp_example(n):
    """Build the Section 9 graph at the largest admissible scale."""
    b = 2
    while (b + 1) ** 2 * (b + 4) <= n:
        b += 1
    k = n // (b + 3)
    assert b**2 <= k and k > b
    classes = [(v,) for v in range(k)]
    adj = [set() for v in range(n)]

    def edge(v, u):
        assert v != u and u not in adj[v] and v not in adj[u]
        adj[v].add(u)
        adj[u].add(v)

    offset = k
    j, cliques = 0, []
    charge = F(0)
    while 8**j <= b * b:
        g0 = b * b // 4**j
        s = b * b // 8**j
        assert g0 >= (1 << j) * s
        charge += F(2 * s, g0 * (g0 + s - 1))
        for t in range(k // g0):
            end = (t + 1) * g0 if t + 1 < k // g0 else k
            gates = tuple(range(t * g0, end))
            clique = tuple(range(offset, offset + s))
            offset += s
            assert g0 <= len(gates) < 2 * g0
            classes.append(clique)
            cliques.append((clique, gates))
            for v in clique:
                for u in gates:
                    edge(u, v)
                for u in clique:
                    if u < v:
                        edge(u, v)
        j += 1
    low_start = offset
    assert offset <= 3 * k and 0 <= n - offset - b * k <= 3 * k
    for perm in gate_permutations(k, b):
        for v, u in enumerate(perm):
            edge(v, offset)
            if u != v:
                edge(u, offset)
            offset += 1
    for t in range(n - offset):
        edge(t % k, offset + t)
    low = range(low_start, n)
    groups = {}
    for u in low:
        groups.setdefault(tuple(sorted(adj[u])), []).append(u)
    classes.extend(tuple(group) for group in groups.values())
    deg = list(map(len, adj))
    for clique, gates in cliques:
        g, s = len(gates), len(clique)
        assert s <= g and all(deg[v] == s + g - 1 for v in clique)
    for v in range(k):
        assert b <= sum(w >= low_start for w in adj[v]) <= 2 * b + 3
        assert b * b <= deg[v] <= 4 * b * b
    assert all(1 <= deg[v] <= 2 for v in low)
    assert len(low) * (b + 3) >= b * n
    if n == 20:
        assert sum(deg) == 2 * 42
        assert deg == [9] * 4 + [7] * 4 + [2] * 8 + [1] * 4
    return b, k, adj, classes, low, cliques, charge


def amp_kernel(adj, classes):
    """Check all count-state rows including holding within cliques.

    An ordered pair of linked classes may have the same indices. The
    diagonal case uses x*(x-1) and (m-x)*(m-x-1) for holding counts.
    Check L_r phi=(r-1)*sum_cut c and normalization as polynomial identities
    in the counts at r=1,4, which is sufficient by affinity.
    """
    n = len(adj)
    who = {v: i for i, group in enumerate(classes) for v in group}
    assert sorted(who) == list(range(n)) and sum(map(len, classes)) == n
    m = list(map(len, classes))
    ds = [len(adj[group[0]]) for group in classes]
    unit = lcm(*ds)
    rates = [unit // d for d in ds]
    near = []
    for i, group in enumerate(classes):
        linked = {who[u] for u in adj[group[0]]}
        neighbors = {v for j in linked for v in classes[j]}
        for v in group:
            assert neighbors - {v} == adj[v]
        assert sum(m[j] for j in linked) - (i in linked) == ds[i]
        near.append(sorted(linked))
    for r in (1, 4):
        const, lin, quad = 0, [0] * len(m), Counter()
        gain, curv = [0] * len(m), Counter()
        single, inner = [0] * len(m), Counter()
        for i, linked in enumerate(near):
            for j in linked:
                assert i in near[j]
                u, d = r * rates[i], rates[i]
                ij = (min(i, j), max(i, j))
                lin[i] += u * m[j]
                lin[j] += d * m[i]
                quad[ij] -= u + d
                gain[i] += u * m[j] * rates[j]
                gain[j] -= d * m[i] * rates[j]
                curv[ij] += (d - u) * rates[j]
                same = i == j
                const += d * m[i] * (m[j] - same)
                lin[i] -= u * same + d * (m[j] - same)
                lin[j] -= d * m[i]
                quad[ij] += u + d
                c = rates[i] * rates[j]
                single[i] += (r - 1) * c * m[j]
                inner[ij] -= (r - 1) * c
        assert const == n * unit and lin == [(r - 1) * unit] * len(m)
        assert not any(quad.values())
        assert gain == single and curv == inner
    return len(m)


def amp_order(n, spectral_cache, harmonic):
    """Finite time, extinction and cut certificates with r=4."""
    b, k, adj, classes, low, cliques, charge = amp_example(n)
    if (k, b) not in spectral_cache:
        spectral_cache[k, b] = gate_expansion(k, b)
    c = spectral_cache[k, b]
    assert 4 * c <= 64
    blocks = amp_kernel(adj, classes)
    degree = list(map(len, adj))
    r, a = F(4), F(2)
    theta = [sum(F(1, degree[u]) for u in row) for row in adj]
    assert sum(theta) == n
    assert min(theta[v] for v in range(k)) >= F(b, 2)
    assert max(theta[v] for v in range(k)) <= 5 * b
    assert max(theta[v] for v in low) <= F(2, b * b)
    assert all(theta[v] <= 3 for group, _ in cliques for v in group)
    dmax = max(degree[:k])
    dmin = min(degree[:k])
    gmin = min(len(gates) for _, gates in cliques)
    cross = max(sum(F(1, degree[u]) for u in adj[v] if u >= low.start) for v in range(k))
    assert charge <= 4 and cross <= 2 * b + 3
    # (43) with actual degrees and the stronger spectral certificate c.
    cut = 2 * dmax * (2 + F(4 * c, b) * (cross + F(1, dmin) + charge) + F(1, gmin))
    assert cut <= 4096 * b * b
    # Lower fixation from (4). For degree 1 use 3/4. For d>=2 use
    # concavity between x=0 and x=1/2 to obtain 1-4^(-1/d) >= 1/d.
    lower = sum(F(3, 4) if d == 1 else F(1, d) for d in degree) / n
    upper = 1 - sum(t / (r + t) for t in theta) / n
    ell = len(low)
    assert lower >= F(ell, 2 * n) >= F(1, 5)
    assert lower <= upper
    assert F(1, 16) <= b * (1 - upper) <= b * (1 - lower) <= 5
    assert (ell * lower) ** 8 >= n
    # In (39) a geometric waiting time at level i has transform <= i/(i+1).
    p = r * max(theta[v] for v in low) / n
    assert 0 < p <= F(8, n * b * b)
    v = F(1)
    for i in range(1, ell):
        t = min(1, i * p)
        v *= t / (t + p)
    assert v <= F(1, ell)
    H = harmonic[n]
    # H_n-1 <= log(n) <= H_n. For z>=1, log(z) >= 1-1/z.
    F_lo = max((H - 1) / 8, 1 - 1 / (ell * lower)) / p
    A_lo = lower * F_lo
    W = sum(F(1, d) for d in degree)
    kappa = r * a / (a + 1) - (a + 1) / a
    assert kappa == F(7, 6) and 1 + W / a <= n
    A_hi = 2 * a * r * n * cut * harmonic[ceil(W / a)] / kappa
    F_hi = A_hi / lower
    assert A_lo >= n * b * b * (H - 1) / 320 and F_lo >= n * b * b * (H - 1) / 64
    assert A_hi <= 65536 * n * b * b * H and F_hi <= 327680 * n * b * b * H
    assert 0 < A_lo <= A_hi and 0 < F_lo <= F_hi
    return (n, b, k, ell, blocks, sum(degree) // 2, c, cut, lower, upper, A_lo, A_hi, F_lo, F_hi)


def verify_amplifier(first, last, csv_path=None):
    """Run all the finite Section 9 certificates."""
    spectral_cache = {}
    H = [F(0)]
    for i in range(1, last + 1):
        H.append(H[-1] + F(1, i))
    rows = [amp_order(n, spectral_cache, H) for n in range(first, last + 1)]
    if csv_path:
        import csv

        with open(csv_path, "w", newline="", encoding="utf-8") as file:
            writer = csv.writer(file, lineterminator="\n")
            writer.writerow(
                [
                    "n",
                    "b",
                    "gates",
                    "low",
                    "blocks",
                    "edges",
                    "spectral_c",
                    "cut_bound",
                    "rho4_lo",
                    "rho4_hi",
                    "A4_lo",
                    "A4_hi",
                    "F4_lo",
                    "F4_hi",
                ]
            )
            writer.writerows(rows)
    print(
        "Amplifier kernels and time brackets:",
        len(rows),
        "gate expansion certificates:",
        len(spectral_cache),
        "PASS",
    )
    return rows


def verify_amp_scale():
    """Large-scale check of the four probabilistic steps using integer powers."""
    count = 0
    for r in (F(1001, 1000), F(101, 100), F(21, 20), F(5, 4), F(3, 2), F(2), F(7, 2), F(10)):
        lam = (1 + r) / 2
        q = 1 / lam
        j = 0
        while F(20, 2**j) > (r - lam) / lam:
            j += 1
        for offset in (32, 48):
            b = 2 ** (3 * j + offset)
            s = b * b // 8**j
            g0 = b * b // 4**j
            # One bound applying to all group sizes g0 <= g < 2*g0.
            dmax = s + 2 * g0 - 2
            assert F(2 * (2 * g0 - 1) * dmax, b * b * s) <= (r - lam) / lam
            H, h = s // 2, s // 4
            assert H > b and h >= b
            alpha = (1 - q) * min(1, r * s / (80 * b * b))
            k0 = min((lam - 1) * s / (2 * dmax), r * alpha / 2, r * s * (1 - q) / (16 * b * b))
            assert k0 > 0
            assert r * s * (1 - q) / (8 * b * b) - 5 * alpha >= k0
            xi = min(1, r / 64)
            assert r / 4 - 5 * xi - xi * r / (4 * b) >= 0
            k1 = xi * r * s * g0 / (4 * dmax * b * b) - (r / 2 + 2) / b
            assert k1 > 0

            def power_bound(x, t):
                assert x > 1 and t >= 4
                return 1 / (comb(t, 4) * (x - 1) ** 4)

            loss = (
                F(3, b + 3)
                + 4 * r / (b * k0)
                + power_bound(lam, b)
                + 3 * s * r * (b + 2) * power_bound(lam, H - 1 - h) / k1
                + power_bound(r, b // 2)
            )
            assert loss < F(1, 1000) and loss < 1 / (1 + r)
            count += 1
    print("Amplifier seeding, persistence and fixation checks:", count, "PASS")


# Sections 5 and 8. Outward rational enclosures of the sharp scale

GRID = 10**8


def grid_bounds(lo, hi):
    return F((lo * GRID) // 1, GRID), F(ceil(hi * GRID), GRID)


def root_bounds(x):
    assert x >= 0
    v = isqrt(x * GRID**2 // 1)
    return F(v, GRID), F(v + 1, GRID)


def small_log(x):
    x = F(x)
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    t = z
    y = F(0)
    for i in range(12):
        y += 2 * t / (2 * i + 1)
        t *= z * z
    return grid_bounds(y, y + 2 * t / (25 * (1 - z * z)))


def log_bounds(x):
    x = F(x)
    k = 0
    while x > 2:
        x /= 2
        k += 1
    lo, hi = small_log(x)
    a, b = small_log(F(2))
    return lo + k * a, hi + k * b


def integral_bounds(r, steps=128, higher=None):
    """I_r by monotone rational Riemann bounds in the formula before Section 1."""
    assert isinstance(r, F)
    values = []
    for j in range(steps + 1):
        u = r - (r - 1 / r) * j / (2 * steps)
        a, b = root_bounds(u * u - 1)
        values.append((log_bounds(u + a)[0], log_bounds(u + b)[1]))
    if higher:
        top = grid_ratio(higher, 100)
        cap = grid_cap(r, higher, 100)
        z0, z1 = log_bounds(top - F(1, GRID))[0], log_bounds(top)[1]
        l0, l1 = log_bounds(cap - F(1, GRID))[0], log_bounds(cap)[1]
        values = [(min(a, l0), min(b, l1)) for a, b in values]
    else:
        z0, z1 = values[0]
    lo = z0 + sum(z[0] for z in values[1:]) / (2 * steps)
    hi = z1 + sum(z[1] for z in values[:-1]) / (2 * steps)
    return grid_bounds(lo, hi)


def closed_integral_bounds(r, R):
    """The elementary antiderivative in Section 7.5. R=r gives I_r."""
    assert 1 < r <= R
    a, b = root_bounds(R * R - 1)
    c, d = root_bounds((R / r) ** 2 - 1)
    z0 = log_bounds(R + a)[0]
    z1 = log_bounds(R + b)[1]
    ell0 = z0 - log_bounds(R / r + d)[1]
    ell1 = z1 - log_bounds(R / r + c)[0]
    sinh0 = R / r * a - R * d
    sinh1 = R / r * b - R * c
    x = (r + 1 / r) / 2
    y = (r - 1 / r) / 2
    lr, ur = log_bounds(r)
    lo = z0 + (r * ell0 - sinh1 - x * ur + y) / (2 * y)
    hi = z1 + (r * ell1 - sinh0 - x * lr + y) / (2 * y)
    assert 0 < lo <= hi
    return grid_bounds(lo, hi)


def check_constants():
    """Compare exact radical-log and Riemann enclosures at all 36 pairs."""
    grid = (F(1001, 1000), F(101, 100), F(21, 20), F(5, 4), F(3, 2), F(2), F(7, 2), F(10))
    bounds = {r: closed_integral_bounds(r, r) for r in grid}
    tested = 0
    for i, r in enumerate(grid):
        for R in grid[i:]:
            a, b = integral_bounds(r, higher=R if R > r else None)
            c, d = closed_integral_bounds(r, R)
            assert max(a, c) <= min(b, d)
            if R > r:
                assert bounds[r][1] < c <= d < bounds[R][0]
            if r == 2 and R in (2, F(7, 2), 10):
                interval = integer_bracket(2 * root_bounds(c)[0], 2 * root_bounds(d)[1])
                assert (
                    interval
                    == {2: (2713358, 2713359), F(7, 2): (3037421, 3037423), 10: (3657104, 3657105)}[
                        R
                    ]
                )
            tested += 1
    assert tested == 36
    print("Sharp constants by independent rational intervals:", tested, "PASS")


def exp_bounds(x):
    x = F(x)
    assert 0 <= x < 24
    total, t = F(0), F(1)
    for i in range(23):
        total += t
        t *= x / (i + 1)
    return grid_bounds(total, total + t / (1 - x / 24))


def sharp_scale(n, interval):
    """Enclose sqrt(log n) exp(2 sqrt(I log n))."""
    a, b = log_bounds(n)
    u, v = interval
    xlo, xhi = 2 * root_bounds(a * u)[0], 2 * root_bounds(b * v)[1]
    lo = root_bounds(a)[0] * exp_bounds(xlo)[0]
    hi = root_bounds(b)[1] * exp_bounds(xhi)[1]
    return grid_bounds(lo, hi)


# Section 10. The entire depth-two sequence with C=1


def pair_id(i, j, h):
    """Levels are -1 through 3. h=1 for a shared branch, 2 for a shared group."""
    if min(i, j) < 0:
        h = 0
    if max(i, j) >= 2:
        h = min(h, 1)
    if i == j and ((i >= 2 and h == 1) or (i == 1 and h == 2)):
        return None
    return (min(i, j), max(i, j), h)


PAIR_CLASSES = (
    [(-1, j, 0) for j in range(-1, 4)]
    + [(i, j, 0) for i in range(4) for j in range(i, 4)]
    + [(i, j, 1) for i in range(4) for j in range(i, 4) if i != j or i < 2]
    + [(0, 0, 2), (0, 1, 2)]
)
PAIR_INDEX = {p: x for x, p in enumerate(PAIR_CLASSES)}
ADJACENT_PAIRS = {(-1, 0, 0), (0, 1, 2), (1, 2, 1), (2, 3, 1)}
LEAF_PAIR = (2, 3, 1)


def lineage_moves(B, k, i, j, h):
    """Move the first endpoint. Return destination, exact rate, leading power of B.

    k denotes a common bulk group size. The endpoint rates at k and k+1
    also bracket the individual terms for an arbitrary mixture of the two.
    None designates a coalescence. Every leading coefficient is 1.
    """
    E, L = B**2 + 1, B**2 * k
    if i == -1:
        if j == -1:
            yield pair_id(0, j, 0), F(L, E), 1
        else:
            yield pair_id(0, j, 0), F((B - 1) * B * k, E), 1
            yield pair_id(0, j, 1), F((B - 1) * k, E), 0
            yield pair_id(0, j, 2), F(k - (j == 0), E), -1
            if j == 0:
                yield None, F(1, E), -2
    if i == 0:
        yield pair_id(-1, j, 0), F(B**2 - (j == -1), L), -1
        if j == -1:
            yield None, F(1, L), -3
        yield pair_id(1, j, h), F(1, k + 1), -1
    if i == 1:
        yield pair_id(0, j, h), F(k - (h == 2 and j == 0), E), -1
        if h == 2 and j == 0:
            yield None, F(1, E), -2
        yield pair_id(2, j, h), F(1, B + 1), -1
    if i == 2:
        if h and j <= 1:
            yield pair_id(1, j, 1), F(B - 1, k + 1), 0
            yield pair_id(1, j, 2), F(1, k + 1), -1
        else:
            yield pair_id(1, j, h), F(B, k + 1), 0
        yield pair_id(3, j, h), F(1), 0
    if i == 3:
        yield pair_id(2, j, h), F(1, B + 1), -1


def partner_weight(B, k, i, j, h):
    """Sum of 1/d at level j in the indicated relation to a specified site at i."""
    tot = {-1: B**2, 0: B**2 * k, 1: B**2, 2: B, 3: B}
    degree = {-1: B**2 * k, 0: B**2 + 1, 1: k + 1, 2: B + 1, 3: 1}
    num = tot[j]
    if min(i, j) >= 0:
        group = k if j == 0 else 1
        if h == 0:
            num -= tot[j] // B
        elif h == 1:
            num = tot[j] // B - (group if i < 2 and j < 2 else 0)
        else:
            num = group
    if i == j and h == (0 if j == -1 else 2 if j <= 1 else 1):
        num -= 1
    assert num > 0
    return F(num, degree[j])


def pair_rate_intervals(B, k, vary=True):
    """Interval rows in the 25 classes. No assertion of exact lumpability for unequal loads."""
    ans = []
    for i, j, h in PAIR_CLASSES:
        row = []
        for a, b in [(i, j), (j, i)]:
            for (p, r, e), (q, s, f) in zip(
                lineage_moves(B, k, a, b, h), lineage_moves(B, k + int(vary), a, b, h), strict=True
            ):
                assert p == q and e == f and r > 0 and s > 0
                row.append((PAIR_INDEX.get(p, -1), min(r, s), max(r, s)))
        assert any(t < 0 for t, _, _ in row) == ((i, j, h) in ADJACENT_PAIRS)
        ans.append(row)
    return ans


def compare_pair_classes(B, L, ids, rows, unit):
    """Compare every observed row in the finer quotient with the analytic rate intervals."""
    k, extra = divmod(L, B**2)
    rates = pair_rate_intervals(B, k, bool(extra))
    bounds = []
    for entries in rates:
        lo, hi = Counter(), Counter()
        for t, a, b in entries:
            lo[t] += a
            hi[t] += b
        bounds.append((lo, hi))
    keys = [None] * len(ids)
    for (a, b, branch, group), i in ids.items():
        state = pair_id(a[0] - 1, b[0] - 1, 2 if group and branch else int(branch))
        keys[i] = PAIR_INDEX[state]
    assert set(keys) == set(range(25))
    for i, row in enumerate(rows):
        obs = Counter()
        for j, w in row.items():
            if j != i:
                assert keys[j] != keys[i]
                obs[keys[j]] -= w
        if sum(row.values()):
            obs[-1] = sum(row.values())
        lo, hi = bounds[keys[i]]
        assert obs.keys() == lo.keys() == hi.keys()
        for t, n in obs.items():
            assert lo[t] <= F(n, unit) <= hi[t]


def pair_majorant(B, k, vary):
    """Positive trial vector. The row test covers every possible load assignment."""
    entries = pair_rate_intervals(B, k, vary)
    rhs = [int(p in ADJACENT_PAIRS) for p in PAIR_CLASSES]

    def worst(z):
        A = []
        for i, row in enumerate(entries):
            coef = [F(0)] * len(entries)
            for t, lo, hi in row:
                w = hi if t >= 0 and z[t] > z[i] else lo
                coef[i] += w
                if t >= 0:
                    coef[t] -= w
            A.append(coef)
        return A

    # Generate candidates. The only required property is the exact check below.
    A = worst([0] * len(entries))
    for _ in range(8):
        z = rational_system(A, rhs)
        nxt = worst(z)
        if A == nxt:
            break
        A = nxt
    assert min(z) > 0
    for i, row in enumerate(entries):
        total = F(0)
        for t, lo, hi in row:
            diff = z[i] - (z[t] if t >= 0 else 0)
            total += min(lo * diff, hi * diff)
        assert total >= rhs[i]
        if not vary:
            assert total == rhs[i]
    margin = []
    for v in range(-1, 4):
        margin.append(
            sum(
                max(partner_weight(B, u, v, i + j - v, h) for u in (k, k + int(vary))) * p
                for (i, j, h), p in zip(PAIR_CLASSES, z)
                if i == v or j == v
            )
        )
    return z, margin


def branch_constants(B, j):
    """Uniform inequalities for both loads j and j+1 in Section 10."""
    R = F(101, 100)
    C = (1 + R) * (2 + F(2, j))
    P = 1 + R * C * (1 + F((j + 1) * (B + 1), B**2 + 1))
    M = P / (B + 1) + B * (C / (j + 1) + F(j + 1, B**2 + 1))
    Lam = 1 + R * P + B * (1 + R * P - C) / (j + 1) + R * M
    volume = F(1, B) + F(B**2 * (j + 1), B**2 + 1) + F(B**2, j + 1) + F(B, B + 1) + B
    if B >= 7:
        assert max(C, P, M) <= 14 and Lam <= 28 and volume <= F(7 * B, 2)
    return C, P


def check_branch_rows(blocks, B, L):
    """Use the true degree of every neighbor in the local correction to the drift."""
    sizes, adj, deg, ids, _ = blocks
    R = F(101, 100)
    j = L // (B**2)
    C, P = branch_constants(B, j)
    Z = [(0, 1, C, P, 0)[kind] for kind, *_ in ids]
    cost = Counter()
    for i, (kind, branch, _) in enumerate(ids):
        if 1 <= kind <= 3:
            cost[branch] += F(sizes[i], deg[i]) * Z[i]
    for i, (kind, branch, _) in enumerate(ids):
        if kind == 4:
            assert deg[i] == 1 and len(adj[i]) == 1 and Z[adj[i][0]] == P
            continue
        drift = sum(F(sizes[h], deg[h]) * (Z[h] - R * Z[i] - 1) for h in adj[i] if ids[h][0] != 4)
        if kind <= 2:
            assert drift >= 0
        elif B >= 7:
            assert cost[branch] <= 14 and 1 + R * P + R * cost[branch] - drift <= 28


def check_branch_inequalities():
    """Depth two, including a real interval in s, asymptotic constants and all orders."""
    cases = 0
    for B in range(7, 14):
        assert base(2, B + 1, 1) - base(2, B, 1) - 1 == 3 * B**2 + 7 * B + 4
        for j in range(B, B + (3 * B**2 + 7 * B + 4) // B**2 + 1):
            branch_constants(B, j)
            _, row = pair_majorant(B, j, True)
            K = max(row)
            n = B * B * (j + 2) + 2 * B
            assert K < 1000
            assert (1 + F(1, 1000)) * K / (1 - K / 1000) < F(n, 2) - 1
            cases += 1
    assert cases == 29

    R = F(101, 100)
    C, P = F(22, 5), F(58, 5)
    assert 7 * 14 + 4 < 14**2
    assert (1 + R) * (2 + F(2, 14)) <= C
    assert 1 + R * C * (1 + F(18 * 15, 14**2)) <= P
    M = P / 15 + C + F(18, 14)
    assert max(C, P, M) <= 14 and 1 + R * P + 1 + R * P - C + R * M <= 28
    assert 3 + F(5, 14) + F(1, 14**2) <= F(7, 2)
    for k, s in [(100, F(1, 100)), (60, F(1, 1000))]:
        d = 1 - 14 * s
        # Integrate the cubic Taylor lower bound on exp(-k*s*u).
        assert k * sum((-k * s) ** (i - 2) * d**i / factorial(i) for i in range(2, 6)) > 28
    assert 1 + 7 + F(7**2, 2) + F(7**3, 6) > 36
    for B, k, s in [(14, 60, F(1, 1000)), (18, 100, F(1, 100))]:
        threshold = F(B**2 + 2 * B + 2, 1) / (1 + s)
        assert (threshold - F(7 * k, 2)) / 2 > F(1, B) + F(7 * k, 2) * s
    assert base(2, 18, 1) == 6516
    assert F(3307, 63) * R <= 54 and 2 * 410 <= 16 * F(3307, 63)
    print("All-order depth-two inequalities and interval pair majorants:", cases, "PASS")


def check_pair_limit():
    """Formal highest-power cancellations for all 25 rows, then independent exact solves."""
    z = [
        1094,
        1094,
        338,
        -67,
        -472,
        724,
        354,
        118,
        -118,
        236,
        118,
        0,
        59,
        0,
        0,
        -62,
        -124,
        -185,
        -354,
        -249,
        -374,
        -877,
        -1903,
        54,
        108,
    ]
    weights = {-1: -1, 0: 1, 1: 1, 2: 0, 3: 1}
    leading = []
    assert len(z) == len(PAIR_INDEX) == 25
    for (i, j, h), v in zip(PAIR_CLASSES, z):
        scale = weights[i] + weights[j] - h
        moves = []
        for a, b in [(i, j), (j, i)]:
            total = 0
            # The two numerical arguments have no effect on a power or destination.
            for dst, _, power in lineage_moves(7, 7, a, b, h):
                t = scale + h - 1 + power
                assert t <= 0
                if t == 0:
                    total += v
                if dst is not None:
                    u = scale + dst[2] - 1 + power
                    assert u <= 0
                    if u == 0:
                        total -= z[PAIR_INDEX[dst]]
            moves.append(total)
        leading.append(tuple(moves))
        goal = 378 * int((i, j, h) in ADJACENT_PAIRS) - 3307 * int((i, j, h) == LEAF_PAIR)
        assert not goal or scale == 0
        assert sum(moves) == goal
    assert [t for t in leading if t != (0, 0)] == [
        (378, 0),
        (134, -134),
        (236, -236),
        (118, -118),
        (1, -1),
        (169, -169),
        (0, 378),
        (503, -503),
        (-2929, 0),
        (216, 162),
    ]
    tested = 0
    for B in (7, 10, 20, 50, 100, 10**3, 10**4, 10**8):
        for k in (B, B + 1, B + 3):
            n = B * B * (k + 2) + 2 * B
            assert base(2, B, 1) <= n < base(2, B + 1, 1)
            _, row = pair_majorant(B, k, False)
            masses = [F(1, k), F(B**2 * k, B**2 + 1), F(B**2, k + 1), F(B, B + 1), F(B)]
            W = sum(masses)
            # Equal group sizes give the exact coalescent, hence n*rho'(1)/B.
            val = sum(x * p for x, p in zip(masses, row)) / (B * W)
            assert abs(val - F(3307, 126)) < F(170, B)
            tested += 1
    print(
        "Leading coalescence identities:", len(leading), "exact large-order slopes:", tested, "PASS"
    )


# Certificate files and command line


def ranges(seq):
    runs = []
    for n in seq:
        if runs and runs[-1][1] + 1 == n:
            runs[-1][1] = n
        else:
            runs.append([n, n])
    return ", ".join(str(a) if a == b else f"{a}..{b}" for a, b in runs) or "none"


def integer_bracket(lo, hi, unit=10**6):
    return lo * unit // 1, -(-hi * unit // 1)


def check_range(first, last, csv_path, verbose):
    rows = []
    scales = [integral_bounds(r) for r in (F(101, 100), F(1001, 1000))]
    for n in range(first, last + 1):
        row = check_order(n)
        normalized = []
        for j, interval in zip((9, 11), scales):
            a, b = sharp_scale(n, interval)
            normalized.extend((n * row[j] / b, n * row[j + 1] / a))
        a, b, c, d = normalized
        assert F(1, 16) <= a <= b <= F(17, 16)
        assert F(1, 8) <= c <= d <= F(13, 50)
        row += tuple(normalized)
        rows.append(row)
        if verbose or n in (20, 50, 100, 150, 200, 300, 400, 500):
            print(
                "n",
                n,
                "B",
                row[1],
                "pair states",
                row[4],
                "rho(101/100) x 10^6 in",
                integer_bracket(*row[9:11]),
                "rho(1001/1000) x 10^6 in",
                integer_bracket(*row[11:13]),
                flush=True,
            )
    if csv_path:
        import csv

        with open(csv_path, "w", newline="", encoding="utf-8") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(
                [
                    "n",
                    "B",
                    "L",
                    "blocks",
                    "pair_states",
                    "raw_upper",
                    "hit_upper",
                    "slope",
                    "K",
                    "lo_101_100",
                    "hi_101_100",
                    "lo_1001_1000",
                    "hi_1001_1000",
                    "clique_1001_1000",
                    "smaller_slope",
                    "below_clique",
                    "above_clique",
                    "ancestor_cap",
                    "ancestor_states",
                    "distinct_rule_histories",
                    "interval_mark_cap",
                    "interval_degree",
                    "interval_C_pos",
                    "interval_C_neg",
                    "interval_E",
                    "gain_ratio_lo",
                    "gain_ratio_hi",
                    "norm_lo_101_100",
                    "norm_hi_101_100",
                    "norm_lo_1001_1000",
                    "norm_hi_1001_1000",
                ]
            )
            writer.writerows(rows)
    assert len(rows) == last - first + 1
    print("Exact whole-kernel identities and rational bounds:", len(rows), "PASS")
    splits = sum(t[19] for t in rows)
    if first == 20 and last == 500:
        assert splits == 324
    print("Rational scale bounds and two switching rules per order: PASS")
    print("Pair rates vs. 25 classes and depth-two gain intervals:", len(rows), "PASS")
    print("Adaptive rules checked. Orders with different rule histories:", splits, "PASS")
    print(
        "Polynomial signs for all 1 < r <= 1001/1000. Mark caps:",
        Counter(t[20] for t in rows),
        "PASS",
    )
    print("Pair-state range:", min(t[4] for t in rows), max(t[4] for t in rows))
    print("Additional ancestral checks:", Counter(t[17] for t in rows if t[17]))
    print("Slope below clique:", ranges(t[0] for t in rows if t[14]))
    print("Certified below clique at 1001/1000:", ranges(t[0] for t in rows if t[15]))
    print("Certified above clique at 1001/1000:", ranges(t[0] for t in rows if t[16]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=20)
    parser.add_argument("--last", type=int, default=500)
    parser.add_argument("--csv", help="optional file for exact rational records")
    parser.add_argument("--amp-csv", help="optional file for amplifier coefficients and bounds")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    if not 20 <= args.first <= args.last <= 500:
        parser.error("require 20 <= first <= last <= 500")
    if args.csv and args.csv == args.amp_csv:
        parser.error("output CSV paths must differ")
    clique_checks()
    small_certificate(args.verbose)
    derivative_crosscheck()
    stationarity_checks()
    ancestral_orbit_check()
    finite_system_crosscheck()
    check_fitness_two()
    check_layers()
    check_prescribed_powers()
    verify_sharp_construction()
    verify_two_fitness()
    check_constants()
    verify_amp_scale()
    check_branch_inequalities()
    check_pair_limit()
    verify_amplifier(args.first, args.last, args.amp_csv)
    check_range(args.first, args.last, args.csv, args.verbose)
    print("PASS")


if __name__ == "__main__":
    main()
