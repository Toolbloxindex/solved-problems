#!/usr/bin/env python3
"""Exact illumination certificates for paper.pdf. Python 3.10+, Linux, stdlib."""
import resource

CAP = 210_000_000
existing = resource.getrlimit(resource.RLIMIT_AS)
limit = min([CAP] + [n for n in existing if n != resource.RLIM_INFINITY])
resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import comb, gcd, lcm
import sys

SIGNS = (-1, 1)


def check(test, why):
    if not test:
        raise AssertionError(why)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def scale(a, k):
    return tuple(k*x for x in a)


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def basis(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))


def determinant(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1)**i * c * determinant(tuple(r[:i]+r[i+1:] for r in A[1:]))
               for i, c in enumerate(A[0]) if c)


def inverse(A):
    n = len(A)
    m = [list(map(F, a+e)) for a, e in zip(A, basis(n))]
    for j in range(n):
        k = next((i for i in range(j, n) if m[i][j]), None)
        if k is None:
            return None
        m[k], m[j] = m[j], m[k]
        factor = m[j][j]
        m[j] = [x/factor for x in m[j]]
        for i in range(n):
            if i != j and m[i][j]:
                m[i] = list(sub(m[i], scale(m[j], m[i][j])))
    return tuple(tuple(row[n:]) for row in m)


def candidates(rows, center):
    """Solve signed basis equalities. Center None gives |row.v| = 1."""
    d = len(rows[0])
    for ids in combinations(range(len(rows)), d):
        inv = inverse(tuple(rows[i] for i in ids))
        if inv is None:
            continue
        for sign in product(SIGNS, repeat=d):
            rhs = sign if center is None else tuple(center[i]+s for i, s in zip(ids, sign))
            yield tuple(dot(row, rhs) for row in inv)


def vertices(rows, center):
    V = {}
    for p in candidates(rows, center):
        y = tuple(dot(row, p)-c for row, c in zip(rows, center))
        if max(map(abs, y)) <= 1:
            V[p] = tuple((i, int(u)) for i, u in enumerate(y) if abs(u) == 1)
    return V


def masks(rows, V, vectors):
    """A positive dot product means the actual inward light is -v."""
    for v in vectors:
        vals = [dot(row, v) for row in rows]
        yield sum(1 << j for j, active in enumerate(V.values())
                  if all(s*vals[i] > 0 for i, s in active))


def primitive(v):
    """Reduce a nonzero rational vector to an integer vector on the same ray."""
    m = lcm(*(x.denominator for x in v))
    values = tuple(int(m*x) for x in v)
    return tuple(x // gcd(*values) for x in values)


def minimum_cover(rows, V, display=True):
    """Enumerate all open sign chambers, then solve the finite covering problem."""
    witnesses = {}
    for v in candidates(rows, None):
        pattern = tuple(dot(row, v) for row in rows)
        if all(abs(t) >= 1 for t in pattern):
            witnesses[tuple(t > 0 for t in pattern)] = v
    rays = dict(zip(masks(rows, V, witnesses.values()), witnesses.values()))
    sets = sorted(set(rays) - {0})
    maximal = tuple(m for m in sets if not any((m | n) == n and n != m for n in sets))
    options = [tuple(m for m in maximal if m >> i & 1) for i in range(len(V))]
    check(all(options), "uncovered vertex in chamber enumeration")
    order = sorted(range(len(V)), key=lambda i: len(options[i]))

    @lru_cache(maxsize=16384)
    def opt(left):
        if not left:
            return 0
        i = next(i for i in order if left >> i & 1)
        return 1 + min(opt(left & ~m) for m in options[i])

    left = (1 << len(V))-1
    optimum = opt(left)
    inward = []
    while left:
        i = next(i for i in order if left >> i & 1)
        m = next(m for m in options[i] if opt(left & ~m) == opt(left)-1)
        inward.append(primitive(scale(rays[m], -1)))
        left &= ~m
    check(len(inward) == optimum, "cover reconstruction")
    for active in V.values():
        check(any(all(s*dot(rows[i], u) < 0 for i, s in active) for u in inward),
              "integer light certificate")
    if display and "--witnesses" in sys.argv:
        print("Optimal inward lights", inward)
    return optimum


def endpoint_checks():
    # Pre-rounding margins are >= 1. At a midpoint each row either
    # never vanishes, or vanishes only at the indicated endpoint.
    branches = 0
    for A, B in product((-1, 0, 1), repeat=2):
        good = [e for e in SIGNS if 1+e*A > 0 and 1+e*B > 0]
        if good:
            check(A*B != -1, "opposite unit entries")
        else:
            check(A == -B and abs(A) == 1, "tie characterization")
        branches += 1
    # Extremal column i and fixed column j, after signing the active rows.
    for a, b, u, v in product(SIGNS, repeat=4):
        if a*b != -1 or abs(a*v-b*u) > 1:
            continue
        check(u == -v, "determinant orientation")
        for t in SIGNS:
            # One common shift, or antipodal perturbation for i != j.
            check(any((1+e*a > 0 or t*u > 0) and
                      (1+e*b > 0 or t*v > 0) for e in SIGNS), "common shift")
            branches += 1
        # If i = j, move toward zero in that coordinate.
        if (a, b) == (u, v):
            check(all((1+e*a > 0 or -e*a > 0) and
                      (1+e*b > 0 or -e*b > 0) for e in SIGNS), "same column")
            branches += 1
    print("Endpoint and determinant cases", branches)


def light_vectors(rows, center, t, paired):
    d = len(t)
    a, b = rows[d:]
    check(all(abs(x) <= 1 for x in t), "box center")
    check((dot(a, t), dot(b, t)) == center[d:], "projected center")
    check(not paired or not any(t), "paired construction needs t = 0")
    j = next((i for i in range(d) if abs(a[i]) == abs(b[i]) == 1), None)
    signs = list(product(SIGNS, repeat=d))
    M = max(map(abs, a))
    kept = [s for s in signs if abs(dot(a, s)-center[d]) <= 1+M]
    shifts = []
    for s in kept:
        h = list(t)
        if j is not None:
            h[j] += -s[j] if paired else (2*d+1)*(1 if t[j] >= 0 else -1)
        shifts.append(tuple(h))
    eps = F(1, 2)
    for s, h in zip(kept, shifts):
        for r in rows:
            p, q = dot(r, sub(s, t)), dot(r, h)
            if p and q:
                eps = min(eps, F(abs(p), 2*abs(q)))
    vectors = [sub(sub(s, t), scale(h, -eps)) for s, h in zip(kept, shifts)]
    check(all(all(x*y > 0 for x, y in zip(s, v)) for s, v in zip(kept, vectors)),
          "strict coordinate signs")
    if paired:
        check(set(vectors) == {scale(v, -1) for v in vectors}, "antipodal lights")
    return vectors, eps


def hyperplane_number(weights, height):
    """Evaluate the crossing-graph formula with a matching and its dual cover."""
    m = len(weights)
    check(m >= 2 and min(weights) > 0 and abs(height) < sum(weights), "hyperplane input")
    values = {s: dot(s, weights) for s in product(SIGNS, repeat=m)}
    zero = {s for s in values if values[s] == height}
    forced = set()
    edges = []
    for s, low in values.items():
        if low >= height:
            continue
        for i in range(m):
            if s[i] > 0:
                continue
            t = s[:i]+(1,)+s[i+1:]
            if values[t] > height:
                if max(s) < 0:
                    forced.add(t)
                elif min(t) > 0:
                    forced.add(s)
                else:
                    edges.append((s, t))
    adj = {}
    for s, t in edges:
        if s not in forced and t not in forced:
            adj.setdefault(s, []).append(t)
    owner = {}

    def augment(s, seen):
        for t in adj[s]:
            if t in seen:
                continue
            seen.add(t)
            if t not in owner or augment(owner[t], seen):
                owner[t] = s
                return True
        return False

    for s in adj:
        augment(s, set())
    check(len(set(owner.values())) == len(owner), "matching disjointness")
    check(all(t in adj[s] for t, s in owner.items()), "matching edges")
    left = set(adj) - set(owner.values())
    pending = list(left)
    right = set()
    while pending:
        s = pending.pop()
        for t in adj[s]:
            if owner.get(t) == s or t in right:
                continue
            right.add(t)
            check(t in owner, "augmenting path")
            if owner[t] not in left:
                pending.append(owner[t])
                left.add(owner[t])
    cover = (set(adj) - left) | right
    check(len(cover) == len(owner), "dual cardinality")
    check(all(s in cover or t in cover or s in forced or t in forced for s, t in edges),
          "crossing cover")
    return len(zero) + len(forced) + len(owner)


def section_checks():
    cases = 0
    for m in range(2, 10):
        for h in range(1-m, m):
            k, half = divmod(m+h, 2)
            if not half:
                target = comb(m, k)
            elif k in (0, m-1):
                target = m
            else:
                target = min(comb(m, k), comb(m, k+1))
            check(hyperplane_number((1,)*m, h) == target, "equal-weight section")
            cases += 1
    # Eliminate y_m, then enumerate chambers of the entire product directly.
    def compare(weights, h, q):
        d = len(weights) - 1 + q
        slab = tuple(F(x, weights[-1]) for x in weights[:-1]) + (0,)*q
        rows = basis(d) + (slab,)
        V = vertices(rows, (0,)*d + (F(h, weights[-1]),))
        target = (1 << q) * hyperplane_number(weights, h)
        check(target == minimum_cover(rows, V, display=False),
              ("weighted section", weights, h, q))

    for weights in ((1, 2, 3, 4), (1, 1, 1, 3), (2, 3, 4, 5), (1, 2, 2, 2)):
        for h in range(1-sum(weights), sum(weights)):
            compare(weights, h, 0)
            cases += 1
    for weights, h in (((1, 2), -1), ((1, 2, 3), F(-3, 2)),
                       ((1, 1, 10), -9), ((1, 1, 1), F(1, 2))):
        for q in (1, 2):
            compare(weights, h, q)
            cases += 1
    check(cases == 158, "section census")
    print("Hyperplane comparisons", cases)


def one_slab():
    a = (1, 1, 1, 1)
    rows = basis(4) + (a,)
    center = (0, 0, 0, 0, F(1, 2))
    V = vertices(rows, center)
    for i, r in enumerate(rows):
        vals = [dot(r, p)-center[i] for p in V]
        check(min(vals) == -1 and max(vals) == 1, "one-slab width")
    check(count_facets(V, len(rows)) == 10, "one-slab facets")
    lights = []
    for s in product(SIGNS, repeat=4):
        if dot(a, s) < -F(1, 2):
            continue
        target = 1 if dot(a, s) >= F(3, 2) else -1
        j = next(i for i in range(4) if a[i]*s[i]*target > 0)
        v = tuple(5*y if i == j else y for i, y in enumerate(s))
        check(target*dot(a, v) > 0, "one-slab sign")
        lights.append(v)
    hit = 0
    for m in masks(rows, V, lights):
        hit |= m
    check(hit == (1 << len(V))-1, "one-slab coverage")
    result = len(V), len(lights), minimum_cover(rows, V)
    check(result == (30, 11, 10), "one-slab values")
    check(hyperplane_number((1,)*5, F(1, 2)) == result[-1], "appended coordinate")
    print("One slab (vertices, constructed lights, exact minimum)", result)


def count_facets(V, n):
    # A supporting inequality gives a facet iff the incident vertices
    # have a barycenter that is strict in every other inequality.
    count = 0
    for i, sign in product(range(n), SIGNS):
        incident = [set(active) for active in V.values() if (i, sign) in active]
        if incident and len(set.intersection(*incident)) == 1:
            count += 1
    return count


def case(name, extra, c, t, paired=False, expected=None, fails=None):
    d = len(t)
    rows = basis(d) + tuple(tuple(map(F, a)) for a in extra)
    center = (0,)*d + c
    determinants = [abs(determinant(minor)) for minor in combinations(rows, d)]
    check(max(determinants) == 1, "frame not maximal")
    V = vertices(rows, center)
    check(V, "no vertices")
    expected_facets = 7 if name == "boundary center" else 2*len(rows)
    check(count_facets(V, len(rows)) == expected_facets, "facet count")
    for i, r in enumerate(rows):
        vals = [dot(r, p)-center[i] for p in V]
        check(min(vals) == -1 and max(vals) == 1, "support width")
    signs = list(product(SIGNS, repeat=d))
    full = (1 << len(V))-1

    def uncovered(vectors):
        hit = 0
        for m in masks(rows, V, vectors):
            hit |= m
        return (full ^ hit).bit_count()

    raw = uncovered(signs)
    if fails is not None:
        check(fails in V, "obstruction point is not a vertex")
        check(uncovered(signs) > 0, "missing obstruction")
        check(all(m == 0 for m in masks(rows, {fails: V[fails]}, signs)), "sign obstruction")
        check(determinants.count(1) == 1, "maximum frame is not unique")
        for s in signs:
            check(any(sign*dot(rows[i], s)*100 + sum(map(abs, rows[i])) < 0
                      for i, sign in V[fails]), "perturbation obstruction")
        # Small integer inward directions displayed in Section 5.2.
        inward = ((-1, 1, 1, 2), (1, 1, -1, -2), (1, -1, 1, -1), (1, -1, -1, 2),
                  (-4, 1, 1, -4), (-4, 1, -4, 1), (1, 1, 1, -1), (1, 1, -1, 1))
        check(uncovered([scale(u, -1) for u in inward]) == 0, "eight inward lights")
        count = "n/a"
    else:
        vectors, eps = light_vectors(rows, center, t, paired)
        check(eps > 0, "positive perturbation")
        check(uncovered(vectors) == 0, "perturbed vectors do not cover")
        count = len(vectors)
    optimum = minimum_cover(rows, V)
    answer = len(V), raw, count, optimum
    print(name, answer)
    if expected is not None:
        check(answer == expected, "certificate mismatch for " + name)
    return answer


def main():
    endpoint_checks()
    section_checks()
    one_slab()
    q = F
    print("Cases (vertices, missed by raw signs, constructed lights, exact minimum)")
    case("two cuts", ((1,1,1,1), (q(1,2),q(1,2),-q(1,2),-q(1,2))),
         (0,0), (0,0,0,0), True, (36, 0, 14, 9))
    case("offset", ((1,1,1,1), (q(1,2),q(1,2),-q(1,2),-q(1,2))),
         (q(1,2),0), (q(1,8),)*4, expected=(36, 0, 10, 9))
    case("ties", ((1,q(1,2),q(1,3),q(1,6)), (-1,q(1,4),q(1,4),q(1,2))),
         (0,0), (0,0,0,0), True, (28, 2, 16, 11))
    case("boundary center", ((q(1,2),1,0,0),(q(1,2),-1,0,0)),
         (-q(1,2),-q(1,2)), (-1,0,0,0), expected=(12, 4, 16, 12))
    case("three rows", ((q(-13,20),q(-13,20),q(127,200),q(125,200)),
                        (q(9,10),0,q(41,100),q(41,100)),
                        (0,q(9,10),q(41,100),q(41,100))),
         (0,0,0), (0,0,0,0), expected=(42, 2, "n/a", 8), fails=(q(1,5),q(1,5),1,1))
    print("RLIMIT_AS", limit, "bytes, peak RSS",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, "KiB")
    print("PASS, 0 failures")


if __name__ == "__main__":
    main()
