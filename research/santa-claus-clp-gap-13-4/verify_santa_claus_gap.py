"""Exact arithmetic and finite checks accompanying PROOF.md.

Run with Python 3. No external files or packages are needed.
The homology and product proofs for arbitrary size are in the paper.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def inv(x):
    if x == 0:
        raise ValueError("zero reciprocal")
    return F(x.denominator, x.numerator)


M, q, t = F(5, 2), F(5, 4), F(1, 4)
A, B, C = F(9, 8), F(17, 16), F(1)
LA, LB, U, D = F(2), F(3, 2), F(1, 2), F(3, 8)
large, larger, huge = F(17, 20), F(37, 40), F(19, 20)
pairbound, smallA, smallB = F(37, 20), F(2, 5), F(3, 10)
threshold, discount = F(7, 8), F(1, 16)


def lp():
    # Normalized rows of (8) in a,b,c,u,d,x order with an upper bound.
    rows = (
        ((4, 0, 0, 1, 0, 0), 2*M),
        ((0, 0, -2, -1, 0, 0), -M),
        ((0, 0, 5, 0, 0, 0), 2*M),
        ((0, 2, 0, 0, 1, 0), M),
        ((-1, 0, -1, 0, -1, 0), -M),
        ((-1, -1, 0, 0, 0, -q), -M),
    )
    point = A, B, C, U, D, t
    weights = F(3, 8), F(3, 8), F(1, 4), F(1, 2), F(1, 2), F(1)
    check(min(point) >= 0 and min(weights) >= 0, "LP signs")
    total = [F(0)]*6
    rhs = F(0)
    for (row, bound), w in zip(rows, weights, strict=True):
        check(sum(i*j for i, j in zip(row, point, strict=True)) == bound,
              "primal equality")
        for j, a in enumerate(row):
            total[j] += a*w
        rhs += w*bound
    check(total == [0, 0, 0, 0, 0, -q], "Farkas left side")
    check(rhs == F(-5, 16) == -q*t, "Farkas right side")
    check(3+t == F(13, 4) and (3+t)*F(4, 13) == 1, "scale")
    check(F(17, 5)-(3+t) == F(3, 20) > 0, "strict gain")
    print("LP primal and Farkas dual agree. Gap 13 over 4. Gain 3 over 20.")


def price(x, cap, slope, floor):
    return min(cap, slope*x, max(floor, q*x))


def prices():
    # All pairwise crossings of the affine pieces. On each closed
    # subinterval every min and max is affine once the branch is fixed.
    # Check both limiting prices at the discontinuity.
    check(A >= B >= C == 1 and LA >= LB >= q > 0, "price order")
    check(U > D > 0 and U == q*smallA and D == q*smallB, "steps")
    lines = {(F(0), c) for c in (0, U, D, A, B, C, M)}
    lines.update((s, F(0)) for s in (q, LA, LB))
    lines.add((q, -discount))
    points = {F(0), F(1), smallA, smallB, t, large, larger, huge, threshold}
    for (a, b), (c, d) in combinations(sorted(lines), 2):
        if a != c:
            x = (d-b)*inv(a-c)
            if 0 <= x <= 1:
                points.add(x)
    grid = sorted(points)
    for lo, hi in zip(grid, grid[1:]):
        low_cap = hi <= threshold
        for x in (lo, hi):
            capA = max(C, q*x-discount) if low_cap else A
            check(C <= capA <= A, "A cap range")
            if low_cap:
                check(capA+C+q*(1+t-x) >= M, "discounted A plus another cap")
            pieces = ((capA, LA, U), (B, LB, D), (C, q, F(0)))
            pa, pb, pc = vals = [price(x, *p) for p in pieces]
            for v, (cap, slope, floor) in zip(vals, pieces, strict=True):
                check(0 <= v <= cap and v <= slope*x, "upper prices")
                check(v >= min(cap, q*x), "uncapped lower price")
                check(v <= max(floor, q*x), "third piece")
            check(pc == min(C, q*x), "phase C")
            check(pa >= min(U, LA*x), "early thin price A")
            check(min(pa, pb) >= min(D, LB*x), "early thin price AB")
            if x <= smallA:
                check(pa <= U, "A singleton center")
            if x <= smallB:
                check(pb <= D, "B singleton center")
    print("Piecewise prices verified on", len(grid)-1, "exact intervals.")


def explosions():
    e = 2*LA*(1-large)
    f = 2*LA*(1-larger)
    g = 2*LB*(1-huge)
    check(pairbound == 2*larger == 1+large, "tip bounds")
    check(0 < large < threshold < larger < huge < 1, "tip order")
    check(e == F(3, 5) < A and f == F(3, 10) < U, "A tails")
    check(g < D < B and smallB < smallA < 1, "B tails")
    check(2*LA == 4 and 4*(1-threshold) == U < e, "center cost")
    # Both closed branches tested at the split, including the worse cap.
    for delta in (0, 1-threshold):
        check(4*delta <= U and 4*A+U <= 2*M, "full cap case")
    for delta in (1-threshold, 1-large):
        cap = q*(1-delta)-discount
        check(C <= cap <= A and cap == F(19, 16)-q*delta, "affine cap")
        check(4*delta >= U, "multiple items")
        check(3*A+cap+4*delta <= F(199, 40) < 2*M, "discount case")
    check(3*A+F(19, 16)+(4-q)*F(3, 20) == F(199, 40), "endpoint")
    cases = [
        ("adjacent copies", 1, 2*A),
        ("omit a", 1, U+LA),
        ("meet center pair", 1, A+e),
        ("meet center larger", 1, A+e+f),
        ("hit second tip and force", 2, 2*A+e+LA),
        ("omit b", 2, 2*A+e+LA),
        ("both tips full price", 2, 4*A+U),
        ("both tips with discount", 2, F(199, 40)),
        ("B pair", 1, 2*B+D),
        ("B larger", 1, B+g+D),
        ("B omit", 1, D+LB),
        ("C two blocks", 1, 2*q),
        ("C four blocks", 2, 4*q),
        ("C small union", 2, q*(2+1+1)),
        ("C three items and a block", 2, q*(3+1)),
        ("C five items", 2, 5*C),
        ("residual weighted incidence", 1, 2*q),
    ]
    for name, count, charge in cases:
        check(0 <= charge <= count*M, name)
    check(2*B+D == M == U+LA and 4*A+U == 5*C == 2*M == 4*q,
          "tight budgets")
    print("Explosion and residual budgets verified in", len(cases), "cases.")


def configurations():
    check(q*(2+t) >= M, "zero caps")
    check(C+q*(1+t) >= M, "one cap")
    check(3*C >= M, "three or more caps")
    check(M-2*C == U == q*smallA == LA*t, "two caps")
    check(2+t-smallA == pairbound, "first stopping rule")
    check(1+t-smallB == huge and LB*t == D == M-A-C, "second stopping rule")
    check(C+q*(1+t)-discount == M, "small A with any cap")
    for i, j in combinations_with_replacement(range(3), 2):
        cap = (A, B, C)
        deficit = M-cap[i]-cap[j]
        if i > 0:
            check(deficit <= LA*t and deficit <= q*(2+t-pairbound),
                  "two later caps")
        elif j < 2:
            check(q*t >= deficit, "full A with A or B")
        else:
            check(deficit == D == q*(1+t-huge) == q*smallB, "full A with C")
            check(LA >= LB and LB*t == deficit, "A with C early mass")
    print("Configuration cases verified, including all six cap pairs.")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def rank(columns):
    # Integer elimination on oriented augmented boundary columns.
    pivots = {}
    for col in columns:
        while any(col):
            j = next(i for i, a in enumerate(col) if a)
            if j not in pivots:
                pivots[j] = col
                break
            p = pivots[j]
            col = [p[j]*a-col[j]*b for a, b in zip(col, p)]
    return len(pivots)


def all_edges(n):
    return tuple((1 << i) | (1 << j) for i, j in combinations(range(n), 2))


INF = 100


@lru_cache(maxsize=6000)
def eta(vertices, edges):
    faces = [[] for _ in range(vertices.bit_count()+1)]
    s = vertices
    while True:
        if all(s & e != e for e in edges):
            faces[s.bit_count()].append(s)
        if not s:
            break
        s = (s-1) & vertices
    incoming = 0
    for k, basis in enumerate(faces):
        index = {x: j for j, x in enumerate(basis)}
        cols = []
        if k+1 < len(faces):
            for x in faces[k+1]:
                col = [0]*len(basis)
                for j, b in enumerate(bits(x)):
                    col[index[x ^ b]] = (-1)**j
                cols.append(col)
        outgoing = rank(cols)
        check(incoming+outgoing <= len(basis), "chain ranks")
        if len(basis) > incoming+outgoing:
            return k
        incoming = outgoing
    return INF


def graph_checks():
    count = 0
    for n in range(6):
        v = (1 << n)-1
        possible = all_edges(n)
        for mask in range(1 << len(possible)):
            edges = tuple(e for j, e in enumerate(possible) if mask >> j & 1)
            k = eta(v, edges)
            count += 1
            if any(not any(b & e for e in edges) for b in bits(v)):
                check(k == INF, "isolated vertex")
            if not v:
                check(k == 0, "empty graph")
            for e in edges:
                deletion = eta(v, tuple(f for f in edges if f != e))
                rest = v & ~e
                for f in edges:
                    if f & e:
                        rest &= ~f
                boom = eta(rest, tuple(f for f in edges if f & rest == f))
                check(k >= min(deletion, 1+boom), "edge inequality")
    check(count == 1100, "all labeled graphs through five vertices")
    print("Augmented homology and edge inequality checked on", count, "graphs.")


def incidence_checks():
    # All subgraphs on these five labels, with a repeated pair, triples,
    # and disjoint pairs. Search rational certificates directly.
    labels = (3, 3, 12, 7, 14)
    n = len(labels)
    dot = tuple(tuple((a & b).bit_count() for b in labels) for a in labels)
    possible = tuple(e for e in all_edges(n)
                     if labels[(e & -e).bit_length()-1] & labels[e.bit_length()-1])
    tested = finite = 0
    witnessed = set()
    for mask in range(1 << len(possible)):
        edges = tuple(e for i, e in enumerate(possible) if mask >> i & 1)
        k = eta((1 << n)-1, edges)
        tested += 1
        if k == INF:
            continue
        finite += 1
        if k in witnessed:
            continue
        # The domination inequalities depend only on the labels and k.
        for units in combinations_with_replacement(range(n), 2*k):
            if all(sum(row[i] for i in units) >= 2 for row in dot):
                witnessed.add(k)
                break
        check(k in witnessed, "incidence certificate")
    check(finite > 0 and tested == 256, "incidence test coverage")
    print("Incidence bound checked on", tested, "graphs with repeated labels.")


def product_checks():
    # All nondecreasing positive thin profiles on a grid, including
    # profiles whose unused items lie in no bundle.
    tested = passed = swaps = outside = 0
    for n in range(2, 8):
        items = (1 << n)-1
        for vals in combinations_with_replacement(range(1, 9), n):
            if not 9 <= sum(vals) <= 18:
                continue
            tested += 1
            value = [0]*(items+1)
            for s in range(1, items+1):
                b = s & -s
                value[s] = value[s ^ b]+vals[b.bit_length()-1]
            bundles = {s for s in range(1, items+1)
                       if value[s] >= 9 and all(value[s ^ x] < 9 for x in bits(s))}
            check(bool(bundles), "positive bundle family")
            hits = [h for h in range(1, items+1)
                    if all((e & h).bit_count() == 1 for e in bundles)]
            options = {}
            for e in bundles:
                for x in bits(e):
                    options[e, x] = [h for h in hits if h & x and
                                     all(value[(e ^ x) | y] >= 9 for y in bits(h))]
            if not all(options.values()):
                continue
            passed += 1
            e = min(bundles, key=lambda a: (a.bit_count(), a))
            for groups in product(*(options[e, x] for x in bits(e))):
                check(all(a & b == 0 for a, b in combinations(groups, 2)), "groups")
                choices = {sum(row) for row in product(*(bits(h) for h in groups))}
                check(choices == bundles, "full product")
                check(all(value[items ^ h] < 9 for h in groups), "free remainder")
                swaps += len(choices) > 1
                outside += sum(groups) != items
    check(tested > passed > 0 and min(swaps, outside) > 0, "product test diversity")
    print("Product lemma checked on", passed, "eligible profiles among", tested, "profiles.")


def allocation_checks():
    half = F(1, 2)
    # Rows 0 and 1, columns 0 and 1. Bits 4 and 5 are the extra items.
    wants = (19, 28, 37, 42)
    values = (1, 1, 1, 1, 2, 2)
    demand = tuple(tuple(i for i, w in enumerate(wants) if w >> j & 1)
                   for j in range(len(values)))
    usage = [F(0)]*len(values)
    for w in wants:
        row = ((w & 15, half), (w & 48, half))
        check(sum(weight for _, weight in row) == 1, "configuration demand")
        for bundle, weight in row:
            check(bundle & w == bundle, "eligibility")
            check(sum(a for j, a in enumerate(values) if bundle >> j & 1) == 2,
                  "configuration value")
            for j in range(len(values)):
                if bundle >> j & 1:
                    usage[j] += weight
    check(usage == [1]*6 and sum(values) == 2*len(wants), "LP optimality")
    opt = count = 0
    for assignment in product(*demand):
        loads = [0]*4
        for j, player in enumerate(assignment):
            loads[player] += values[j]
        opt = max(opt, min(loads))
        count += 1
    check(count == 64 and opt == 1 and 2*opt == 2, "integral optimum")
    check((3+t)*opt >= 2, "guarantee on gap example")
    print("Gap-two example verified on all", count, "full eligible allocations.")


def instance_grid():
    # Three players, all multisets of three interest masks for each
    # profile. Each takes two half-weight configurations at threshold 4.
    seen = feasible = 0
    for values in ((1, 2, 2, 3, 4), (1, 1, 2, 4, 4), (1, 2, 3, 3, 4)):
        masks = range(1 << len(values))
        total = [sum(v for j, v in enumerate(values) if m >> j & 1)
                 for m in masks]

        def minimal(target):
            return [m for m in masks if total[m] >= target
                    and all(total[m ^ x] < target for x in bits(m))]

        big = minimal(4)
        little = minimal(2)
        pairs = {}
        singles = {}
        for w in masks:
            eligible = [a for a in big if a & w == a]
            pairs[w] = [(a | b, a & b)
                        for a, b in combinations_with_replacement(eligible, 2)]
            singles[w] = [a for a in little if a & w == a]
        for wants in combinations_with_replacement(masks, 3):
            seen += 1
            for (a, aa), (b, bb), (c, cc) in product(*(pairs[w] for w in wants)):
                # The single letters mark at least one use. The doubled
                # letters mark two uses by one player. Capacity is two.
                if aa & (b | c) or bb & (a | c) or cc & (a | b) or a & b & c:
                    continue
                feasible += 1
                check(any(not ((x & y) | (x & z) | (y & z))
                          for x, y, z in product(*(singles[w] for w in wants))),
                      "allocation grid")
                break
    check(seen == 17952 and 0 < feasible < seen and 1 < 4*F(4, 13) <= 2,
          "instance coverage and rounded target")
    print("Three-player tests passed for", feasible,
          "half-integral witnesses among", seen, "instances.")


def main():
    lp()
    prices()
    explosions()
    configurations()
    graph_checks()
    incidence_checks()
    product_checks()
    allocation_checks()
    instance_grid()
    print("All checks passed.")


if __name__ == "__main__":
    main()
