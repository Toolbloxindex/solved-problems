"""Exact controls for the two-root cut identity and the K9-minus-matching example.

SPDX-License-Identifier: Apache-2.0
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from random import Random


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def arc_path(n, arcs, mask, source, target):
    """Return one path as an edge mask, or None when the vertices are separated."""
    if source == target:
        return 0
    visited = {source}
    pending = [(source, 0)]
    while pending:
        vertex, path = pending.pop()
        for i in bits(mask):
            u, v = arcs[i]
            if vertex == v:
                u, v = v, u
            if u == vertex and v not in visited:
                extended = path | (1 << i)
                if v == target:
                    return extended
                visited.add(v)
                pending.append((v, extended))
    return None


def forest(n, arcs, mask):
    count = n
    components = list(range(n))
    for i in bits(mask):
        u, v = arcs[i]
        a, b = components[u], components[v]
        if a != b:
            count -= 1
            components = [a if label == b else label for label in components]
    return n - count == mask.bit_count()


def min_coefficients(n, arcs):
    """Enumerate Eulerian masks in the input orientation and find the first layer."""
    neighbors = [[] for _ in range(n)]
    for i, (u, v) in enumerate(arcs):
        neighbors[u].append((i, v, 1))
        neighbors[v].append((i, u, -1))
    # Process all unassigned incident edges of one vertex at a time.
    rows = []
    pending = set(range(n))
    while pending:
        vertex = min(pending, key=lambda v: (sum(w in pending for _, w, _ in neighbors[v]), v))
        pending.remove(vertex)
        rows.append((vertex, [(i, w, sign) for i, w, sign in neighbors[vertex] if w in pending]))

    balance = [0] * n
    eulerian = []

    def visit(step, mask):
        if step == n:
            eulerian.append((mask, (-1) ** mask.bit_count()))
            return
        vertex, row = rows[step]
        for local_mask in range(1 << len(row)):
            selected = [row[i] for i in bits(local_mask)]
            if balance[vertex] + sum(sign for _, _, sign in selected) != 0:
                continue
            for i, w, sign in selected:
                balance[w] -= sign
            visit(step + 1, mask | sum(1 << i for i, _, _ in selected))
            for i, w, sign in selected:
                balance[w] += sign

    visit(0, 0)
    for k in range(len(arcs) + 1):
        coefficients = {}
        for indices in combinations(range(len(arcs)), k):
            deleted = sum(1 << i for i in indices)
            diff = sum(sign for mask, sign in eulerian if not mask & deleted)
            if diff:
                coefficients[deleted] = diff
        if coefficients:
            return k, coefficients, len(eulerian)
    raise AssertionError("deleting all arcs must give a nonzero coefficient")


def cycle_traversal(arcs, cycle):
    first = next(bits(cycle))
    start, vertex = arcs[first]
    signs = {first: 1}
    remaining = cycle ^ (1 << first)
    for _ in range(cycle.bit_count() - 1):
        i, = [i for i in bits(remaining) if vertex in arcs[i]]
        u, v = arcs[i]
        signs[i] = 1 if vertex == u else -1
        vertex = v if vertex == u else u
        remaining ^= 1 << i
    assert vertex == start and not remaining
    return signs


def check_energy(n, arcs, summary):
    k, coeff, eulerian_count = min_coefficients(n, arcs)
    summary[f"k={k}"] += 1
    summary["Eulerian subsets"] += eulerian_count
    forests = [mask for mask in coeff if forest(n, arcs, mask)]
    assert forests
    for r, s in combinations(range(n), 2):
        summary["root pairs"] += 1
        diagonal = external = 0
        internal = defaultdict(int)
        has_separating = False
        for deleted in forests:
            path = arc_path(n, arcs, deleted, r, s)
            if path is None:
                has_separating = True
                continue
            a = coeff[deleted]
            diagonal += path.bit_count() * a * a
            for e in bits(path):
                restored = deleted ^ (1 << e)
                side = [arc_path(n, arcs, restored, r, v) is not None for v in range(n)]
                cut_e = int(side[arcs[e][0]]) - int(side[arcs[e][1]])
                cut_total = a * cut_e
                for f, (u, v) in enumerate(arcs):
                    if deleted & (1 << f):
                        continue
                    cut_f = int(side[u]) - int(side[v])
                    exchanged = restored | (1 << f)
                    cut_total += cut_f * coeff.get(exchanged, 0)
                    if not cut_f:
                        continue
                    term = a * cut_e * cut_f * coeff.get(exchanged, 0)
                    if arc_path(n, arcs, deleted, u, v) is None:
                        if term:
                            assert forest(n, arcs, exchanged)
                            assert arc_path(n, arcs, exchanged, r, s) is None
                        external += term
                    else:
                        internal[deleted | (1 << f)] += term
                assert not cut_total
        assert has_separating
        for augmented, actual in internal.items():
            cycle = sum(1 << h for h in bits(augmented) if forest(n, arcs, augmented ^ (1 << h)))
            signs = cycle_traversal(arcs, cycle)
            assert sum(sign * coeff.get(augmented ^ (1 << h), 0) for h, sign in signs.items()) == 0
            h = next(bits(cycle))
            # Removing h identifies which cycle arc is used by the root path.
            path = arc_path(n, arcs, augmented ^ (1 << h), r, s)
            assert path is not None
            b = sum(signs[i] * coeff.get(augmented ^ (1 << i), 0) for i in bits(path & cycle))
            assert actual == 2 * b * b
            summary["cycle groups"] += 1
            summary["positive cycle groups"] += int(actual > 0)
        assert diagonal + sum(internal.values()) + external == 0
        summary["positive path diagonals"] += int(diagonal > 0)


def labelled_hosts(summary):
    for n in range(2, 6):
        complete = tuple(combinations(range(n), 2))
        for host in range(1, 1 << len(complete)):
            if any(arc_path(n, complete, host, 0, v) is None for v in range(n)):
                continue
            summary["hosts"] += 1
            edges = tuple(complete[i] for i in bits(host))
            # Every orientation of the same score differs by an Eulerian reversal.
            # The signed coefficients change by one global sign at the first nonzero layer.
            representatives = {}
            for reverse in range(1 << len(edges)):
                arcs = tuple((v, u) if reverse >> i & 1 else (u, v)
                             for i, (u, v) in enumerate(edges))
                score = tuple(sum(v == u for u, _ in arcs) for v in range(n))
                representatives.setdefault(score, arcs)
            summary["orientations"] += 1 << len(edges)
            summary["score vectors"] += len(representatives)
            for arcs in representatives.values():
                check_energy(n, arcs, summary)


def exact_coefficient(edges, n, demand):
    """Coefficient by eliminating one vertex and all its remaining edges."""
    pending = set(range(n))
    rows = []
    while pending:
        v = min(pending, key=lambda u: (sum(u in e and set(e) <= pending for e in edges), u))
        pending.remove(v)
        rows.append((v, tuple((b, False) if a == v else (a, True) for a, b in edges
                              if v in (a, b) and (b if a == v else a) in pending)))

    @cache
    def visit(step, needs):
        if step == n:
            return 1
        v, row = rows[step]
        need = needs[v]
        if not 0 <= need <= len(row):
            return 0
        value = 0
        for outgoing in combinations(range(len(row)), need):
            chosen = set(outgoing)
            successor = list(needs)
            sign = 1
            for i, (w, v_is_larger) in enumerate(row):
                chose_v = i in chosen
                if not chose_v:
                    successor[w] -= 1
                if chose_v == v_is_larger:
                    sign = -sign
            if min(successor) >= 0:
                successor[v] = 0
                value += sign * visit(step + 1, tuple(successor))
        return value

    return visit(0, demand)


def expansion_check(edges, demand):
    """Multiply edge factors in two independent halves and match exponents."""
    split = len(edges) // 2
    counts = []
    for half in (edges[:split], edges[split:]):
        coefficients = Counter()
        for choices in range(1 << len(half)):
            powers = [0] * len(demand)
            for i, edge in enumerate(half):
                powers[edge[choices >> i & 1]] += 1
            coefficients[tuple(powers)] += (-1) ** choices.bit_count()
        counts.append(coefficients)
    return sum(value * counts[1][tuple(need - used for need, used in zip(demand, powers))]
               for powers, value in counts[0].items())


def dense_example():
    n = 9
    removed = {(0, 1), (2, 3), (4, 5), (5, 6), (6, 7), (7, 8), (4, 8)}
    graph = tuple(e for e in combinations(range(n), 2) if e not in removed)
    degree = [sum(v in e for e in graph) for v in range(n)]
    assert degree == [7] * 4 + [6] * 5 and len(graph) == 29
    demand = tuple((d - 1) // 2 for d in degree)
    nonempty = range(1, 1 << n)
    edge_connectivity = min(sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in graph)
                            for mask in range(1, (1 << n) - 1))
    assert edge_connectivity == 6
    assert max(sum(demand[v] + 1 for v in bits(mask))
               - sum(bool(mask & ((1 << u) | (1 << v))) for u, v in graph) for mask in nonempty) == 2
    rng = Random(271828)
    for _ in range(100):
        retained = tuple(sorted(rng.sample(graph, sum(demand))))
        coefficient = exact_coefficient(retained, n, demand)
        if coefficient:
            assert coefficient == expansion_check(retained, demand)
            print(f"K9 minus a five-cycle and a disjoint matching of size two: edge connectivity {edge_connectivity}, "
                  f"maximal-demand coefficient {coefficient}.")
            print("Retained edges:", retained)
            return
    raise AssertionError("sample cap exhausted")


def main():
    summary = Counter()
    labelled_hosts(summary)
    print("All connected labelled hosts of orders 2 through 5:", dict(sorted(summary.items())),
          flush=True)
    for n in (5, 7):
        cyclic_tournament = tuple((u, (u + d) % n) for u in range(n) for d in range(1, (n + 1) // 2))
        summary = Counter()
        check_energy(n, cyclic_tournament, summary)
        print(f"Cyclic tournament K{n}:", dict(sorted(summary.items())), flush=True)
    cycle_control = (
        (1, 0), (2, 0), (3, 0), (0, 5), (0, 6), (1, 2), (3, 1), (5, 1), (6, 1),
        (3, 2), (2, 4), (2, 6), (4, 3), (3, 5), (6, 3), (4, 5), (6, 4), (6, 5),
    )
    summary = Counter()
    check_energy(7, cycle_control, summary)
    assert summary["positive cycle groups"] == 12
    print("Seven-vertex control with nonzero cycle contributions:",
          dict(sorted(summary.items())), flush=True)
    triangle = ((0, 1), (1, 2), (2, 0))
    check_energy(3, triangle, Counter())
    k, coefficients, _ = min_coefficients(3, triangle)
    assert k == 1 and len(coefficients) == 3
    assert all(mask != 0 for mask in coefficients)
    print("Directed triangle: two roots separate; no minimum deletion separates three roots.")
    dense_example()


if __name__ == "__main__":
    main()
