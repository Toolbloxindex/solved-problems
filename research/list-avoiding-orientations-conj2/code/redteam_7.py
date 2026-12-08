"""Small exhaustive checks independent of the manuscript's replay."""
from itertools import combinations, product


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def signed_balance(arcs, target, *, eulerian=False):
    """Expand edge choices directly, pruning negative tail-score budgets."""
    need = list(target)

    def visit(i):
        if i == len(arcs):
            return int(not any(need))
        u, v = arcs[i]
        if eulerian:
            without = visit(i + 1)
            need[u] -= 1
            need[v] += 1
            with_arc = visit(i + 1)
            need[u] += 1
            need[v] -= 1
            return without - with_arc
        result = 0
        for tail, sign in ((u, 1), (v, -1)):
            if need[tail]:
                need[tail] -= 1
                result += sign * visit(i + 1)
                need[tail] += 1
        return result

    return visit(0)


def forest_components(n, edges):
    components = list(range(n))
    for u, v in edges:
        source, destination = components[u], components[v]
        if source == destination:
            return None
        components = [destination if c == source else c for c in components]
    return components


def check_root_separation():
    possible = tuple(combinations(range(4), 2))
    digraph_count = root_count = two_deletion_count = 0
    for states in product((0, 1, -1), repeat=len(possible)):
        arcs = tuple(edge[::sign] for edge, sign in zip(possible, states) if sign)
        for size in range(len(arcs) + 1):
            nonzero = []
            for deleted in combinations(arcs, size):
                remaining = tuple(arc for arc in arcs if arc not in deleted)
                if signed_balance(remaining, (0,) * 4, eulerian=True):
                    nonzero.append(deleted)
            if nonzero:
                break
        forests = [forest_components(4, deleted) for deleted in nonzero]
        for r, s in possible:
            assert any(c is not None and c[r] != c[s] for c in forests)
            root_count += 1
        digraph_count += 1
        two_deletion_count += size >= 2
    joined_triangles = ((0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (2, 3))
    zero = (0,) * 6
    minimum = []
    for size in range(3):
        for deleted in combinations(joined_triangles, size):
            remaining = tuple(arc for arc in joined_triangles if arc not in deleted)
            if signed_balance(remaining, zero, eulerian=True):
                assert size == 2
                minimum.append(deleted)
    assert len(minimum) == 9
    for r, s in combinations(range(6), 2):
        assert any(c is not None and c[r] != c[s]
                   for c in (forest_components(6, d) for d in minimum))
    print("Bridge-joined directed triangles: 9 minimum two-edge deletions, 15 pairs")
    print(f"Root separation: {digraph_count} digraphs, {root_count} pairs, "
          f"{two_deletion_count} digraphs requiring at least two deletions")


def check_six_vertices():
    vertices = set(range(6))
    possible = tuple(combinations(range(6), 2))
    shores = [frozenset(s) for s in subsets(tuple(vertices)) if 0 < len(s) < 6]
    graph_count = partition_count = local_count = clip_count = 0
    for edges in subsets(possible):
        degree = [sum(v in edge for edge in edges) for v in range(6)]
        if any(d < 3 or d % 2 == 0 for d in degree):
            continue
        cuts = {s: tuple((u, v) for u, v in edges if (u in s) != (v in s))
                for s in shores}
        if min(map(len, cuts.values())) < 3:
            continue
        eligible = [s for s in shores if len(s) == 2 and len(cuts[s]) == 4]
        if not eligible:
            continue
        graph_count += 1
        score = tuple((d - 1) // 2 for d in degree)
        assert any(signed_balance(h, score) for h in combinations(edges, sum(score)))
        for left in eligible:
            partition_count += 1
            right = vertices - left
            cut = tuple((u, v) if u in left else (v, u) for u, v in cuts[left])
            for a, b in cut:
                kept = list(cut)
                for v in sorted(right - {b}):
                    ports = [edge for edge in cut if edge[1] == v]
                    if len(ports) == score[v] + 1:
                        kept.remove(ports[0])
                clip_count += len(kept) < len(cut)
                demands = (
                    tuple(score[v] - (v == a) if v in left else 0 for v in range(6)),
                    tuple(score[v] - sum(w == v for _, w in kept) + 2 * (v == b)
                          if v in right else 0 for v in range(6)),
                )
                for side, q in zip((left, right), demands):
                    internal = tuple(edge for edge in edges if set(edge) <= side)
                    assert min(q) >= 0
                    assert any(signed_balance(h, q)
                               for h in combinations(internal, sum(q)))
                    local_count += 1
    assert graph_count and clip_count
    print(f"Stage 7 at order six: {graph_count} graphs, {partition_count} cuts, "
          f"{local_count} local witnesses, {clip_count} clipped prescriptions")


if __name__ == "__main__":
    check_root_separation()
    check_six_vertices()
