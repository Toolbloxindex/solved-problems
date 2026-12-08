"""Cross-check selected graph ideals by elimination from the defining edge map."""

from itertools import combinations
import json

from probe import CONTROLS, exponent_vector
from toric import (
    GraphIdeal, all_edge_gvd, branch_ideal, buchberger, fixed_order, graph6, incidence,
    incidence_rank, minimal_masks, squarefree_heads, support, support_primes,
)


def elimination(n, edges, order):
    """No Graver bound or primitive-walk filtering is used here."""
    m = len(edges)
    source = [(exponent_vector(n + m, [i]), exponent_vector(n + m, [m+u, m+v]))
              for i, (u, v) in enumerate(edges)]
    basis = buchberger(source, tuple(range(m, m+n)) + order)
    return tuple((head[:m], tail[:m]) for head, tail in basis
                 if not any(head[m:]) and not any(tail[m:]))


def make_family(left, right, paths):
    edges = [(0, 1)]
    vertex = 2

    def append_walk(start, end, length):
        nonlocal vertex
        walk = [start] + list(range(vertex, vertex + length - 1)) + [end]
        vertex += length - 1
        start_index = len(edges)
        edges.extend(tuple(sorted((a, b))) for a, b in zip(walk, walk[1:]))
        return (list(range(start_index, start_index + length, 2)),
                list(range(start_index + 1, start_index + length, 2)))

    left_blocks = [append_walk(0, 0, length) for length in left]
    right_blocks = [append_walk(1, 1, length) for length in right]
    path_blocks = [append_walk(0, 1, length) for length in paths]
    front = tuple(i for a, _ in left_blocks + right_blocks + path_blocks for i in a)
    order = front + tuple(i for i in range(len(edges)) if i not in front)

    swaps = [(a + d, b + c) for group in (left_blocks, right_blocks, path_blocks)
             for (a, b), (c, d) in combinations(group, 2)]
    cross = [(a + d, b + [0] + c) for a, b in left_blocks for c, d in path_blocks]
    cross += [(a + c, b + [0] + d) for a, b in right_blocks for c, d in path_blocks]
    cross += [(a + c, b + d + [0, 0]) for a, b in left_blocks for c, d in right_blocks]
    proposed = tuple(sorted((exponent_vector(len(edges), a), exponent_vector(len(edges), b))
                            for a, b in swaps + cross))
    return vertex, tuple(edges), order, proposed


def check_family(left, right, paths):
    n, edges, order, proposed = make_family(left, right, paths)
    graph = GraphIdeal(n, edges)
    for a, b in proposed:
        assert incidence(n, edges, a) == incidence(n, edges, b)
    expected = buchberger(proposed, order)
    assert expected == elimination(n, edges, order)
    assert expected == graph.toric_lex(order)
    assert set(a for a, _ in expected) == set(a for a, _ in proposed)
    assert squarefree_heads(expected)
    nodes, fail = fixed_order(graph.active, minimal_masks(support(a) for a, _ in expected), order)
    assert fail is None
    return {"left_cycles": left, "right_cycles": right, "even_paths": paths,
            "vertices": n, "edges": edges, "order": order, "basis": expected, "fixed_states": nodes}


def check_obstruction():
    graph = GraphIdeal(*graph6("ECZw"))
    bad = tuple(range(graph.m))
    good = (0, 7, 1, 2, 3, 4, 5, 6)
    bad_basis = elimination(graph.n, graph.edges, bad)
    assert bad_basis == graph.toric_lex(bad) and squarefree_heads(bad_basis)
    active, branch = branch_ideal(graph, bad, bad_basis, (True, False))
    expected = tuple(sorted((exponent_vector(graph.m, [i, 7]), None) for i in (4, 5)))
    assert branch == expected
    primes = support_primes(active, branch)
    assert primes == (124, 204)
    dimensions = [incidence_rank(graph.n, graph.edges, mask) for mask in primes]
    assert dimensions == [5, 4]
    good_basis = elimination(graph.n, graph.edges, good)
    assert good_basis == graph.toric_lex(good) and squarefree_heads(good_basis)
    nodes, failed = fixed_order(graph.active, minimal_masks(support(a) for a, _ in good_basis), good)
    assert failed is None
    gvd, gvd_nodes, proof = all_edge_gvd(graph, bad)
    assert gvd
    return {"graph6": "ECZw", "edges": graph.edges, "bad_order": bad, "bad_order_basis": bad_basis,
            "bad_branch_E": [0], "bad_branch_F": [1], "bad_branch_basis": branch,
            "minimal_prime_supports": primes, "minimal_prime_dimensions": dimensions,
            "good_order": good, "good_order_basis": good_basis, "good_order_fixed_states": nodes,
            "unrestricted_gvd_states": gvd_nodes, "unrestricted_gvd_certificate": proof}


def main():
    controls = []
    for name, (n, edges) in CONTROLS.items():
        order = (1, 0) + tuple(range(2, len(edges)))
        basis = elimination(n, edges, order)
        assert basis == GraphIdeal(n, edges).toric_lex(order)
        controls.append({"control": name, "elimination_basis": basis})
    family = [check_family(left, right, paths) for left, right, paths in (
        ([3], [3], []), ([3], [3], [2]), ([3], [3], [2, 2]),
        ([3, 3], [3], [2]), ([3], [5], [4]), ([3, 3], [3, 3], [2]),
    )]
    evidence = {"controls": controls, "family": family, "statement_c_obstruction": check_obstruction()}
    result = json.dumps(evidence, sort_keys=True, indent=2)
    print(result)


if __name__ == "__main__":
    main()
