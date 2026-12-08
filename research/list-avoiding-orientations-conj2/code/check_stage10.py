"""Exact coefficient and cut checks for the near-complete shore theorem.

SPDX-License-Identifier: Apache-2.0
"""

from itertools import combinations
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_stage3 import degrees
from check_stage6 import prescribed_orientation
from check_stage7 import certify_connectivity, local_witnesses
from check_stage9 import check_join, clique, coefficient, lower_to_target
from verify import scores, signed_eulerian


def complement_matching(vertices, missing, restored_at=None):
    pairs = list(missing)
    used = {vertex for edge in pairs for vertex in edge}
    unmatched = sorted(set(vertices) - used)
    restored_edge = None
    if restored_at is not None:
        unmatched.remove(restored_at)
        restored_edge = tuple(sorted((restored_at, unmatched.pop(0))))
    assert len(unmatched) % 2 == 0
    pairs.extend(zip(unmatched[::2], unmatched[1::2]))
    return tuple(edge for edge in combinations(vertices, 2) if edge not in pairs), restored_edge


def exact_left(order, left, missing, target, high_ports):
    if order % 2 == 0:
        assert not high_ports
        edges, _ = complement_matching(tuple(range(order)), missing)
        score = (order // 2 - 1,) * order
        assert abs(coefficient(edges, score)) == factorial(order // 2)
        return lower_to_target(edges, score, target)

    vertices = tuple(range(order))
    source = high_ports[0] if high_ports else 0
    raised = high_ports[1] if len(high_ports) == 2 else None
    remaining = tuple(v for v in vertices if v != source)
    edges, restored = complement_matching(remaining, [e for e in missing if source not in e], raised)
    local_index = {v: i for i, v in enumerate(remaining)}
    local_edges = tuple((local_index[u], local_index[v]) for u, v in edges)
    assert abs(coefficient(local_edges, tuple(target[v] for v in remaining))) == factorial(
        order // 2 - (raised is not None)
    )
    source_edges = tuple(e for e in left if source in e)[:target[source]]
    assert len(source_edges) == target[source]
    result = edges + source_edges
    assert set(result) <= set(left)
    assert abs(coefficient(result, target)) == factorial(order // 2 - (restored is not None))
    return result


def hall_bounds(edges, target):
    order = len(target)
    ordinary = spare = 0
    for n_vertices in range(1, order + 1):
        for subset in combinations(range(order), n_vertices):
            vertices = set(subset)
            supply = sum(u in vertices or v in vertices for u, v in edges)
            need = sum(target[v] for v in vertices)
            ordinary = max(ordinary, need - supply)
            spare = max(spare, need + sum(target[v] > 0 for v in vertices) - supply)
    return ordinary, spare


def check_instance(name, left_order, left_missing, right_order, right, right_ports, seed):
    left = clique(left_order, left_missing)
    cut = tuple((u, left_order + v) for u, v in enumerate(right_ports))
    graph = left + tuple((u + left_order, v + left_order) for u, v in right) + cut
    order = left_order + right_order
    degree = degrees(order, graph)
    demand = tuple((d - 1) // 2 for d in degree)
    odd_split = tuple(sum(d % 2 for d in side) for side in (degree[:left_order], degree[left_order:]))
    unavailable = {v for e in left_missing for v in e}
    high_ports = tuple(u for u, _ in cut if u not in unavailable) if left_order % 2 else ()
    selected = tuple(cut[u] for u in high_ports[2:])
    certify_connectivity(graph, order, max(2, odd_split[1] + 4 * len(selected) - 5))

    selected_tail = {u for u, _ in selected}
    selected_head = {v for _, v in selected}
    keep = tuple(e for e in cut if e in selected or demand[e[1]] > 0)
    kept_head = {v for _, v in keep}
    left_target = tuple(demand[v] - (v in selected_tail) for v in range(left_order))
    right_target = tuple(demand[v] - (v in kept_head) + 2 * (v in selected_head)
                         for v in range(left_order, order))
    deficits = hall_bounds(right, right_target)
    assert deficits[0] == 0 and deficits[1] <= 2
    retained_a = exact_left(left_order, left, left_missing, left_target, high_ports[:2])
    c_a = coefficient(retained_a, left_target)
    retained_b, c_b = next(local_witnesses(right, right_target, seed))
    assert c_a and c_b
    print(f"{name}: odd split={odd_split}, selected={selected}, discarded={tuple(e for e in cut if e not in keep)}")
    print(f"  right Hall deficits={deficits}, local coefficients={(c_a, c_b)}", flush=True)
    check_join(retained_a, retained_b, keep, selected, demand, left_order, c_a * c_b)


def check_vandermonde():
    for m in range(2, 6):
        matching = tuple((2 * i, 2 * i + 1) for i in range(m))
        for restored in (0, 1, 2):
            graph = clique(2 * m, matching[restored:])
            q = tuple(m - 1 + (v % 2 == 0 and v < 2 * restored) for v in range(2 * m))
            c = coefficient(graph, q)
            expected = 0 if restored == 2 else factorial(m - restored)
            assert abs(c) == expected
            arcs = prescribed_orientation(graph, q)
            assert scores(2 * m, arcs) == q
            assert signed_eulerian(2 * m, arcs) * (-1) ** sum(u > v for u, v in arcs) == c
        print(f"K{2 * m}: coefficient magnitudes with zero, one, two edges restored are "
              f"{factorial(m)}, {factorial(m - 1)}, 0.", flush=True)


def check_array_obstruction():
    cycle = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}
    beta = {pair: 1 if pair in cycle else -1 for pair in combinations(range(5), 2)}
    assert all(sum(beta[pair] for pair in combinations(subset, 2)) == 0
               for subset in combinations(range(5), 4))
    print("Abstract five-port control: all local pair entries are nonzero and all five joins vanish.")


def main():
    check_vandermonde()
    check_array_obstruction()
    check_instance("Five ports, all cut endpoints degree at least five", 7, ((0, 1),),
                   9, clique(9, ((0, 1),)), tuple(range(5)), 707)
    check_instance("Seven ports with two selections", 9, ((0, 1), (2, 7)),
                   9, clique(9, ((0, 1), (2, 3))), tuple(range(7)), 708)
    check_instance("Even near-complete shore", 6, ((0, 1), (3, 4)),
                   7, clique(7, ((0, 1),)), tuple(range(5)), 709)
    check_instance("Degree-two unselected port", 7, ((0, 1),),
                   8, clique(7, ((0, 1),)) + ((5, 7),), (0, 1, 2, 7, 3), 710)
    check_instance("Degree-two selected port", 7, ((0, 1),),
                   8, clique(7, ((0, 1),)) + ((5, 7),), (0, 1, 2, 3, 7), 712)
    check_instance("Three ports, no selected edge", 7, ((0, 3),),
                   7, clique(7), tuple(range(3)), 711)


if __name__ == "__main__":
    main()
