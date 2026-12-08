"""Exact replay of the cut-vertex score bound.

SPDX-License-Identifier: Apache-2.0
"""

from functools import cache
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_stage3 import degrees
from check_stage4 import exact_coefficient
from check_stage6 import prescribed_orientation
from verify import scores, signed_eulerian


def components(vertices, edges):
    remaining = set(vertices)
    neighbors = {v: set() for v in remaining}
    for u, v in edges:
        if u in remaining and v in remaining:
            neighbors[u].add(v)
            neighbors[v].add(u)
    result = []
    while remaining:
        reached = {min(remaining)}
        pending = list(reached)
        while pending:
            new = neighbors[pending.pop()] - reached
            reached.update(new)
            pending.extend(sorted(new))
        result.append(tuple(sorted(reached)))
        remaining.difference_update(reached)
    return result


def mask_edges(edges):
    return tuple((1 << u, 1 << v) for u, v in edges)


@cache
def branch_parameters(order, edges):
    d = degrees(order, edges)
    masked = mask_edges(edges)
    cuts = (sum(bool(subset & u) != bool(subset & v) for u, v in masked)
            for subset in range(2, 1 << order, 2))
    odd = sum(value % 2 for value in d[1:])
    return d[0], odd, min(cuts), max(0, (d[0] + 2 - odd) // 2)


def split_scores(branches):
    parameters = [branch_parameters(order, edges) for order, edges in branches]
    for degree, odd, connectivity, capacity in parameters:
        assert (degree - odd) % 2 == 0
        assert 0 <= capacity <= degree
        if odd > min(degree + 4, connectivity + 5):
            return None
    degree = sum(row[0] for row in parameters)
    odd = sum(row[1] for row in parameters) + degree % 2
    exceptional = sum(s == d + 4 for d, s, _, _ in parameters)
    remaining = (degree - 1) // 2
    assert sum(row[3] for row in parameters) - remaining == (
        2 * len(branches) + 2 + 2 * exceptional - odd) // 2
    if odd > 2 * len(branches) + 2 + 2 * exceptional:
        return None
    demands = []
    for (order, edges), (_, _, _, capacity) in zip(branches, parameters):
        score = min(remaining, capacity)
        remaining -= score
        demands.append((score,) + tuple((d - 1) // 2 for d in degrees(order, edges)[1:]))
    assert remaining == 0
    return parameters, demands, odd


@cache
def verify_hall(edges, demand):
    masked = mask_edges(edges)
    p = tuple(1 << v for v in range(len(demand)))
    largest_deficit = 0
    for subset in range(1 << len(demand)):
        q = sum(d for bit, d in zip(p, demand) if bit & subset)
        spare = sum(d > 0 for bit, d in zip(p, demand) if bit & subset)
        incident = sum(bool(subset & (u | v)) for u, v in masked)
        assert q <= incident
        largest_deficit = max(largest_deficit, q + spare - incident)
    assert largest_deficit <= 2
    return largest_deficit


def find_witness(edges, demand, candidates):
    for candidate in candidates:
        retained = tuple(sorted(candidate))
        coeff = exact_coefficient(retained, len(demand), demand)
        if coeff:
            arcs = prescribed_orientation(retained, demand)
            assert scores(len(demand), arcs) == demand
            diff = signed_eulerian(len(demand), arcs)
            assert (-1) ** sum(u > v for u, v in arcs) * diff == coeff
            return coeff, diff, arcs
    raise AssertionError((edges, demand))


@cache
def small_witness(edges, demand):
    verify_hall(edges, demand)
    return find_witness(edges, demand, combinations(edges, sum(demand)))


def check_small():
    counts = [0, 0, 0, 0]
    for order in range(3, 7):
        all_edges = tuple(combinations(range(order), 2))
        for mask in range(1 << len(all_edges)):
            edges = tuple(e for i, e in enumerate(all_edges) if mask & (1 << i))
            if len(edges) < order - 1 or len(components(range(order), edges)) != 1:
                continue
            for root in range(order):
                pieces = components(set(range(order)) - {root}, edges)
                if len(pieces) == 1:
                    continue
                counts[0] += 1
                branches = []
                for piece in pieces:
                    translate = {v: i for i, v in enumerate((root,) + piece)}
                    local_edges = tuple(sorted(tuple(sorted((translate[u], translate[v])))
                                               for u, v in edges
                                               if u in translate and v in translate))
                    branches.append((len(translate), local_edges))
                plan = split_scores(branches)
                assert plan is not None  # At most six odd vertices at these orders.
                _, demands, odd = plan
                counts[1] += odd == 6
                combined = []
                coef_product = 1
                orientation_product = 1
                for (_, local_edges), piece, demand in zip(branches, pieces, demands):
                    coeff, diff, arcs = small_witness(local_edges, demand)
                    vertices = (root,) + piece
                    combined.extend((vertices[u], vertices[v]) for u, v in arcs)
                    coef_product *= coeff * (-1) ** sum(
                        (u > v) != (vertices[u] > vertices[v]) for u, v in arcs)
                    orientation_product *= diff
                    counts[2] += 1
                target = tuple((d - 1) // 2 for d in degrees(order, edges))
                assert scores(order, combined) == target
                retained = tuple(sorted(tuple(sorted(arc)) for arc in combined))
                assert exact_coefficient(retained, order, target) == coef_product
                assert signed_eulerian(order, combined) == orientation_product
                counts[3] += 1
    print(f"labelled orders 3..6: {counts[0]} cut-vertex instances, {counts[1]} with six odd vertices")
    print(f"  {counts[2]} branch checks, {counts[3]} direct global coefficient and Eulerian checks")


def clique(order, removed=()):
    return order, tuple(edge for edge in combinations(range(order), 2) if edge not in removed)


def check_example(name, branches, expected_odd, seed):
    plan = split_scores(branches)
    assert plan is not None
    parameters, demands, odd = plan
    assert odd == expected_odd
    print(f"{name}: {odd} odd vertices, branch (root degree, odd away from root, connectivity, cap) {parameters}")
    rng = Random(seed)
    offset = 0
    combined = []
    host = []
    diffs = []
    for (order, edges), demand in zip(branches, demands):
        deficit = verify_hall(edges, demand)
        candidates = (rng.sample(edges, sum(demand)) for _ in range(400))
        coeff, diff, arcs = find_witness(edges, demand, candidates)
        print(f"  root score {demand[0]}, max Hall deficit {deficit}, coefficient {coeff}, signed count {diff}")
        local_to_global = (0,) + tuple(range(offset + 1, offset + order))
        host.extend((local_to_global[u], local_to_global[v]) for u, v in edges)
        combined.extend((local_to_global[u], local_to_global[v]) for u, v in arcs)
        offset += order - 1
        diffs.append(diff)
    target = tuple((d - 1) // 2 for d in degrees(offset + 1, host))
    assert scores(offset + 1, combined) == target
    print(f"  global signed count by branch factorization {prod(diffs)}, edges {len(combined)}")
    print(f"  directions {tuple(combined)}")


def main():
    check_small()
    triangle = ((1, 2), (1, 3), (2, 3))
    two_odd = clique(9, triangle + ((4, 5),))
    four_odd = clique(11, triangle + ((4, 5), (6, 7)))
    check_example("six odd, dense branches", (two_odd, four_odd), 6, 801)
    check_example("eight odd, three dense branches", (two_odd, two_odd, four_odd), 8, 802)
    zero = (10, tuple(e for e in combinations(range(1, 10), 2) if e not in ((5, 6), (7, 8)))
            + tuple((0, v) for v in range(1, 5)))
    check_example("eight odd, zero root score in one branch", (zero, clique(11)), 8, 803)
    bridge = (8, ((0, 1),) + tuple(e for e in combinations(range(1, 8), 2)
                                  if e not in ((2, 3), (4, 5))))
    check_example("six odd, degree-one zero-score branch", (bridge, clique(7)), 6, 804)


if __name__ == "__main__":
    main()
