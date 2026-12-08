"""Exact replay of the one-edge score transfer and four-to-six-edge cuts.

SPDX-License-Identifier: Apache-2.0
"""

from collections import deque
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_stage3 import degrees
from check_stage4 import exact_coefficient
from check_stage5 import max_deficit
from check_stage6 import prescribed_orientation
from verify import scores, signed_eulerian


def shifted(demand, vertex, amount):
    return tuple(value + amount * (v == vertex) for v, value in enumerate(demand))


def certify_connectivity(edges, order, lower_bound):
    """Find the required number of edge-disjoint paths from 0 to every vertex."""
    neighbors = [[] for _ in range(order)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    for target in range(1, order):
        capacity = {(u, v): 1 for u, row in enumerate(neighbors) for v in row}
        for _ in range(lower_bound):
            previous = {0: None}
            queue = deque([0])
            while queue and target not in previous:
                u = queue.popleft()
                for v in neighbors[u]:
                    if v not in previous and capacity[u, v]:
                        previous[v] = u
                        queue.append(v)
            assert target in previous
            v = target
            while previous[v] is not None:
                u = previous[v]
                capacity[u, v] -= 1
                capacity[v, u] += 1
                v = u


def local_witnesses(edges, demand, seed):
    generator = Random(seed)
    for _ in range(120):
        subgraph = tuple(sorted(generator.sample(edges, sum(demand))))
        value = exact_coefficient(subgraph, len(demand), demand)
        if value:
            yield subgraph, value


def check_instance(name, sides, ports, left_order, right_order, seed):
    left, right = sides
    order = left_order + right_order
    full_right = tuple((u + left_order, v + left_order) for u, v in right)
    cut = tuple((u, v + left_order) for u, v in ports)
    host = tuple(sorted(left + full_right + cut))
    degree = degrees(order, host)
    target = tuple((d - 1) // 2 for d in degree)
    size = len(cut)
    assert sum(d % 2 for d in degree[:left_order]) == 6 - size
    assert sum(d % 2 for d in degree[left_order:]) == size
    certify_connectivity(host, order, size - 1)
    assert sum(p + 1 for p in target) - len(host) == 3

    special = cut[0]
    kept = [special]
    omitted = []
    for edge in cut[1:]:
        head = edge[1]
        if sum(v == head for _, v in kept) < target[head] + 2 * (head == special[1]):
            kept.append(edge)
        else:
            omitted.append(edge)
    demand_left = shifted(target[:left_order], special[0], -1)
    demand_right = tuple(target[v] - sum(head == v for _, head in kept)
                         + 2 * (v == special[1]) for v in range(left_order, order))
    assert max_deficit(left, demand_left) == max_deficit(right, demand_right) == 2

    left_witness, coefficient_left = next(local_witnesses(left, demand_left, seed))
    for right_witness, coefficient_right in local_witnesses(right, demand_right, seed + 1):
        internal = left_witness + tuple((u + left_order, v + left_order)
                                        for u, v in right_witness)
        without_special = tuple(sorted(internal + tuple(kept[1:])))
        with_special = tuple(sorted(without_special + (special,)))
        raised = shifted(target, special[1], 1)
        full = exact_coefficient(with_special, order, raised)
        smaller = exact_coefficient(without_special, order, target)
        assert full + smaller == (-1) ** (len(kept) - 1) * coefficient_left * coefficient_right
        if not smaller:
            continue
        retained, coefficient = without_special, smaller
        assert len(retained) == sum(target)
        arcs = prescribed_orientation(retained, target)
        assert scores(order, arcs) == target
        signed = signed_eulerian(order, arcs)
        assert signed * (-1) ** sum(u > v for u, v in arcs) == coefficient
        print(f"{name}: cut={cut}, clipped={tuple(omitted)}, local=({coefficient_left}, {coefficient_right})")
        print(f"  raised/full={full}, exact/without chosen edge={smaller}, exact witness={coefficient}")
        print(f"  signed Eulerian count={signed}, arcs={arcs}")
        return
    raise AssertionError(f"search cap exhausted for {name}")


def check_raised_branch():
    # A={a}, B={b,c,d}; ab is selected, ac is the other cut edge.
    # On B only bd is present. It can supply b, while c is isolated on B.
    target = (1, 0, 1, 0)
    raised = shifted(target, 1, 1)
    full_edges = ((0, 1), (0, 2), (1, 3))
    assert exact_coefficient(full_edges[2:], 4, (0, 1, 0, 0)) == 1
    full = exact_coefficient(full_edges, 4, raised)
    smaller = exact_coefficient(full_edges[1:], 4, target)
    assert (full, smaller) == (-1, 0)
    retained = full_edges[:2]
    assert exact_coefficient(retained, 4, target) == -1
    arcs = prescribed_orientation(retained, target)
    assert scores(4, arcs) == target and signed_eulerian(4, arcs) == 1
    print(f"raised-only control: full={full}, without chosen edge={smaller}, trimmed arcs={arcs}")


def main():
    left = tuple(combinations(range(9), 2))
    right = tuple(combinations(range(11), 2))
    for k in (4, 5, 6):
        removed = {(2 * i, 2 * i + 1) for i in range(k - 3)}
        trimmed_left = tuple(edge for edge in left if edge not in removed)
        check_instance(f"matching {k}", (trimmed_left, right),
                       tuple((i, i) for i in range(k)), 9, 11, 7000 + k)

    removed = {(0, 1), (4, 5)} | {(u, 8) for u in (2, 3, 4, 5, 6)}
    trimmed_left = tuple(edge for edge in left if edge not in removed)
    assert degrees(9, trimmed_left)[8] == 3
    check_instance("matching 4 at edge connectivity 3", (trimmed_left, right),
                   tuple((i, i) for i in range(4)), 9, 11, 7034)

    right = tuple(combinations(range(9), 2)) + ((0, 9), (1, 9), (2, 10), (3, 10))
    left = tuple(edge for edge in left if edge != (0, 1))
    check_instance("repeated ports", (left, right), ((0, 9), (1, 9), (2, 10), (3, 10)),
                   9, 11, 7014)
    check_raised_branch()


if __name__ == "__main__":
    main()
