"""Exact finite checks of the five- through eight-edge cut certificates.

Uses the coefficient elimination, flow, and balance routines from the
earlier companion proofs dated 7 December 2026.
SPDX-License-Identifier: Apache-2.0
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_stage3 import degrees
from check_stage4 import exact_coefficient
from check_stage5 import max_deficit
from check_stage6 import prescribed_orientation
from check_stage7 import certify_connectivity, local_witnesses
from verify import scores, signed_eulerian


def edge_subsets(edges):
    for size in range(len(edges) + 1):
        yield from combinations(edges, size)


def coefficient(edges, target):
    assert len(edges) == sum(target)
    return exact_coefficient(tuple(sorted(edges)), len(target), target)


def lower_to_target(edges, score, target):
    while score != target:
        v = next(i for i, value in enumerate(score) if value > target[i])
        score = tuple(value - (i == v) for i, value in enumerate(score))
        for edge in edges:
            if v in edge:
                smaller = tuple(e for e in edges if e != edge)
                if coefficient(smaller, score):
                    edges = smaller
                    break
        else:
            raise AssertionError("Derivative had no nonzero summand")
    return edges


def check_join(left, right, cut, selected, target, offset, local_product):
    initial = left + tuple((u + offset, v + offset) for u, v in right)
    fixed_edges = initial + tuple(e for e in cut if e not in selected)
    raised = Counter(v for _, v in selected)
    terms = []
    for retained in edge_subsets(selected):
        extra = Counter(v for _, v in retained)
        score = tuple(value + extra[v] for v, value in enumerate(target))
        edges = fixed_edges + retained
        terms.append((retained, score, edges, coefficient(edges, score)))
    assert sum(value for _, _, _, value in terms) == (-1) ** (len(cut) - len(selected)) * local_product
    assert tuple(terms[-1][1]) == tuple(value + raised[v] for v, value in enumerate(target))
    selected_edges, score, edges, _ = next(term for term in terms if term[3])
    retained = lower_to_target(edges, score, target)
    exact = coefficient(retained, target)
    arcs = prescribed_orientation(retained, target)
    assert scores(len(target), arcs) == target
    signed = signed_eulerian(len(target), arcs)
    assert exact and signed * (-1) ** sum(u > v for u, v in arcs) == exact
    print(f"  expansion={tuple(value for _, _, _, value in terms)}, selected edges in term={selected_edges}")
    print(f"  exact coefficient={exact}, signed Eulerian count={signed}, arcs={arcs}")
    return len(selected_edges)


def clique(order, removed=()):
    return tuple(e for e in combinations(range(order), 2) if e not in removed)


def check(name, k, left, right, ports, left_order, right_order, chosen, seed, z=None):
    cut = tuple((u, v + left_order) for u, v in ports)
    selected = tuple(cut[i] for i in chosen)
    right_global = tuple((u + left_order, v + left_order) for u, v in right)
    edges = left + right_global + cut
    order = left_order + right_order
    degree = degrees(order, edges)
    target = tuple((d - 1) // 2 for d in degree)
    assert len(cut) == k and len(set(edges)) == len(edges)
    assert sum(d % 2 for d in degree[:left_order]) == 8 - k
    assert sum(d % 2 for d in degree[left_order:]) == k - 2
    certify_connectivity(edges, order, k - 2 if z is None else k)
    assert sum(p + 1 for p in target) - len(edges) == 3

    a = Counter(u for u, _ in selected)
    b = Counter(v for _, v in selected)
    if z is None:
        assert target[selected[0][0]] == 1
    else:
        z += left_order
        assert target[z] == sum(v == z for _, v in cut) and not b[z]
        assert all(target[v] + 2 * b[v] <= degree[v] for v in b)
        required = set(b) | {v for v in range(left_order, order) if degree[v] % 2}
        if z not in required:
            optional = tuple(v for v in range(left_order, order) if v != z and v not in required)
            for additional in edge_subsets(optional):
                shore = required.union(additional)
                assert sum((u in shore) != (v in shore) for u, v in edges) >= k + 1

    keep = list(selected)
    discarded = []
    for u, v in cut:
        if (u, v) in selected:
            continue
        if sum(head == v for _, head in keep) < target[v] + 2 * b[v]:
            keep.append((u, v))
        else:
            discarded.append((u, v))
    kept_counts = Counter(v for _, v in keep)
    q_left = tuple(target[v] - a[v] for v in range(left_order))
    q_right = tuple(target[v] - kept_counts[v] + 2 * b[v] for v in range(left_order, order))
    left_deficit = max_deficit(left, q_left)
    right_deficit = max_deficit(right, q_right)
    assert left_deficit == 2 and right_deficit <= 2
    witness_left, value_left = next(local_witnesses(left, q_left, seed))
    witness_right, value_right = next(local_witnesses(right, q_right, seed + 1))
    print(f"{name}: odd split={(8 - k, k - 2)}, selected={selected}, discarded={tuple(discarded)}")
    print(f"  local deficits={(left_deficit, right_deficit)}, coefficients={(value_left, value_right)}")
    check_join(witness_left, witness_right, tuple(keep), selected, target, left_order, value_left * value_right)
    return len(discarded)


def main():
    for k in (5, 6):
        # The degree-four left port is 9; the right clique loses one edge.
        left = clique(9) + tuple((i, 9) for i in (0, 1, k - 1 if k == 5 else 2))
        right = clique(11, ((0, 1),))
        ports = ((9, 0),) + tuple((i, i + 1) for i in range(k - 1))
        assert not check(f"one transfer, k={k}", k, left, right, ports, 10, 11, (0,), 9100 + k)

    left = clique(9) + ((0, 9), (1, 9))
    right = clique(11) + ((2, 11),)
    ports = ((9, 0), (0, 11), (1, 11), (2, 11), (3, 1))
    assert check("one transfer, two discards", 5, left, right, ports, 10, 12, (0,), 9120) == 2

    # The unselected port 11 is even. Each right shore is a minimal cut shore
    # of its specified odd count: splitting a clique crosses more than k
    # edges, and removing 11 from the shore raises the cut size by two.
    for k in (5, 6):
        left = clique(9, ((0, 1), (2, 3))[:k - 4])
        right = clique(11) + tuple((i, 11) for i in (0, 1, 6, 7))
        ports = ((0, 11), (1, 11)) + tuple((i + 2, i) for i in range(k - 2))
        assert not check(f"two transfers, k={k}", k, left, right, ports, 9, 12, (2, 3), 9140 + k, z=11)

    for k in (7, 8):
        left = clique(11, tuple((2 * i, 2 * i + 1) for i in range(k - 4)))
        right = clique(11) + tuple((i, 11) for i in (0, 1, 7, 8, 9))
        ports = tuple((i, 11) for i in range(3)) + tuple((i + 3, i) for i in range(k - 3))
        assert not check(f"two transfers, k={k}", k, left, right, ports, 11, 12, (3, 4), 9140 + k, z=11)

    left = clique(9, ((0, 1), (2, 3)))
    right = clique(11) + tuple((i, 11) for i in (0, 1, 2, 3))
    ports = ((0, 11), (1, 11), (2, 11), (3, 0), (4, 0), (5, 0))
    assert not check("two transfers at a common head", 6, left, right, ports, 9, 12, (3, 4), 9160, z=11)

    print("raised-only control:")
    selected = ((0, 2), (1, 3))
    assert check_join((), ((0, 2), (1, 3)), selected, selected, (1, 1, 0, 0, 0, 0), 2, 1) == 2


if __name__ == "__main__":
    main()
