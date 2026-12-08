"""Check which balanced score vectors admit minimum forests separating their lows.

SPDX-License-Identifier: Apache-2.0
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_stage3 import decode_graph6, degrees, orientation_masks, signed_bitsets
from check_stage4 import exact_coefficient, expansion_check, min_coefficients


def separates(order, edges, deleted, roots):
    components = list(range(order))
    for i in deleted:
        u, v = edges[i]
        a, b = components[u], components[v]
        if a == b:
            return False
        components = [a if label == b else label for label in components]
    return len({components[v] for v in roots}) == len(roots)


def scan(order, edges, score, roots):
    masks = orientation_masks(order, edges, score)
    if not masks:
        return None
    all_masks, negatives, retaining = signed_bitsets(masks, len(edges))
    for k in range(order):
        nonzero = False
        for deleted in combinations(range(len(edges)), k):
            compatible = all_masks
            for i in deleted:
                compatible &= retaining[i]
            if compatible.bit_count() == 2 * (compatible & negatives).bit_count():
                continue
            nonzero = True
            if separates(order, edges, deleted, roots):
                return k, True
        if nonzero:
            return k, False
    raise AssertionError((order, edges, score))


def labelled_six():
    n = 6
    all_edges = tuple(combinations(range(n), 2))
    for mask in range(1 << len(all_edges)):
        edges = tuple(edge for i, edge in enumerate(all_edges) if mask & (1 << i))
        if any(d % 2 == 0 for d in degrees(n, edges)):
            continue
        components = list(range(n))
        for u, v in edges:
            a, b = components[u], components[v]
            components = [a if label == b else label for label in components]
        if len(set(components)) == 1:
            yield str(mask), n, edges


def check_graphs(label, graphs):
    counts = Counter()
    obstacles = {}
    for name, n, edges in graphs:
        deg = degrees(n, edges)
        odds = [v for v, d in enumerate(deg) if d % 2]
        if len(odds) != 6:
            continue
        counts['hosts'] += 1
        results = {}
        edge_set = {frozenset(edge) for edge in edges}
        for lows in combinations(odds, 3):
            score = tuple(d // 2 + int(d % 2 and v not in lows) for v, d in enumerate(deg))
            result = scan(n, edges, score, lows)
            if result is None:
                counts['infeasible scores'] += 1
                continue
            k, protected = result
            counts['feasible scores'] += 1
            counts[f'k={k}'] += 1
            results[lows] = result
            if not protected:
                counts['scores without separating forest'] += 1
                obstacles.setdefault('fixed score', (name, lows, k))
        for lows, (k, protected) in results.items():
            highs = tuple(v for v in odds if v not in lows)
            reversed_k, reverse_protected = results[highs]
            assert k == reversed_k
            if lows < highs and not (protected or reverse_protected):
                counts[f'reversal pairs failing at k={k}'] += 1
                assert k >= 2
                if k == 2:
                    assert all(frozenset(e) in edge_set for t in (lows, highs)
                               for e in combinations(t, 2))
        global_min = min(k for k, _ in results.values())
        counts[f'global k={global_min}'] += 1
        if global_min >= 3:
            obstacles.setdefault('global minimum at least three', (name, global_min))
        globally_protected = any(k == global_min and ok for k, ok in results.values())
        counts['hosts with separating global minimum'] += globally_protected
        counts['hosts with separating minimum for some score'] += any(ok for _, ok in results.values())
        if not globally_protected:
            obstacles.setdefault('global minimum', name)
    print(label, dict(sorted(counts.items())))
    print('first obstacles', obstacles)


def prism_control():
    cycle = ((0, 1), (1, 2), (2, 0))
    arcs = cycle + tuple((u + 3, v + 3) for u, v in cycle)
    arcs += tuple((u + 3, u) for u in range(3))
    k, diff, _ = min_coefficients(6, arcs)
    assert k == 2
    assert diff == {(1 << i) | (1 << j): 1 for i in range(3) for j in range(3, 6)}
    print('prism control: nine nonzero deletion pairs, one edge from each triangle')


def comparison_control():
    # In the first K9 the removed edge is {0, 1}. Vertex 0 is made a source
    # on three retained edges. The remaining eight vertices lose a matching.
    def matching_removed(vertices, matching):
        return tuple(e for e in combinations(vertices, 2) if e not in matching)

    matching = ((1, 2), (3, 4), (5, 6), (7, 8))
    side_a = matching_removed(range(1, 9), matching) + ((0, 2), (0, 3), (0, 4))
    # On the intact K9, vertices 0 and 1 need four. Use vertex 0 as a source
    # and keep the edge {1, 2} of the matching.
    side_b = matching_removed(range(1, 9), matching[1:]) + tuple((0, i) for i in range(1, 5))

    a = exact_coefficient(side_a, 9, (3,) * 9)
    b = exact_coefficient(side_b, 9, (4, 4) + (3,) * 7)
    assert a and b
    assert a == expansion_check(side_a, (3,) * 9)
    assert b == expansion_check(side_b, (4, 4) + (3,) * 7)
    # Cut edges are A2->B0 and A3->B1. Every orientation giving the global
    # target must direct both from A to B, by summing the target on side A.
    assert len(side_a) + 2 == sum((3, 3, 4, 4) + (3,) * 5)
    print('dense 18-vertex comparison: local exact coefficients', a, b,
          'global absolute coefficient', abs(a * b))


def max_deficit(edges, demand):
    n = len(demand)
    edge_masks = tuple((1 << u) | (1 << v) for u, v in edges)
    max_extra = 0
    for mask in range(1 << n):
        selected = [p for v, p in enumerate(demand) if mask & (1 << v)]
        supplied = sum(bool(mask & edge) for edge in edge_masks)
        assert sum(selected) <= supplied
        max_extra = max(max_extra, sum(p + 1 for p in selected if p) - supplied)
    return max_extra


def cut_controls():
    # Crossing edges are i--i between the copies, for i in range(c).
    controls = (
        (1, ((4, 5), (6, 7)), ()),
        (2, ((6, 7),), ()),
        (3, ((6, 7),), ((0, 1),)),
        (4, ((6, 7),), ((0, 1), (2, 3))),
    )
    for c, remove_a, remove_b in controls:
        odd_counts = []
        deficits = []
        for i, removed in enumerate((remove_a, remove_b)):
            edges = tuple(e for e in combinations(range(9), 2) if e not in removed)
            deg = [d + int(v < c) for v, d in enumerate(degrees(9, edges))]
            odd_counts.append(sum(d % 2 for d in deg))
            demand = [(d - 1) // 2 - int(i == 0 and v < c) for v, d in enumerate(deg)]
            deficits.append(max_deficit(edges, demand))
        assert sum(odd_counts) == 6 and odd_counts[1] + c <= 4
        assert max(deficits) <= 2
        print(f'cut size {c}: odd counts {odd_counts}, local maximum deficits {deficits}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths', nargs='+', type=Path)
    args = parser.parse_args()
    prism_control()
    comparison_control()
    cut_controls()
    check_graphs('labelled order six', labelled_six())
    for path in args.paths:
        check_graphs(path.name, ((line.decode(), *decode_graph6(line))
                                 for line in path.read_bytes().splitlines()))
