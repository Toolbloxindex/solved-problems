"""Exhaustive controls using explicit word moves and no retiming."""

from collections import Counter
import math
from itertools import product
from pathlib import Path
import sys

from construct import is_dag, necklaces
from coverage_cnf import masks


def follow(start, edges):
    seen = {start}
    queue = [start]
    for v in queue:
        for w in edges[v]:
            if w not in seen:
                seen.add(w)
                queue.append(w)
    return seen


def control(k, expected_mds, expected_components, expected_arcs, path):
    groups = list(necklaces(k))
    mds = {frozenset(c) for c in product(*groups) if is_dag(k, c)}
    n = 1 << (k - 1)
    f_edges = {s: set() for s in mds}
    i_edges = {s: [] for s in mds}
    for selected in mds:
        for f in range(n):
            left = frozenset((f, f + n))
            right = frozenset((2 * f, 2 * f + 1))
            if left <= selected:
                target = (selected - left) | right
                assert target in mds
                f_edges[selected].add(target)
            if f in (0, n - 1):
                continue
            for a in range(2):
                e, g = f + a * n, 2 * f + 1 - a
                if e in selected and g in selected:
                    target = (selected - {e}) | {2 * f + a}
                    assert target in mds
                    i_edges[selected].append((target, 2 * f + a))

    component = {}
    while len(component) < len(mds):
        start = min(mds - component.keys(), key=lambda s: sorted(s))
        part = follow(start, f_edges)
        assert not part.intersection(component)
        for s in part:
            assert follow(s, f_edges) == part
            component[s] = start
    quotient = {v: set() for v in component.values()}
    labeled_arcs = set()
    for s, edges in i_edges.items():
        for t, label in edges:
            assert component[s] != component[t]
            labeled_arcs.add((component[s], component[t], label))
            quotient[component[s]].add(component[t])
    for s, targets in quotient.items():
        assert all(s in quotient[t] for t in targets)
    assert follow(next(iter(quotient)), quotient) == quotient.keys()
    reps = [frozenset(words) for words in masks(path)]
    assert all(r in mds for r in reps)
    assert {component[r] for r in reps} == quotient.keys()
    assert len(reps) == expected_components
    assert (len(mds), len(quotient), len(labeled_arcs)) == (
        expected_mds, expected_components, expected_arcs
    )
    sizes = Counter(Counter(component.values()).values())
    print(
        f"k={k} transversals={math.prod(map(len, groups))} MDSs={len(mds)} "
        f"F_components={len(quotient)} sizes={dict(sorted(sizes.items()))} "
        f"labeled_I_arcs={len(labeled_arcs)} connected=yes"
    )


if __name__ == "__main__":
    control(4, 30, 3, 8, Path(sys.argv[1]))
    control(5, 28, 1, 0, Path(sys.argv[2]))
