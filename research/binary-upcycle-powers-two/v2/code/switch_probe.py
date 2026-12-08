#!/usr/bin/env python3
"""Diagnose the prefix product and test square switches on two lifts."""
from collections import Counter
from itertools import combinations
from time import perf_counter

from ccr_lift import ccr_matching, double, step, xor
from upcycle import DATA, balance, cube_matching, euler_components, load, pattern, verify


def switches(edges, n):
    partners = cube_matching(edges, n)
    for low, axis in sorted(edges):
        for i in range(n):
            other = 1 << i
            if other != axis and low & other == 0 and partners[low | other] == axis:
                yield (
                    frozenset({(low, axis), (low | other, axis)}),
                    frozenset({(low, other), (low | axis, other)}),
                )


def delta(removed, added, n):
    change = Counter()
    for edges, sign in ((removed, -1), (added, 1)):
        for edge in edges:
            word = pattern(edge, n)
            change[word[:-1]] += sign
            change[word[1:]] -= sign
    return tuple(sorted((v, d) for v, d in change.items() if d))


def control(n, name):
    edges = load(name, n)
    candidates = [(old, new, delta(old, new, n)) for old, new in switches(edges, n)]
    singles = Counter()
    pairs = Counter()
    for old, new, signature in candidates:
        if not signature:
            singles[len(euler_components((edges - old) | new, n))] += 1
    disjoint = 0
    for (old, new, s), (other_old, other_new, t) in combinations(candidates, 2):
        if old & other_old:
            continue
        disjoint += 1
        if s == tuple((v, -d) for v, d in t):
            changed = (edges - old - other_old) | new | other_new
            cube_matching(changed, n)
            assert not any(balance(changed, n))
            pairs[len(euler_components(changed, n))] += 1
    print(f"control n={n}: switches={len(candidates)} disjoint_pairs={disjoint} "
          f"balanced_singles_by_component_count={dict(sorted(singles.items()))} "
          f"balanced_pairs_by_component_count={dict(sorted(pairs.items()))}")
    return edges


def prefix_product(edges, m):
    n = 2 * m
    lifted = {((low << m) | right, axis << m)
              for low, axis in edges for right in range(1 << m)}
    cube_matching(lifted, n)
    plus, minus = balance(lifted, n)
    assert sum(plus.values()) == sum(minus.values())
    phases = Counter()
    for word, residual in plus.items():
        phases[word.find("*")] += residual
    negative_phases = Counter()
    for word, residual in minus.items():
        negative_phases[word.find("*")] += residual
    print(f"prefix product n={n}: edges={len(lifted)} "
          f"positive_vertices={len(plus)} negative_vertices={len(minus)} "
          f"positive_units={sum(plus.values())} "
          f"out_minus_in_by_star_index={dict(sorted(phases.items()))} "
          f"in_minus_out_by_star_index={dict(sorted(negative_phases.items()))}")


def orbit_switch(edges, word, n):
    vertices = set()
    removed, added = set(), set()
    for _ in range(2 * n):
        i, j = [n - 1 - k for k, c in enumerate(word) if c == "*"]
        a, b = 1 << i, 1 << j
        x = int(word.replace("*", "0"), 2)
        square = {x, x | a, x | b, x | a | b}
        assert vertices.isdisjoint(square)
        vertices.update(square)
        if (x, a) in edges:
            old_axis, new_axis = a, b
        else:
            old_axis, new_axis = b, a
        removed.update({(x, old_axis), (x | new_axis, old_axis)})
        added.update({(x, new_axis), (x | old_axis, new_axis)})
        word = step(word)
    assert removed <= edges and added.isdisjoint(edges)
    assert len(removed) == len(added) == 4 * n
    assert not delta(removed, added, n)
    return (edges - removed) | added


def main():
    control(4, "witness-n4")
    edges = control(8, "witness-n8")
    control(8, "workshop-n8")
    start = perf_counter()
    prefix_product(edges, 8)
    print(f"prefix product seconds={perf_counter() - start:.6f}")
    start = perf_counter()
    seed = set((DATA / "ccr-seed-n8.txt").read_text().split())
    contexts, _ = double(seed, 8)
    lifted = ccr_matching(contexts, 16)
    components = Counter()
    # One square orbit per distinct base context, associated with p=0.
    for b in sorted(seed):
        p = "0" * 7
        switched = orbit_switch(lifted, p + "*" + xor(p, b) + "*", 16)
        cube_matching(switched, 16)
        assert not any(balance(switched, 16))
        tours = euler_components(switched, 16)
        components[len(tours)] += 1
        if len(tours) == 1:
            verify(tours[0], 16)
    print(f"CCR n=16: each batch has 32 disjoint four-word squares "
          f"tested_batches={sum(components.values())} "
          f"balanced_batches_by_component_count={dict(sorted(components.items()))} "
          f"seconds={perf_counter() - start:.6f}")


if __name__ == "__main__":
    main()
