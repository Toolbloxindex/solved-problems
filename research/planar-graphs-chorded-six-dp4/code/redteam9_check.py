"""Independent exhaustive fan check using a different spanning tree.

Complete matchings on tb, ba, ac, cd are identities after relabeling
along that tree. Complete bc and bd are arbitrary permutations, and td
is an arbitrary partial matching. Completion away from td preserves a
miss on td and can only make extensions harder. Simultaneous relabeling
puts the pair at d in {0, 1} and the triple at c in {0, 1, 2} or
{0, 2, 3}, according to their intersection. Neither tip is list-restricted
while building the entire relation of extendible tip pairs.
"""

from itertools import combinations, permutations, product


COLORS = range(4)
PERMUTATIONS = tuple(permutations(COLORS))
PAIRS = tuple(sum(1 << color for color in pair) for pair in combinations(COLORS, 2))


def partial_matchings():
    """Use -1 for an unmatched source color."""
    return {
        tuple(target if keep else -1 for target, keep in zip(mapping, kept))
        for mapping in PERMUTATIONS
        for kept in product((False, True), repeat=4)
    }


def check_fan():
    matchings = partial_matchings()
    assert len(matchings) == 209
    covers = misses_checked = max_miss_failures = max_hit_failures = 0
    for c_list in ((0, 1, 2), (0, 2, 3)):
        for bc, bd in product(PERMUTATIONS, repeat=2):
            # Enumerate (b,c,d) first and record which d witnesses each (t,a).
            # The edge td is imposed only after this table is built.
            witnesses = [[0] * 4 for _ in COLORS]
            for b, c, d in product(COLORS, c_list, (0, 1)):
                if c == bc[b] or d == bd[b] or c == d:
                    continue
                for t, a in product(COLORS, repeat=2):
                    if t != b and a != b and a != c:
                        witnesses[t][a] |= 1 << d
            for td in matchings:
                covers += 1
                failed = []
                for t, row in enumerate(witnesses):
                    allowed = 3 ^ (1 << td[t]) if td[t] in (0, 1) else 3
                    failed.append(sum(1 << a for a, mask in enumerate(row) if not mask & allowed))
                    failures = failed[-1].bit_count()
                    if td[t] in (0, 1):
                        max_hit_failures = max(max_hit_failures, failures)
                    else:
                        misses_checked += 1
                        max_miss_failures = max(max_miss_failures, failures)
                        assert failures <= 1, (c_list, bc, bd, td, t)
                for left, right in combinations(failed, 2):
                    common = left & right
                    assert all(common & pair != pair for pair in PAIRS), (c_list, bc, bd, td)
    assert covers == 240_768
    assert max_miss_failures == 1 and max_hit_failures == 2
    print(f"{covers:,} alternative-tree fan representatives; no all-forbidden two-by-two submatrix")
    print(f"{misses_checked:,} miss rows; maximum failures {max_miss_failures} on a miss, {max_hit_failures} on a hit")


def six_cycles(edges):
    cycles = []
    vertices = sorted(set().union(*edges))
    for subset in combinations(vertices, 6):
        for tail in permutations(subset[1:]):
            cycle = subset[:1] + tail
            if tail[0] > tail[-1]:
                continue
            rim = cycle_edges(cycle)
            if rim <= edges:
                chords = {edge for edge in edges - rim if edge <= set(cycle)}
                cycles.append((cycle, chords))
    return cycles


def cycle_edges(cycle):
    return {frozenset(pair) for pair in zip(cycle, cycle[1:] + cycle[:1])}


def check_literature_example():
    base = (0, 1, 2, 3, 4, 5)
    edges = cycle_edges(base) | {frozenset(pair) for pair in ((0, 6), (1, 6), (2, 6), (0, 7), (6, 7))}
    sixes = six_cycles(edges)
    assert len(sixes) == 2 and all(not chords for _, chords in sixes)
    adjoining = ((0, 1, 6), (0, 1, 2, 6), (0, 1, 2, 6, 7))
    assert all(cycle_edges(cycle) <= edges and frozenset((0, 1)) in cycle_edges(cycle) for cycle in adjoining)
    print("Eight-vertex witness: exactly two six-cycles, both chordless; lengths 3, 4, 5, 6 share edge 01")


if __name__ == "__main__":
    check_fan()
    check_literature_example()
