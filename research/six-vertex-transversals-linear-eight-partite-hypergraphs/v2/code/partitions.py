"""Partition exact-cover prototype and two independent transversal checks."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path
import json


@cache
def masks(n):
    return tuple(1 << i for i in range(n))


def indices(block):
    while block:
        bit = block & -block
        yield bit.bit_length() - 1
        block ^= bit


def partitions(rows):
    if not rows or len(set(rows)) != len(rows) or len({len(row) for row in rows}) != 1:
        raise ValueError("expected a nonempty rectangular list of distinct edges")
    columns = []
    for column in zip(*rows, strict=True):
        blocks = defaultdict(int)
        for i, label in enumerate(column):
            blocks[label] |= 1 << i
        columns.append(tuple(sorted(blocks.values())))
    return tuple(columns)


def cover_search(sides, n, budget):
    """Branch on a still-uncovered edge with the fewest useful covering blocks."""
    vertices = tuple((side, block) for side, blocks in enumerate(sides) for block in blocks)
    neighbors = tuple(tuple(v for v in vertices if v[1] & bit) for bit in masks(n))
    calls = 0

    @cache
    def visit(remaining, k):
        nonlocal calls
        calls += 1
        if not remaining:
            return ()
        if k == 0 or max((remaining & b).bit_count() for _, b in vertices) * k < remaining.bit_count():
            return None
        options = min((neighbors[i] for i in indices(remaining)), key=len)
        for vertex in sorted(options, key=lambda v: -(v[1] & remaining).bit_count()):
            tail = visit(remaining & ~vertex[1], k - 1)
            if tail is not None:
                return (vertex,) + tail
        return None

    return visit((1 << n) - 1, budget), calls


def dual_dp(rows):
    """Independent 0/1 subset DP, rebuilding incidences from coordinate strings."""
    covered_by = {}
    for edge_index, row in enumerate(rows):
        for vertex in enumerate(row):
            covered_by[vertex] = covered_by.get(vertex, 0) | 1 << edge_index
    best = {0: 0}
    for coverage in covered_by.values():
        for union, value in list(best.items()):
            extended = union | coverage
            if best.get(extended, len(rows) + 1) > value + 1:
                best[extended] = value + 1
    return best[(1 << len(rows)) - 1], len(best)


def block_pairs(block):
    return frozenset(combinations(indices(block), 2))


def candidate_error(sides, n):
    pair_count = Counter()
    for side in sides:
        seen = 0
        for block in side:
            if not block or seen & block:
                return "side is not a partition"
            seen |= block
            pair_count.update(block_pairs(block))
        if seen != (1 << n) - 1:
            return "side is not a partition"
    if len(pair_count) != n * (n - 1) // 2 or set(pair_count.values()) != {1}:
        return "a pair does not occur exactly once"
    return None


def partitions_of_graph(n, allowed, profile):
    """Side partitions with a prescribed size multiset using only allowed pairs."""
    def legal_blocks(available, size):
        first = available & -available
        options = [1 << j for j in indices(available ^ first)
                   if (first.bit_length() - 1, j) in allowed]
        for rest in combinations(options, size - 1):
            block = first | sum(rest)
            if block_pairs(block) <= allowed:
                yield block

    # Cache materialized values, since the recursion revisits residual masks.
    @cache
    def choices(available, size):
        return tuple(legal_blocks(available, size))

    def visit(available, sizes):
        if not sizes:
            yield ()
        for size in sorted(set(sizes), reverse=True):
            pos = sizes.index(size)
            rest = sizes[:pos] + sizes[pos + 1:]
            for block in choices(available, size):
                for tail in visit(available ^ block, rest):
                    yield (block,) + tail

    yield from visit((1 << n) - 1, tuple(profile))


def search(n, side_options, tau):
    """Enumerate requested side domains and lazily learn exact block nogoods."""
    cuts = set()
    stats = Counter()
    universe = frozenset(combinations(range(n), 2))

    def visit(prefix, unused, selected):
        stats["prefixes"] += 1
        if any(cut <= selected for cut in cuts):
            stats["cut_hits"] += 1
            return
        k = len(prefix)
        if k == len(side_options):
            if unused:
                return
            stats["pair_exact"] += 1
            cover, _ = cover_search(prefix, n, tau - 1)
            if cover is None:
                yield prefix
            else:
                cuts.add(frozenset(cover))
            return
        option = side_options[k]
        if option[0] == "fixed":
            options = (option[1],)
        else:
            options = partitions_of_graph(n, unused, option[1])
        for side in options:
            pairs = frozenset().union(*(block_pairs(b) for b in side))
            if pairs <= unused:
                yield from visit(prefix + (side,), unused - pairs,
                                 selected | {(k, b) for b in side})

    return visit((), universe, set()), cuts, stats


def describe(rows, tau, linear):
    n = len(rows)
    sides = partitions(rows)
    assert (candidate_error(sides, n) is None) == linear
    agreements = Counter(sum(a == b for a, b in zip(x, y, strict=True))
                         for x, y in combinations(rows, 2))
    assert min(agreements) == 1 and (max(agreements) == 1) == linear
    lower, lower_nodes = cover_search(sides, n, tau - 1)
    upper, upper_nodes = cover_search(sides, n, tau)
    assert lower is None and upper is not None
    assert len(upper) == tau
    assert frozenset().union(*(set(indices(b)) for _, b in upper)) == set(range(n))
    dp_tau, dp_states = dual_dp(rows)
    assert dp_tau == tau
    if linear:
        fixed = [("fixed", side) for side in sides[:-2]]
        free = [("profile", sorted(b.bit_count() for b in side)) for side in sides[-2:]]
        accepted, cuts, stats = search(n, fixed + free, tau)
        accepted = {tuple(tuple(sorted(s)) for s in candidate) for candidate in accepted}
        assert sides in accepted
        completions = dict(stats) | {"accepted": len(accepted), "learned_cuts": len(cuts)}
    return {
        "n": n, "r": len(sides), "pairs": dict(agreements), "tau": tau,
        "side_profiles": [sorted((b.bit_count() for b in s), reverse=True) for s in sides],
        "cover_zero_based_side_and_edges": [(i, list(indices(b))) for i, b in upper],
        "cover_oracle_states": [lower_nodes, upper_nodes], "independent_dp_states": dp_states,
        "two_free_sides": completions if linear else None,
    }


def replay():
    controls = json.loads(Path("data/controls.json").read_text())
    result = {name: describe(case["rows"], case["tau"], case.get("linear", True)) for name, case in controls.items()}
    for label, source in (("h38", "rank8_h38_22"), ("plane", "rank8_plane22")):
        rows = controls[source]["rows"][1:]
        sides = partitions(rows)
        n = len(rows)
        assert candidate_error(sides, n) is None
        assert dual_dp(rows)[0] == 6
        fixed = [("fixed", side) for side in sides[:-2]]
        free = [("profile", sorted(b.bit_count() for b in side)) for side in sides[-2:]]
        accepted, cuts, stats = search(n, fixed + free, 7)
        assert not list(accepted) and cuts
        for cut in cuts:
            covered = set().union(*(set(indices(b)) for _, b in cut))
            assert len(cut) <= 6 and covered == set(range(n))
        if label == "plane":
            assert stats["cut_hits"] > 0
        result[f"negative_control_{label}_21"] = dict(stats) | {
            "tau_of_transcribed_deletion": 6,
            "learned_cuts_zero_based_side_and_edges": [
                [(i, list(indices(b))) for i, b in cut]
                for cut in sorted(map(sorted, cuts))
            ],
        }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    replay()
