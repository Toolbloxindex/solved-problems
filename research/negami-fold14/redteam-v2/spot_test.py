#!/usr/bin/env python3
"""P1S6 spot checks using disjoint paths and Hall witnesses."""

from collections import Counter, defaultdict
import gzip
from itertools import combinations, permutations, product
import json
from math import prod
from pathlib import Path
import runpy

CAMPAIGN = Path(__file__).resolve().parents[1]
SOURCES = (0, -1, -2, -3)
PORTS = tuple((p, s) for p in (1, 2, 3) for s in SOURCES if p != -s)


def disjoint_leaf_paths(components):
    """Use the explicit sets of vertices on the unique paths in the forest."""
    paths = []
    for component in range(components):
        for first, last in combinations(range(9), 2):
            a, b = (component, first), (component, last)
            branch_a, branch_b = (component, 9 + first // 3), (component, 9 + last // 3)
            vertices = {a, b, branch_a, branch_b}
            if branch_a != branch_b:
                vertices.add((component, 12))
            paths.append((a, b, vertices))
    return [(a, b, c, d) for (a, b, first), (c, d, second) in combinations(paths, 2)
            if first.isdisjoint(second)]


def path_oracle(trees, boundary, obstructions):
    incidences = defaultdict(list)
    for i, tree in enumerate(trees):
        assert len(set(tree)) >= 3
        for port, site in enumerate(tree):
            incidences[site].append((i, port))
    for split in product(*(permutations(incidences[site]) for site in boundary)):
        order = {leaf: i for i, leaf in enumerate(sum(split, ()))}
        for a, b, c, d in obstructions:
            left, right = sorted((order[a], order[b]))
            if (left < order[c] < right) != (left < order[d] < right):
                break
        else:
            return True
    return False


def triple_check():
    primary = runpy.run_path(str(CAMPAIGN / "p1s4/probe.py"))["split_fits"]
    inverse = runpy.run_path(str(CAMPAIGN / "p1s5/verify.py"))["split_exists"]
    # Start with three consecutive sectors. A common apex site lies between
    # their first and last leaves. The first two sectors also share one -1 site.
    trees = (
        (0, 1, 2, 3, 4, 5, 6, 8, 7),
        (14, 15, 16, 0, 8, 9, 10, 11, 12),
        (20, 21, 22, 23, 24, 25, 0, 18, 19),
    )
    site_sources = defaultdict(set)
    for tree in trees:
        for (_, source), site in zip(PORTS, tree, strict=True):
            site_sources[site].add(source)
    assert all(len(sources) == 1 for sources in site_sources.values())
    assert all(len(set(sites)) == 3 for sites in zip(*trees, strict=True))
    boundary = tuple(sorted(site_sources))
    obstructions = disjoint_leaf_paths(3)
    # Exchange typed ports independently. Permutation 0 is the identity.
    exchanges = {1: (0, 1), 3: (0, 2), 4: (1, 2), 6: (0, 2), 8: (0, 1)}
    tally = Counter()
    for selectors in product((False, True), repeat=len(exchanges)):
        assignment = list(map(list, trees))
        for (port, (a, b)), swap in zip(exchanges.items(), selectors, strict=True):
            if swap:
                assignment[a][port], assignment[b][port] = assignment[b][port], assignment[a][port]
        assignment = tuple(map(tuple, assignment))
        accepted = path_oracle(assignment, boundary, obstructions)
        if not any(selectors):
            assert accepted
        tally[accepted] += 1
        for order in (boundary, boundary[::-1], boundary[7:] + boundary[:7]):
            assert path_oracle(assignment, order, obstructions) == accepted
            assert primary(assignment, order) == accepted
            assert inverse(assignment, order) == accepted
    assert tally[True] and tally[False]
    return len(obstructions), dict(tally)


def hall_failure(labels, boundaries, occupancy, source):
    vertices = {v for v, label in enumerate(labels) if label == source}
    slots = [vertices.intersection(face)
             for face, size in zip(boundaries[1:], occupancy, strict=True) for _ in range(size)]
    slots += [vertices.intersection(boundaries[0])] * (len(vertices) - sum(occupancy))
    assert len(slots) == len(vertices)
    for size in range(1, len(slots) + 1):
        for subset in combinations(slots, size):
            if len(set.union(*subset)) < size:
                return size
    return None


def outer_frontier_check():
    accounting = json.loads((CAMPAIGN / "p1s5/cert/accounting.json").read_text())
    outcomes = defaultdict(Counter)
    for row in accounting:
        h = row["h"]
        if h not in (7, 8):
            continue
        for expansion in row["expansions"]:
            labels, boundaries = expansion["labels"], expansion["boundaries"]
            m = len(boundaries[0]) // 3
            # Reconstruct the score-eleven occupancy domain from perimeters.
            caps = [(2 * len(face) - 3) // 9 for face in boundaries[1:]]
            expected = {tuple(occ): counts for occ, counts in expansion["occupancies"]
                        if sum(occ) == 11 - h}
            for occupancy in product(*(range(cap + 1) for cap in caps)):
                t = sum(occupancy)
                if h + t != 11 or 3 * (h - t) > 2 * m:
                    continue
                assert m >= (5 if h == 7 else 8)
                counts = expected.pop(occupancy)
                witnesses = [hall_failure(labels, boundaries, occupancy, s) for s in SOURCES]
                assert [size is None for size in witnesses] == list(map(bool, counts))
                assert any(size is not None for size in witnesses)
                outcomes[h]["vectors"] += 1
                outcomes[h]["largest_minimum_witness"] = max(
                    outcomes[h]["largest_minimum_witness"],
                    min(size for size in witnesses if size is not None),
                )
            assert not expected
    assert {h: row["vectors"] for h, row in outcomes.items()} == {7: 1920, 8: 3072}
    return {h: dict(row) for h, row in sorted(outcomes.items())}


def previous_edition_check():
    old_dir = CAMPAIGN / "p1s2/cert"
    new_dir = CAMPAIGN / "p1s5/cert"
    new_cases = json.loads((new_dir / "inputs.json").read_text())
    new_disks = json.loads((new_dir / "disks.json").read_text())
    new_by_factors = {}
    for case, decision in zip(new_cases, new_disks, strict=True):
        if case["key"][0] + case["t"] > 10:
            continue
        assert case["key"] == decision["key"]
        signature = case_signature(case)
        assert signature not in new_by_factors
        new_by_factors[signature] = list(zip(case["faces"], decision["disks"], strict=True))

    old_cases = json.loads((old_dir / "disk-inputs.json").read_text())
    old_disks = json.loads((old_dir / "decisions.json").read_text())["cases"]
    disks = accepted = 0
    for case, decision in zip(old_cases, old_disks, strict=True):
        assert case["key"] == decision["key"]
        new_faces = new_by_factors.pop(case_signature(case))
        for old, (face, layouts) in zip(decision["faces"], new_faces, strict=True):
            assert old["face"] == face["face"] == layouts["face"]
            options = [{tuple(ends): i for i, ends in enumerate(factor)} for factor in face["options"]]
            ranks = []
            for layout in layouts["layouts"]:
                for numbering in permutations(layout):
                    rank = 0
                    for ends, factor in zip(zip(*numbering), options, strict=True):
                        rank = rank * len(factor) + factor[ends]
                    ranks.append(rank)
            trace = gzip.decompress((old_dir / old["trace"]).read_bytes())
            assert len(trace) == old["inputs"] == face["ranks"] == prod(map(len, options))
            assert sorted(ranks) == old["accepted"]
            assert trace.count(0) == len(ranks) and all(trace[rank] == 0 for rank in ranks)
            disks += 1
            accepted += len(ranks)
    assert not new_by_factors and (len(old_cases), disks, accepted) == (14, 42, 46)
    return len(old_cases), disks, accepted


def case_signature(case):
    faces = [{key: value for key, value in face.items() if key != "ranks"} for face in case["faces"]]
    return json.dumps((case["global_options_by_source"], faces), sort_keys=True)


if __name__ == "__main__":
    print("Three-tree disjoint-path checks:", triple_check(), flush=True)
    print("Score-eleven Hall checks:", outer_frontier_check(), flush=True)
    print("Fold-14 cross-edition checks (cases, disks, accepted ranks):", previous_edition_check(), flush=True)
