#!/usr/bin/env python3
"""Check that completed upper logs cover the required queries and roots."""

import sys
from itertools import combinations, permutations
from math import factorial
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "data/stage5"


def exhaustion(path):
    lines = path.read_text().splitlines()
    assert not any(line.startswith(("CAPPED ", "SURVIVOR ", "survivor ")) for line in lines), path
    summary, = (line for line in lines if line.startswith("EXHAUSTED "))
    return dict(word.split("=", 1) for word in summary.split()[1:])


def require(summary, path, **expected):
    assert all(summary[key] == str(value) for key, value in expected.items()), path


def pair_and_image_orbits(n):
    # A rank-(n-1) image is indexed by its one omitted state.
    def cycles(action):
        unvisited = set(action)
        count = 0
        while unvisited:
            state = next(iter(unvisited))
            while state in unvisited:
                unvisited.remove(state)
                state = action[state]
            count += 1
        return count

    pairs = list(combinations(range(n), 2))
    pair_sum = joint_sum = 0
    for action in permutations(range(n)):
        on_pairs = {(i, j): tuple(sorted((action[i], action[j]))) for i, j in pairs}
        pair_cycles = cycles(on_pairs)
        pair_sum += 1 << pair_cycles
        joint_sum += 1 << (pair_cycles + cycles(dict(enumerate(action))))
    order = factorial(n)
    assert pair_sum % order == joint_sum % order == 0
    return pair_sum // order, joint_sum // order


def check_rank(logs):
    graphs, roots = pair_and_image_orbits(6)
    assert (graphs, roots) == (156, 5096)
    print(f"independent Burnside count: {graphs} graph orbits, {roots} joint orbits")
    for name, cutoff, best in (("rank6-image-3120.log", 3120, 0), ("rank6-image-3119-all.log", 3119, 3119)):
        path = logs / name
        result = exhaustion(path)
        require(result, path, n=6, threshold=6, initial=cutoff, final=cutoff, best=best,
                orbits=graphs, graphs=32768, image_roots=roots)
        if best:
            require(result, path, family_leaves=1, other_leaves=0)
        print(f"rank-five/six, cutoff {cutoff}: 5096 canonical roots, {result['nodes']} nodes")


def check_intervals(logs):
    position, total = 1, 0
    cutoff_used = 0
    for line in (DATA / "upper.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        solver, threshold, cutoff, options, start, end, name = line.split()
        first, last = int(start), int(end)
        assert solver in {"intervals", "bounded", "anchor-bounded"} and threshold == "6"
        cutoff_used = max(cutoff_used, int(cutoff))
        assert first == position and first <= last <= 16142
        path = logs / name
        result = exhaustion(path)
        require(result, path, n=6, T=6, K=cutoff,
                first=first, last=last, completed=last, shard="0/1",
                processed=last-first+1, canonical=min(16142, last+1))
        if solver == "anchor-bounded":
            assert int(cutoff) > 3119, path
            assert int(result["anchors"]) >= 0, path
        else:
            require(result, path, final_K=cutoff, best=0, options=options, mode=2)
        if last == 16142:
            require(result, path, raw=7785061)
        position = last + 1
        total += int(result["nodes"])
    assert position == 16143
    print(f"unrestricted threshold-six cutoff {cutoff_used}: all 16142 roots, {total} nodes")


if __name__ == "__main__":
    directory = Path(sys.argv[1]) if len(sys.argv) > 1 else DATA
    check_rank(directory)
    check_intervals(directory)
