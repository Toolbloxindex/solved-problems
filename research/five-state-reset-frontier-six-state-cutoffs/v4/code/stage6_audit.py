#!/usr/bin/env python3
"""Check canonical graph coverage and settings in the Stage 6 upper receipts."""
from collections import defaultdict
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "data" / "stage6"
PROFILE_COUNT = 156


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_fields(line):
    return dict(word.split("=", 1) for word in line.split() if "=" in word)


def audit():
    covered = defaultdict(set)
    totals = defaultdict(lambda: [0, 0])
    names = set()
    for line in (DATA / "upper.tsv").read_text().splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        *arguments, name = line.split()
        cutoff, rank, first, last, collections, shared, masks = map(int, arguments)
        require(name not in names, f"Duplicate receipt: {name}")
        names.add(name)
        require(1 <= first <= last <= PROFILE_COUNT, f"Invalid interval: {name}")
        graph_range = set(range(first, last + 1))
        key = cutoff, rank, collections, shared, masks
        require(not covered[key] & graph_range, f"Overlapping intervals: {name}")
        covered[key].update(graph_range)
        log = (DATA / name).read_text().splitlines()
        header = read_fields(log[0])
        expected = {
            "n": 6, "T": 6, "K": cutoff, "rank_cap": 2400, "first": first, "last": last,
            "split": 1, "pair_bound": 3, "pair_roots": 1, "rank": rank,
            "separate_permutations": 1, "local": 1, "image_collections": collections,
            "shared_edges": shared, "mask_pools": masks,
        }
        # Older receipts predate one or more optional layout flags.
        header.setdefault("image_collections", "0")
        header.setdefault("shared_edges", "0")
        header.setdefault("mask_pools", "0")
        require(all(header.get(k) == str(v) for k, v in expected.items()), f"Settings differ: {name}")
        require(header.get("shard") == "0/1", f"Unexpected shard: {name}")
        endings = [entry for entry in log if entry.startswith("EXHAUSTED ")]
        require(len(endings) == 1, f"Missing or duplicate exhaustion footer: {name}")
        require(not any(entry.startswith(("SURVIVOR ", "CAPPED ")) for entry in log),
                f"Interrupted or satisfiable receipt: {name}")
        footer = read_fields(endings[0])
        require(footer.get("shard") == "0/1", f"Wrong completed shard: {name}")
        expected = {"K": cutoff, "rank_cap": 2400, "profiles": 32768, "orbits": PROFILE_COUNT,
                    "processed": len(graph_range)}
        require(all(footer.get(k) == str(v) for k, v in expected.items()), f"Coverage differs: {name}")
        totals[key][0] += int(footer["anchors"])
        totals[key][1] += int(footer["nodes"])
    require(bool(covered), "No receipts")
    for key, profiles in sorted(covered.items()):
        require(len(profiles) == PROFILE_COUNT, f"Missing canonical profiles for {key}")
        cutoff, rank, collections, shared, masks = key
        anchors, nodes = totals[key]
        print(f"COVERED K={cutoff} rank={rank} collections={collections} shared={shared} masks={masks} "
              f"orbits={len(profiles)} anchors={anchors} nodes={nodes}")


if __name__ == "__main__":
    audit()
