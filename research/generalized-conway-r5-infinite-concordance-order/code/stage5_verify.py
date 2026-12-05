"""Replay the reduced action, Figure 2 symmetry and stabilization windows."""

from collections import Counter
import csv
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / subdir) for subdir in ("code", "redteam-4", "redteam-v2")]
from boundaries import confirm_local_complex, mirror_permutation
from closed_tangle import EXTERIOR
from compare import intervals, matrix_paths
from compute import digest
from figure2 import derive
from stage3_verify import box_preserving_match
from stage4_verify import blocks, decode


DATA = ROOT / "data"
OUTSIDE_CROSSINGS = 18
EXTERIOR_RADIUS = 9
SUPPORT_SEED = 2 * EXTERIOR_RADIUS + 4
ACTION_SEED = EXTERIOR_RADIUS + 5
TARGETS = range(-1, -13, -1)


def read_rows(name, key):
    rows = [json.loads(line) for line in (DATA / name).read_text().splitlines()]
    result = {key(row): row for row in rows}
    assert len(result) == len(rows)
    return result


def homology_window(paths, low=None, high=None, shift=0):
    return {(h+shift, q-2*shift): d for h, q, d, _, _ in paths
            if (low is None or h >= low) and (high is None or h <= high)}


def check_n_friend_join():
    case = json.loads((DATA / "stage5-n-friend-join.json").read_text())
    names = set(case["named_n_friend_obstructions"])
    assert len(names) == len(case["named_n_friend_obstructions"]) == 15
    with (DATA / "frontier-crosswalk.csv").open(newline="") as stream:
        matched = {row["name"]: row["archive_smooth"] for row in csv.DictReader(stream)
                   if row["name"] in names}
    assert matched == case["archive_smooth_on_frontier_intersection"]
    assert matched == dict.fromkeys(names, "-1") and case["archive_smooth_open_matches"] == []
    return len(matched)


def main():
    diagrams = {row["n"]: row for row in json.loads(
        (DATA / "stage5-diagrams.json").read_text())}
    generated = read_rows("stage5-tangle.jsonl", lambda row: row["n"])
    exported = read_rows("stage5-yui.jsonl", lambda row: int(row["id"].split("_")[-1]))
    assert diagrams.keys() == generated.keys() == exported.keys() == set(TARGETS)

    wires = {frozenset(wire) for wire in EXTERIOR}
    assert {frozenset(map(mirror_permutation, wire)) for wire in EXTERIOR} == wires
    for k in range(1, 25):
        confirm_local_complex(k)

    summaries = []
    for n in TARGETS:
        case = diagrams[n]
        record = exported[n]
        paths = generated[n]["paths"]
        assert case["r"] == generated[n]["r"] == 4
        assert record["id"] == case["id"] == f"C_4_{n:+d}"
        assert record["field"] == 3 and record["pd_sha256"] == digest(case["pd"])
        pd, signs = derive(n, r=4)
        reflected_pd, _ = derive(-n, r=4, mirror=True)
        assert pd == case["pd"]
        assert len(pd) == OUTSIDE_CROSSINGS - 2*n
        assert signs[:OUTSIDE_CROSSINGS].count(-1) == EXTERIOR_RADIUS
        assert signs[OUTSIDE_CROSSINGS:] == [1] * (-2*n)
        box_preserving_match(pd, reflected_pd, OUTSIDE_CROSSINGS)

        assert matrix_paths(record) == paths, n
        degrees, _, action, _ = decode(record)
        decomposition = intervals(paths)
        assert decomposition == blocks(degrees, action, 3), n
        diags = Counter()
        for h, q, d, _, _ in paths:
            diags[q+2*h] += d
        assert diags == {-2: -112*n, 0: 1-112*n}
        centers = Counter()
        for (h, q, length), count in decomposition.items():
            if q+2*h == 0 and length <= 2:
                centers[h-length+1, length] += count
        assert min(center for center, _ in centers) == 1
        summaries.append({
            "n": n,
            "diagram_sha256": record["pd_sha256"],
            "diagonal_dimensions": dict(sorted(diags.items())),
            "short_block_centers_and_lengths": [
                [center, length, count] for (center, length), count in sorted(centers.items())
            ],
            "minimum_short_block_center": min(center for center, _ in centers),
            "low_zero_diagonal_paths": [row for row in paths
                                       if row[0] <= 3 and 2*row[0]+row[1] == 0],
            "tangle_chain_dimension": generated[n]["chain_dimension"],
        })

    windows = []
    for n in TARGETS[:-1]:
        k = -2*n
        old, new = generated[n]["paths"], generated[n-1]["paths"]
        if k >= ACTION_SEED:
            assert [row for row in old if row[0] <= 3] == [row for row in new if row[0] <= 3]
            windows.append({"transition": [k, k+2], "action_source_through_h": 3,
                            "adjacent_chain_through_h": 4})
        if k >= SUPPORT_SEED:
            low = k - EXTERIOR_RADIUS - 2
            high = EXTERIOR_RADIUS + 3
            assert low + 1 >= high
            assert homology_window(old, high=low) == homology_window(new, high=low)
            assert homology_window(old, low=high-2, shift=2) == homology_window(new, low=high)
            windows[-1].update({"unshifted_through_h": low, "shifted_from_h": high})

    print(json.dumps({"field": 3, "r": 4, "support_seed_k": SUPPORT_SEED,
                      "action_seed_k": ACTION_SEED, "normal_form_checked_through_k": 24,
                      "mirror_matches": len(summaries), "independent_path_matches": len(summaries),
                      "known_n_friend_matches": check_n_friend_join(),
                      "cases": summaries, "stabilization_windows": windows}, indent=2))


if __name__ == "__main__":
    main()
