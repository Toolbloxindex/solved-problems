"""Generate the Stage 4 anchor inputs from labeled partial triple systems."""

from collections import Counter
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import json
import sys


def shape_roster(k):
    labels = range(k)
    triples = tuple(combinations(labels, 3))
    orders = tuple(permutations(labels))
    orbits = {}
    counts = Counter()
    for count in range(k * (k - 1) // 6 + 1):
        for shape in combinations(triples, count):
            pairs = {pair for triple in shape for pair in combinations(triple, 2)}
            if len(pairs) != 3 * count:
                continue
            if len(shape) + 5 * k - comb(k, 2) > 20:
                continue
            memberships = Counter(v for triple in shape for v in triple)
            if any(not 0 <= 6 - k + memberships[v] <= 5 for v in labels):
                continue
            if shape not in orbits:
                orbit = {
                    tuple(sorted(tuple(sorted(perm[v] for v in triple)) for triple in shape))
                    for perm in orders
                }
                representative = min(orbit)
                assert not any(member in orbits for member in orbit)
                orbits.update(dict.fromkeys(orbit, representative))
            counts[orbits[shape]] += 1
    return counts


def incidence_masks(k, shape):
    shared_pairs = {p for triple in shape for p in combinations(triple, 2)}
    incidence = [*shape, *(p for p in combinations(range(k), 2) if p not in shared_pairs)]
    for v in range(k):
        incidence.extend([(v,)] * (5 - sum(v in p for p in incidence)))
    assert len(incidence) == 5 * k - comb(k, 2) + len(shape) <= 20
    masks = tuple(sum(1 << i for i, p in enumerate(incidence) if v in p) for v in range(k))
    assert all(mask.bit_count() == 5 for mask in masks)
    assert all((a & b).bit_count() == 1 for a, b in combinations(masks, 2))
    return masks


def main():
    k = int(sys.argv[1])
    if k not in (3, 4, 5, 6):
        raise SystemExit("usage: make_inputs.py {3|4|5|6} [--stage-4-only]")
    baseline = json.loads((Path(__file__).resolve().parents[1] / "stage-2/skeletons.json").read_text())
    counts = shape_roster(k)
    recorded = {tuple(tuple(t) for t in shape): orbit for shape, orbit in baseline[str(k)]}
    assert counts == recorded
    for shape in sorted(counts, key=lambda x: list(x)):
        if "--stage-4-only" in sys.argv and k == 6 and len(shape) in (0, 4):
            continue
        print(k, 30 - 3 * k, 6, *incidence_masks(k, shape))


if __name__ == "__main__":
    main()
