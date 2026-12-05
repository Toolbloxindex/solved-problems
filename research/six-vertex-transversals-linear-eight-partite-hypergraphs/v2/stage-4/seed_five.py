"""Normalize candidate sides consisting of one 5-block and two 4-blocks."""

from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import argparse
import json
import runpy

incidence_masks = runpy.run_path(str(Path(__file__).with_name("make_inputs.py")))["incidence_masks"]


def point_types(anchors):
    return [sum(1 << label for label, anchor in enumerate(anchors) if (anchor >> p) & 1)
            for p in range(20)]


def anchor_families(anchors):
    families = [(0, 0)]
    for anchor in anchors:
        families += [(union | anchor, count + 1) for union, count in families]
    return families


def permutations_of_types(k, types):
    histogram = Counter(types)
    for perm in permutations(range(k)):
        renamed = {t: sum(1 << perm[i] for i in range(k) if (t >> i) & 1)
                   for t in histogram}
        if all(histogram[t] == histogram[image] for t, image in renamed.items()):
            yield perm, renamed


def point_mask(points):
    return sum(1 << p for p in points)


def signature(anchor, first, second, types, renamings):
    """The counts capture all point permutations within each incidence type."""
    def pattern(block):
        return tuple(t for i, t in enumerate(types) if (block >> i) & 1)

    a, b = pattern(first), pattern(second)
    encodings = []
    for perm, renamed in renamings:
        images = sorted((tuple(sorted(renamed[t] for t in a)), tuple(sorted(renamed[t] for t in b))))
        encodings.append((perm[anchor], *images))
    return min(encodings)


def probe(k, shape):
    anchors = incidence_masks(k, shape)
    types = point_types(anchors)
    family = anchor_families(anchors)
    renamings = tuple(permutations_of_types(k, types))
    quads = []
    for points in combinations(range(20), 4):
        b = point_mask(points)
        if all((b & a).bit_count() <= 1 for a in anchors) and all(
            (b | union).bit_count() < 10 + 2 * n for union, n in family
        ):
            quads.append(b)
    orbits = {}
    labeled = 0
    for i, a in enumerate(anchors):
        alone = [q for q in quads if not (a & q)]
        for b, c in combinations(alone, 2):
            if b & c or any((union | b | c).bit_count() >= 12 + 2 * n
                            for union, n in family if n <= 4):
                continue
            labeled += 1
            key = signature(i, b, c, types, renamings)
            orbits.setdefault(key, (i, b, c))
    return {"triples": shape, "labeled_seeds": labeled, "orbit_count": len(orbits),
            "representatives": sorted(orbits.values())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchors", type=int, choices=(3, 4, 5), default=5)
    parser.add_argument("--input", action="store_true")
    args = parser.parse_args()
    k = args.anchors
    roster = json.loads((Path(__file__).resolve().parents[1] / "stage-2/skeletons.json").read_text())
    for shape, _ in roster[str(k)]:
        shape = tuple(tuple(t) for t in shape)
        result = probe(k, shape)
        if args.input:
            for _, first, second in result["representatives"]:
                print(k, 30 - 3 * k, 6, *incidence_masks(k, shape), first, second)
        else:
            print(json.dumps(result))


if __name__ == "__main__":
    main()
