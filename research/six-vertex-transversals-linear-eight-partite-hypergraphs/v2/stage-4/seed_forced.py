"""Enumerate orbits of simultaneous forced sides for 3 or 4 five-blocks."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import runpy

HERE = Path(__file__).resolve().parent
tools = runpy.run_path(str(HERE / "seed_five.py"))
incidence_masks = tools["incidence_masks"]
point_types = tools["point_types"]
anchor_families = tools["anchor_families"]
permutations_of_types = tools["permutations_of_types"]
point_mask = tools["point_mask"]


def subsets(blocks):
    answer = [(0, 0)]
    for block in blocks:
        answer += [(union | block, count + 1) for union, count in answer]
    return answer


def normalize(sides, original_types, renamings):
    """Compare complete point-incidence tables modulo anchor and quad order."""
    width = 2 * len(sides)
    blocks = [b for _, x, y in sides for b in (x, y)]
    masks = tuple(sum(1 << i for i, b in enumerate(blocks) if (b >> p) & 1)
                  for p in range(20))
    table = Counter(zip(original_types, masks, strict=True))
    encodings = []
    for perm, types in renamings:
        columns = sorted(range(len(sides)), key=lambda i: perm[sides[i][0]])
        side_key = tuple(perm[sides[i][0]] for i in columns)
        for flips in product((False, True), repeat=len(sides)):
            order = [2 * i + int(flip) + (-1 if flip else 1) * j
                     for i, flip in zip(columns, flips, strict=True) for j in (0, 1)]
            translated = tuple(sorted(
                ((types[t] << width) | sum(((mask >> i) & 1) << j for j, i in enumerate(order)), count)
                for (t, mask), count in table.items()
            ))
            encodings.append((side_key, translated))
    return min(encodings)


def enumerate_shapes(k, shape, depth):
    anchors = incidence_masks(k, shape)
    types = point_types(anchors)
    renamings = tuple(permutations_of_types(k, types))
    fixed = anchor_families(anchors)
    relevant = {j: tuple((base, 8 + 2 * (j + a)) for base, a in fixed if a + j <= 6)
                for j in range(1, 7)}

    @cache
    def allowed(union, j):
        return all((union | base).bit_count() < threshold for base, threshold in relevant[j])

    quads = tuple(
        block for points in combinations(range(20), 4) if (block := point_mask(points))
        and all((block & a).bit_count() < 2 for a in anchors) and allowed(block, 1)
    )
    roster = [()]
    statistics = []
    for level in range(depth):
        next_roster = {}
        attempts = 0
        for previous in roster:
            occupied = {i for i, _, _ in previous}
            earlier = [b for _, x, y in previous for b in (x, y)]
            prior = subsets(earlier)
            eligible = [b for b in quads if all((q & b).bit_count() < 2 for q in earlier)
                        and all(allowed(u | b, n + 1) for u, n in prior if n <= 5)]
            for i, anchor in enumerate(anchors):
                if i in occupied:
                    continue
                choices = [b for b in eligible if not (b & anchor)]
                for b, c in combinations(choices, 2):
                    if b & c or any(not allowed(u | b | c, n + 2) for u, n in prior if n <= 4):
                        continue
                    attempts += 1
                    sides = (*previous, (i, b, c))
                    signature = normalize(sides, types, renamings)
                    next_roster.setdefault(signature, sides)
        roster = list(next_roster.values())
        statistics.append({"depth": level + 1, "attempts": attempts, "orbits": len(roster)})
    return {"k": k, "triples": shape, "statistics": statistics,
            "representatives": sorted(roster)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("anchors", type=int, choices=(3, 4))
    parser.add_argument("--input", action="store_true")
    parser.add_argument("--case", type=int, choices=(0, 1))
    args = parser.parse_args()
    k = args.anchors
    baseline = json.loads((HERE.parent / "stage-2/skeletons.json").read_text())
    for i, (shape, _) in enumerate(baseline[str(k)]):
        if args.case is not None and i != args.case:
            continue
        shape = tuple(tuple(t) for t in shape)
        result = enumerate_shapes(k, shape, 6 - k)
        if args.input:
            for sides in result["representatives"]:
                print(k, 30 - 3 * k, 6, *incidence_masks(k, shape),
                      *(b for _, x, y in sides for b in (x, y)))
        else:
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
