"""Kauffman bracket breadth via exact transfer on partial boundary matchings."""

import json
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SMOOTHINGS = [((0, 1), (2, 3)), ((0, 3), (1, 2))]


def glue(matching, pairs, boundary):
    parent = {e: e for pair in matching + pairs for e in pair}

    def root(e):
        while parent[e] != e:
            e = parent[e]
        return e

    circles = 0
    for a, b in matching + pairs:
        ra, rb = root(a), root(b)
        if ra == rb:
            circles += 1
        else:
            parent[ra] = rb
    ends = defaultdict(list)
    for e in sorted(boundary):
        ends[root(e)].append(e)
    assert all(len(group) == 2 for group in ends.values())
    return tuple(sorted(tuple(group) for group in ends.values())), circles


def bracket(pd):
    diagrams = [tuple(row) for row in pd]
    boundary = set()
    states = {(): Counter({0: 1})}
    while diagrams:
        crossing = min(diagrams, key=lambda row: len(boundary ^ odd_labels(row)))
        diagrams.remove(crossing)
        boundary ^= odd_labels(crossing)
        new = defaultdict(Counter)
        for matching, polynomial in states.items():
            for sign, smoothing in zip((1, -1), SMOOTHINGS, strict=True):
                pairs = tuple((crossing[i], crossing[j]) for i, j in smoothing)
                target, circles = glue(matching, pairs, boundary)
                changed = polynomial
                for _ in range(circles):
                    product = Counter()
                    for power, coeff in changed.items():
                        product[power - 2] -= coeff
                        product[power + 2] -= coeff
                    changed = product
                result = new[target]
                for power, coeff in changed.items():
                    result[power + sign] += coeff
        states = {m: Counter({i: c for i, c in g.items() if c}) for m, g in new.items()}
    assert not boundary and states.keys() == {()}
    return sorted(states[()].items())


def odd_labels(row):
    return {e for e, count in Counter(row).items() if count % 2}


def main():
    inputs = json.loads((ROOT / "data/diagrams.json").read_text())
    trefoil = [(1, 4, 2, 5), (3, 6, 4, 1), (5, 2, 6, 3)]
    p = bracket(trefoil)
    assert p[-1][0] - p[0][0] == 16  # Jones breadth three, plus one for the loop scalar.
    outputs = {}
    for row in inputs:
        if "family" not in row:
            continue
        p = bracket(row["pd"])
        width = p[-1][0] - p[0][0] - 4
        assert width % 4 == 0
        outputs[row["id"]] = {
            "jones_breadth": width // 4, "bracket_with_every_loop_factor": p,
        }
    print(json.dumps(outputs, indent=2))


if __name__ == "__main__":
    main()
