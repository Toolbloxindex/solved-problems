"""Recompute the finite controls and replay the recorded Q4 certificate."""

import json
from pathlib import Path

from control_q4 import three_cycle
from cube import bits, edges, replay, signatures
from finite import count_assignments, top_control


DATA = Path(__file__).resolve().parents[1] / "data"


def read_json(name):
    return json.loads((DATA / name).read_text())


def q4():
    records = read_json("q4-control.json")
    assert [tuple(row["signature"]) for row in records] == list(signatures(4))
    allowed = [list(bits(v)) for v in range(1, 16)]
    total = 0
    for row in records:
        root = tuple(row["root"])
        counts = {1 << i: r for i, r in enumerate(row["signature"])}
        assert all(c & v == c and c in counts for v, c in enumerate(root, 1))
        assert all(root.count(c) == n for c, n in counts.items())
        reached = {root}
        for witness in row["edges"]:
            source, target = tuple(witness["parent"]), tuple(witness["target"])
            assert source in reached and target not in reached
            assert all(c & v == c and c in counts for v, c in enumerate(target, 1))
            assert all(target.count(c) == n for c, n in counts.items())
            slides = [(tuple(e), d) for e, d in witness["slides"]]
            assert len(slides) == 4
            assert replay(edges(source), slides, 4) == edges(target)
            if witness["kind"] == "three-cycle":
                assert three_cycle(source, target)
            else:
                assert witness["kind"] == "swap"
                assert sum(a != b for a, b in zip(source, target)) == 2
            reached.add(target)
        assert len(reached) == row["states"] == count_assignments(allowed, counts)
        total += len(reached)
    return total


def q5():
    recorded = read_json("q5-control.json")
    fresh = json.loads(json.dumps(top_control(5)))
    assert recorded == fresh
    text = (DATA / "independent-q5.txt").read_text().splitlines()
    other = {}
    for line in text[1:-1]:
        fields = tuple(map(int, line.split()))
        other[fields[:5]] = fields[5:]
    assert {
        (r["vacancies"], *r["tiles"]): (len(r["ordered_signatures"]), r["states"])
        for r in recorded
    } == other
    return sum(len(r["ordered_signatures"]) for r in fresh), len(fresh), sum(
        r["states"] for r in fresh
    )


if __name__ == "__main__":
    print("Q4 upright states:", q4())
    print("Q5 ordered signatures, quotient instances, tile states:", q5())
