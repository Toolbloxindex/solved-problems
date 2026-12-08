#!/usr/bin/env python3
"""Check published controls, the H4 replay, and the affine pattern replay."""
import csv
from itertools import permutations
import json
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "data"
TABLE1 = {
    ("A3-control", 6): (0, 0, 1, 2, 4, 3, 1),
    ("B3-control", 9): (0, 0, 1, 1, 3, 2, 4, 4, 3, 1),
    ("H3-control", 15): (0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 3, 2, 4, 4, 3, 1),
    ("aA2", 12): (0, 0, 0, 3, 0, 6, 0, 6, 0, 6, 0, 6, 0),
    ("T334", 12): (0, 0, 0, 2, 1, 2, 4, 0, 6, 0, 4, 2, 2),
    ("TriangleTail", 12): (0, 0, 2, 6, 9, 16, 16, 22, 27, 28, 32, 40, 50),
}
RANGES = {"aA2": 120, "aB2": 70, "aG2": 70, "T334": 29, "T237": 44,
          "TriangleTail": 23, "Linf33": 22, "RApath": 18, "H4": 60}


def read(name):
    with (DATA / f"{name}.csv").open() as file:
        return [{k: int(v) for k, v in row.items()} for row in csv.DictReader(file)]


def permutation(word):
    p = list(range(4))
    for label in word:
        s = int(label) - 1
        p[s], p[s + 1] = p[s + 1], p[s]
    return tuple(p)


def inversions(p):
    inv = [p.index(i) for i in range(4)]
    return frozenset((i, j) for i in range(4) for j in range(i + 1, 4) if inv[i] > inv[j])


def example_15():
    w = permutation("32123")
    identity = tuple(range(4))
    by_inv = {inversions(p): p for p in permutations(range(4))}
    expected = {frozenset((permutation(u), permutation(v))) for u, v in
                (("12", "321"), ("32", "123"))}
    actual = set()
    for inv, u in by_inv.items():
        if u != identity and inv < inversions(w):
            v = by_inv.get(inversions(w) - inv)
            if v is not None:
                actual.add(frozenset((u, v)))
    assert actual == expected
    assert sum(a > b for a, b in zip(w, w[1:])) == 2
    assert all(sum(a > b for a, b in zip(p, p[1:])) == 1 for pair in actual for p in pair)
    print("Example 1.5: exactly {12,321} and {32,123}, each 2=1+1")


def verify():
    example_15()
    for (name, cap), coefficients in TABLE1.items():
        actual = tuple(r['bip_elements'] for r in read(name)[:cap + 1])
        assert actual == coefficients, name
        print(f"Table 1: {name} through {cap} matches")
    assert read("aB2")[2]["bip_elements"] == 1
    assert read("aG2")[3]["bip_elements"] == 1
    print("Extra controls: affine B2 degree 2 and affine G2 degree 3 differ from Table 1")
    for name, cap in RANGES.items():
        rows = read(name)
        assert [r["length"] for r in rows] == list(range(cap + 1))
        assert not any(r["violations"] for r in rows)
    primary = [{k: v for k, v in row.items() if k != "interval_visits"} for row in read("H4")]
    assert primary == read("H4-independent")
    assert sum(r["elements"] for r in primary) == 14400
    assert sum(r["bip_elements"] for r in primary) == 2039
    assert sum(r["pairs"] for r in primary) == 10967
    assert all(row["bip_elements"] == (3 if n == 3 else 6 if n >= 5 and n % 2 else 0)
               for n, row in enumerate(read("aA2")))
    print("H4: 61 layers agree. Affine A2 closed form matches through length 120.")
    results = [(DATA / filename).read_text().splitlines() for filename in
               ("affine-rank3.jsonl", "affine-rank3-independent.jsonl")]
    assert results[0] == results[1]
    expected = [(2, 27, 12), (4, 74, 26), (12, 337, 58)]
    for line, counts in zip(results[0], expected, strict=True):
        result = json.loads(line)
        assert result["violations"] == 0
        assert tuple(result[key] for key in ("chamber_types", "nonidentity_type_sign_patterns",
                                             "ordered_compatible_pattern_pairs")) == counts
    print("Affine rank-three replay: all three aggregate tables agree")


if __name__ == "__main__":
    verify()
