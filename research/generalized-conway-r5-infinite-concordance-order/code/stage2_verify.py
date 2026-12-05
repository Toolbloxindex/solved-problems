"""Check explicit e2 minors, the local dot calculation, and bracket growth."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from compute import digest
from jones_span import bracket
from verify_family import determinant


def multiply(left, right):
    product = Counter()
    for (a, b), c in left.items():
        for (u, v), d in right.items():
            if a + u < 2 and b + v < 2:
                product[a + u, b + v] += c * d
    return {key: value for key, value in product.items() if value}


def local_maps():
    # Put b aside, since the bottom sheet passes along unchanged. Use (a,O)
    # as the basis variables of the top sheet and new circle.
    checked = 0
    for top in (0, 1):
        inclusion = {(top, 1): 1}
        if top == 0:
            inclusion[1, 0] = -1
        merged = Counter()
        for (a, circle), coefficient in inclusion.items():
            if a + circle < 2:
                merged[a + circle] += coefficient
        assert all(coefficient == 0 for coefficient in merged.values())
        for dot in (0, 1):
            transferred = multiply(inclusion, {(0, dot): 1})
            projected = {a: c for (a, circle), c in transferred.items() if circle == 1}
            assert projected == ({top + dot: (-1) ** dot} if top + dot < 2 else {})
            checked += 1
    return checked


def certify_ranks(diagrams, filename, p):
    records = (ROOT / "data" / filename).read_text().splitlines()
    cases = {}
    for line, diagram in zip(records, diagrams, strict=True):
        row = json.loads(line)
        assert row["field"] == p and row["id"] == diagram["id"]
        assert row["pd_sha256"] == digest(diagram["pd"])
        assert row["crossings"] == 14 + 2 * abs(diagram["n"])
        target, source = row["dims"][2], row["dims"][1]
        assert target == 3 and row["ranks"]["r"] == 0
        entries = [[0] * source for _ in range(target)]
        for matrix, i, j, coef in row["entries"]:
            if matrix == 2:
                assert 0 < coef < p and entries[i][j] == 0
                entries[i][j] = coef
        for columns in combinations(range(source), target):
            minor = [[r[j] for j in columns] for r in entries]
            det = determinant(minor) % p
            if det:
                cases[row["id"]] = {"columns_zero_based": columns, "minor": minor,
                                    "determinant_mod_p": det, "dims": row["dims"],
                                    "cpu_s": row["cpu_s"], "rss_kib": row["rss_kib"]}
                break
        else:
            raise AssertionError(f"missing surjectivity minor for {row['id']} over F{p}")
    return cases


def bracket_growth(diagrams):
    inputs = {diagram["n"]: diagram["pd"] for diagram in diagrams}
    result = {}
    for ray in (-1, 1):
        two = dict(bracket(inputs[ray]))
        four = dict(bracket(inputs[2 * ray]))
        # For either convention, the two even-power eigenvalues are
        # A^(2s), A^(-6s) per full twist. A nonzero difference excludes
        # the possibility that the evaluated bracket has only that eigenvalue.
        exponents = (-6, -2, 2, 6)
        witnesses = {}
        for exponent in exponents:
            support = set(four) | {j + exponent for j in two}
            differences = [(i, four.get(i, 0) - two.get(i - exponent, 0)) for i in sorted(support)]
            witnesses[exponent] = next((i, c) for i, c in differences if c)
        result[ray] = {"bracket_k2": sorted(two.items()), "bracket_k4": sorted(four.items()),
                       "difference_coefficients": witnesses}
    return result


def main():
    diagrams = json.loads((ROOT / "data/stage2-diagrams.json").read_text())
    assert {row["n"] for row in diagrams} == set(range(-7, 0)) | set(range(1, 8))
    print(json.dumps({
        "local_dot_checks_over_Z": local_maps(),
        "F3": certify_ranks(diagrams, "stage2-f3.jsonl", 3),
        "F5": certify_ranks(diagrams, "stage2-f5.jsonl", 5),
        "bracket_growth": bracket_growth(diagrams),
    }, indent=2))


if __name__ == "__main__":
    main()
