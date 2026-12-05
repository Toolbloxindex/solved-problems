"""Replay diagram matches, maximal minors and Jones bounds for Stage 3."""

from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "code"), str(ROOT / "redteam-v2")]
from compute import digest, measures
from figure2 import adjacency, derive
from jones_span import bracket
from stage2_verify import local_maps
from verify_family import determinant, load


def box_preserving_match(left, right, outside):
    """Find a rotation-system isomorphism preserving overpasses and the twist box."""
    left_edges, right_edges = adjacency(left), adjacency(right)
    assert len(left) == len(right)
    for first in range(0, 4 * len(right), 2):
        match = {}
        used = set()
        pending = [(0, first)]
        while pending:
            dart, target = pending.pop()
            crossing, slot = divmod(dart, 4)
            image, image_slot = divmod(target, 4)
            rotation = (image_slot - slot) % 4
            if crossing in match:
                if match[crossing] != (image, rotation):
                    break
                continue
            if image in used or rotation % 2 or (crossing < outside) != (image < outside):
                break
            match[crossing] = (image, rotation)
            used.add(image)
            pending.extend((left_edges[4 * crossing + i], right_edges[4 * image + (i + rotation) % 4])
                           for i in range(4))
        else:
            assert len(match) == len(left)
            return [match[i] for i in range(len(left))]
    raise AssertionError("the two diagram transcriptions do not match")


def proof_of_surjectivity(record, diagram, p, pd_key):
    assert record["pd_sha256"] == digest(diagram[pd_key])
    assert record["field"] == p and record["crossings"] == len(diagram[pd_key])
    assert measures(record["dims"], record["entries"], p) == record["ranks"]
    _, source, target, _ = record["dims"]
    assert target == record["ranks"]["e2_rank"] == 4 and record["ranks"]["r"] == 0
    matrix = [[0] * source for _ in range(target)]
    for action, i, j, coefficient in record["entries"]:
        if action == 2:
            matrix[i][j] = coefficient
    for columns in combinations(range(source), target):
        minor = [[row[j] for j in columns] for row in matrix]
        residue = sum((-1) ** j * entry * determinant([row[:j] + row[j + 1:] for row in minor[1:]])
                      for j, entry in enumerate(minor[0])) % p
        if residue:
            return {"dims": record["dims"], "columns_zero_based": columns, "minor": minor,
                    "determinant_mod_p": residue, "pd_sha256": record["pd_sha256"]}
    raise AssertionError(f"missing surjectivity minor for {record['id']} over F{p}")


def difference(first, first_shift, second, second_shift):
    exponents = {i + first_shift for i in first} | {j + second_shift for j in second}
    result = {i: first.get(i - first_shift, 0) - second.get(i - second_shift, 0)
              for i in exponents}
    return {i: coefficient for i, coefficient in result.items() if coefficient}


def jones_ray(polynomials):
    """Resolve the two full-twist eigenvalues and certify the eventual breadth."""
    b1, b2, b3 = polynomials[:3]
    choices = [(a, b) for a, b in ((2, -6), (-2, 6))
               if difference(b3, 0, b2, a) == difference(b2, b, b1, a + b)]
    (a, b), = choices
    first = difference(b2, 0, b1, b)
    second = difference(b1, a, b2, 0)
    assert first and second
    rising, up, falling, down = (first, a, second, b) if a > b else (second, b, first, a)
    # At s=1 the largest and smallest exponents come from different terms.
    # Each inequality strengthens as s increases.
    assert max(rising) > max(falling)
    assert min(falling) < min(rising)
    intercept = max(rising) - min(falling) - abs(a - b) - 4
    assert intercept % 4 == 0 and up - down == 8
    widths = []
    for s, poly in enumerate(polynomials, 1):
        left = difference(poly, a, poly, b)
        right = difference(first, (s - 1) * a, {i: -c for i, c in second.items()}, (s - 1) * b)
        assert left == right
        raw_width = max(poly) - min(poly) - 4
        assert raw_width % 4 == 0
        assert raw_width == intercept + 8 * (s - 1)
        if s >= 2:
            assert raw_width // 4 > 19
        widths.append(raw_width // 4)
    return {"slopes": [a, b], "P": sorted(first.items()), "Q": sorted(second.items()),
            "breadth_at_s_1_to_8": widths, "breadth_intercept_in_s_minus_1": intercept // 4,
            "brackets": [sorted(poly.items()) for poly in polynomials]}


def main():
    data = ROOT / "data"
    inputs = {r["n"]: r for r in json.loads((data / "stage3-diagrams.json").read_text())}
    assert inputs.keys() == set(range(-8, 0)) | set(range(1, 9))
    runs = {p: load(data / f"stage3-f{p}.jsonl") for p in (3, 5)}
    for records in runs.values():
        assert records.keys() == {r["id"] for r in inputs.values()}
    diagrams = {}
    polynomials = {}
    ranks = {}
    for n, row in inputs.items():
        name = f"C_4_{n:+d}"
        assert row["id"] == name and row["outside_negative"] == 9 and row["mirror"] == (n > 0)
        assert row["twist_crossings"] == 2 * abs(n) and len(row["pd"]) == 18 + 2 * abs(n)
        fresh, signs = derive(n, r=4, mirror=n > 0)
        assert fresh == row["independent_pd"]
        assert signs[:18].count(-1) == 9 and signs[18:] == [1] * (2 * abs(n))
        diagrams[name] = box_preserving_match(fresh, row["pd"], 18)
        polynomials[n] = dict(bracket(fresh))
        assert polynomials[n] == dict(bracket(row["pd"]))
        records = {p: runs[p][name] for p in runs}
        assert records[3]["dims"] == records[5]["dims"]
        assert records[3]["reverse_ties"] is False and records[5]["reverse_ties"] is True
        ranks[name] = {p: proof_of_surjectivity(records[p], row, p, key)
                       for p, key in ((3, "independent_pd"), (5, "pd"))}
    rays = {sign: jones_ray([polynomials[sign * s] for s in range(1, 9)]) for sign in (-1, 1)}
    control_match = box_preserving_match(inputs[1]["independent_pd"], inputs[-1]["pd"], 18)
    print(json.dumps({"local_dot_checks_over_Z": local_maps(), "diagram_matches": diagrams,
                      "surjectivity_minors": ranks, "jones_rays": rays, "mirror_match_at_abs_n_1": control_match}, indent=2))


if __name__ == "__main__":
    main()
