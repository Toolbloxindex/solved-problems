#!/usr/bin/env python3
"""Replay the five known maxima and validate every saved lower-bound witness."""
import json
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import subprocess
import sys


def load_rows(directory, filename):
    return [json.loads(line) for line in (directory / "data" / filename).read_text().splitlines()]


def run(directory, script, moduli):
    cmd = [sys.executable, "-I", str(directory / "code" / script), *map(str, moduli)]
    return json.loads(subprocess.check_output(cmd, text=True))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_witness(row):
    moduli = row["moduli"]
    witness = row["witness"]
    for element in witness:
        require(len(element) == len(moduli) and all(0 <= x < n for x, n in zip(element, moduli)),
                f"invalid group element {element}")
    for length in range(1, len(witness) + 1):
        for subset in combinations(witness, length):
            require(any(sum(coords) % n for coords, n in zip(zip(*subset), moduli)),
                    f"zero-sum subset in {moduli}: {subset}")
    weight = sum(Fraction(1, lcm(*(n // gcd(n, x) for x, n in zip(g, moduli))))
                 for g in witness)
    require(weight == Fraction(row["lower_bound"]), f"incorrect weight in {moduli}")
    require(weight * row["exponent"] == row["scaled_weight"],
            f"incorrect scaled weight in {moduli}")


def main():
    directory = Path(__file__).resolve().parents[1]
    reproduction = load_rows(directory, "reproduction.jsonl")
    reference = load_rows(directory, "reference.jsonl")
    expected = {(2, 2): ("1", "3/2"), (6,): ("7/6", "4/3"), (2, 4): ("5/4", "3/2"),
                (2, 6): ("5/3", "11/6"), (3, 6): ("11/6", "2")}
    require(set(expected) == {tuple(row["moduli"]) for row in reproduction},
            "reproduction group list differs")
    require(set(expected) == {tuple(row["moduli"]) for row in reference},
            "reference group list differs")
    witness_count = 0
    for filename in ("reproduction.jsonl", "scale.jsonl", "scale-followup.jsonl"):
        for row in load_rows(directory, filename):
            verify_witness(row)
            witness_count += 1
    for saved in reproduction:
        moduli = saved["moduli"]
        lower, upper = expected[tuple(moduli)]
        actual = run(directory, "cross_search.py", moduli)
        for key in ("complete", "lower_bound", "scaled_weight", "nodes", "bound_prunes", "witness"):
            require(actual[key] == saved[key], f"{moduli} search mismatch on {key}")
        require(actual["complete"] and actual["lower_bound"] == lower,
                f"{moduli} little cross number mismatch")
        saved_reference = next(row for row in reference if row["moduli"] == moduli)
        actual_reference = run(directory, "reference.py", moduli)
        require(actual_reference == saved_reference, f"{moduli} tuple-set replay mismatch")
        require((actual_reference["k"], actual_reference["K"]) == (lower, upper),
                f"{moduli} reference maxima mismatch")
        print(f"{moduli}: k={lower}, K={upper}, {actual['nodes']} search nodes")
    print(f"Checked {witness_count} saved lower-bound witnesses by direct subset enumeration.")


if __name__ == "__main__":
    main()
