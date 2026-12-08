"""Verify saved atom and negative-square witnesses by different word formulas."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
import json
from math import factorial
from pathlib import Path
import sys


# Explicit homogeneous Lie word expansions, in certificate order.
BASIS = (
    {"1": 1}, {"2": 1}, {"12": 1, "21": -1},
    {"112": 1, "121": -2, "211": 1}, {"212": 2, "221": -1, "122": -1},
    {"1112": 1, "1121": -3, "1211": 3, "2111": -1},
    {"1212": 2, "1122": -1, "2121": -2, "2211": 1},
    {"2212": 3, "2221": -1, "2122": -3, "1222": 1},
)
BROWNIAN = {"11": Q(1, 2), "22": Q(1, 2)}


def exp_coefficient(tensor):
    @cache
    def power_coefficient(w, k):
        if k == 0:
            return int(not w)
        return sum(tensor.get(w[:j], 0) * power_coefficient(w[j:], k - 1)
                   for j in range(1, len(w) + 1))

    return lambda w: sum(Q(power_coefficient(w, k)) / factorial(k)
                         for k in range(len(w) + 1))


def interleave(u, v):
    for indices in combinations(range(len(u) + len(v)), len(u)):
        left, right = iter(u), iter(v)
        yield "".join(next(left) if j in indices else next(right)
                      for j in range(len(u) + len(v)))


def square_value(moment, f):
    return sum(a * b * sum(moment(w) for w in interleave(u, v))
               for u, a in f.items() for v, b in f.items())


def target_for(label):
    coeffs = defaultdict(Q, BROWNIAN)
    if label == "brownian":
        return coeffs
    name, epsilon = label.split(":")
    factors = set(permutations(("1", "1" if name == "xxz" else "2", "z")))
    for fs in factors:
        for replacement, sign in (("12", 1), ("21", -1)):
            coeffs["".join(replacement if f == "z" else f for f in fs)] += (
                Q(epsilon) * sign / len(factors))
    return {w: c for w, c in coeffs.items() if c}


def check_atoms(record):
    target = target_for("xxz:1/3")
    assert {w: Q(a) for w, a in record["target"].items()} == target
    expected = exp_coefficient(target)
    atoms = []
    for atom in record["atoms"]:
        weight = Q(atom["weight"])
        assert weight > 0
        coords = list(map(Q, atom["log_coordinates"]))
        assert len(coords) == len(BASIS)
        ell = defaultdict(Q)
        for coord, element in zip(coords, BASIS):
            for w, c in element.items():
                ell[w] += coord * c
        atoms.append((weight, exp_coefficient(ell)))
    assert sum(weight for weight, _ in atoms) == 1
    for n in range(5):
        for letters in product("12", repeat=n):
            w = "".join(letters)
            assert sum(weight * moment(w) for weight, moment in atoms) == expected(w)
    return len(atoms)


def main():
    data = json.loads(Path(sys.argv[1]).read_text())
    expected = {"": 1, "11": Q(1, 2), "22": Q(1, 2),
                **{w: Q(1, 8) for w in ("1111", "1122", "2211", "2222")}}
    assert {w: Q(a) for w, a in data["brownian"]["moments"].items()} == expected
    assert {w: Q(a) for w, a in data["brownian"]["log"].items()} == BROWNIAN
    for label, h in (("example_6c", "1"), ("section_6_item_4", "2")):
        z_squared = {"1212": 1, "1221": -1, "2112": -1, "2121": 1}
        tensor = {"11": Q(1), **{h + h + w: Q(-c) for w, c in z_squared.items()}}
        moment = exp_coefficient(tensor)
        f = {w: Q(a) for w, a in data[label]["square_coordinate"].items()}
        assert square_value(moment, f) == Q(data[label]["square_moment"]) == -4
    atom_count = check_atoms(data["atomic_control"])
    negatives = 0
    for label, tests in data["hankel"].items():
        moment = exp_coefficient(target_for(label))
        for test in tests.values():
            if test["status"] == "indefinite":
                f = {w: Q(a) for w, a in test["square"].items()}
                actual = square_value(moment, f)
                assert actual == Q(test["value"]) and actual < 0
                negatives += 1
    print(f"Verified Brownian coefficients, 2 source examples, {atom_count} atoms, "
          f"and {negatives} other negative-square certificates.")


if __name__ == "__main__":
    main()
