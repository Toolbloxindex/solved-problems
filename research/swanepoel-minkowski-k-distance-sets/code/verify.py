#!/usr/bin/env python3
"""Check scan witnesses and graph hashes with independently generated edges."""

import argparse
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path


CONTROL_RESULTS = {
    "linf_2_2": (9, [1, 2]),
    "linf_2_3": (16, [1, 2, 3]),
    "linf_3_2": (27, [1, 2]),
    "linf_3_3": (64, [1, 2, 3]),
    "l1_octahedron": (6, [2]),
    "l1_cuboctahedron_and_origin": (13, [2, 4]),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def controls(records):
    require({item["name"] for item in records} == CONTROL_RESULTS.keys(), "control cases")
    for item in records:
        points = list(map(tuple, item["points"]))
        if item["name"].startswith("linf"):
            _, d, k = item["name"].split("_")
            expected_points = product(range(int(k) + 1), repeat=int(d))
            metric = max
        else:
            expected_points = (p for p in product((-1, 0, 1), repeat=3)
                               if sum(map(abs, p)) in (
                                   {1} if item["name"] == "l1_octahedron" else {0, 2}))
            metric = sum
        require(set(points) == set(expected_points), item["name"] + " coordinates")
        values = {metric(abs(x - y) for x, y in zip(a, b, strict=True))
                  for a, b in combinations(points, 2)}
        require((len(points), sorted(values)) == CONTROL_RESULTS[item["name"]], item["name"])
        require(item["size"] == len(points) and item["distances"] == sorted(values), item["name"])


def build_graphs(points, rows):
    """Use projected positions instead of the search's difference lookup."""
    images = [tuple(sum(coefficient * value for coefficient, value in zip(row, point, strict=True))
                    for row in rows) for point in points]
    shells = {}
    for j, b in enumerate(images):
        for i in range(j):
            a = images[i]
            d = max(abs(x - y) for x, y in zip(a, b, strict=True))
            require(d > 0, "norm forms fail to separate box points")
            if d not in shells:
                shells[d] = [0] * len(points)
            shells[d][i] += 1 << j
            shells[d][j] += 1 << i
    return images, shells


def brute_clique(adjacency):
    @lru_cache(maxsize=None)
    def size(candidates):
        if not candidates:
            return 0
        bit = candidates & -candidates
        vertex = bit.bit_length() - 1
        rest = candidates - bit
        return max(size(rest), 1 + size(rest & adjacency[vertex]))

    return size((1 << len(adjacency)) - 1)


def verify_scan(record):
    points = list(product(range(record["side"] + 1), repeat=3))
    require(len(points) == record["vertices"], "box size")
    indices = {point: i for i, point in enumerate(points)}
    images, shells = build_graphs(points, record["rows"])
    distances = sorted(shells)
    require(record["distances"] == distances, "shell distances")
    full_hash = sha256()
    expected_pairs = set(combinations(distances, 2)) or {(distances[0], distances[0])}
    upper = {"at_most_two": 1, "greater_than_two": 1}
    checked = 0
    for a, b, _, _, expected_hash in record["distance_pairs"]:
        require((a, b) in expected_pairs, "unexpected or repeated pair")
        expected_pairs.remove((a, b))
        adjacency = [x | y for x, y in zip(shells[a], shells[b], strict=True)]
        checksum = sha256(json.dumps(adjacency, separators=(",", ":")).encode()).hexdigest()
        require(checksum == expected_hash, "adjacency hash")
        full_hash.update(bytes.fromhex(checksum))
        if record["side"] == 2:
            label = "at_most_two" if b <= 2 * a else "greater_than_two"
            upper[label] = max(upper[label], brute_clique(adjacency))
            checked += 1
    require(not expected_pairs and record["graph_sha256"] == full_hash.hexdigest(), "graph manifest")
    for label, item in record["cases"].items():
        chosen = [images[indices[tuple(point)]] for point in item["points"]]
        actual = sorted({max(abs(x - y) for x, y in zip(a, b, strict=True))
                         for a, b in combinations(chosen, 2)})
        require(item["size"] == len(set(chosen)) and actual == item["distances"], "witness")
        require(len(actual) < 2 or (label == "at_most_two") == (actual[1] <= 2 * actual[0]), "ratio")
        if record["side"] == 2:
            require(item["size"] == upper[label], "independent side-2 maximum")
    return len(record["distance_pairs"]), checked


def verify_bound_constants():
    penalty = 4 * (1 - Fraction(14, 15) ** 3)
    require(Fraction(1000, 27) + penalty == Fraction(127524, 3375) < 38, "volume bound")
    require((Fraction(7, 2) - Fraction(3, 6)) ** 3 == 27, "distance ratio three")
    require(Fraction(14, 15) * (Fraction(3, 4) + Fraction(1, 2)) == Fraction(7, 6),
            "expansion factor")
    fixed = ((0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1))
    edge_degree = []
    for point in fixed:
        directions = {j for neighbor in fixed for j in range(3)
                      if sum(abs(x - y) for x, y in zip(point, neighbor, strict=True)) == 1
                      and abs(point[j] - neighbor[j]) == 1}
        edge_degree.append(len(directions))
    require(edge_degree == [2, 2, 2, 2, 3, 3], "six representative degrees")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", nargs="+", type=Path)
    args = parser.parse_args()
    verify_bound_constants()
    total_boxes, total_pairs, total_checked = 0, 0, 0
    for log in args.logs:
        with log.open(encoding="utf-8") as source:
            header = json.loads(next(source))
            require(header["format"] == 1, "format version")
            controls(header["controls"])
            for line in source:
                record = json.loads(line)
                pairs, checked = verify_scan(record)
                total_boxes += 1
                total_pairs += pairs
                total_checked += checked
    print(f"Six controls, proof arithmetic, {total_boxes} boxes and {total_pairs} graph hashes passed.")
    print(f"Independent exhaustive clique recurrence checked {total_checked} side-2 graphs.")


if __name__ == "__main__":
    main()
