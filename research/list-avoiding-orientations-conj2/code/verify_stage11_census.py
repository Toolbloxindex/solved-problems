"""Recompute the small-shore rank bound by sparse multiplication and exact rank.

Input hosts come from the writer's enumerator. This check chooses different
retained subgraphs, expands each edge factor by sparse multiplication, and
uses rational Gaussian elimination rather than modular pivots.
SPDX-License-Identifier: Apache-2.0
"""

import argparse
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_stage3 import degrees
from check_stage8 import components
from check_stage11 import PAIRS, add_rank_row
from check_stage11_census import hosts


def row_by_multiplication(edges, target, exponents):
    terms = {(0,) * len(target): 1}
    for tail, head in edges:
        successor = {}
        for index, direction in ((tail, 1), (head, -1)):
            for powers, value in terms.items():
                if powers[index] == target[index] or not value:
                    continue
                new = (*powers[:index], powers[index] + 1, *powers[index + 1:])
                successor[new] = successor.get(new, 0) + direction * value
        terms = successor
    return [terms.get(powers, 0) for powers in exponents]


def retained_sets(edges, size, rng):
    tried = set()
    for _ in range(60):
        subset = tuple(sorted(rng.sample(edges, size)))
        if subset not in tried:
            yield subset
            tried.add(subset)
    for subset in combinations(sorted(edges), size):
        if subset not in tried:
            yield subset


def check_order(order, path=None, shard_index=0, shard_count=1):
    rng = Random(20261207 + order + shard_index)
    verified = max_tried = 0
    for index, edges in enumerate(hosts(order, path)):
        if index % shard_count != shard_index:
            continue
        d = degrees(order, edges)
        if min(d) < 2:
            continue
        if path is None and len(components(range(order), edges)) != 1:
            continue
        marked_sets = combinations(range(order), 5) if path else (tuple(range(5)),)
        multiplicity = 1
        if order == 8 and len(edges) == comb(order, 2):
            # All markings of the complete graph agree up to relabelling.
            marked_sets = (tuple(range(5)),)
            multiplicity = comb(order, 5)
        for ports in marked_sets:
            full = tuple(value + (v in ports) for v, value in enumerate(d))
            if min(full) < 3 or sum(value % 2 for value in full) != 3:
                continue
            target = tuple((value - 1) // 2 for value in full)
            exponents = [tuple(value - (v in (ports[i], ports[j]))
                               for v, value in enumerate(target))
                         for i, j in PAIRS]
            basis = {}
            retained_size = sum(target) - 2
            for tried, retained in enumerate(retained_sets(edges, retained_size, rng), 1):
                row = row_by_multiplication(retained, target, exponents)
                if add_rank_row(basis, row) and len(basis) == 6:
                    max_tried = max(max_tried, tried)
                    break
            else:
                raise AssertionError((edges, ports, len(basis)))
            verified += multiplicity
    label = f"order {order}" if shard_count == 1 else f"order {order}, shard {shard_index + 1}/{shard_count}"
    expected = ({5: 170, 6: 4910, 7: 3288}[order] if shard_count == 1
                else (24825, 25271, 25668, 25597)[shard_index])
    assert verified == expected, (label, verified, expected)
    print(f"{label}: verified {verified} marked shores by multiplication and rational rank; "
          f"maximum {max_tried} retained sets per shore.", flush=True)


def main():
    directory = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order-eight-shard", type=int, choices=range(4))
    args = parser.parse_args()
    if args.order_eight_shard is None:
        check_order(5)
        check_order(6)
        check_order(7, directory / "data" / "stage3-graph7c.g6")
    else:
        check_order(8, directory / "data" / "stage3-graph8c.g6", args.order_eight_shard, 4)


if __name__ == "__main__":
    main()
