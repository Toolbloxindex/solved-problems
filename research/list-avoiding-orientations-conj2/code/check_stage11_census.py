"""Certify rank at least six for every eligible marked shore through order seven.

Each accepted shore has six integral coefficient rows with independent
reductions modulo 101. At order seven the unmarked connected hosts come
from Brendan McKay's pinned graph6 enumeration, distributed CC BY 4.0.
SPDX-License-Identifier: Apache-2.0
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_stage3 import decode_graph6, degrees
from check_stage8 import components
from check_stage9 import coefficient
from check_stage11 import PAIRS


MODULUS = 101


def add_row(basis, row):
    row = [value % MODULUS for value in row]
    for pivot, other in sorted(basis.items()):
        factor = row[pivot]
        if factor:
            row = [(a - factor * b) % MODULUS for a, b in zip(row, other)]
    pivot = next((i for i, value in enumerate(row) if value), None)
    if pivot is not None:
        inverse = pow(row[pivot], -1, MODULUS)
        basis[pivot] = [(value * inverse) % MODULUS for value in row]


def certify_shore(edges, full_degree, ports):
    target = tuple((degree - 1) // 2 for degree in full_degree)
    demands = tuple(tuple(demand - (v in (ports[i], ports[j]))
                          for v, demand in enumerate(target))
                    for i, j in PAIRS)

    basis = {}
    for tried, retained in enumerate(combinations(edges, sum(target) - 2), 1):
        row = tuple(coefficient(retained, demand) for demand in demands)
        add_row(basis, row)
        if len(basis) == 6:
            return tried
    raise AssertionError((edges, ports, len(basis)))


def hosts(order, graph6_path=None):
    if graph6_path:
        rows = graph6_path.read_bytes().splitlines()
        assert len(rows) == len(set(rows)) == {7: 853, 8: 11117}[order]
        for line in rows:
            decoded_order, edges = decode_graph6(line)
            assert order == decoded_order
            assert len(components(range(order), edges)) == 1
            yield edges
        return

    all_edges = tuple(combinations(range(order), 2))
    min_edges = (3 * order - 5 + 1) // 2
    for edge_count in range(min_edges, len(all_edges) + 1):
        yield from combinations(all_edges, edge_count)


def census(order, graph6_path=None):
    cases = Counter()
    retained_sets = max_tried = 0
    for edges in hosts(order, graph6_path):
        d = degrees(order, edges)
        if min(d) < 2:
            continue
        port_sets = combinations(range(order), 5) if graph6_path else (tuple(range(5)),)
        for ports in port_sets:
            full_degree = tuple(value + (v in ports) for v, value in enumerate(d))
            if min(full_degree) < 3 or sum(value % 2 for value in full_degree) != 3:
                continue
            if graph6_path is None and len(components(range(order), edges)) != 1:
                continue
            tried = certify_shore(edges, full_degree, ports)
            cases[min(full_degree[v] for v in ports)] += 1
            retained_sets += tried
            max_tried = max(max_tried, tried)
    print(f"order {order}: {sum(cases.values())} eligible marked shores; "
          f"minimum port degree counts {dict(sorted(cases.items()))}; "
          f"{retained_sets} tested retained sets; maximum {max_tried} per shore.", flush=True)


def main():
    directory = Path(__file__).resolve().parent.parent
    census(5)
    census(6)
    census(7, directory / "data" / "stage3-graph7c.g6")


if __name__ == "__main__":
    main()
