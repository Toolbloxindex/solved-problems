"""Exact support scan for a cyclic permutation wreath product H wr C_3."""

import argparse
import ast
from collections import Counter
from itertools import combinations, product
from pathlib import Path


def cyclic_triples(size):
    for a, b, c in product(range(size), repeat=3):
        if (a, b, c) <= min((b, c, a), (c, a, b)):
            yield a, b, c


def wreath_supports(base_rows, columns):
    counts = Counter()
    for a, b, c in cyclic_triples(len(base_rows)):
        u, v, w = (base_rows[i][1] for i in (a, b, c))
        diagonal = a == b == c
        mask = 0
        for i, (x, y, z) in enumerate(columns):
            value = u[x] * v[y] * w[z]
            if not diagonal:
                value += u[y] * v[z] * w[x] + u[z] * v[x] * w[y]
            if value:
                mask |= 1 << i
        counts[mask] += 3 if diagonal else 1
    return counts


def first_witness(support_g, support_h, column_count):
    difference = support_g.copy()
    difference.subtract(support_h)
    discrepancy = {mask: n for mask, n in difference.items() if mask and n}
    if not discrepancy:
        return None
    for k in range(1, column_count + 1):
        for indices in combinations(range(column_count), k):
            mask = sum(1 << i for i in indices)
            if sum(n for s, n in discrepancy.items() if s & mask):
                g = sum(n for s, n in support_g.items() if s & mask)
                h = sum(n for s, n in support_h.items() if s & mask)
                return indices, g, h
    raise AssertionError("support discrepancy without a subset witness")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tables", type=Path)
    args = parser.parse_args()
    tables = {}
    for line in args.tables.read_text().splitlines():
        if line.startswith("BASE\t"):
            _, order, rows = line.split("\t")
            tables[int(order)] = ast.literal_eval(rows)
    if sorted(tables) != [24, 216]:
        raise ValueError("expected both base tables")
    columns = list(cyclic_triples(4))
    for order, rows in tables.items():
        assert sum(degree**2 for degree, _ in rows) == order
        assert all(len(values) == 4 for _, values in rows)
        assert all(type(value) is int for _, values in rows for value in values)
    g = wreath_supports(tables[216], columns)
    h = wreath_supports(tables[24], columns)
    for label, histogram in (("global", g), ("local", h)):
        print(label, "irreducibles", histogram.total(), "support histogram", sorted(histogram.items()))
    witness = first_witness(g, h, len(columns))
    printable = None if witness is None else ([columns[i] for i in witness[0]], *witness[1:])
    print("picky class triples", len(columns), "witness", printable)


if __name__ == "__main__":
    main()
