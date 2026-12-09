#!/usr/bin/env python3
"""Build the McLaughlin graph and check a binary spectral witness."""
from itertools import combinations
from time import process_time


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def witt_blocks():
    generator = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
    words = [0]
    for shift in range(12):
        words += [word ^ (generator << shift) for word in words]
    blocks = [word for word in words if word.bit_count() == 7]
    quadruples = [quad for block in blocks for quad in combinations(set_bits(block), 4)]
    assert len(set(quadruples)) == len(quadruples) == 8855
    return blocks


def mclaughlin_graph():
    # Switch the point/block graph at the neighbors of point 0, then delete 0.
    blocks = witt_blocks()
    vertices = [("point", 1 << i) for i in range(1, 23)]
    vertices += [("block", word) for word in sorted(blocks)]
    rows = [0] * len(vertices)
    for i, (kind, bits) in enumerate(vertices):
        switched_i = kind == "block" and bool(bits & 1)
        for j in range(i):
            other_kind, other_bits = vertices[j]
            switched_j = other_kind == "block" and bool(other_bits & 1)
            intersection = (bits & other_bits).bit_count()
            if kind == other_kind:
                edge = kind == "block" and intersection == 1
            else:
                edge = intersection == 1
            if edge ^ switched_i ^ switched_j:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
    return rows


def find_clique(rows, need, candidates):
    if need == 0:
        return ()
    while candidates.bit_count() >= need:
        bit = candidates & -candidates
        candidates ^= bit
        vertex = bit.bit_length() - 1
        suffix = find_clique(rows, need - 1, candidates & rows[vertex])
        if suffix is not None:
            return (vertex, *suffix)
    return None


def main():
    start = process_time()
    rows = mclaughlin_graph()
    n = len(rows)
    assert n == 275 and all(row.bit_count() == 112 for row in rows)
    for i, j in combinations(range(n), 2):
        adjacent = rows[i] >> j & 1
        assert (rows[i] & rows[j]).bit_count() == (30 if adjacent else 56)
    clique = find_clique(rows, 5, (1 << n) - 1)
    assert clique is not None
    mask = sum(1 << vertex for vertex in clique)
    for i, row in enumerate(rows):
        assert (row & mask).bit_count() == 2 + 2 * (i in clique)
    # Column of 10I + 2J - 5A at vertex 0. Check it is in the -28 eigenspace.
    direction = [10 * (i == 0) + 2 - 5 * (rows[0] >> i & 1) for i in range(n)]
    assert sum(direction) == 0 and direction[0] == 12
    for value, row in zip(direction, rows):
        assert sum(direction[j] for j in set_bits(row)) == -28 * value
    print("SRG(275,112,30,56) verified from the 23-point Witt design")
    print(f"5-clique={clique}, neighbor counts inside=4 outside=2")
    print("direction=column_0(10I+2J-5A), normalized simplex volume=(1+150m)^22")
    print(f"cpu_s={process_time() - start:.6f}")


if __name__ == "__main__":
    main()
