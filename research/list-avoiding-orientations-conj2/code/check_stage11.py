"""Exact replay of five-port joining identities and witness certificates.

The graph-polynomial and Eulerian counting routines come from companion
work dated 7 December 2026.
SPDX-License-Identifier: Apache-2.0
"""

from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_stage3 import degrees
from check_stage4 import expansion_check
from check_stage6 import prescribed_orientation
from check_stage7 import certify_connectivity
from check_stage9 import clique, coefficient
from check_stage10 import hall_bounds
from verify import scores, signed_eulerian


PORTS = tuple(range(5))
PAIRS = tuple(combinations(PORTS, 2))
PAIR_INDEX = {pair: index for index, pair in enumerate(PAIRS)}
FOUR_SETS = tuple(combinations(PORTS, 4))
FOUR_TERMS = tuple(
    tuple((PAIR_INDEX[pair], PAIR_INDEX[tuple(v for v in group if v not in pair)])
          for pair in combinations(group, 2))
    for group in FOUR_SETS
)


def join_values(left, right):
    return tuple(sum(left[i] * right[j] for i, j in terms) for terms in FOUR_TERMS)


def add_rank_row(basis, row):
    work = list(map(Fraction, row))
    for column in range(len(work)):
        value = work[column]
        if not value:
            continue
        if column not in basis:
            basis[column] = [entry / value for entry in work]
            return True
        work = [entry - value * pivot for entry, pivot in zip(work, basis[column])]
    return False


def rank(rows):
    basis = {}
    for row in rows:
        add_rank_row(basis, row)
    return len(basis)


def joining_matrix(left):
    return tuple(tuple(left[next(i for i, j in terms if j == column)]
                       if any(j == column for _, j in terms) else 0
                       for column in range(len(PAIRS)))
                 for terms in FOUR_TERMS)


def check_algebra():
    assert rank([[1, 1, 0]] * 2) == 1
    assert rank([[1, 1, 1, 1, 1, 1]] * 6) == 1
    assert rank([[1, 1, 0], [1, 0, 0]]) == 2
    print("Exact rank regressions pass for repeated rows and a pivot created by reduction.")
    for row in product((-1, 1), repeat=len(PAIRS)):
        assert any(join_values(row, row))
        assert rank(joining_matrix(row)) == 5
    cycle = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}
    ones = (1,) * len(PAIRS)
    pattern = tuple(1 if pair in cycle else -1 for pair in PAIRS)
    assert join_values(ones, pattern) == (0,) * len(FOUR_SETS)
    print("All 1024 sign arrays pass the square and rank checks. The two-array cancellation control passes.")


def shore_data(edges, order):
    global_degree = tuple(value + (v in PORTS) for v, value in enumerate(degrees(order, edges)))
    assert min(global_degree) >= 3
    assert sum(value % 2 for value in global_degree) == 3
    target = tuple((value - 1) // 2 for value in global_degree)
    demands = tuple(tuple(value - (v in pair) for v, value in enumerate(target))
                    for pair in PAIRS)
    assert all(ordinary == 0 and spare <= 2
               for ordinary, spare in (hall_bounds(edges, q) for q in demands))
    return target, demands


def find_rows(edges, demands, seed, required_rank):
    generator = Random(seed)
    retained_size = sum(demands[0])
    rows = []
    for _ in range(600):
        retained = tuple(sorted(generator.sample(edges, retained_size)))
        row = tuple(coefficient(retained, q) for q in demands)
        if rank([value for _, value in rows] + [row]) == len(rows):
            continue
        if retained_size <= 16:
            assert row == tuple(expansion_check(retained, q) for q in demands)
        rows.append((retained, row))
        full_support = all(any(value[i] for _, value in rows) for i in range(len(PAIRS)))
        if full_support and len(rows) >= required_rank:
            return rows
    raise AssertionError((seed, len(rows), required_rank))


def certify_join(name, left, right, order_a, order_b, perm, seed, symmetric=False):
    target_a, demands_a = shore_data(left, order_a)
    target_b, demands_b = shore_data(right, order_b)
    right_global = tuple((order_a + u, order_a + v) for u, v in right)
    cut = tuple((i, order_a + perm[i]) for i in PORTS)
    host = left + right_global + cut
    certify_connectivity(host, order_a + order_b, 4)
    target = target_a + target_b
    assert target == tuple((value - 1) // 2 for value in degrees(len(target), host))

    rows_a = find_rows(left, demands_a, seed, required_rank=1 if symmetric else 6)
    if symmetric:
        assert perm == PORTS and left == right and target_a == target_b
        rows_b = rows_a
    else:
        indices = tuple(PAIR_INDEX[tuple(sorted(perm[v] for v in pair))] for pair in PAIRS)
        rows_b = [(edges, tuple(row[i] for i in indices))
                  for edges, row in find_rows(right, demands_b, seed + 1, 1)]
    print(f"{name}: ports={perm}, exact scores={target}, row ranks at least {(len(rows_a), len(rows_b))}")
    for label, rows in (("A", rows_a), ("B", rows_b)):
        for edges, row in rows:
            print(f"  {label} row {row} from {edges}")

    for (sub_a, row_a), (sub_b, row_b) in product(rows_a, rows_b):
        internal = sub_a + tuple((order_a + u, order_a + v) for u, v in sub_b)
        for group, value in zip(FOUR_SETS, join_values(row_a, row_b)):
            if not value:
                continue
            retained = internal + tuple(cut[i] for i in group)
            assert set(retained) <= set(host)
            assert coefficient(retained, target) == value
            arcs = prescribed_orientation(retained, target)
            assert scores(len(target), arcs) == target
            signed = signed_eulerian(len(target), arcs)
            assert signed * (-1) ** sum(u > v for u, v in arcs) == value
            print(f"  four ports={group}, coefficient={value}, signed Eulerian count={signed}")
            print(f"  arcs={arcs}")
            return
    raise AssertionError("all replay joins vanished")


def main():
    check_algebra()
    # Port 4 is on the deleted triangle; its full degree is five in the smaller shore.
    removed = ((0, 1), (4, 5), (4, 6), (5, 6))
    left = clique(7, removed)
    right = clique(9, removed)
    certify_join("Symmetric shores", left, left, 7, 7, PORTS, 1101, symmetric=True)
    certify_join("Unequal shores with a permuted matching", left, right, 7, 9,
                 (3, 0, 4, 2, 1), 1102)


if __name__ == "__main__":
    main()
