#!/usr/bin/env python3
"""Compare the small multiplicity matrices with three perfect matchings."""
from itertools import permutations
from pathlib import Path
import runpy


def matching_matrices(a):
    for p in permutations(range(a)):
        for q in permutations(range(a)):
            rows = []
            for neighbors in zip(range(a), p, q):
                row = tuple(neighbors.count(i) for i in range(a))
                if max(row) == 3:
                    break
                rows.append(row)
            if len(rows) == a:
                yield tuple(rows)


def column_orbit(matrix):
    return min(tuple(sorted(tuple(row[i] for i in order) for row in matrix))
               for order in permutations(range(len(matrix))))


def main():
    matrices = runpy.run_path(str(Path(__file__).with_name("cores.py")))["matrices"]
    for a in range(2, 5):
        expected = {column_orbit(matrix) for matrix in matching_matrices(a)}
        actual = {column_orbit(matrix) for matrix in matrices(a)}
        assert expected == actual
        print(f"a={a}, {len(actual)} multiplicity-matrix orbits in both generators")


if __name__ == "__main__":
    main()
