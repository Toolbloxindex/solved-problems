#!/usr/bin/env python3
"""Check the two-block Jacobian formula using integer graph connectivity."""

import argparse


def embedding_dimension(a, b):
    # Derive the equations from the permutation matrix, without the
    # subdiagonal chain formula used in the proof.
    n = a + b
    w = list(range(a, 0, -1)) + list(range(n, a, -1))
    inverse = {value: i for i, value in enumerate(w)}
    variables = {(i, j) for i in range(n) for j in range(i)}
    zero = (-1, -1)
    parent = {variable: variable for variable in variables | {zero}}

    def root(variable):
        while parent[variable] != variable:
            parent[variable] = parent[parent[variable]]
            variable = parent[variable]
        return variable

    for j in range(n - 2):
        for i in range(j + 2, n):
            left = (inverse.get(w[i] + 1, -1), j)
            right = (i, inverse.get(w[j] - 1, -1))
            left = root(left if left in variables else zero)
            right = root(right if right in variables else zero)
            parent[left] = right
    return len({root(v) for v in variables | {zero}}) - 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=64)
    args = parser.parse_args()
    count = 0
    for n in range(3, args.max_n + 1):
        for a in range(1, n):
            b = n - a
            actual = embedding_dimension(a, b)
            expected = n - 2 + min(a, b)
            if actual != expected:
                raise ValueError((n, a, b, actual, expected))
            count += 1
    print(f"Verified the two-block Jacobian formula for {count} compositions, 3 <= n <= {args.max_n}.")


if __name__ == "__main__":
    main()
