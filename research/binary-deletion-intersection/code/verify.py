#!/usr/bin/env python3
"""Replay the separation-three deletion-ball witnesses with exact integers."""

import argparse
from collections import defaultdict
from itertools import combinations, product
from math import comb
from pathlib import Path


def alternating(length):
    return ("01" * ((length + 1) // 2))[:length]


def witness(n):
    suffix = "0110" if n % 2 else "1001"
    return alternating(n - 4) + suffix, "10011" + alternating(n - 5)


def deletion_ball(n, t):
    if not 0 <= t <= n:
        return 0
    return sum(comb(n - t, j) for j in range(min(t, n - t) + 1))


def published_formula(n, t):
    return sum(
        weight * deletion_ball(n - shift_n, t - shift_t)
        for weight, shift_n, shift_t in
        ((6, 6, 3), (4, 8, 3), (6, 9, 3), (4, 11, 3), (2, 13, 5), (1, 13, 6))
    )


def next_positions(word):
    table = [None] * (len(word) + 1)
    table[-1] = (len(word) + 1, len(word) + 1)
    for i in range(len(word) - 1, -1, -1):
        row = list(table[i + 1])
        row[int(word[i])] = i + 1
        table[i] = tuple(row)
    return table


def greedy_profile(x, y, cap):
    """Count distinct reads at all radii up to cap by paired next positions."""
    n = len(x)
    assert n == len(y) and 0 <= cap <= n
    nx, ny = next_positions(x), next_positions(y)
    states = {(0, 0): 1}
    profile = [0] * (cap + 1)
    for length in range(1, n + 1):
        following = defaultdict(int)
        for (i, j), multiplicity in states.items():
            for bit in (0, 1):
                a, b = nx[i][bit], ny[j][bit]
                if max(a, b) <= min(n, length + cap):
                    following[a, b] += multiplicity
        states = following
        if n - length <= cap:
            profile[n - length] = sum(states.values())
    if cap == n:
        profile[n] = 1
    return profile


def retained_sets(word, k):
    return {"".join(word[i] for i in positions)
            for positions in combinations(range(len(word)), k)}


def is_subsequence(read, word):
    cursor = iter(word)
    return all(bit in cursor for bit in read)


def enumerate_reads(x, y, k):
    return {"".join(bits) for bits in product("01", repeat=k)
            if is_subsequence(bits, x) and is_subsequence(bits, y)}


def lcs_length(x, y):
    row = [0] * (len(y) + 1)
    for a in x:
        diagonal = 0
        for j, b in enumerate(y, 1):
            previous = row[j]
            row[j] = diagonal + 1 if a == b else max(row[j - 1], previous)
            diagonal = previous
    return row[-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reads", type=Path, help="write the sorted length-eight reads")
    args = parser.parse_args()
    x, y = witness(13)
    for k in (8, 10, 11):
        reads = retained_sets(x, k) & retained_sets(y, k)
        assert reads == enumerate_reads(x, y, k)
        assert len(reads) == {8: 155, 10: 20, 11: 0}[k]
        print(f"n=13 k={k} common={len(reads)}")
        if k == 8 and args.reads:
            args.reads.write_text("".join(f"{z}\n" for z in sorted(reads)))
    assert lcs_length(x, y) == 10
    print(f"n=13 x={x} y={y} lcs=10")
    shifts = ((6, 6, 3), (4, 8, 3), (6, 9, 3), (4, 11, 3), (2, 13, 5), (1, 13, 6))
    terms = [weight * len(retained_sets(alternating(13 - a), 8 - a + r))
             if r <= 5 else 0 for weight, a, r in shifts]
    assert terms == [96, 28, 24, 4, 2, 0]
    assert sum(terms) == published_formula(13, 5) == 154
    print(f"n=13 t=5 published terms={terms} sum={sum(terms)}")
    x, y = witness(14)
    reads = retained_sets(x, 8) & retained_sets(y, 8)
    assert reads == enumerate_reads(x, y, 8)
    assert lcs_length(x, y) == 11 and len(reads) == 221
    assert published_formula(14, 6) == 219
    print(f"n=14 x={x} y={y} lcs=11 common={len(reads)} published=219")
    print("n	I3	I4	I5	M(n,5)	difference")
    for n in range(13, 81):
        x, y = witness(n)
        assert lcs_length(x, y) == n - 3
        profile = greedy_profile(x, y, 5)
        assert profile == [0, 0, 0, 20, 20*n - 166, published_formula(n, 5) + 2 - (n == 13)]
        print(n, *profile[3:], published_formula(n, 5),
              profile[5] - published_formula(n, 5), sep="\t")


if __name__ == "__main__":
    main()
