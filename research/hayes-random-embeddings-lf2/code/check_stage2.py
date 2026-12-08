#!/usr/bin/env python3
"""Exact small-case checks of the word and rooted-tree calculations."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd


def append(word, letter):
    if word and word[-1] == -letter:
        return word[:-1]
    return word + (letter,)


def core(word):
    while word and word[0] == -word[-1]:
        word = word[1:-1]
    return word


def relabel(word, images):
    return tuple(images[s - 1] if s > 0 else -images[-s - 1] for s in word)


def neighbors(vertex, root_children, loops, q):
    if vertex:
        yield vertex[:-1], 1
    else:
        if loops:
            yield (), loops
    for child in range(q if vertex else root_children):
        yield vertex + (child,), 1


def closed_walk_counts(start, root_children, loops, q, degree):
    # Any return in at most degree steps stays inside this ball.
    ball = {start}
    frontier = {start}
    for _ in range(degree // 2):
        following = {
            other
            for vertex in frontier
            for other, _ in neighbors(vertex, root_children, loops, q)
        } - ball
        ball.update(following)
        frontier = following
    counts = Counter({start: 1})
    result = [1]
    for _ in range(degree):
        following = Counter()
        for vertex, multiplicity in counts.items():
            for other, weight in neighbors(vertex, root_children, loops, q):
                if other in ball:
                    following[other] += multiplicity * weight
        counts = following
        result.append(counts[start])
    return result


def diagonal_difference(root_children, loops, q, degree, regular):
    total = [0] * (degree + 1)
    for level in range(degree + 1):
        row = closed_walk_counts((0,) * level, root_children, loops, q, degree)
        vertices = root_children * q ** (level - 1) if level else 1
        for k, (value, baseline) in enumerate(zip(row, regular, strict=True)):
            total[k] += vertices * (value - baseline)
    return total


def count_by_rotation(images, letters, degree):
    q = len(letters) - 1
    counts = {}
    for m in range(2, degree + 1):
        for shift in range(1, m):
            g = gcd(m, shift)
            count = 0
            for prefix in product(letters, repeat=g):
                word = [0] * m
                for start, letter in enumerate(prefix):
                    for step in range(m // g):
                        word[(start + step * shift) % m] = letter
                        (letter,) = relabel((letter,), images)
                    if letter != prefix[start]:
                        break
                else:
                    if all(word[j] != -word[j - 1] for j in range(m)):
                        count += 1
            assert count <= len(letters) * q ** (g - 1)
            counts[m, shift] = count
    return counts


def check(images, degree):
    r = len(images)
    d = 2 * r
    q = d - 1
    letters = tuple(s for s in range(-r, r + 1) if s)
    f = sum(s == relabel((s,), images)[0] for s in letters)
    regular = closed_walk_counts((), d, 0, q, degree)
    graph_trace = diagonal_difference(d - f, f, q, degree, regular)
    branch_trace = diagonal_difference(q, 0, q, degree, regular)
    graph_root = closed_walk_counts((), d - f, f, q, degree)
    reconstructed = count_by_rotation(images, letters, degree)

    rotations = Counter()
    word_trace = []
    total_correction = []
    word_counts = Counter({(): 1})
    for k in range(degree + 1):
        assert word_counts[()] == regular[k]
        zero_matches = 0
        all_matches = 0
        for word, count in word_counts.items():
            middle = core(word)
            if not middle:
                continue
            twisted = relabel(middle, images)
            if middle == twisted:
                zero_matches += count
                all_matches += count
            for j in range(1, len(middle)):
                if middle[j:] + middle[:j] == twisted:
                    all_matches += count
                    if len(middle) == len(word) == k:
                        rotations[k, j] += 1
        word_trace.append(zero_matches)
        total_correction.append(all_matches)
        if k < degree:
            following = Counter()
            for word, count in word_counts.items():
                for letter in letters:
                    following[append(word, letter)] += count
            word_counts = following

    assert word_trace == graph_trace
    assert all(rotations[key] == count for key, count in reconstructed.items())
    assert (1 - q) * branch_trace[1] == 0
    assert graph_trace[1] == graph_root[1] == f
    if f > 1:
        ratio = Fraction(1, f - 1)
        edge_candidate = q * ratio + 1 / ratio
        assert f + (d - f) * ratio == edge_candidate
        if q * ratio**2 < 1:
            assert edge_candidate**2 > 4 * q
            assert edge_candidate <= d
    print(f"images={images}, degree={degree}, fixed={f}, passed")
    print(f"  zero-shift moments: {word_trace}")
    print(f"  all-shift moments:  {total_correction}")
    return total_correction


if __name__ == "__main__":
    assert check((2, 1), 7)[2] == 4
    check((2, -1), 6)
    check((1, 2, -3), 6)
    check((1, 2, 4, 5, 3), 5)
