"""Reproduce the scout counts and measure deterministic tile reconfiguration."""

import json
import random
from collections import Counter
from time import process_time

from cube import bits, edges, move1, replay, sampled_assignment, signatures
from cube import top_counts, top_options, water_fill
from puzzle import Puzzle


def water(n):
    start = process_time()
    seen = list(signatures(n))
    m = n - 1
    for a in seen:
        d, r, h = water_fill(a)
        assert tuple(sorted(d)) == d and sum(d) == (1 << m) - 1
        assert all(sum(d[:k]) >= 1 << k for k in range(1, m))
        assert h >= n - 1 and all(0 <= q < h for q in r)
        for mask in range(1, (1 << m) - 1):
            indices = [b.bit_length() - 1 for b in bits(mask)]
            q = sum(r[i] for i in indices)
            assert h + q >= 1 << mask.bit_count()
            if m >= 4 and q > 0:
                assert sum(d[i] for i in indices) >= (1 << mask.bit_count()) + 1
        if n >= 6:
            assert h >= max(r) + 5
    return {"dimension": n, "signatures": len(seen), "cpu_seconds": process_time() - start}


def gadget():
    rng = random.Random(331584)
    counts = Counter()
    start = process_time()
    for n in range(3, 7):
        full = (1 << n) - 1
        for _ in range(200):
            i, j, k = rng.sample(list(bits(full)), 3)
            a = rng.getrandbits(n) & (full ^ i ^ j ^ k)
            section = [rng.choice(list(bits(v))) for v in range(1, full + 1)]
            for v, c in ((a | j, j), (a | i | j, i),
                         (a | j | k, j), (a | i | j | k, k)):
                section[v - 1] = c
            initial = edges(section)
            actual = replay(initial, move1(a, i, j, k), n)
            section[(a | j | k) - 1] = k
            section[(a | i | j | k) - 1] = j
            assert actual == edges(section)
            counts[n] += 1
    return {"counts": counts, "cpu_seconds": process_time() - start}


def balanced(n):
    low, extra = divmod((1 << n) - 1, n)
    return (low,) * (n - extra) + (low + 1,) * extra


def test_puzzle(n, signature_runs, rng):
    options = top_options(n)
    start_assignment = process_time()
    cases = []
    for a, iterations in signature_runs:
        _, r, h = water_fill(a)
        counts = top_counts(r, h)
        target = sampled_assignment(options, counts, random.Random(17))
        for _ in range(iterations):
            source = sampled_assignment(options, counts, rng)
            cases.append((source, target))
    sample_seconds = process_time() - start_assignment
    start = process_time()
    lengths = []
    for source, target in cases:
        puzzle = Puzzle(source)
        paths = puzzle.canonicalize(target)
        # Replay against original configuration and primitive move definition.
        replayed = Puzzle(source)
        for u, v in paths:
            replayed.step(u, v)
        assert tuple(replayed.labels[1:]) == target
        lengths.append(len(paths))
    return {
        "dimension": n, "cases": len(cases), "upper_face_cells": len(options),
        "replay_included_cpu_seconds": process_time() - start,
        "sampling_cpu_seconds": sample_seconds,
        "median_slides": sorted(lengths)[len(lengths) // 2],
        "max_slides": max(lengths),
    }


if __name__ == "__main__":
    rng = random.Random(6070901)
    stress = []
    for n, a in (
        (4, [(s, 10) for s in signatures(4)]),
        (5, [(s, 10) for s in signatures(5)]),
        (6, [(s, 3) for s in rng.sample(list(signatures(6)), 200)]),
    ):
        stress.append(test_puzzle(n, a, rng))
    timings = [test_puzzle(n, [(balanced(n), 20)], rng) for n in range(5, 10)]
    print(json.dumps({"water": [water(n) for n in range(4, 7)],
                      "four_slide": gadget(), "canonicalizer": stress,
                      "benchmark": timings}, indent=2))
