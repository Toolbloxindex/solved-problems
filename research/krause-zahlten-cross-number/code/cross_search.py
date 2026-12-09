#!/usr/bin/env python3
"""Maximize the little cross number in a product of cyclic groups."""
import argparse
from fractions import Fraction
from itertools import product
import json
from math import gcd, lcm, prod
import resource
import time


def prime_powers(n):
    p = 2
    while p * p <= n:
        power = 1
        while n % p == 0:
            power *= p
            n //= p
        if power > 1:
            yield power
        p += 1
    if n > 1:
        yield n


def search(moduli, node_limit=None, length_bound=None):
    if any(n < 2 for n in moduli):
        raise ValueError("cyclic moduli must be at least two")
    size = prod(moduli)
    exponent = lcm(*moduli)
    elements = list(product(*(range(n) for n in moduli)))
    index = {x: i for i, x in enumerate(elements)}
    orders = [lcm(*(n // gcd(n, x) for n, x in zip(moduli, g)))
              for g in elements]
    weights = [exponent // order for order in orders]
    negatives = [1 << index[tuple(-x % n for x, n in zip(g, moduli))]
                 for g in elements]
    candidates = sorted(range(1, size), key=lambda g: (-weights[g], g))

    # Integer bit i represents the i-th lexicographic group element.
    strides = [prod(moduli[j + 1:]) for j in range(len(moduli))]
    translations = []
    for j, (n, stride) in enumerate(zip(moduli, strides)):
        shifts = [None]
        for x in range(1, n):
            no_wrap = sum(1 << i for i, g in enumerate(elements) if g[j] < n - x)
            shifts.append((no_wrap, x * stride, (n - x) * stride))
        translations.append(shifts)
    moves = [tuple(translations[j][x] for j, x in enumerate(g) if x)
             for g in elements]

    def append(sums, g):
        shifted = sums
        for no_wrap, forward, backward in moves[g]:
            shifted = ((shifted & no_wrap) << forward) | ((shifted & ~no_wrap) >> backward)
        return sums | shifted

    witness = []
    for i, n in enumerate(moduli):
        for power in prime_powers(n):
            g = [0] * len(moduli)
            g[i] = n // power
            witness.extend([index[tuple(g)]] * (power - 1))
    sums = 1
    for g in witness:
        if sums & negatives[g]:
            raise RuntimeError("initial witness has a zero-sum")
        sums = append(sums, g)
    if length_bound is not None and len(witness) > length_bound:
        raise ValueError("length bound excludes the initial witness")

    best = sum(weights[g] for g in witness)
    nodes = pruned = 0
    complete = True
    path = []

    def visit(sums, start, score, copies):
        nonlocal best, witness, nodes, pruned, complete
        if node_limit is not None and nodes >= node_limit:
            complete = False
            return
        nodes += 1
        if score > best:
            best, witness = score, path.copy()

        # Each successful append adds at least one new subset sum.
        slots = size - sums.bit_count()
        if length_bound is not None:
            slots = min(slots, length_bound - len(path))
        if not slots or start == len(candidates):
            return

        # Relax simultaneous availability. Individually impossible terms
        # stay impossible under further appends. Each g has order(g)-1 copies.
        remaining = slots
        upper = score
        for j in range(start, len(candidates)):
            g = candidates[j]
            if sums & negatives[g]:
                continue
            available = orders[g] - 1 - (copies if j == start else 0)
            take = min(available, remaining)
            upper += take * weights[g]
            remaining -= take
            if not remaining:
                break
        if upper <= best:
            pruned += 1
            return

        for j in range(start, len(candidates)):
            if not complete:
                break
            g = candidates[j]
            if score + slots * weights[g] <= best:
                break
            if sums & negatives[g]:
                continue
            path.append(g)
            visit(append(sums, g), j, score + weights[g], copies + 1 if j == start else 1)
            path.pop()

    start_cpu = time.process_time()
    start_wall = time.monotonic()
    visit(1, 0, 0, 0)
    return {
        "moduli": moduli, "size": size, "exponent": exponent,
        "length_bound": length_bound, "node_limit": node_limit,
        "complete": complete, "lower_bound": str(Fraction(best, exponent)),
        "scaled_weight": best, "nodes": nodes, "bound_prunes": pruned,
        "witness": [elements[g] for g in witness],
        "cpu_seconds": round(time.process_time() - start_cpu, 6),
        "wall_seconds": round(time.monotonic() - start_wall, 6),
        "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moduli", nargs="+", type=int)
    parser.add_argument("--nodes", type=int)
    parser.add_argument("--length-bound", type=int,
                        help="external proven bound on the length of zero-sum-free sequences")
    args = parser.parse_args()
    print(json.dumps(search(args.moduli, args.nodes, args.length_bound), sort_keys=True))


if __name__ == "__main__":
    main()
