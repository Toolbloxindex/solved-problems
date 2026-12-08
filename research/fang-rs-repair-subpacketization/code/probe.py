#!/usr/bin/env python3
"""Replay the s=2 optimization, controls, and six-point incidence bounds."""

import argparse
from functools import cache
from itertools import combinations
import json
from math import gcd, isqrt, lcm, prod
import platform
from time import perf_counter, process_time


@cache
def primes(count):
    result = []
    candidate = 2
    while len(result) < count:
        if all(candidate % p for p in result if p <= isqrt(candidate)):
            result.append(candidate)
        candidate += 1
    return tuple(result)


def primorial(count):
    return prod(primes(count))


def check_degrees(degrees, d, s=2):
    minimum = None
    count = 0
    for target, degree in enumerate(degrees):
        others = degrees[:target] + degrees[target + 1:]
        for helpers in combinations(others, d):
            helper_degree = lcm(*helpers)
            ratio = degree // gcd(degree, helper_degree)
            minimum = ratio if minimum is None else min(minimum, ratio)
            count += 1
    assert minimum is not None and minimum >= s
    return {"minimum_ratio": minimum, "repair_pairs": count, "lcm": lcm(*degrees)}


def arithmetic_certificate(n, d):
    witness = check_degrees(primes(n), d)
    # Labelled integer relaxation, solved exactly by assigning the cheapest
    # prime bases within each of the private and residual factor groups.
    rows = []
    for deficient in range(n + 1):
        private = n - deficient
        shared = {0: 0, 1: d + 1}.get(deficient, 2 * d)
        rows.append({
            "deficient": deficient,
            "private_primes": private,
            "shared_primes": shared,
            "lower_product": primorial(private) * primorial(shared),
        })
    lower = min(row["lower_product"] for row in rows)
    assert lower == witness["lcm"]
    return {"n": n, "d": d, "s": 2, "delta": lower, "rows": rows, "witness": witness}


def affine_control(d):
    t = 5
    lines = [{t * x + (a * x + b) % t for x in range(t)}
             for a in range(t) for b in range(t)]
    lines.append(set(range(t)))  # One vertical line, x = 0.
    weights = primes(t * t)
    degrees = tuple(prod(weights[point] for point in line) for line in lines)
    assert len(set(map(frozenset, lines))) == 26
    assert set.union(*lines) == set(range(25))
    result = check_degrees(degrees, d)
    assert result["lcm"] == primorial(25) < primorial(26)
    return {"t": t, "n": len(lines), "d": d, "G2_26": primorial(26), **result}


def six_point_patterns():
    """Lower costs under a six-distinct-prime cap and the matching lemma."""
    rows = []
    edges = list(combinations(range(6), 2))
    matchings = [
        matching for size in range(4)
        for matching in combinations(edges, size)
        if len(set(sum(matching, ()))) == 2 * size
    ]
    assert len(matchings) == 76
    for b in range(1, 7):
        needed_edges = {edge for edge in edges if any(v < b for v in edge)}
        assert len(needed_edges) == b * (11 - b) // 2
        assert max(sum(0 in edge for edge in matching) for matching in matchings) == 1
        assert max(len(set(matching) & needed_edges) for matching in matchings) <= 3
        candidates = []
        for private in range(6 - b, 7):
            for shared in range(5, 7):
                if 2 * shared + 1 < len(needed_edges):
                    continue
                # There are exactly six distinct factors in the local degree.
                overlap = private + shared - 6
                if 0 <= overlap <= min(private, shared):
                    candidates.append(primorial(6) * primorial(overlap))
        lower = min(candidates, default=None)
        assert lower is None or lower > primorial(7)
        rows.append({"deficient": b, "incident_edges": len(needed_edges),
                     "lower_product_with_six_primes": lower})
    assert 2 * (3 * 5 * 7 * 11)**2 > primorial(7)  # Li, Lemma 32 proof
    assert primorial(6)**2 > primorial(7)
    return {"matchings": len(matchings), "rows": rows,
            "Li_five_prime_lower_bound": 2 * (3 * 5 * 7 * 11)**2,
            "global_squared_product": primorial(6)**2,
            "target_cross_ratio_degree": primorial(7)}


def abstract_compositum_example():
    """Five perfect matchings satisfy the degree identities abstractly."""
    vertices = frozenset(range(6))
    rotations = [
        [(5, shift), ((shift + 1) % 5, (shift - 1) % 5),
         ((shift + 2) % 5, (shift - 2) % 5)]
        for shift in range(5)
    ]
    colors = {frozenset(edge): p for p, matching in zip(primes(5), rotations)
              for edge in matching}
    assert len(colors) == 15
    degrees = {}
    for size in range(7):
        for points in combinations(vertices, size):
            subset = frozenset(points)
            if size < 4:
                degrees[subset] = 1
            elif size == 4:
                degrees[subset] = primorial(5) // colors[vertices - subset]
            else:
                degrees[subset] = primorial(5)
    composita = 0
    for a in degrees:
        for b in degrees:
            if len(a & b) >= 3:
                assert degrees[a | b] == lcm(degrees[a], degrees[b])
                composita += 1
    repairs = 0
    for helpers in (s for s in degrees if len(s) == 4):
        for target in vertices - helpers:
            assert degrees[helpers | {target}] // degrees[helpers] >= 2
            repairs += 1
    return {"global_degree": degrees[vertices], "composita_checked": composita,
            "repair_pairs": repairs,
            "prime_matchings": {p: sorted(tuple(sorted(e)) for e, v in colors.items() if v == p)
                                for p in primes(5)}}


def measured(function, *args):
    wall, cpu = perf_counter(), process_time()
    result = function(*args)
    return result, {"wall_seconds": perf_counter() - wall, "cpu_seconds": process_time() - cpu}


def replay():
    results = {"arithmetic": [], "affine_plane": []}
    timings = {"arithmetic": [], "affine_plane": []}
    for n, d in ((5, 4), (6, 4), (7, 4), (8, 4), (9, 5), (10, 5)):
        result, timing = measured(arithmetic_certificate, n, d)
        results["arithmetic"].append(result)
        timings["arithmetic"].append(timing)
    for d in (2, 3, 4):
        result, timing = measured(affine_control, d)
        results["affine_plane"].append(result)
        timings["affine_plane"].append(timing)
    for name, function in (("six_point", six_point_patterns),
                           ("abstract_compositum", abstract_compositum_example)):
        results[name], timings[name] = measured(function)
    return results, {"python": platform.python_version(), **timings}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timings", type=argparse.FileType("w"))
    args = parser.parse_args()
    results, timings = replay()
    print(json.dumps(results, indent=2, sort_keys=True))
    if args.timings:
        json.dump(timings, args.timings, indent=2, sort_keys=True)
        args.timings.write("\n")


if __name__ == "__main__":
    main()
