#!/usr/bin/env python3
"""Replay the binary GL_3 control and independently evaluate root witnesses."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial
from pathlib import Path
import json

from tensor import character, conjugate, partitions, z


def gl3_direct():
    """Enumerate all matrices by their binary columns, then count fixed flags."""
    vectors = range(1, 8)
    planes = {frozenset((0, a, b, a ^ b)) for a, b in combinations(vectors, 2)}
    flags = [(line, plane) for plane in planes for line in plane if line]
    total = [[0] * 3 for _ in range(3)]
    order = 0
    for a, b, c in product(vectors, repeat=3):
        if b == a or c in (a, b, a ^ b):
            continue
        images = (0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)
        order += 1
        fixed_lines = sum(images[v] == v for v in vectors)
        fixed_planes = {p for p in planes if frozenset(images[v] for v in p) == p}
        fixed_flags = sum(images[line] == line and plane in fixed_planes for line, plane in flags)
        values = (1, fixed_lines - 1, fixed_flags - fixed_lines - len(fixed_planes) + 1)
        for i, u in enumerate(values):
            for j, v in enumerate(values):
                total[i][j] += u*u*v
    assert order == 168
    result = []
    for row in total:
        assert all(value % order == 0 for value in row)
        result.append([value // order for value in row])
    assert result == [[1, 0, 0], [1, 2, 2], [1, 2, 3]]
    return result


@cache
def pair_cycle_expansion(pairs, singletons):
    """Expand prod(p_k[e_2]) prod(p_l) with the denominator 2^len(pairs)."""
    terms = Counter()
    for fused in product((False, True), repeat=len(pairs)):
        cycle = list(singletons)
        sign = 1
        for k, one_cycle in zip(pairs, fused, strict=True):
            if one_cycle:
                cycle.append(2*k)
                sign = -sign
            else:
                cycle.extend((k, k))
        terms[tuple(sorted(cycle, reverse=True))] += sign
    return tuple((cycle, coefficient) for cycle, coefficient in terms.items() if coefficient)


@cache
def trace(shape, pairs, singletons):
    numerator = sum(mult * character(shape, cycle)
                    for cycle, mult in pair_cycle_expansion(pairs, singletons))
    result, remainder = divmod(numerator, 2**len(pairs))
    assert remainder == 0
    return result


@cache
def class_weights(r, s):
    order = factorial(r)*factorial(s)
    return order, [(a, b, order // (z(a)*z(b))) for a in partitions(r) for b in partitions(s)]


def witnesses(record):
    n = record["n"]
    labels = [tuple(shape) for shape in record["labels"]]
    allowed = [mu[0] <= (n + 1)//2 for mu in labels]
    polynomials = record["polynomial"]
    assert all(allowed[i] == all(map(bool, row)) for i, row in enumerate(polynomials))
    assert all(allowed[i] == bool(row[-1]) for i, row in enumerate(polynomials))

    checked = 0
    types_used = set()
    for j, tau in enumerate(labels):
        s = sum(height % 2 for height in conjugate(tau))
        r = (n - s)//2
        order, classes = class_weights(r, s)
        tau_traces = [trace(tau, a, b) for a, b, _ in classes]
        assert sum(t * w for t, (_, _, w) in zip(tau_traces, classes, strict=True)) >= order
        types_used.add((r, s))
        for i, mu in enumerate(labels):
            if not allowed[i]:
                continue
            assert trace(mu, (1,)*r, (1,)*s) > 0
            numerator = sum(trace(mu, a, b)**2 * t * w
                            for t, (a, b, w) in zip(tau_traces, classes, strict=True))
            invariant, remainder = divmod(numerator, order)
            assert remainder == 0 and 1 <= invariant <= polynomials[i][j][0]
            checked += 1
    print(json.dumps({"n": n, "labels": len(labels), "universal_labels": sum(allowed),
                      "witnesses": checked, "excluded_labels_steinberg_zero": len(labels)-sum(allowed),
                      "distinct_splits": len(types_used)}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    args = parser.parse_args()
    direct = gl3_direct()
    print(json.dumps({"gl3_direct_q2": direct}))
    with args.table.open() as stream:
        assert json.loads(next(stream)) == {"example_2_13_kronecker": 0}
        for line in stream:
            record = json.loads(line)
            if record["n"] == 3:
                assert record["q2"] == direct
            if record["n"] == 4:
                assert record["polynomial"][2][1] == [1]
            witnesses(record)


if __name__ == "__main__":
    main()
