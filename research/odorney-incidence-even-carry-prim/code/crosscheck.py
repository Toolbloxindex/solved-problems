#!/usr/bin/env python3
"""Replay ranks by fusion rules and check selected spans by explicit Frobenius."""
from functools import cache
from itertools import product, zip_longest
import json
from pathlib import Path
import re
from time import perf_counter

from primitive import compositions, expected_carry, partitions, weight_data


def fuse(inputs, level, step):
    counts = {0: 1}
    for b in inputs:
        output = {}
        for a, multiplicity in counts.items():
            for c in range(abs(a - b), min(a + b, 2 * level - a - b) + 1, step):
                output[c] = output.get(c, 0) + multiplicity
        counts = output
    return counts


@cache
def fusion_coefficient(lengths, target, p):
    if target < 1 or target % p == 0 or any(i % p == 0 for i in lengths):
        return 0
    q = 1
    while q * p < max(*lengths, target):
        q *= p
    if q == 1:
        return fuse(tuple(i - 1 for i in lengths), p - 2, 2).get(target - 1, 0)

    def decode(size):
        digit, remainder = divmod(size, q)
        assert remainder
        return digit, q - remainder if digit % 2 else remainder

    digits, residues = zip(*(decode(i) for i in lengths))
    digit, residue = decode(target)
    return (fuse(digits, p - 1, 1).get(digit, 0)
            * fusion_coefficient(tuple(sorted(residues)), residue, p))


def dense_reduce(rows, columns, p):
    pivots = []
    for c in range(columns):
        i = len(pivots)
        first = next((j for j in range(i, len(rows)) if rows[j][c]), None)
        if first is None:
            continue
        rows[i], rows[first] = rows[first], rows[i]
        inverse = pow(rows[i][c], -1, p)
        rows[i] = [x * inverse % p for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[c]:
                rows[j] = [(x - row[c] * y) % p for x, y in zip(row, rows[i])]
        pivots.append(c)
    return pivots


@cache
def kernel(u, t, p):
    inputs = tuple(compositions(t, len(u), u))
    outputs = tuple(compositions(t + 1, len(u), u))

    def adjacent(b, v):
        difference = tuple(y - x for x, y in zip(b, v))
        return int(sorted(difference) == [0] * (len(u) - 1) + [1])

    rows = [[adjacent(v, b) for v in inputs] for b in outputs]
    pivots = dense_reduce(rows, len(inputs), p)
    basis = []
    for free in range(len(inputs)):
        if free in pivots:
            continue
        vector = {inputs[free]: 1}
        for row, col in enumerate(pivots):
            if rows[row][free]:
                vector[inputs[col]] = -rows[row][free] % p
        basis.append(vector)
    return basis


def direct_span(u, t, p):
    """Expand F_K on all possible residue monomial multiples in this bidegree."""
    n = len(u)
    d, e = sum(u) - t, t + 1
    bounds = (p - 1,) * n
    steps = tuple(product(range(n), repeat=p - 1))
    inputs = tuple(compositions(t, n, u))
    vectors = []
    for e0 in range(1, e // p + 1):
        for d0 in range((d + p - 1) // p + 1):
            z_degree = e - p * e0
            w_degree = p * d0 + (p - 1) * (n - 1) - d
            for z in compositions(z_degree, n, bounds):
                for w in compositions(w_degree, n, bounds):
                    shifted = tuple(i - p + 1 - zi + wi for i, zi, wi in zip(u, z, w))
                    if any(i < 0 or i % p for i in shifted):
                        continue
                    u0 = tuple(i // p for i in shifted)
                    for vector in kernel(u0, e0 - 1, p):
                        result = {}
                        for b, x in vector.items():
                            numerator = [p * i + zi for i, zi in zip(b, z)]
                            for indices in steps:
                                expanded = numerator.copy()
                                for i in indices:
                                    expanded[i] += 1
                                if all(i <= cap for i, cap in zip(expanded, u)):
                                    key = tuple(expanded)
                                    result[key] = (result.get(key, 0) + x) % p
                        vectors.append([result.get(b, 0) for b in inputs])
    return len(kernel(u, t, p)), len(dense_reduce(vectors, len(inputs), p))


def main():
    start = perf_counter()
    cert = json.loads(Path("data/counterexample.json").read_text())
    p, e, u = cert["p"], cert["e"], tuple(cert["weight"])
    basis = tuple(map(tuple, cert["ordered_basis"]))
    cycle, image, dual = (cert[key] for key in ("cycle", "frobenius_span_generator", "separating_functional"))
    assert p == 3 and cert["n"] == len(u) == 3 and u == (1, 1, 1)
    assert e == 3 and cert["d"] == sum(u) - (e - 1) == 1
    assert set(basis) == set(compositions(e - 1, len(u), u))
    # Every squarefree term in degree two maps to the top monomial.
    # From degree zero, T^2 contributes exactly two copies of each pair.
    assert sum(cycle) % p == 0 and image == [2] * len(basis) and sum(image) % p == 0
    assert sum(x * y for x, y in zip(dual, image)) % p == 0
    assert sum(x * y for x, y in zip(dual, cycle)) % p != 0
    assert direct_span(u, e - 1, p) == (2, 1)
    print("Verified the Conjecture 4.1 cycle and separating functional.")

    direct_controls = [(3, m - 1, u) for m in range(1, 5)
                       for u in partitions(2 * m - 2, 3)]
    direct_controls.extend((3, 6, u) for u in partitions(12, 4))
    direct_controls.extend([(3, 1, (1, 0, 0)), (3, 2, (1, 1, 1)),
                            (5, 4, (2, 2, 1)), (2, 4, (2, 2, 2, 2, 0))])
    for p, t, u in direct_controls:
        kernel_dim, image_dim = direct_span(u, t, p)
        size, r1, rp1, rp, prim = list(weight_data(u, p))[t]
        assert (kernel_dim, image_dim, kernel_dim - image_dim) == (size - r1, rp1 - rp, prim), (p, t, u)
    print(f"Explicit Frobenius expansion agreed on {len(direct_controls)} weight spaces.")
    for p, t, u in [(3, 1, (1, 0, 0)), (3, 2, (1, 1, 1)), (3, 6, (3, 3, 3, 3))]:
        print(f"p={p} t={t} u={u}: (kernel, image)={direct_span(u, t, p)}")

    compared = 0
    prefix_rows = 0
    for filename in sorted(Path("data").glob("ranks-*-B24.jsonl")):
        n, p, bound = map(int, re.fullmatch(r"ranks-n(\d+)-p(\d+)-B(\d+)\.jsonl", filename.name).groups())
        with filename.open() as stream:
            for degree in range(bound):
                for u in partitions(degree, n):
                    stored_u, rows = json.loads(next(stream))
                    assert tuple(stored_u) == u and len(rows) == degree + 1
                    length_inputs = tuple(i + 1 for i in u)
                    for t, row in enumerate(rows):
                        c = 2 * t - degree + 1
                        expected = fusion_coefficient(length_inputs, c, p) if 1 <= c < p else 0
                        assert row[-1] == expected, (filename, u, t, row, expected)
                        compared += 1
            assert next(stream, None) is None
        for smaller in (12, 16):
            prefix = filename.with_name(filename.name.replace("B24", f"B{smaller}"))
            with filename.open() as full, prefix.open() as partial:
                expected_lines = (line for line in full if sum(json.loads(line)[0]) < smaller)
                for actual_line, expected_line in zip_longest(partial, expected_lines):
                    assert actual_line == expected_line, prefix
                    prefix_rows += 1
    print(f"Fusion coefficients agreed on all {compared} weight spaces in the B24 sweep.")
    print(f"Verified {prefix_rows} weight records in the B12 and B16 prefixes.")

    extended = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        for degree in range(0, 81, 2):
            for u in partitions(degree, 3):
                actual = fusion_coefficient(tuple(i + 1 for i in u), 1, p)
                assert actual == expected_carry(u, p), (p, u, actual)
                extended += 1
        fusion_coefficient.cache_clear()
    print(f"Even-carry formula agreed with fusion at {extended} additional prime-weight pairs (including overlaps).")
    print(f"Elapsed seconds {perf_counter() - start:.4f}.")


if __name__ == "__main__":
    main()
