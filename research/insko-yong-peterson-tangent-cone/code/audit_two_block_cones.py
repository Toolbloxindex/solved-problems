#!/usr/bin/env python3
"""Check the cone Hilbert series against exact root-subset multiplicities."""

import argparse
from functools import cache
from itertools import combinations
import json
from pathlib import Path
import re


def divide_monic(polynomial, divisor):
    remainder = list(polynomial)
    degree = len(divisor) - 1
    quotient = [0] * max(0, len(remainder) - degree)
    for i in range(len(remainder) - 1, degree - 1, -1):
        coefficient = remainder[i]
        quotient[i - degree] = coefficient
        for j, entry in enumerate(divisor):
            remainder[i - degree + j] -= coefficient * entry
    return quotient, remainder[:degree]


@cache
def cyclotomic(n):
    polynomial = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            polynomial, remainder = divide_monic(polynomial, cyclotomic(d))
            if any(remainder):
                raise ValueError(f"nonexact cyclotomic division for {n}, {d}")
    return polynomial


def multiplicity(n, b):
    divisor = cyclotomic(n)
    order_sum = 0
    for roots in combinations(range(n), b):
        for j in range(1, b + 1):
            elementary = [0] * n
            for indices in combinations(roots, j):
                elementary[sum(indices) % n] += 1
            _, remainder = divide_monic(elementary, divisor)
            if any(remainder):
                order_sum += j
                break
        else:
            raise ValueError(f"nonzero root product vanished for {roots}")
    value, residue = divmod(order_sum, n)
    if residue:
        raise ValueError(f"nonintegral multiplicity for {n}, {b}")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="output of two_block_cones.sing")
    parser.add_argument("--rees", type=Path, help="output of two_block_rees.sing")
    parser.add_argument("--patch", type=Path, nargs="*", default=(), help="patch sweep JSONL logs")
    args = parser.parse_args()
    line_format = re.compile(
        r"CASE (\d+) (\d+) DIM (\d+) PD (\d+) CUTDIM (\d+) H ([0-9, ]+) CUT ([0-9, ]+)"
    )
    numerators = {}
    for line in args.output.read_text().splitlines():
        case = line_format.fullmatch(line)
        if case is None:
            raise ValueError(f"unexpected solver output: {line}")
        n, b, dim, pd, cutdim = map(int, case.groups()[:5])
        h = tuple(map(int, case[6].split(",")))
        cut = tuple(map(int, case[7].split(",")))
        if (n, b) in numerators or (dim, pd, cutdim) != (1, b - 1, 0) or h != cut:
            raise ValueError(f"dimension, depth, cut or duplicate mismatch: {line}")
        numerators[n, b] = h
        if sum(h) != multiplicity(n, b):
            raise ValueError(f"root-subset multiplicity disagrees with {line}")
    expected = {(n, b) for n in range(4, 13) for b in range(2, min(n // 2, 5) + 1)}
    if set(numerators) != expected:
        raise ValueError(f"case coverage mismatch: {set(numerators) ^ expected}")
    print(f"{len(numerators)} exact cone Hilbert series agree with the cuts and root-subset multiplicities.")

    if args.rees:
        seen = set()
        for line in args.rees.read_text().splitlines():
            case = re.fullmatch(r"CASE (\d+) (\d+) DIM (\d+) PD (\d+) H ([0-9, ]+)", line)
            if case is None:
                raise ValueError(f"unexpected deformation output: {line}")
            n, b, dim, pd = map(int, case.groups()[:4])
            h = tuple(map(int, case[5].split(",")))
            if (n, b) in seen or (dim, pd) != (1, b - 1) or h != numerators[n, b]:
                raise ValueError(f"deformation mismatch: {line}")
            seen.add((n, b))
        expected_rees = {(n, b) for n, b in expected if n <= 11 and (n, b) != (11, 5)}
        if seen != expected_rees:
            raise ValueError(f"deformation coverage mismatch: {seen ^ expected_rees}")
        print(f"{len(seen)} saturated-deformation checks agree with the local standard bases.")

    patch_points = set()
    for path in args.patch:
        for row in map(json.loads, path.read_text().splitlines()):
            n, mask = row["n"], row["mask"]
            missing = ((1 << (n - 1)) - 1) ^ mask
            if row["status"] != "finished" or missing.bit_count() != 1:
                raise ValueError(f"invalid patch row: {row}")
            a = missing.bit_length()
            b = min(a, n - a)
            invariants = row["prime"], row["dimension"], row["depth"]
            h = (*row["h"], 0)
            if invariants != (0, n - 1, n - 1) or h != numerators[n, b]:
                raise ValueError(f"patch result mismatch: {row}")
            patch_points.add((n, mask, row["seed"]))
    if args.patch:
        print(f"{len(patch_points)} original flag patch checks agree with the factor curves.")


if __name__ == "__main__":
    main()
