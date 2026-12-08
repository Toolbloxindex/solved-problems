#!/usr/bin/env python3
"""Emit an exact binary LP for s=2 feasible tuples whose lcm divides M."""

import argparse
from itertools import combinations


def factor(number):
    divisor = 2
    while divisor * divisor <= number:
        exponent = 0
        while number % divisor == 0:
            exponent += 1
            number //= divisor
        if exponent:
            yield divisor, exponent
        divisor += 1
    if number > 1:
        yield number, 1


def write_model(n, d, bound):
    levels = [(p, t) for p, e in factor(bound) for t in range(1, e + 1)]
    xs = {(p, t, i): f"x_{p}_{t}_{i}" for p, t in levels for i in range(n)}
    variables = list(xs.values())
    print("Minimize\n obj: dummy\nSubject To\n fixed: dummy = 0")
    for p, t in levels:
        if t > 1:
            for i in range(n):
                print(f" {xs[p, t, i]} - {xs[p, t-1, i]} <= 0")
    for i in range(n):
        for helpers in combinations((h for h in range(n) if h != i), d):
            witnesses = []
            helper_name = "_".join(map(str, helpers))
            for p, t in levels:
                z = f"z_{p}_{t}_{i}_{helper_name}"
                witnesses.append(z)
                print(f" {z} - {xs[p, t, i]} <= 0")
                for h in helpers:
                    print(f" {z} + {xs[p, t, h]} <= 1")
            print(" " + (" + ".join(witnesses) or "dummy") + " >= 1")
            variables.extend(witnesses)
    print("Binary\n dummy")
    print(*variables, sep="\n ")
    print("End")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("d", type=int)
    parser.add_argument("M", type=int)
    args = parser.parse_args()
    if not 1 <= args.d < args.n or args.M < 1:
        parser.error("require 1 <= d < n and M >= 1")
    write_model(args.n, args.d, args.M)


if __name__ == "__main__":
    main()
