#!/usr/bin/env python3
"""Exact independent arithmetic paths for the literal stage-2 seed blocks.
Does not import or run the search, Lean, or any of the stage-1 checkers.
"""
from fractions import Fraction
from math import gcd
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
SEEDS = (
    (43, 686910449675497095171700293519969190, 100, (3, 3)),
    (45, 22416077890849759739015837091772759830, 109, (4, 3)),
)


def direct(word):
    acc = Fraction(0)
    for d in reversed(word):
        acc = 1 / (d + acc)
    return acc.numerator, acc.denominator


def euclid(a, q):
    quotients = []
    while a:
        d, r = divmod(q, a)
        quotients.append(d)
        q, a = a, r
    return tuple(quotients), q


def check(a, q, word):
    assert 0 < a < q and gcd(a, q) == 1
    assert len(word) >= 2 and all(1 <= d <= 5 for d in word)
    assert 2 <= word[0] <= 4 and 2 <= word[-1] <= 4
    assert direct(word) == (a, q)
    assert euclid(a, q) == (word, 1)


def main():
    blocks = re.findall(r"^```text\n([\d\n]+)\n```$", (ROOT / "RESULT-2.md").read_text(), re.M)
    assert len(blocks) == len(SEEDS)
    lean = (ROOT / "lean/SevenRays.lean").read_text()
    for (c, a, length, ends), block in zip(SEEDS, blocks, strict=True):
        q = 7**c
        word = tuple(int(s) for s in "".join(block.split()))
        literal = re.search(rf"def seed{c} : List Nat :=\s*\[([\d,\s]+)\]", lean)
        assert literal is not None
        assert word == tuple(map(int, re.findall(r"\d+", literal[1])))
        assert len(word) == length and (word[0], word[-1]) == ends and max(word) == 5
        for j in range(7):
            assert q == 7**(c * 2**j)
            check(a, q, word)
            print(f"PASS c={c} j={j} n={c * 2**j} length={len(word)} "
                  f"ends={word[0],word[-1]} max={max(word)}")
            if j < 6:
                x = word[-1]
                w0 = word[:-1]
                sign = (-1)**len(word)
                assert sign == (-1 if (c, j) == (45, 0) else 1)
                word = w0 + (x + 1, x - 1) + w0[::-1]
                a, q = a*q + sign, q*q
    c, a, _, _ = SEEDS[0]
    q = 7**c
    w, _ = euclid(a, q)
    for bad in ((a + 1, q, w), (a, q + 1, w), (a, q, w[:-1] + (5,))):
        try:
            check(*bad)
        except AssertionError:
            continue
        raise AssertionError("mutation was not rejected")
    print("PASS 3 negative controls (numerator, denominator, S1 endpoint)")


if __name__ == "__main__":
    main()
