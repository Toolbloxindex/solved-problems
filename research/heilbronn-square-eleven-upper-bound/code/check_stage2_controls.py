#!/usr/bin/env python3
"""Check exact constants, determinant cuts, and a known feasible F6 box."""
import argparse
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from random import Random
import subprocess

Q = 65536
R = Fraction(221, 2500)


def determinant(a, b, c):
    return sum(x * (v - w) for (x, _), v, w in
               zip((a, b, c), (b[1], c[1], a[1]), (c[1], a[1], b[1])))


def small(boxes):
    cap = R * Q**2
    return all(abs(determinant(a, b, c)) <= cap
               for a, b, c in product(*(product(*box) for box in boxes)))


def bound_checks():
    def poly(t):
        return ((3456*t - 1764)*t + 268)*t - 9
    lo = Fraction("0.04653741958254177")
    hi = Fraction("0.04653741958254178")
    assert poly(lo) < 0 < poly(hi)
    assert Fraction(19, 20)*lo > R/2
    assert (1 + 36*Fraction(181, 2500))**2 > 13
    assert Fraction(1, 34) < R/2 and Fraction(2, 32) < R
    print("Cubic bracket, strict 5% comparison, and rational cut hypotheses passed.")


def arithmetic_control(binary):
    rng = Random(2215000)
    boxes = []
    for _ in range(5000):
        points = []
        width = rng.choice((0, 2048, 8192, 65536))
        for _ in range(3):
            point = []
            for _ in range(2):
                start = rng.randint(0, Q)
                point.append((start, min(Q, start + rng.randint(0, width))))
            points.append(point)
        boxes.append(points)
    sent = "".join(" ".join(str(v) for p in box for coordinate in p for v in coordinate) + "\n"
                   for box in boxes)
    run = subprocess.run([binary, "inspect", "221", "2500"], check=True,
                         input=sent, text=True, capture_output=True)
    tested = 0
    for box, output in zip(boxes, run.stdout.splitlines(), strict=True):
        cut, keep, *coords = map(int, output.split())
        assert cut in (0, 1) and keep in (0, 1)
        assert bool(cut) == small(box)
        if keep:
            for j, (new_l, new_h) in enumerate(zip(coords[::2], coords[1::2], strict=True)):
                original = box[j//2][j%2]
                lo, hi = original
                assert lo <= new_l <= new_h <= hi
                if lo < new_l:
                    box[j//2][j%2] = (lo, new_l)
                    assert small(box)
                    tested += 1
                if new_h < hi:
                    box[j//2][j%2] = (new_h, hi)
                    assert small(box)
                    tested += 1
                box[j//2][j%2] = (new_l, new_h)
    print(f"Python corner enumeration matched {len(boxes)} determinant tests; {tested} nonempty-box slabs checked.")


def feasible_control(binary):
    data = Path(__file__).resolve().parents[1] / "data/goldberg11.csv"
    points = [(Fraction(x), 1-Fraction(y))
              for x, y in (line.split(",") for line in data.read_text().splitlines())]
    a, b, c, d, e, f = map(Fraction, ("1/3", "7/9", "1/6", "5/6", "7/9", "1/3"))
    assert {(0, a), (0, b), (c, 0), (d, 0), (1, e), (f, 1)} <= set(points)
    assert 0 <= a <= e <= b <= 1 and 0 <= c <= f <= d <= 1
    assert min(abs(determinant(*triple))/2 for triple in combinations(points, 3)) == Fraction(1, 27)
    assert Fraction(73, 2000) < Fraction(1, 27)
    bounds = []
    for x in (a, b, c, d, e, f):
        lo = x*Q // 1
        bounds.extend((lo, lo + (x*Q != lo)))
    sent = "goldberg " + " ".join(map(str, bounds)) + "\n"
    command = [binary, "6", "73", "1000", "0", "300", "1200", "1", "2", "2"]
    report = subprocess.run(command, input=sent, text=True, capture_output=True, check=True).stdout.split()
    assert report[:2] == ["goldberg", "0"] and report[9:11] == ["1", "1"]
    print("Feasible reflected Goldberg F6 box at area 73/2000 was not closed, with local work and no clique cap hit.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    binary = str(args.binary.resolve())
    bound_checks()
    arithmetic_control(binary)
    feasible_control(binary)
