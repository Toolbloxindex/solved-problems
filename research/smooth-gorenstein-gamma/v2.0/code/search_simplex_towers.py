"""Search smooth Gorenstein towers of simplexes by exact Ehrhart counting."""

import argparse
import json
import random
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ehrhart_probe import ROOT, from_counts, gamma_vector, inequality_input, run_normaliz


# (Gorenstein index, number of blocks, minimum block width, maximum block width)
SHAPES = [(1, 5, 1, 4), (2, 6, 1, 6), (3, 5, 2, 7), (4, 6, 2, 8),
          (5, 7, 3, 10), (1, 10, 2, 8), (2, 12, 2, 9), (3, 14, 3, 10),
          (1, 22, 3, 9), (2, 25, 2, 10), (4, 15, 3, 10)]
MAX_CAPACITY = 70


@lru_cache(maxsize=16384)
def next_options(index, prev_width, prev_bound, min_width, max_width):
    """Lengths at all vertices are positive and the center is all ones."""
    options = []
    for width in range(min_width, max_width + 1):
        for twist in range(-4, 5) if prev_width else (0,):
            intercept, remainder = divmod(width + 1 - twist * prev_width, index)
            minimum = intercept + min(0, twist * prev_bound)
            maximum = intercept + max(0, twist * prev_bound)
            if not remainder and minimum >= 1 and maximum <= MAX_CAPACITY:
                options.append((width, intercept, twist, maximum))
    return tuple(options)


def random_tower(index, length, min_width, max_width, rng, prefix=()):
    tower = list(prefix)
    while len(tower) < length:
        width, _, _, bound = tower[-1] if tower else (0, 0, 0, 0)
        options = next_options(index, width, bound, min_width, max_width)
        if not options:
            return None
        tower.append(rng.choice(options))
    return tuple(tower)


@lru_cache(maxsize=32768)
def simplex_slice(width, capacity):
    return tuple(comb(z + width - 1, width - 1) for z in range(capacity + 1))


def count_points(tower, k):
    values = (1,)
    for width, intercept, twist, maximum in tower:
        cumulative = tuple(accumulate(values, initial=0))
        total = cumulative[-1]
        limit = k * intercept
        counts = simplex_slice(width, k * maximum)
        if twist > 0:
            values = tuple(n * (total - cumulative[max(0, min(len(values), -((limit - z) // twist)))])
                           for z, n in enumerate(counts))
        elif twist < 0:
            values = tuple(n * cumulative[max(0, min(len(values), (limit - z) // -twist + 1))]
                           for z, n in enumerate(counts))
        else:
            values = tuple(total * n for n in counts)
    return sum(values)


def coefficients(tower, index):
    dimension = sum(row[0] for row in tower)
    degree = dimension + 1 - index
    counts = [count_points(tower, k) for k in range(degree // 2 + 1)]
    low = from_counts(counts, dimension)
    mirror = low if degree % 2 else low[:-1]
    hstar = low + mirror[::-1]
    return counts, hstar, gamma_vector(hstar)


def facets(tower):
    dimension = sum(row[0] for row in tower)
    rows = []
    start = prev = 0
    for width, intercept, twist, _ in tower:
        for coordinate in range(start, start + width):
            row = [0] * (dimension + 1)
            row[coordinate + 1] = 1
            rows.append(tuple(row))
        row = [intercept] + [0] * dimension
        row[prev + 1:start + 1] = [twist] * (start - prev)
        row[start + 1:start + 1 + width] = [-1] * width
        rows.append(tuple(row))
        prev, start = start, start + width
    return rows


def normaliz_controls(normaliz):
    examples = [
        (1, ((2, 3, 0, 3), (2, 5, -1, 5), (2, 1, 1, 6))),
        (2, ((1, 1, 0, 1), (2, 1, 1, 2), (3, 3, -1, 3), (1, 1, 0, 1))),
        (3, ((2, 1, 0, 1), (3, 2, -1, 2), (5, 1, 1, 3))),
    ]
    with TemporaryDirectory(prefix="tower-", dir=ROOT / ".scratch") as directory:
        prefix = Path(directory) / "control"
        for index, tower in examples:
            prev_width = prev_bound = 0
            for block in tower:
                if block not in next_options(index, prev_width, prev_bound, block[0], block[0]):
                    raise ValueError(f"Bad control parameters: {tower}")
                prev_width, _, _, prev_bound = block
            _, hstar, gamma = coefficients(tower, index)
            dimension = sum(row[0] for row in tower)
            assert run_normaliz(normaliz, prefix, inequality_input(facets(tower), dimension),
                                dimension, index) == (hstar, gamma)
            print(json.dumps({"control": tower, "index": index, "gamma": gamma}), flush=True)


@lru_cache(maxsize=256)
def product_gamma(degree):
    """Gamma coefficients of the product of two unimodular degree-size simplexes."""
    return tuple(comb(degree, 2*i) * comb(2*i, i) for i in range(1, degree // 2 + 1))


def record(tower, index, counts, hstar, gamma):
    degree = len(hstar) - 1
    ratios = [Fraction(g, b) for g, b in zip(gamma[1:], product_gamma(degree), strict=True)]
    position = min(range(len(ratios)), key=ratios.__getitem__)
    return {"tower": tower, "index": index, "dimension": sum(row[0] for row in tower),
            "degree": degree, "counts": counts, "hstar": hstar, "gamma": gamma,
            "smallest_ratio": str(ratios[position]), "ratio_coefficient": position + 1}


def search(shape, rounds, rng):
    index, length, min_width, max_width = shape
    seen = set()
    best = None
    best_top = None
    minima = {"gamma": None, "normalized": None, "top_normalized": None}
    degree_min = degree_max = None
    for iteration in range(rounds):
        parent = best_top if iteration % 3 == 2 else best
        prefix = () if parent is None or iteration % 3 == 0 else parent[:rng.randrange(1, length)]
        tower = random_tower(index, length, min_width, max_width, rng, prefix)
        if tower is None or tower in seen:
            continue
        counts, hstar, gamma = coefficients(tower, index)
        degree = len(hstar) - 1
        if degree < 7 or not any(row[2] for row in tower):
            continue
        seen.add(tower)
        degree_min = degree if degree_min is None else min(degree_min, degree)
        degree_max = degree if degree_max is None else max(degree_max, degree)
        example = record(tower, index, counts, hstar, gamma)
        if min(gamma) < 0:
            return {"shape": shape, "checked": len(seen), "negative": example}
        score = min(gamma[1:])
        if minima["gamma"] is None or score < minima["gamma"]:
            minima["gamma"] = score
        ratio = Fraction(example["smallest_ratio"])
        if minima["normalized"] is None or ratio < minima["normalized"]:
            minima["normalized"], best = ratio, tower
            best_record = example
        top_ratio = Fraction(gamma[-1], product_gamma(degree)[-1])
        if minima["top_normalized"] is None or top_ratio < minima["top_normalized"]:
            minima["top_normalized"], best_top = top_ratio, tower
            best_top_record = example
    if not seen:
        raise ValueError(f"No valid towers in shape {shape}")
    return {"shape": shape, "checked": len(seen), "degree_range": [degree_min, degree_max],
            "minimum_nonconstant_gamma": minima["gamma"], "best_normalized": best_record,
            "least_top_gamma_normalized": str(minima["top_normalized"]), "best_top": best_top_record}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", default=1500, type=int)
    parser.add_argument("--seed", default=261006419, type=int)
    parser.add_argument("--shapes", nargs="+", type=int, default=list(range(len(SHAPES))))
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--normaliz", default="normaliz")
    args = parser.parse_args()
    if args.controls:
        normaliz_controls(args.normaliz)
    for n in args.shapes:
        result = search(SHAPES[n], args.rounds, random.Random(args.seed + n))
        print(json.dumps(result), flush=True)
        if "negative" in result:
            break


if __name__ == "__main__":
    main()
