"""Recover two S4 cohomology characters from the coordinate action over Q."""

import gzip
import json
from collections import Counter
from itertools import permutations
from math import factorial
from pathlib import Path

from check_collision_complex import algebra_slices, set_partitions


# Representatives of 1^4, 2 1^2, 2^2, 3 1 and 4, with their class sizes.
CLASSES = (
    ((0, 1, 2, 3), 1),
    ((1, 0, 2, 3), 6),
    ((1, 0, 3, 2), 3),
    ((1, 2, 0, 3), 8),
    ((1, 2, 3, 0), 6),
)
IRREDUCIBLES = {
    (4,): (1, 1, 1, 1, 1),
    (3, 1): (3, 1, -1, 0, -1),
    (2, 2): (2, 0, 2, -1, 0),
    (2, 1, 1): (3, -1, -1, 0, 1),
    (1, 1, 1, 1): (1, -1, 1, 1, -1),
}


def relabel(allocations, permutation, vertical):
    indices = {allocation: index for index, allocation in enumerate(allocations)}
    images = []
    for allocation in allocations:
        image = [0] * len(permutation)
        for label, target in enumerate(permutation):
            image[target] = allocation[label]
        labels = [permutation[label] for label, color in enumerate(allocation) if color == 0]
        sign = -1 if vertical and labels[0] > labels[1] else 1
        images.append((indices[tuple(image)], sign))
    return images


def trace(basis, images, t_degree):
    result = 0
    for pivot, vector in basis.items():
        work = {(images[index][0], exponents): value * images[index][1] ** t_degree
                for (index, exponents), value in vector.items()}
        while work:
            leading = min(work)
            coefficient = work[leading]
            if leading == pivot:
                result += coefficient
            for key, value in basis[leading].items():
                updated = work.get(key, 0) - coefficient * value
                if updated:
                    work[key] = updated
                else:
                    work.pop(key, None)
    return result


def check(vertical):
    colors = (0, 0, 1, 2) if vertical else (0, 1, 2, 3)
    order = max(colors) + 1
    max_q = order
    allocations = sorted(set(permutations(colors)))
    images = [relabel(allocations, permutation, vertical) for permutation, _ in CLASSES]
    characters = {}
    for partition in set_partitions(order):
        slices = algebra_slices(partition, allocations, order, vertical, max_q)
        weight = (-1) ** (order - len(partition)) * factorial(len(partition) - 1)
        for t in range(int(vertical) + 1):
            for q in range(max_q + 1):
                values = characters.setdefault((q, t), [0] * len(CLASSES))
                for index, action in enumerate(images):
                    values[index] += weight * trace(slices[q, t], action, t)
    result = {}
    for shape, irreducible in IRREDUCIBLES.items():
        multiplicities = Counter()
        for degree, values in characters.items():
            scaled = sum(size * value * entry for (_, size), value, entry
                         in zip(CLASSES, values, irreducible, strict=True))
            multiplicity, remainder = divmod(scaled, 24)
            assert remainder == 0 and multiplicity >= 0
            if multiplicity:
                multiplicities[degree] = multiplicity
        if multiplicities:
            result[shape] = dict(sorted(multiplicities.items()))
    return result


def earlier_mixed_character():
    certificate = Path(__file__).resolve().parents[1] / "data/cumulants-n10.jsonl.gz"
    with gzip.open(certificate, "rt") as stream:
        for line in stream:
            shapes, result = json.loads(line)
            if sorted(shapes) == [[1], [1], [1, 1]]:
                return {tuple(shape): {(q, t): coefficient for q, t, coefficient in entries}
                        for shape, entries in result}
    raise ValueError("Mixed tuple missing from the first edition's certificate")


if __name__ == "__main__":
    mixed = check(vertical=True)
    assert mixed == earlier_mixed_character()
    print(f"One two-cell column and two singletons: {mixed}", flush=True)
    singletons = check(vertical=False)
    assert singletons[(2, 2)] == {(0, 0): 3, (1, 0): 1}
    print(f"Four singletons: {singletons}")
