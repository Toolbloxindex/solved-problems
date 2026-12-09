#!/usr/bin/env python3
"""Independent tuple-set exhaustive replay. Uses no objective pruning."""
import argparse
from fractions import Fraction
from itertools import product
import json
from math import prod


def replay(moduli):
    zero = (0,) * len(moduli)
    elements = list(product(*(range(n) for n in moduli)))
    weights = []
    for g in elements:
        for i in range(1, prod(moduli) + 1):
            if all(i * x % n == 0 for x, n in zip(g, moduli)):
                weights.append(Fraction(1, i))
                break
    best, largest_atom, count = Fraction(0), Fraction(1), 0

    def visit(sums, total, start, score):
        nonlocal best, largest_atom, count
        best = max(best, score)
        # Deleting any term of any atom gives such a prefix, up to ordering.
        neg_total = tuple(-x % n for x, n in zip(total, moduli))
        largest_atom = max(largest_atom, score + weights[elements.index(neg_total)])
        count += 1
        for i in range(start, len(elements)):
            g = elements[i]
            translated = {tuple((x + y) % n for x, y, n in zip(s, g, moduli))
                          for s in sums}
            if zero not in translated:
                new_total = tuple((x + y) % n for x, y, n in zip(total, g, moduli))
                visit(sums | translated, new_total, i, score + weights[i])

    visit({zero}, zero, 1, Fraction(0))
    return dict(moduli=moduli, k=str(best), K=str(largest_atom), prefixes=count)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("moduli", nargs="+", type=int)
    args = parser.parse_args()
    print(json.dumps(replay(args.moduli), sort_keys=True))
