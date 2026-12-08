"""Exact Schur coefficients using the h-generators (Bachmann–Yu, eq. 2.32)."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from hashlib import sha256
from math import factorial, isqrt, prod
import json
from time import process_time


@cache
def partitions(size, bound):
    if size == 0:
        return ((),)
    return tuple((part,) + tail
                 for part in range(min(size, bound), 0, -1)
                 for tail in partitions(size - part, part))


@cache
def subshapes(shape, bound):
    if not shape or not bound:
        return ((),)
    return ((),) + tuple((part,) + tail
                         for part in range(1, min(shape[0], bound) + 1)
                         for tail in subshapes(shape[1:], part))


@cache
def horizontal(shape, size):
    """Pieri interlacing: outer[i+1] <= shape[i] <= outer[i]."""
    if size == 0:
        return (shape,)
    if not shape:
        return ((size,),)
    return tuple((shape[0] + first,) + tail
                 for first in range(size + 1)
                 for tail in horizontal(shape[1:], size - first)
                 if not tail or tail[0] <= shape[0])


def convolve(left, right, limit):
    return [sum(left[i] * right[n - i]
                for i in range(max(0, n + 1 - len(right)), min(len(left), n + 1)))
            for n in range(limit + 1)]


def scaled_h(maximum):
    # v_p((2j+1)!) <= j for odd primes, and <= 2j for p=2.
    scale = 16 * prod(p for p in range(3, 2 * maximum + 2, 2)
                      if all(p % d for d in range(3, isqrt(p) + 1, 2)))
    sinh = [Fraction(scale**j, 4**j * factorial(2 * j + 1))
            for j in range(maximum + 1)]
    assert all(value.denominator == 1 for value in sinh)
    sinh = [int(value) for value in sinh]
    inverse = [1]
    for j in range(1, maximum + 1):
        inverse.append(-sum(sinh[i] * inverse[j - i] for i in range(1, j + 1)))
    square = convolve(sinh, sinh, maximum)
    table = [[1] + [0] * n for n in range(maximum + 1)]
    power = inverse
    for j in range(maximum + 1):
        for gap in range(maximum - j + 1):
            table[j + gap][j] = power[gap]
        power = convolve(power, square, maximum - j)
    return scale, table


@cache
def conjugate(shape):
    return tuple(sum(row >= column for row in shape)
                 for column in range(1, (shape[0] if shape else 0) + 1))


def run(maximum):
    scale, table = scaled_h(maximum)
    schur = {(): {(): 1}}
    h_products = {(): {(): 1}}
    plain_h_products = {(): {(): 1}}
    for size in range(maximum + 1):
        started = process_time()
        counts = Counter()
        minimum_v2 = Counter()
        examples = {}
        digest = sha256()
        zeros = []
        for shape in partitions(size, size):
            if shape:
                part, tail = shape[0], shape[1:]
                product = defaultdict(int)
                for inner, coeff in h_products[tail].items():
                    for degree, scalar in enumerate(table[part]):
                        for outer in horizontal(inner, degree):
                            product[outer] += coeff * scalar
                h_products[shape] = product
                plain = defaultdict(int)
                for inner, coeff in plain_h_products[tail].items():
                    for outer in horizontal(inner, part):
                        plain[outer] += coeff
                assert plain.pop(shape) == 1
                plain_h_products[shape] = plain | {shape: 1}
                coeffs = product.copy()
                for other, multiplicity in plain.items():
                    for inner, coeff in schur[other].items():
                        coeffs[inner] -= multiplicity * coeff
                schur[shape] = {inner: coeff for inner, coeff in coeffs.items() if coeff}

            allowed = subshapes(shape, size)
            assert set(schur[shape]).issubset(allowed)
            counts["pairs"] += len(allowed)
            for inner in allowed:
                gap = size - sum(inner)
                coeff = schur[shape].get(inner, 0)
                value = Fraction(coeff, scale**gap)
                digest.update(f"{shape}:{inner}:{value}\n".encode())
                if not value:
                    zeros.append([shape, inner])
                    continue
                counts["negative" if value < 0 else "positive"] += 1
                if shape == conjugate(shape):
                    counts["self_conjugate_outer_pairs"] += 1
                if sum(i < row and (i >= len(inner) or i >= inner[i])
                       for i, row in enumerate(shape)):
                    counts["diagonal_box_pairs"] += 1
                if gap == 1:
                    (content,) = (shape[i] - 1 - i for i in range(len(shape))
                                  if shape[i] != (inner[i] if i < len(inner) else 0))
                    assert value == Fraction(2 * content - 1, 24)
                # The scale has 2-valuation 4, so coeff is 16^gap d times an odd unit.
                v2 = (coeff & -coeff).bit_length() - 1
                if gap not in examples or v2 < minimum_v2[gap]:
                    minimum_v2[gap] = v2
                    examples[gap] = [shape, inner, str(value)]
        yield {"size": size, **counts, "zeros": zeros, "sha256": digest.hexdigest(),
               "min_v2_of_scaled_coefficients": dict(minimum_v2),
               "min_v2_examples": examples, "cpu_seconds": round(process_time() - started, 5)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maximum", type=int)
    args = parser.parse_args()
    for entry in run(args.maximum):
        print(json.dumps(entry), flush=True)
