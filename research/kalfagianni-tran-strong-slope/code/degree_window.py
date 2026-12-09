#!/usr/bin/env python3
"""Compute exact extreme degrees using certified, adaptive Laurent windows."""

import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import resource
from time import process_time

from jones import operators, unpack


STRIDE = 4


def local_edges(n, bits, direction, width):
    edges = {}
    for key, row in operators(n, bits, STRIDE).items():
        converted = []
        for a, b, origin, value in row:
            polynomial = unpack(origin, value, bits, STRIDE)
            offset = min(direction * e for e in polynomial)
            packed = sum(c << (((direction * e - offset) // STRIDE) * bits)
                         for e, c in polynomial.items() if direction * e - offset < width * STRIDE)
            converted.append((a, b, offset, packed))
        edges[key] = converted
    return edges


def endpoint(n, word, strands, direction, width):
    # The coefficient bound also covers reduced polynomials from the broken trace.
    norm_bound = n**strands * 3**((n - 1) * max(1, len(word)))
    bits = norm_bound.bit_length() + 2
    modulus = 1 << (width * bits)
    mask = modulus - 1
    half_modulus = modulus >> 1
    half_base = 1 << (bits - 1)
    edges = local_edges(n, bits, direction, width)

    def centered(value):
        return ((value + half_modulus) & mask) - half_modulus

    def merge(old, origin, value):
        if old is None:
            return origin, centered(value)
        old_origin, old_value = old
        delta, remainder = divmod(origin - old_origin, STRIDE)
        if remainder:
            raise ArithmeticError('Inconsistent crossing exponent class')
        if delta >= width:
            return old
        if delta <= -width:
            return origin, centered(value)
        if delta >= 0:
            return old_origin, centered(old_value + (value << (delta * bits)))
        return origin, centered(value + (old_value << (-delta * bits)))

    total = None
    for start in product(range(n), repeat=strands - 1):
        source = (0,) + start
        state = {source: (0, 1)}
        for crossing in word:
            i = abs(crossing) - 1
            sign = 1 if crossing > 0 else -1
            next_state = {}
            for labels, (origin, value) in state.items():
                for a, b, delta, factor in edges[sign, labels[i], labels[i + 1]]:
                    target = labels[:i] + (a, b) + labels[i + 2:]
                    offset = origin + delta
                    existing = next_state.get(target)
                    if existing is None or offset < existing[0] + width * STRIDE:
                        next_state[target] = merge(existing, offset, value * factor)
            # Keep zero residues, since their unknown tails still have a lower bound.
            state = next_state
        if source in state:
            origin, value = state[source]
            trace_weight = 2 * (2 * sum(start) - len(start) * (n - 1))
            total = merge(total, origin + direction * trace_weight, value)
    if total is None or total[1] == 0:
        return None
    origin, value = total
    order = ((value & -value).bit_length() - 1) // bits
    coefficient = (value >> (order * bits)) & ((1 << bits) - 1)
    if coefficient >= half_base:
        coefficient -= 2 * half_base
    writhe = sum(1 if crossing > 0 else -1 for crossing in word)
    exponent = direction * (origin + STRIDE * order) + writhe * (n*n - 1) - direction * 2 * (n - 1)
    return exponent, STRIDE * order, coefficient


def degree(n, word, strands, direction):
    width = 8
    while True:
        result = endpoint(n, word, strands, direction, width)
        if result is not None:
            exponent, canceled, coefficient = result
            return str(Fraction(exponent, 4)), canceled, coefficient, width * STRIDE
        width *= 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('knots', nargs='+')
    parser.add_argument('--colors', type=int, nargs='+', required=True)
    args = parser.parse_args()
    if min(args.colors) < 1:
        parser.error('colors must be positive')
    inputs = json.loads((Path(__file__).resolve().parents[1] / 'data/braids.json').read_text())
    for knot in args.knots:
        case = inputs[knot]
        for n in args.colors:
            start = process_time()
            lo, low_cancel, low_coefficient, low_width = degree(n, case['word'], case['strands'], 1)
            hi, high_cancel, high_coefficient, high_width = degree(n, case['word'], case['strands'], -1)
            print(json.dumps({
                'knot': knot, 'n': n, 'd_minus': lo, 'd_plus': hi,
                'canceled_x_exponents': [low_cancel, high_cancel],
                'endpoint_coefficients': [low_coefficient, high_coefficient],
                'window_widths': [low_width, high_width],
                'cpu_seconds': round(process_time() - start, 6),
                'peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            }), flush=True)


if __name__ == '__main__':
    main()
