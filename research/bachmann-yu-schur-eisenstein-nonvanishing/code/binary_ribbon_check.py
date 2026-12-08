"""Check the binary-ribbon congruence using exact Jacobi–Trudi transitions."""

import argparse
from collections import defaultdict
from functools import cache

from independent import jacobi_trudi
from transition import horizontal, partitions, scaled_h, subshapes


def add(left, right, sign=1):
    result = defaultdict(int, left)
    for key, value in right.items():
        result[key] += sign * value
    return {key: value for key, value in result.items() if value}


def multiply(left, right):
    result = defaultdict(int)
    for parts, coefficient in left.items():
        for other, scalar in right.items():
            result[tuple(sorted(parts + other, reverse=True))] += coefficient * scalar
    return {key: value for key, value in result.items() if value}


@cache
def expand_complete_product(parts):
    if not parts:
        return {(): 1}
    result = defaultdict(int)
    for inner, coefficient in expand_complete_product(parts[1:]).items():
        for outer in horizontal(inner, parts[0]):
            result[outer] += coefficient
    return result


def boxes(outer, inner):
    return {(i, j) for i, size in enumerate(outer)
            for j in range(inner[i] if i < len(inner) else 0, size)}


def components(cells):
    remaining = set(cells)
    while remaining:
        first = remaining.pop()
        found = [first]
        for i, j in found:
            for neighbor in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
                if neighbor in remaining:
                    remaining.remove(neighbor)
                    found.append(neighbor)
        yield found


@cache
def character_parity(outer, inner, cycles):
    if not cycles:
        return outer == inner
    size = sum(outer) - cycles[0]
    parity = False
    for remainder in partitions(size, outer[0]):
        if any(a > b for a, b in zip(remainder, outer)) or len(remainder) > len(outer):
            continue
        if any(a > b for a, b in zip(inner, remainder)) or len(inner) > len(remainder):
            continue
        removed = boxes(outer, remainder)
        if any({(i + 1, j), (i, j + 1), (i + 1, j + 1)} <= removed for i, j in removed):
            continue
        if len(next(components(removed))) == len(removed):
            parity ^= character_parity(remainder, inner, cycles[1:])
    return parity


@cache
def tableau_count(outer, inner):
    if outer == inner:
        return 1
    count = 0
    padded_inner = inner + (0,) * (len(outer) - len(inner))
    next_parts = outer[1:] + (0,)
    for i, (part, lower, next_part) in enumerate(zip(outer, padded_inner, next_parts)):
        if part > max(lower, next_part):
            remainder = outer[:i] + (part - 1,) + outer[i + 1:]
            count += tableau_count(tuple(x for x in remainder if x), inner)
    return count


def component_partitions(component):
    rows = defaultdict(list)
    for i, j in component:
        rows[i].append(j)
    left = min(j for _, j in component)
    outer = tuple(max(row) + 1 - left for _, row in sorted(rows.items()))
    inner = tuple(min(row) - left for _, row in sorted(rows.items()))
    return outer, tuple(part for part in inner if part)


def binary_parts(size):
    return tuple(1 << i for i in reversed(range(size.bit_length())) if size & (1 << i))


def run(maximum):
    _, table = scaled_h(maximum)
    complete = [{(j,) if j else (): coefficient for j, coefficient in enumerate(row)
                 if coefficient} for row in table]
    all_pairs = nonzero_residues = covered_nonstrip = extended = short_gaps = 0
    for size in range(maximum + 1):
        for outer in partitions(size, size):
            expansion = jacobi_trudi(outer, complete, {(): 1}, {}, add, multiply)
            coefficients = defaultdict(int)
            for parts, scalar in expansion.items():
                for inner, coefficient in expand_complete_product(parts).items():
                    coefficients[inner] += scalar * coefficient
            for inner in subshapes(outer, size):
                groups = list(components(boxes(outer, inner)))
                weight = sum(len(group).bit_count() for group in groups)
                modulus = 2 << weight
                residue = coefficients[inner] % modulus
                shapes = [component_partitions(group) for group in groups]
                parities = [tableau_count(*shape) % 2 for shape in shapes]
                assert parities == [character_parity(*shape, binary_parts(len(group)))
                                    for shape, group in zip(shapes, groups)], (outer, inner)
                predicted = all(parities)
                assert residue == (int(predicted) << weight), (outer, inner, residue, weight, predicted)
                all_pairs += 1
                nonzero_residues += predicted
                covered_nonstrip += predicted and any(
                    len({i for i, _ in group}) > 1 and len({j for _, j in group}) > 1 for group in groups)
                even_groups = [group for group, odd in zip(groups, parities) if not odd]
                corners = sum(len(group) == 3 for group in even_groups)
                squares = sum(len(group) == 4 and len({i for i, _ in group}) == 2
                              and len({j for _, j in group}) == 2 for group in even_groups)
                if corners <= 1 and corners + squares == len(even_groups):
                    valuation = weight + corners + squares
                    assert coefficients[inner] % (2 << valuation) == (1 << valuation), (outer, inner)
                    extended += bool(even_groups)
                    short_gaps += sum(map(len, groups)) <= 4
                else:
                    assert sum(map(len, groups)) > 4, (outer, inner)
        print(size, all_pairs, nonzero_residues, covered_nonstrip, extended, short_gaps, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maximum", type=int)
    print("size pairs odd_component_counts odd_with_nonstrip extra_in_exact_family gaps_at_most_four")
    run(parser.parse_args().maximum)
