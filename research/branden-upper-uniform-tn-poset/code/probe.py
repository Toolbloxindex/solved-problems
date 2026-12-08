#!/usr/bin/env python3
"""Exact rank-transition, determinant, and chain checks for Stage 1."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
import json
from math import comb, prod
from pathlib import Path
from time import perf_counter


def rank_transition(levels, contains):
    """Levels have original ranks; return the dual's matrix or a mismatch."""
    rank = len(levels) - 1
    rows = []
    for i in range(rank, -1, -1):
        n = rank - i
        row = None
        for x in levels[i]:
            counts = [sum(contains(x, y) for y in levels[j])
                      for j in range(rank, i - 1, -1)]
            counts += [0] * i
            if row is not None and counts != row:
                return None, (i, row, counts)
            row = counts
        assert row is not None and row[n] == row[0] == 1
        rows.append(row)
    return rows, None


def determinant(matrix):
    """Bareiss elimination with pivoting and exact division."""
    work = [row[:] for row in matrix]
    sign, previous = 1, 1
    for k in range(len(work) - 1):
        pivot_row = next((i for i in range(k, len(work)) if work[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            work[k], work[pivot_row] = work[pivot_row], work[k]
            sign = -sign
        pivot = work[k][k]
        for i in range(k + 1, len(work)):
            for j in range(k + 1, len(work)):
                numerator = work[i][j] * pivot - work[i][k] * work[k][j]
                work[i][j], remainder = divmod(numerator, previous)
                assert remainder == 0
            work[i][k] = 0
        previous = pivot
    return sign * work[-1][-1]


def minors(matrix):
    counts = {}
    witness = None
    for size in range(1, len(matrix) + 1):
        indices = list(combinations(range(len(matrix)), size))
        signs = Counter()
        for rows, columns in product(indices, repeat=2):
            value = determinant([[matrix[i][j] for j in columns] for i in rows])
            signs['negative' if value < 0 else 'positive' if value else 'zero'] += 1
            if value < 0 and witness is None:
                witness = (rows, columns, value)
        counts[size] = dict(sorted(signs.items()))
    return {'counts_by_order': counts, 'first_negative': witness}


def dowling_levels(rank, order):
    """Represent the zero block by 0 and normalized labelled blocks by 1,2,..."""
    levels = [[] for _ in range(rank + 1)]

    def extend(points, blocks):
        if len(points) == rank:
            levels[rank - blocks].append(points)
            return
        extend(points + ((0, 0),), blocks)
        for block, label in product(range(1, blocks + 1), range(order)):
            extend(points + ((block, label),), blocks)
        extend(points + ((blocks + 1, 0),), blocks + 1)

    extend((), 0)
    return levels


def dowling_contains(lower, upper, order):
    block_images = {}
    for (block, a), (image, b) in zip(lower, upper, strict=True):
        if block == 0:
            if image != 0:
                return False
        else:
            image_and_shift = (image, (b - a) % order if image else 0)
            if block_images.setdefault(block, image_and_shift) != image_and_shift:
                return False
    return True


def dowling_recurrence(rank, order):
    rows = [[1] + [0] * rank]
    for _ in range(rank):
        prev = rows[-1]
        rows.append([(prev[k - 1] if k else 0) + (1 + order * k) * prev[k]
                     for k in range(rank + 1)])
    return rows


def bounded_chain_polynomial(matrix):
    """p counts chains with both endpoints by number of strict steps."""
    polynomials = [[1]]
    for i in range(1, len(matrix)):
        polynomial = [0] * (i + 1)
        for j, smaller in enumerate(polynomials):
            for d, coefficient in enumerate(smaller):
                polynomial[d + 1] += matrix[i][j] * coefficient
        polynomials.append(polynomial)
    return polynomials[-1]


def direct_chain_polynomial(levels, contains):
    """Count all unbounded chains, using each original flat as last element."""
    degree = len(levels)
    chains = {}
    result = [1] + [0] * degree
    for level in levels:
        for x in level:
            ending = [0, 1] + [0] * (degree - 1)
            for y, smaller in chains.items():
                if y != x and contains(y, x):
                    for d in range(1, degree):
                        ending[d + 1] += smaller[d]
            chains[x] = ending
            for d in range(1, degree + 1):
                result[d] += ending[d]
    return result


def polynomial_remainder(a, b):
    a = a[:]
    while a and len(a) >= len(b):
        factor = a[-1] / b[-1]
        shift = len(a) - len(b)
        for j, coefficient in enumerate(b):
            a[shift + j] -= factor * coefficient
        while a and a[-1] == 0:
            a.pop()
    return a


def evaluate(poly, x):
    total = 0
    for value in reversed(poly):
        total = total * x + value
    return total


def variations(sequence, x):
    values = [evaluate(poly, x) for poly in sequence]
    signs = [1 if val > 0 else -1 for val in values if val]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def root_certificate(bounded):
    quotient = list(map(Fraction, bounded[1:]))
    assert bounded[0] == 0 and quotient[0] and evaluate(quotient, -1)
    derivative = [i * c for i, c in enumerate(quotient)][1:]
    sequence = [quotient, derivative]
    while remainder := polynomial_remainder(*sequence[-2:]):
        sequence.append([-c for c in remainder])
    assert len(sequence[-1]) == 1
    left, right = variations(sequence, -1), variations(sequence, 0)
    assert left - right == len(quotient) - 1
    return {'sturm_sequence_constant_first': [[str(c) for c in p] for p in sequence],
            'variations_at_minus_one_and_zero': [left, right],
            'simple_roots_in_open_interval': left - right,
            'full_chain_roots_at_minus_one': 2}


def inflate_endpoints(proper):
    result = [0] * (len(proper) + 2)
    for i, value in enumerate(proper):
        result[i] += value
        result[i + 1] += 2 * value
        result[i + 2] += value
    return result


def controls():
    evidence = {}
    for order in (1, 2, 3):
        levels = dowling_levels(4, order)

        def contains(x, y):
            return dowling_contains(x, y, order)

        matrix, mismatch = rank_transition(levels, contains)
        assert mismatch is None and matrix == dowling_recurrence(4, order)
        stats = minors(matrix)
        assert stats['first_negative'] is None
        bounded = bounded_chain_polynomial(matrix)
        full = direct_chain_polynomial(levels, contains)
        assert full == inflate_endpoints(bounded[1:])
        evidence[order] = {'rank_transition': matrix,
                           'flat_counts': [len(level) for level in levels],
                           'p4_constant_first': bounded,
                           'full_chain_constant_first': full,
                           'minors': stats, 'roots': root_certificate(bounded)}
    return evidence


def flat_levels(rankline, size):
    full = len(rankline) - 1
    levels = [[] for _ in range(rankline[-1] - 47)]
    for mask, rank_byte in enumerate(rankline):
        outside = full ^ mask
        while outside:
            bit = outside & -outside
            if rankline[mask | bit] == rank_byte:
                break
            outside ^= bit
        else:
            levels[rank_byte - 48].append(mask)
    assert size == full.bit_count()
    return levels


def subset(x, y):
    return x & y == x


def paving_matrix(size, levels):
    rank = len(levels) - 1
    p = size - rank
    hyperplanes = Counter(mask.bit_count() for mask in levels[-2])
    rows = [[1] + [0] * rank]
    for n in range(1, rank + 1):
        weights = sum(count * Fraction(comb(p + n, size - h), comb(size, size - h))
                      for h, count in hyperplanes.items())
        assert weights.denominator == 1
        rows.append([1, int(weights)] + [comb(p + n, p + k) for k in range(2, rank + 1)])
    return rows


def catalogue(path, max_size):
    totals = defaultdict(Counter)
    cases = defaultdict(list)
    matrices = {}
    with path.open('rb') as lines:
        for index, line in enumerate(lines):
            ranks = line.strip()
            if index == 0:
                assert ranks == b'NULL'
                continue
            size = len(ranks).bit_length() - 1
            assert len(ranks) == 1 << size
            if size > max_size:
                break
            rank = ranks[-1] - 48
            totals[size]['all'] += 1
            if rank not in (4, 5, 6):
                continue
            counts = totals[size, rank]
            counts['all'] += 1
            if any(ranks[1 << i] != 49 for i in range(size)) or any(
                ranks[(1 << i) | (1 << j)] != 50 for i, j in combinations(range(size), 2)
            ):
                continue
            counts['simple'] += 1
            levels = flat_levels(ranks, size)
            matrix, mismatch = rank_transition(levels, subset)
            if mismatch is not None:
                continue
            counts['upper_uniform'] += 1
            flat_sizes = [sorted(Counter(x.bit_count() for x in level).items()) for level in levels]
            pmd = all(len(sizes) == 1 for sizes in flat_sizes)
            paving = all(flat_sizes[i] == [(i, comb(size, i))] for i in range(rank - 1))
            dowling_atom_count = size >= rank and (size - rank) % comb(rank, 2) == 0 and size > rank
            if paving:
                assert matrix == paving_matrix(size, levels)
            counts['paving'] += paving
            counts['pmd'] += pmd
            counts['non_pmd_certified_non_dowling'] += not (pmd or dowling_atom_count)
            key = tuple(map(tuple, matrix))
            if key not in matrices:
                matrices[key] = minors(matrix)
            cases[size, rank].append({'index': index, 'pmd': pmd, 'paving': paving,
                                      'dowling_compatible_atom_count': dowling_atom_count,
                                      'rank_transition': matrix, 'flat_size_counts': flat_sizes,
                                      'minors': matrices[key]})
    evidence = {'counts': {str(k): dict(v) for k, v in totals.items()},
                'cases': {str(k): v for k, v in cases.items()},
                'distinct_matrices': len(matrices)}
    return evidence


def design_levels(size, rank, blocks):
    """Make rank-r paving flats from large blocks extended by leftover (r-1)-sets."""
    full = (1 << size) - 1
    covered = set()
    for block in blocks:
        atoms = [a for a in range(size) if block & (1 << a)]
        assert len(atoms) >= rank and block < full
        for selection in combinations(atoms, rank - 1):
            mask = sum(1 << a for a in selection)
            assert mask not in covered
            covered.add(mask)
    levels = [[sum(1 << a for a in choice) for choice in combinations(range(size), k)]
              for k in range(rank)]
    levels[-1] = blocks + [x for x in levels[-1] if x not in covered]
    return levels + [[full]]


def designs():
    results = {}
    # The extended binary Golay code, via the cyclic [23,12,7] generator.
    generator = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
    octads = []
    for message in range(1 << 12):
        word = 0
        for bit in range(12):
            if message & (1 << bit):
                word ^= generator << bit
        word |= (word.bit_count() % 2) << 23
        if word.bit_count() == 8:
            octads.append(word)
    assert len(octads) == 759
    # Derive the octads at fixed points to get S(r-2, r+1, r+17).
    for rank in (4, 5, 6):
        pin_count = 7 - rank
        pins = (1 << pin_count) - 1
        size = 24 - pin_count
        blocks = [word >> pin_count for word in octads if word & pins == pins]
        levels = design_levels(size, rank, blocks)
        matrix = paving_matrix(size, levels)
        design_counts = Counter()
        for block in blocks:
            atoms = [a for a in range(size) if block & (1 << a)]
            design_counts.update(combinations(atoms, rank - 2))
        assert len(design_counts) == comb(size, rank - 2) and set(design_counts.values()) == {1}
        for i in range(rank - 1):
            counts = Counter()
            for hyperplane in levels[-2]:
                atoms = [1 << a for a in range(size) if hyperplane & (1 << a)]
                counts.update(sum(elements) for elements in combinations(atoms, i))
            assert set(counts) == set(levels[i]) and set(counts.values()) == {matrix[rank - i][1]}
        stats = minors(matrix)
        assert stats['first_negative'] is None
        assert len({mask.bit_count() for mask in levels[-2]}) > 1
        assert (size - rank) % comb(rank, 2) != 0
        results[rank] = {'size': size, 'large_hyperplanes_as_masks': blocks,
                         'rank_transition': matrix, 'minors': stats}
    return results


def gaussian(n, k, q):
    if not 0 <= k <= n:
        return 0
    numerator = prod(q ** (n - i) - 1 for i in range(k))
    denominator = prod(q ** (k - i) - 1 for i in range(k))
    quotient, remainder = divmod(numerator, denominator)
    assert remainder == 0
    return quotient


def multiply_f27(a, b):
    # Ternary coefficients modulo X^3-X-1, which has no root in F_3.
    left = [a // 3**i % 3 for i in range(3)]
    right = [b // 3**i % 3 for i in range(3)]
    result = [0] * 5
    for i, j in product(range(3), repeat=2):
        result[i + j] += left[i] * right[j]
    for i in (4, 3):
        result[i - 2] += result[i]
        result[i - 3] += result[i]
    return sum(coefficient % 3 * 3**i for i, coefficient in enumerate(result[:3]))


def affine_spread():
    q = 3
    directions = [[(x, multiply_f27(m, x)) for x in range(1, 27)] for m in range(27)]
    directions.append([(0, y) for y in range(1, 27)])
    assert set(pair for direction in directions for pair in direction) == (
        set(product(range(27), repeat=2)) - {(0, 0)})
    assert sum(map(len, directions)) == 27**2 - 1
    large = (q**3 + 1) * q**3
    small = q**4 * gaussian(6, 2, q) - large * q * gaussian(3, 2, q)

    def lower(h, i):
        if i > h:
            return 0
        return q ** (h - i) * gaussian(h - 1, i - 1, q) if i else 1

    from_ambient = [[1, 0, 0, 0, 0]]
    for i in range(3, -1, -1):
        a_i = lower(7, i)
        column = [a_i, small * lower(3, i) + large * lower(4, i),
                  lower(7, 2) * lower(2, i), lower(7, 1) * lower(1, i), lower(0, i)]
        assert all(value % a_i == 0 for value in column)
        from_ambient.append([value // a_i for value in column])
    direct = [[1, 0, 0, 0, 0], [1, 1, 0, 0, 0],
              [1, gaussian(5, 1, q) - gaussian(2, 1, q) + 1, 1, 0, 0],
              [1, gaussian(6, 2, q) - (q**3 + 1) * (gaussian(3, 2, q) - 1),
               gaussian(6, 1, q), 1, 0],
              [1, small + large, q**5 * gaussian(6, 1, q), q**6, 1]]
    assert direct == from_ambient
    stats = minors(direct)
    assert stats['first_negative'] is None
    return {'size': q**6, 'hyperplanes_by_size': {q**2: small, q**3: large},
            'rank_transition': direct, 'minors': stats}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['controls', 'catalogue', 'designs', 'affine-spread'])
    parser.add_argument('output', type=Path)
    parser.add_argument('--catalogue', type=Path)
    parser.add_argument('--max-size', type=int, default=9)
    args = parser.parse_args()
    started = perf_counter()
    if args.mode == 'controls':
        evidence = controls()
    elif args.mode == 'designs':
        evidence = designs()
    elif args.mode == 'affine-spread':
        evidence = affine_spread()
    else:
        if args.catalogue is None:
            parser.error("--catalogue is required in catalogue mode")
        evidence = catalogue(args.catalogue, args.max_size)
    args.output.write_text(json.dumps(evidence, indent=2, sort_keys=True) + '\n')
    print(f'{args.mode}: {perf_counter() - started:.6f} s')


if __name__ == '__main__':
    main()
