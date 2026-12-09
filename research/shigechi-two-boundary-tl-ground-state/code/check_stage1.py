#!/usr/bin/env python3
"""Exact replay of Shigechi's unit-bulk Hamiltonian and coordinate sums."""

import argparse
from collections import deque
from fractions import Fraction
from itertools import combinations
import json
from math import comb, factorial, prod
from time import process_time


TABLE = {
    'A': [2, 5, 14, 43, 142, 499, 1850, 7193, 29186],
    'BI1': [3, 10, 38, 156, 692, 3256, 16200, 84496, 460592],
    'BI2': [3, 11, 44, 192, 892, 4396, 22752, 123248, 695024],
    'BI3': [3, 11, 45, 200, 952, 4796, 25412, 140720, 811280],
    'BIII': [3, 11, 45, 201, 963, 4899, 26253, 147345, 862083],
}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def spin_kernel(n, boundary):
    """Solve all local kernel equations by propagation from the all-minus spin."""
    size = 1 << n
    values = [None] * size
    values[0] = Fraction(1)
    queue = deque([0])
    while queue:
        word = queue.popleft()
        for bit in range(n - 1):
            if ((word >> bit) ^ (word >> (bit + 1))) & 1:
                swapped = word ^ (3 << bit)
                if values[swapped] is None:
                    values[swapped] = values[word]
                    queue.append(swapped)
                require(values[swapped] == values[word], ('bulk', n, word, bit))
        toggled = word ^ 1
        ratio = 1 / boundary if word & 1 else boundary
        if values[toggled] is None:
            values[toggled] = ratio * values[word]
            queue.append(toggled)
        require(values[toggled] == ratio * values[word], ('right', n, word))
    require(all(v is not None and v > 0 for v in values), ('connected', n, boundary))

    for word, value in enumerate(values):
        for bit in (1, 1 << (n - 1)):
            diagonal = 1 / boundary if word & bit else boundary
            require(values[word ^ bit] - diagonal * value == 0, ('wall', n, word, bit))
        bulk = sum(value - values[word ^ (3 << bit)] for bit in range(n - 1)
                   if ((word >> bit) ^ (word >> (bit + 1))) & 1)
        require(bulk == 0, ('Hamiltonian bulk residual', n, word))
    return [int(v) if v.denominator == 1 else v for v in values]


def diagram_masks(word, n, kind, boundary):
    """Return endpoint flip masks and magnitudes for Section 3.1 blocks."""
    down = []
    blocks = []
    for position in range(n - 1, -1, -1):
        bit = 1 << position
        if not word & bit:
            down.append(bit)
        elif down:
            blocks.append((down.pop() | bit, 1))

    if kind == 'A':
        return blocks
    if kind == 'BIII':
        inverse = 1 if boundary == 1 else 1 / boundary
        blocks.extend((bit, inverse) for bit in down)
        return blocks

    m = int(kind[2:])
    residual = list(reversed(down))
    blocks.extend((bit, 1) for bit in residual[:m])
    for j in range(m, len(residual) - 1, 2):
        blocks.append((residual[j] | residual[j + 1], 1))
    return blocks


def solve_coordinates(spin, n, kind, boundary):
    """Solve the unit triangular change of basis by ordered substitution."""
    remainder = spin.copy()
    coordinates = []
    column_terms = 0
    for word in range(1 << n):
        blocks = diagram_masks(word, n, kind, boundary)
        value = remainder[word]
        coordinates.append(value)
        terms = [(word, 1)]
        for mask, multiplier in blocks:
            terms += [(row ^ mask, -sign * multiplier) for row, sign in terms]
        column_terms += len(terms)
        for row, sign in terms[1:]:
            require(row > word, ('triangular', n, kind, word, row))
            remainder[row] -= value * sign
    return coordinates, column_terms


def reconstruct(coordinates, n, kind, boundary):
    """Check every spin coordinate by enumerating flipped block subsets."""
    result = [0] * (1 << n)
    for word, coefficient in enumerate(coordinates):
        blocks = diagram_masks(word, n, kind, boundary)
        for count in range(len(blocks) + 1):
            for flips in combinations(blocks, count):
                row = word + sum((word ^ mask) - word for mask, _ in flips)
                weight = prod(-multiplier for _, multiplier in flips)
                result[row] += coefficient * weight
    return result


def brute_matrix_histogram(n):
    supports = [(1 << i) | (1 << j) for i in range(n) for j in range(i, n)]
    counts = [0] * (n + 1)
    # Each choice of upper-triangle entries determines the whole symmetric matrix.
    for weight in range(n + 1):
        for positions in combinations(supports, weight):
            occupied = 0
            for position in positions:
                if occupied & position:
                    break
                occupied |= position
            else:
                counts[weight] += 1
    return counts


def polynomial_product_numerator(i, n):
    return sum(2 ** (i - k) * comb(i, k) * prod(n - i - j for j in range(k))
               for k in range(i + 1))


def coefficients_formula(n):
    return [Fraction(comb(n, i) * polynomial_product_numerator(i, n), 2 ** i)
            for i in range(n + 1)]


def recurrence(left, right, count, multiplier, pair_weight):
    sequence = [left, right]
    for n in range(2, count + 1):
        sequence.append(multiplier * sequence[-1] + pair_weight * (n - 1) * sequence[-2])
    return sequence


def finite_checks():
    a = recurrence(1, 2, 9, 2, 1)
    # The recurrence starts at n=3. Index zero is unused for this check.
    b = [None, 1, 3]
    for n in range(3, 11):
        b.append(2 * b[-1] + (2 * n - 2) * b[-2])
    c = recurrence(1, 3, 9, 3, 2)
    require(a[1:] == TABLE['A'] and b[2:] == TABLE['BI1'] and c[1:] == TABLE['BIII'],
            'recurrence versus Table 1')
    published_polynomials = [(1, 1), (2, -1, 1), (-16, 17, -6, 1),
                             (248, -230, 83, -14, 1)]
    for i, polynomial in enumerate(published_polynomials, start=1):
        # Agreement at i+1 distinct arguments identifies degree-at-most-i polynomials.
        for n in range(i, 2 * i + 1):
            require(sum(coefficient * n ** power for power, coefficient in enumerate(polynomial))
                    == polynomial_product_numerator(i, n), ('P_i', i, n))

    output = {}
    for n in range(1, 10):
        unit = Fraction(1)
        spin = spin_kernel(n, unit)
        row = {'unit_spin': spin, 'unit_coordinates': {}}
        for kind in dict.fromkeys((*TABLE, f'BI{n + 1}')):
            values, _ = solve_coordinates(spin, n, kind, unit)
            require(reconstruct(values, n, kind, unit) == spin, ('reconstruct', n, kind))
            table_kind = kind if kind in TABLE else 'BIII'
            require(sum(values) == TABLE[table_kind][n - 1], ('Table 1', n, kind))
            row['unit_coordinates'][kind] = values
        histogram = [0] * (n + 1)
        for word, value in enumerate(row['unit_coordinates']['A']):
            histogram[word.bit_count()] += value
        require(row['unit_coordinates']['BIII'] == row['unit_coordinates'][f'BI{n + 1}'],
                ('stabilized basis', n))
        require(histogram == histogram[::-1] == coefficients_formula(n), ('Eq. (102)', n))
        if n <= 6:
            require(histogram == brute_matrix_histogram(n), ('matrix count', n))
        require(recurrence(1, 2, n + 1, 2, 2)[-1] == 2 * sum(row['unit_coordinates']['BI1']),
                ('BI determinant', n))
        row['refined_coefficients'] = histogram

        # Consecutive positive integers give N+1 distinct Q+1/Q values for N >= 1.
        # Thus a degree <= N polynomial in that variable is determined by the checks.
        row['boundary_parameter_checks'] = {}
        for boundary_value in range(1, n + 2):
            boundary = Fraction(boundary_value)
            spin = spin_kernel(n, boundary)
            evaluation = {}
            for kind, t in [('A', boundary), ('BIII', boundary + 1 / boundary)]:
                values, _ = solve_coordinates(spin, n, kind, boundary)
                require(reconstruct(values, n, kind, boundary) == spin, ('reconstruct', n, kind, boundary_value))
                total = sum(values)
                determinant = recurrence(1, 1 + t, n, 1 + t, t)[-1]
                require(total == determinant, ('refined determinant', n, kind, boundary_value))
                require(total == sum(value * t ** i for i, value in enumerate(histogram)),
                        ('refined sum', n, kind, boundary_value))
                evaluation[kind] = str(total)
            row['boundary_parameter_checks'][boundary_value] = evaluation
        output[n] = row
    return output


def benchmark(sizes):
    results = []
    for n in sizes:
        spin = [1] * (1 << n)
        row = {'n': n, 'dimension': len(spin), 'bases': {}}
        for kind in ('A', 'BI1', 'BIII'):
            start = process_time()
            values, terms = solve_coordinates(spin, n, kind, Fraction(1))
            elapsed = process_time() - start
            row['bases'][kind] = {'seconds_cpu': round(elapsed, 6),
                                  'column_terms': terms, 'sum': sum(values)}
        results.append(row)
    return results


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--benchmark', nargs='+', type=int, metavar='N')
    arguments = parser.parse_args()
    result = benchmark(arguments.benchmark) if arguments.benchmark else finite_checks()
    print(json.dumps(result, indent=2))
