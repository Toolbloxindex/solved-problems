"""Replay the finite certificates and save exact witness data."""

import argparse
from fractions import Fraction
from functools import cache
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
from time import perf_counter, process_time

from shuffle import (
    alternating_block, apply, binomial_signatures, brute_matrices, characteristic, families,
    matrix, pairs, partitions, project_scaled, signatures, wedge_project_scaled, witness,
)


build = cache(binomial_signatures)


def linear_factor_remainder(coefficients, prime):
    remaining = [coefficient % prime for coefficient in coefficients]
    for root in range(prime):
        while len(remaining) > 1:
            quotient = [remaining[0]]
            for coefficient in remaining[1:]:
                quotient.append((coefficient + root * quotient[-1]) % prime)
            if quotient.pop():
                break
            remaining = quotient
    return remaining


def specht_matrix(n, a):
    return [project_scaled(n, row) for row in a]


def specht_characteristic(n, a, limit=None):
    scale = (n-1)*(n-2)
    result = []
    for degree, coefficient in enumerate(characteristic(specht_matrix(n, a), limit)):
        value, remainder = divmod(coefficient, scale**degree)
        assert not remainder
        result.append(value)
    return result


def irrational_witness(n, shape, a):
    coefficients = specht_characteristic(n, a)
    while not coefficients[-1]:
        coefficients.pop()
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
              59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131)
    for prime in primes:
        residual = linear_factor_remainder(coefficients, prime)
        if len(residual) > 1:
            return dict(shape=shape, coefficients=coefficients, prime=prime, residual=residual)
    return dict(shape=shape, coefficients=coefficients, prime=None)


def rank_one_check(n, shape, v, expected):
    a = matrix(shape, build=build)
    v = project_scaled(n, v)
    assert any(v)
    assert apply(a, v) == [expected*value for value in v]
    coeffs = specht_characteristic(n, a, limit=2)
    assert coeffs == [1, -expected, 0]
    return dict(shape=shape, eigenvalue=expected)


def family_characteristic(n):
    shape = (3, 2, *(1,)*(n-5))
    a = matrix(shape, build=build)
    coeffs = specht_characteristic(n, a, limit=4)
    assert coeffs[-1] == 0 and coeffs[-2] != 0
    pair_index = {pair: j for j, pair in enumerate(pairs(n))}
    rev = [pair_index[n-1-j, n-1-i] for i, j in pairs(n)]
    from math import prod
    assert all(a[i][j] == a[rev[i]][rev[j]] for i in range(len(a)) for j in range(len(a)))
    projection = specht_matrix(n, a)
    trace = -coeffs[1]
    reversed_trace = sum(projection[i][j] for i, j in enumerate(rev))
    scale = (n-1)*(n-2)
    odd, remainder = divmod(scale * trace - reversed_trace, 2 * scale)
    assert not remainder
    tr_even = trace - odd
    plane_det = coeffs[2] - odd*tr_even
    assert coeffs[-2] == -prod((odd, plane_det))
    discriminant = tr_even**2-4*plane_det
    wedge = alternating_block(n, matrix(shape, True, build))
    wedge = [wedge_project_scaled(n, row) for row in wedge]
    wedge_coeffs = characteristic(wedge, limit=4)
    assert wedge_coeffs[-1] == 0 and wedge_coeffs[-2] != 0
    wedge_trace = Fraction(-wedge_coeffs[1], n)
    wedge_even = Fraction(-wedge_coeffs[1]-sum(wedge[i][j] for i, j in enumerate(rev)), 2*n)
    wedge_odd = wedge_trace-wedge_even
    wedge_det = Fraction(wedge_coeffs[2], n**2)-wedge_even*wedge_odd
    assert Fraction(wedge_coeffs[3], n**3) == -wedge_even*wedge_det
    wedge_discriminant = wedge_odd**2-4*wedge_det
    assert wedge_discriminant.denominator == 1
    return dict(n=n, odd=odd, even_trace=tr_even, even_determinant=plane_det,
                discriminant=discriminant, nonsquare=isqrt(discriminant)**2 != discriminant,
                wedge_discriminant=int(wedge_discriminant))


def run_n(n, full=True):
    started = perf_counter()
    cpu_start = process_time()
    shapes = list(partitions(n))
    if n in (4, 5):
        brute = brute_matrices(n, True)
        for shape in shapes:
            formula = matrix(shape, ordered=True, build=build)
            assert formula == brute[shape] == matrix(shape, ordered=True, build=signatures)
    tested = {
        shape: matrix(shape, n <= 7, build)
        for shape in shapes if families(shape) or (len(shape) > 1 and shape[0] > 1)
    }
    construction = perf_counter() - started
    witnesses = []
    controls = 0
    misses = []
    for a, b in combinations(tested, 2):
        same = bool(families(a) & families(b))
        if same and not full:
            continue
        result = witness(tested[a], tested[b], n if n >= 8 else None)
        if same:
            assert result is None, (a, b, result)
            controls += 1
        elif result is not None:
            witnesses.append((a, b, *result))
        else:
            misses.append((a, b))
    commutation_end = perf_counter()
    ordered_fallback = []
    remaining = []
    if n >= 8:
        ordered = {}
        for a, b in misses:
            for shape in (a, b):
                if shape not in ordered:
                    ordered[shape] = matrix(shape, True, build)
            result = witness(ordered[a], ordered[b])
            if result is None:
                remaining.append((a, b))
            else:
                ordered_fallback.append((a, b, *result))
    fallback_end = perf_counter()
    record = dict(n=n, brute_shapes=len(shapes) if n in (4, 5) else 0,
                  module='ordered_pairs' if n <= 7 else 'specht_n_minus_2_2',
                  controls=controls, witnesses=witnesses, misses=misses,
                  ordered_fallback=ordered_fallback, remaining=remaining)
    if full and n <= 9:
        record['irrationality'] = [
            irrational_witness(n, shape, matrix(shape, build=build) if n <= 7 else a)
            for shape, a in tested.items() if not families(shape)
        ]
    if full and 5 <= n <= 7:
        k = n-5
        record['rank_one'] = [
            rank_one_check(n, (3, *(1,)*(n-3)), [j-i for i, j in pairs(n)],
                           (24, 168, 1344)[k]),
            rank_one_check(n, (2, 2, *(1,)*(n-4)), [j-i+i*j for i, j in pairs(n)],
                           (68, 616, 6048)[k]),
        ]
    record['timing_s'] = {
        'construction_wall': construction, 'commutators_wall': commutation_end-started-construction,
        'ordered_fallback_wall': fallback_end-commutation_end, 'total_wall': perf_counter()-started, 'total_cpu': process_time()-cpu_start,
    }
    return record


def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--benchmark', nargs='+', type=int)
    args = parser.parse_args()
    if args.benchmark:
        for n in args.benchmark:
            record = run_n(n, full=False)
            write_json(Path(f'data/benchmark-{n}.json'), record)
            print(n, len(record['witnesses']), len(record['ordered_fallback']), len(record['remaining']), record['timing_s'], flush=True)
        return
    for n in range(4, 10):
        record = run_n(n)
        write_json(Path(f'data/reproduction-{n}.json'), record)
        print(n, len(record['witnesses']), len(record['ordered_fallback']), len(record['remaining']), record['timing_s'], flush=True)
    records = [family_characteristic(n) for n in range(5, 11)]
    assert all(record['nonsquare'] for record in records)
    write_json(Path('data/family-discriminants.json'), records)
    print(records)


if __name__ == '__main__':
    main()
