"""Check coverage in independently generated integer and finite-field logs."""

import argparse
import ast
import re
from math import isqrt
from pathlib import Path


CASES = {19: (7, 11), 31: (5, 37), 37: (11, 47, 73), 49: (2, 19, 31, 79)}


def verify_integer(path):
    seen = set()
    for match in re.finditer(
        r'^order=(\d+) weights=(\([^\n]*\)) period-value norms=(\[[^\n]*\])\n'
        r'(?:primes removed from residuals=\(([^\n]*)\)\n)?'
        r'nonconstant initial strings=(\d+) eliminated by position=(\[[^\n]*\])\n'
        r'residuals and frequencies=(\[[^\n]*\])$', path.read_text(), re.M,
    ):
        raw_n, _, norms, omitted, count, eliminated, residuals = match.groups()
        n = int(raw_n)
        seen.add(n)
        assert omitted is None or ast.literal_eval(f'({omitted})') == (n,)
        norms = ast.literal_eval(norms)
        eliminated = ast.literal_eval(eliminated)
        residuals = ast.literal_eval(residuals)
        assert len(norms) == (n - 1) // 6
        assert int(count) == len(norms)**6 - 1
        assert sum(c for _, c in eliminated + residuals) == int(count)
        used = set()
        for value in [*norms, *(r for r, _ in residuals)]:
            assert value > 0
            for prime in CASES[n]:
                while value % prime == 0:
                    used.add(prime)
                    value //= prime
            assert value == 1, (n, value)
        assert used == set(CASES[n])
        print(f'{n}: {count} integer initial strings, residual primes {CASES[n]}')
    assert seen == set(CASES) - {49}


def prime_divisors_in(values, primes):
    found = set()
    for value in values:
        assert value > 0
        for prime in primes:
            assert all(prime % d for d in range(2, isqrt(prime) + 1))
            while value % prime == 0:
                value //= prime
                found.add(prime)
        assert value == 1, value
    return found


def verify_square(path):
    match = re.fullmatch(
        r'order=49 weights=\(([^\n]*)\) period-value norms=(\[[^\n]*\])\n'
        r'primes removed from residuals=\(([^\n]*)\)\n'
        r'normalized nonconstant strings=(\d+) affine representatives=(\d+)\n'
        r'eliminated by position=(\[[^\n]*\])\n'
        r'residuals and frequencies=(\[[^\n]*\])\n', path.read_text(),
    )
    assert match is not None
    weights, norms, excluded, normalized, representatives, eliminated, residuals = match.groups()
    assert ast.literal_eval(f'({weights})') == (1, 18, 30)
    assert ast.literal_eval(f'({excluded})') == (2, 7, 79)
    assert int(normalized) == (8**7 - 8) // 7
    # Burnside: identity, six translations and multipliers of orders 2, 3, 6.
    # A nontrivial label rotation allows eight choices only on a 7-cycle.
    fixed = 8**7 + 6*8 + 7*8**4 + 14*8**3 + 14*8**2 + 6*(36 + 6*8)
    assert int(representatives) == fixed // (42*7) - 2 == 7258
    eliminated = ast.literal_eval(eliminated)
    residuals = ast.literal_eval(residuals)
    assert sum(count for _, count in eliminated + residuals) == 7258
    assert prime_divisors_in(ast.literal_eval(norms), (2, 79)) == {2, 79}
    assert prime_divisors_in([r for r, _ in residuals], (19, 31, 16073)) == {19, 31, 16073}
    assert 16073 % 49 == 1
    print('49: 7,258 affine representatives, residual primes (2, 19, 31, 79, 16073)')
    print('49: characteristic 16073 excluded by its residue 1 modulo 49')


def verify_fields(path):
    rows = {}
    for match in re.finditer(
        r'order=(\d+) char=(\d+) degree=(\d+) allowed=(\d+) initial=(\d+) rejected=\s*'
        r'(.*?) survivors=(\d+)', path.read_text(), re.S,
    ):
        n, ell, degree, allowed, initial = map(int, match.groups()[:5])
        histogram = ast.literal_eval(match[6].strip())
        assert sum(count for _, count in histogram) + int(match[7]) == initial
        assert int(match[7]) == 0
        assert pow(ell, degree, 3*n) == 1
        assert initial == (n - 1) // 3 * allowed**2
        assert (n, ell) not in rows
        rows[n, ell] = initial
    assert set(rows) == {(n, ell) for n, primes in CASES.items() for ell in primes}
    for n, ell in sorted(rows):
        print(f'{n} in characteristic {ell}: {rows[n, ell]} initial triples of trace pairs, zero survivors')
    print(f'{sum(rows.values())} initial triples in total, zero survivors')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--integer', type=Path, default=Path('data/stage2-integer.txt'))
    parser.add_argument('--square', type=Path, default=Path('data/stage2-square.txt'))
    parser.add_argument('--fields', type=Path, default=Path('data/stage2-fields.txt'))
    args = parser.parse_args()
    verify_integer(args.integer)
    verify_square(args.square)
    verify_fields(args.fields)
