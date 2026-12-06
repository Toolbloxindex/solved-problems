#!/usr/bin/env python3
"""Bound the cleared Newton remainder and drive its exact CRT certificate."""

import argparse
from dataclasses import dataclass
import json
from math import comb, isqrt, prod
from pathlib import Path
import subprocess

from check_habiro_bridge77 import bridge, direct_bridge, exact_structure, read_operator, specialize


LOW, HIGH = -29, 4
ORDER = 6
FACTORIAL = HIGH - LOW


@dataclass(frozen=True)
class Box:
    qlo: int
    qhi: int
    vlo: int
    vhi: int
    norm: int

    def __mul__(self, other):
        return Box(self.qlo + other.qlo, self.qhi + other.qhi,
                   self.vlo + other.vlo, self.vhi + other.vhi, self.norm * other.norm)

    def __add__(self, other):
        return Box(min(self.qlo, other.qlo), max(self.qhi, other.qhi),
                   min(self.vlo, other.vlo), max(self.vhi, other.vhi), self.norm + other.norm)


def box(terms):
    return Box(min(a for a, b, c in terms), max(a for a, b, c in terms),
               min(b for a, b, c in terms), max(b for a, b, c in terms),
               sum(abs(c) for a, b, c in terms))


def divide_jones(rows):
    """Cancel 1-q^i Q by exact synthetic division in Q over Z[q]."""
    result = []
    for i, row in enumerate(rows):
        coeffs = [{} for _ in range(60)]
        for a, b, c in row:
            assert a >= 0 and 0 <= b < len(coeffs) and a not in coeffs[b]
            coeffs[b][a] = c
        for b in range(1, 60):
            for a, c in coeffs[b-1].items():
                coeffs[b][a+i] = coeffs[b].get(a+i, 0) + c
        assert not any(coeffs[-1].values())
        result.append([(a, b, c) for b, column in enumerate(coeffs[:-1])
                       for a, c in sorted(column.items()) if c])
    return result


def summands():
    for d in range(LOW, HIGH+1):
        for j in range(-4, 5):
            for u in range(j-d+1):
                yield d, j, u


def ratio_factors(d, j, u):
    difference = j+d-1
    pivot = 2-u
    if difference < 0:
        return (), range(pivot+difference+1, pivot+1)
    return range(pivot+1, pivot+difference+1), ()


def bridge_bound(divided):
    factors = sorted({a for d, j, u in summands() for a in ratio_factors(d, j, u)[1]})
    assert factors == list(range(factors[0], factors[-1]+1))
    row = {}
    for d, j, u in summands():
        # x=q^(1-u)V and the input to the divided Jones polynomial is q^(-3-u)V.
        bounds = box([(a-(3+u)*b, b, c) for a, b, c in divided[j+4]])
        exponent = -(1-u+j)*d+u*(u+1)//2-29*(1-u)
        bounds *= Box(exponent, exponent, -29-j-d, -29-j-d, 1)
        bounds *= Box(min(0, 2*(1-u)), max(0, 2*(1-u)), 0, 2, 4)
        # (q;q)_33 divided by the two factorials is a Gaussian binomial times
        # the leftover 33-(j-d) binomial factors. The Gaussian norm is binom(j-d,u).
        lower_factorial = j-d-u
        degree = (FACTORIAL*(FACTORIAL+1)-u*(u+1)-lower_factorial*(lower_factorial+1))//2
        bounds *= Box(0, degree, 0, 0, comb(j-d, u)*2**(FACTORIAL-j+d))
        numerator, denominator = ratio_factors(d, j, u)
        for a in [*numerator, *(a for a in factors if a not in denominator)]:
            bounds *= Box(min(a, 0), max(a, 0), 0, 2, 2)
        row[d] = row[d]+bounds if d in row else bounds
    return row, factors


def remainder_bound(row, habiro):
    row = dict(row)
    for d in range(HIGH, LOW+ORDER-1, -1):
        shift = d-ORDER+1
        coeffs = [box([(a+shift*b, b, c) for a, b, c in column]) for column in habiro]
        lead = row.pop(d)
        row = {e: bounds*coeffs[-1] for e, bounds in row.items()}
        for i in range(ORDER):
            e = d-ORDER+i
            row[e] += lead*coeffs[i]
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('helper', type=Path, nargs='?')
    parser.add_argument('--prime-limit', type=int, help='limit to this many primes for a partial replay')
    parser.add_argument('--shift', type=int, default=0, help='skip this many leading primes for a partial replay')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--smoke', action='store_true', help='run a small grid and one corrupted-input control')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    jones = read_operator(root/'data/stage2-candidate77.json')
    habiro = read_operator(root/'data/stage3-habiro77.json')
    exact_structure(jones)
    divided = divide_jones(jones)
    for i, row in enumerate(divided):
        expected = {(a, b): c for a, b, c in jones[i]}
        actual = {}
        for a, b, c in row:
            actual[a, b] = actual.get((a, b), 0) + c
            actual[a+i, b+1] = actual.get((a+i, b+1), 0) - c
        assert {k: c for k, c in actual.items() if c} == expected
    print('Divided Jones coefficient counts:', list(map(len, divided)), flush=True)
    row, factors = bridge_bound(divided)
    final = remainder_bound(row, habiro)
    qspan = max(b.qhi-b.qlo for b in final.values())
    vspan = max(b.vhi-b.vlo for b in final.values())
    height = max(b.norm for b in final.values())
    print(f'Cleared remainder bounds: q-span {qspan}, V-span {vspan}, coefficient norm < 2^{height.bit_length()}.', flush=True)
    print(f'Common V factors: 1-V²q^a for {factors[0]} <= a <= {factors[-1]}.', flush=True)
    if args.helper:
        from concurrent.futures import ThreadPoolExecutor
        primes = []
        value = 2**31-1
        while prod(primes) <= height:
            if all(value % d for d in range(3, 1+isqrt(value), 2)):
                primes.append(value)
            value -= 2
        assert 1 <= args.jobs <= 6
        rows = divided+habiro
        payload = '\n'.join(str(len(row))+' '+ ' '.join(' '.join(map(str, term)) for term in row)
                            for row in rows)+'\n'
        primes_to_check = primes[args.shift:]
        if args.prime_limit is not None:
            primes_to_check = primes_to_check[:args.prime_limit]

        def run(prime):
            cmd = ['nice', '-n', '10', str(args.helper.resolve()), str(prime), str(qspan+1),
                   str(vspan+1), str(factors[0]), str(factors[-1])]
            result = subprocess.run(cmd, input=payload, text=True, capture_output=True)
            if result.returncode:
                raise ValueError(f'grid failed at prime {prime}: {result.stderr.strip()}')
            return result.stdout.strip()

        if args.smoke:
            prime = 65537
            q = pow(3, -4, prime)
            original = specialize(jones, q, prime)
            for h in (33, 40):
                assert bridge(original, q, pow(q, h, prime), prime) == direct_bridge(original, q, h, prime)
            print('The product formula agrees with direct divided differences at h=33 and h=40.')
            cmd = ['nice', '-n', '10', str(args.helper.resolve()), '65537', '3', '5',
                   str(factors[0]), str(factors[-1])]
            print(subprocess.run(cmd, input=payload, text=True, capture_output=True, check=True).stdout.strip())
            changed = payload.split()
            changed[3] = str(int(changed[3])+1)
            check = subprocess.run(cmd, input=' '.join(changed), text=True, capture_output=True)
            assert check.returncode == 1 and 'nonzero remainder' in check.stderr
            print('Changing one divided Jones coefficient produced a nonzero grid remainder.')
            return

        with ThreadPoolExecutor(max_workers=args.jobs) as executor:
            for message in executor.map(run, primes_to_check):
                print(message, flush=True)
        modulus = prod(primes_to_check)
        print(f'Product of the {len(primes_to_check)} checked primes has {modulus.bit_length()} bits.', flush=True)
        if modulus > height:
            print('Certified all six rational remainder coefficients over Q(q,V).', flush=True)
        else:
            print('Partial prime run. The CRT height requirement remains.', flush=True)


if __name__ == '__main__':
    main()
