#!/usr/bin/env python3
"""Check exact Jones reciprocity and test a finite-band Newton-basis bridge."""

import argparse
from collections import defaultdict
from functools import cache
import json
from pathlib import Path


LOW, HIGH = -29, 4


def read_operator(path):
    return json.loads(path.read_text())['coefficients_by_shift']


def lift(first, second):
    p, r = 65537, 786433
    inv = pow(p, -1, r)
    terms = []
    for left, right in zip(first, second, strict=True):
        a, b = [{(k, e): 8*c for k, e, c in row} for row in (left, right)]
        row = []
        for k, e in sorted(a.keys() | b.keys()):
            c = a.get((k, e), 0) % p
            c += p * ((b.get((k, e), 0) - c) * inv % r)
            if c > p*r//2:
                c -= p*r
            if c:
                row.append([k, e, c])
        terms.append(row)
    return terms


def exact_structure(operator):
    assert len(operator) == 9 and all(0 <= e <= 59 for row in operator for _, e, _ in row)
    for j, row in enumerate(operator):
        opposite = {(236+k-8*e, 59-e): c for k, e, c in operator[8-j]}
        assert {(k, e): c for k, e, c in row} == opposite
        at_zero_color = defaultdict(int)
        for k, e, c in row:
            at_zero_color[k-j*e] += c
        assert not any(at_zero_color.values())


def exact_habiro_specializations(operator):
    for row, expected in ((operator[0], (53, 14, 8)), (operator[-1], (50, 14, 8))):
        peak = max(row, key=lambda term: term[:2])
        assert tuple(peak) == expected
        assert all(k <= peak[0] and e <= peak[1] for k, e, _ in row)
        assert sum((k, e) == tuple(peak[:2]) for k, e, _ in row) == 1
    at_one = [sum(c for _, _, c in row) for row in operator]
    alexander_reversed = [1, -1, 1]
    quotient = [0, -1, -1, 2, -1]
    product = [0] * len(at_one)
    for i, a in enumerate(alexander_reversed):
        for j, b in enumerate(quotient):
            product[i+j] += a*b
    assert at_one == product


def specialize(operator, q, prime):
    polynomials = []
    for row in operator:
        polynomial = [0] * (1 + max(e for _, e, _ in row))
        for k, e, c in row:
            polynomial[e] += pow(q, k, prime) * c
        polynomials.append([value % prime for value in polynomial])
    return polynomials


def evaluate(poly, point, prime):
    result = 0
    for coefficient in reversed(poly):
        result = (point * result + coefficient) % prime
    return result


def bridge(polynomials, q, v, prime):
    @cache
    def qpower(k):
        return pow(q, k, prime)

    @cache
    def vpower(k):
        return pow(v, k, prime)

    factorial = [1]
    for u in range(1, HIGH-LOW+1):
        factorial.append(factorial[-1]*(1-qpower(u)) % prime)

    @cache
    def factorial_ratio(difference, u):
        # (q;q)_(m+h+1+difference)/(q;q)_(m+h+1), m=h+1-u.
        exponent = 2-u
        terms = range(1, difference+1) if difference >= 0 else range(difference+1, 1)
        value = 1
        for i in terms:
            value = value * (1-v*v*qpower(exponent+i)) % prime
        return value if difference >= 0 else pow(value, -1, prime)

    @cache
    def coefficient(j, u):
        x = v*qpower(1-u) % prime  # q^m
        value = evaluate(polynomials[j+4], x*qpower(-4) % prime, prime)
        # Center Q-degree and cancel the reciprocal factor 1+x.
        return value * pow(x, -29, prime) * pow(1+x, -1, prime) % prime

    result = []
    for d in range(LOW, HIGH+1):
        value = 0
        for j in range(-4, 5):
            for u in range(j-d+1):
                x = v*qpower(1-u) % prime
                denominator = (1-x*qpower(j))*factorial[u]*factorial[j-d-u] % prime
                exponent = -(1-u+j)*d+u*(u+1)//2
                numerator = (coefficient(j, u)*(-1)**u*vpower(-j-d)*qpower(exponent)
                             * (1-x)*(1-x*x)*factorial_ratio(j+d-1, u))
                value += numerator * pow(denominator, -1, prime)
        result.append(value % prime)
    return result


def direct_bridge(polynomials, q, h, prime):
    """Use the original Newton basis and the divided-difference definition."""
    @cache
    def x(n):
        return (pow(q, n, prime)+pow(q, -n, prime)) % prime

    @cache
    def sigma(k, n):
        if not k:
            return 1
        return sigma(k-1, n)*(x(n)-x(k)) % prime

    answer = []
    for d in range(LOW, HIGH+1):
        total = 0
        for m in range(1, h+2):
            denominator = 1
            for i in range(1, h+2):
                if i != m:
                    denominator = denominator*(x(m)-x(i)) % prime
            q_m = pow(q, m, prime)
            numerator = sum(evaluate(polynomials[j+4], pow(q, m-4, prime), prime)*sigma(h+d, m+j)
                            for j in range(-4, 5))
            total += numerator*pow(denominator*(1+q_m) % prime, -1, prime)*pow(q_m, -29, prime)
        answer.append(total % prime)
    return answer


def remainder(row, habiro, q, v, prime):
    """Reduce the bridge to the six freely specified cyclotomic values."""
    result = list(row)
    for d in range(HIGH, LOW+5, -1):
        start = d-6
        point = v*pow(q, start+1, prime) % prime
        coefficients = [evaluate(polynomial, point, prime) for polynomial in habiro]
        multiplier = result[d-LOW]*pow(coefficients[-1], -1, prime) % prime
        for j, coefficient in enumerate(coefficients):
            index = start+j-LOW
            result[index] = (result[index] - multiplier*coefficient) % prime
    assert not any(result[6:])
    return result[:6]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('jones', type=Path)
    parser.add_argument('habiro_first', type=Path)
    parser.add_argument('habiro_second', type=Path)
    parser.add_argument('habiro_lifted', type=Path)
    args = parser.parse_args()
    jones = read_operator(args.jones)
    habiro = lift(read_operator(args.habiro_first), read_operator(args.habiro_second))
    exact_structure(jones)
    assert len(habiro) == 7 and sum(map(len, habiro)) == 1079
    assert [row for row in habiro[3] if row[1] == 17] == [[60, 17, 4], [61, 17, 4], [62, 17, 8]]
    exact_habiro_specializations(habiro)
    args.habiro_lifted.write_text(json.dumps({'status': 'interpolated candidate',
                                              'index': 'F(n)=C(n-1), Y=q^n',
                                              'coefficients_by_shift': habiro}, separators=(',', ':'))+'\n')
    print('Exact reciprocity and all nine zero-color coefficient identities passed.')
    print('Cyclotomic endpoints are nonsingular at all positive colors. Alexander test at q=1 passed.')
    print('Cyclotomic candidate height:', max(abs(c) for row in habiro for _, _, c in row))
    for prime, brackets in ((65537, (3, 27, 243)), (786433, (10, 10000000 % 786433)),
                             (1179649, (19, pow(19, 7, 1179649)))):
        tests = 0
        for bracket in brackets:
            q = pow(bracket, -4, prime)
            p, h = specialize(jones, q, prime), specialize(habiro, q, prime)
            for newton_index in (33, 40):
                v = pow(q, newton_index, prime)
                assert bridge(p, q, v, prime) == direct_bridge(p, q, newton_index, prime)
            for v in range(2, 24):
                try:
                    row = bridge(p, q, v, prime)
                    reduced = remainder(row, h, q, v, prime)
                except ValueError:
                    continue  # poles of the test or of the forward H step
                if any(reduced):
                    raise ValueError(f'nonzero bridge remainder at p={prime}, q={q}, v={v}: {reduced}')
                tests += 1
        assert tests >= 20
        print(f'p={prime}: {tests} held-out bridge evaluations with six zero residuals each.')


if __name__ == '__main__':
    main()
