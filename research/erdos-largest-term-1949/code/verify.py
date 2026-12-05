#!/usr/bin/env python3
"""Replay the census without importing its generator; uses only integer/rational ops."""
import argparse
import csv
import json
from fractions import Fraction
from itertools import zip_longest
from math import gcd, isqrt
from pathlib import Path
import sys

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def require(pred, reason):
    if not pred:
        raise ValueError(reason)


def independent_log2(bits):
    # log(2) = log(3/2)+log(4/3) = 2*atanh(1/5)+2*atanh(1/7).
    unit = 1 << bits
    terms = (bits + 3) // 4  # 5**(2*terms) > 2**bits
    lower = 0
    for b in (5, 7):
        d = b
        for k in range(terms):
            lower += (2*unit) // ((2*k+1)*d)
            d *= b*b
        # Tail < 2/(d*(1-b**(-2))); this is < one fixed-point unit.
        require(2*unit*b*b < d*(b*b-1), 'log(2) tail too large')
    return Fraction(lower, unit), Fraction(lower+2*terms+2, unit)


def first_ineq(q, twice_n, low, high):
    # n log((m-1)/(m-2)) = (2n/q) * sum_{i>=0} q**(-2i)/(2i+1).
    w = Fraction(1, q*q)
    base = Fraction(twice_n, q)
    lo = base*(1+w/3)
    hi = lo+base*w*w/(5*(1-w))
    if lo >= high:
        return True
    if hi <= low:
        return False
    raise ValueError('ambiguous largest-term inequality')


def second_ineq(m, n, low, high):
    # After multiplying by ell>0, sign of delta-(25/12-3ell+c/m)
    # is sign of 3ell^2 + A ell - mn. It is increasing here (A>0).
    base = Fraction(m*(2*m-3), 2) - Fraction(25, 12)
    left = base - Fraction(116, m)
    right = base + Fraction(87, m)
    require(left > 0, 'polynomial monotonicity')
    if (3*low+left)*low >= m*n:
        return True
    if (3*high+right)*high <= m*n:
        return False
    raise ValueError('ambiguous power-sum inequality')


def replay(exponent, cert, table):
    e = exponent
    cutoff = 10**e
    Q = 2*cutoff-5
    require(cert['cutoff_exponent'] == e and int(cert['q_cap']) == Q, 'cutoff mismatch')
    low, high = independent_log2(7*e+256)
    decimal = 10**cert['log_scale_exponent']
    require(Fraction(int(cert['log_lower']), decimal) <= low < high <=
            Fraction(int(cert['log_upper']), decimal), 'stored log enclosure')
    a = cert['cf']
    require(len(a) >= 3 and a[0] == 0 and all(type(z) is int and z > 0 for z in a[1:]), 'quotient syntax')
    # Convert every prefix to a convergent, then check the *whole* prefix
    # by putting our independent enclosure inside the last CF cylinder.
    v = [(0, 1)]
    p0, q0 = 1, 0
    for z in a[1:]:
        p, q = v[-1]
        v.append((z*p+p0, z*q+q0))
        p0, q0 = p, q
    p, q = v[-1]
    edges = sorted([Fraction(p, q), Fraction(p+p0, q+q0)])
    require(edges[0] < low < high < edges[1], 'CF cylinder check')
    require(v[-2][1] <= Q < q, 'stopping denominator is not first past Q')
    require(cert['stop_index'] == len(a)-1 and int(cert['stop_q']) == q, 'stopping metadata')
    require(high < Fraction(25,36), 'analytic multiplier bound needs log(2)<25/36')
    expected, got = [], []
    small = []
    stricter = 0
    counts = {'first-fails': 0, 'second-fails': 0, 'pair': 0}
    for j, (p, q) in enumerate(v[:-1]):
        if j % 2 or p <= 0 or p % 2 or q % 2 == 0:
            continue
        require(gcd(p,q) == 1, 'nonreduced convergent')
        t = 1
        outcomes = []
        # Check completeness directly (no square root and no cap used to generate).
        while t*q <= Q and 2*t*t < a[j+1]+2:
            m, n = (t*q+3)//2, t*p//2
            require(3 <= m < cutoff and n >= 1, 'domain')
            if m < 100_000:
                small.append((m,n))
                if 2*(m-2)**n >= (m-1)**n:
                    outcome = 'first-fails'
                elif sum(k**n for k in range(1,m)) <= m**n:
                    outcome = 'second-fails'
                else:
                    outcome = 'pair'
            elif not first_ineq(t*q, 2*n, low, high):
                outcome = 'first-fails'
            elif not second_ineq(m, n, low, high):
                outcome = 'second-fails'
            else:
                outcome = 'pair'
            counts[outcome] += 1
            if 4*t*t < a[j+1]+2:
                stricter += 1
            else:
                require(outcome != 'pair', 'stronger quarter-cap missed a pair')
            if outcome == 'pair':
                got.append((m,n,j,t))
            outcomes.append(outcome)
            t += 2
        cap = min(Q//q, isqrt((a[j+1]+1)//2))
        require(t-2 <= cap < t, 'stored cap must yield exactly the tested odds')
        expected.append([j, cap, outcomes])
    require(expected == cert['rows'], 'coverage or sign log mismatch')
    got.sort()
    require(len(got)==len({(m,n) for m,n,_,_ in got}), 'duplicate pairs')
    with table.open(newline='') as f:
        reader = csv.reader(f, delimiter='\t')
        require(next(reader) == ['m','n','j','t'], 'TSV header')
        for i, (line, sol) in enumerate(zip_longest(reader, got), start=2):
            require(line is not None and sol is not None and tuple(map(int,line)) == sol,
                    f'TSV mismatch on line {i}')
    print(f'PASS 10^{e}: j_stop={len(a)-1}; {len(expected)} parity rows; {sum(counts.values())} candidates; {counts}; quarter-cap={stricter}; small={small}')
    return got


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('exponents', nargs='+', type=int)
    parser.add_argument('--data', type=Path, default=Path('data'))
    args = parser.parse_args()
    prev = None
    for e in sorted(set(args.exponents)):
        require(e >= 1, 'exponent must be positive')
        stem = args.data / f'census-{e}'
        pairs = replay(e, json.loads(stem.with_suffix('.json').read_text()), stem.with_suffix('.tsv'))
        if prev:
            old_e, old_pairs = prev
            require([p for p in pairs if p[0] < 10**old_e] == old_pairs, 'nested census mismatch')
            print(f'PASS nested census: {len(pairs)-len(old_pairs)} additional pairs from 10^{old_e} to 10^{e}')
        prev = (e, pairs)


if __name__ == '__main__':
    main()
