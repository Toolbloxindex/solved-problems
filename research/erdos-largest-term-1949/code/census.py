#!/usr/bin/env python3
"""Generate an exact finite census and a compact certificate (stdlib only)."""
import argparse
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path
import sys

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def log2_fixed(digits):
    scale = 10**digits
    k = (11 * digits + 9) // 10
    power = 3
    lo = 0
    for i in range(k):
        lo += 2 * scale // ((2*i + 1) * power)
        power *= 9
    # Geometric upper bound for the neglected tail, ignoring its (2i+1).
    if 18 * scale >= 8 * power:
        raise ArithmeticError('tail bound exceeds fixed-point unit')
    return scale, lo, lo + k + 1, k


def quotients(lo, hi, scale):
    a, b, c, d = lo, scale, hi, scale
    while b and d:
        u, v = a // b, c // d
        if u != v:
            break
        yield u
        a, b, c, d = b, a % b, d, c % d


def decision(m, n, L, U):
    if m < 100_000:
        if 2 * pow(m-2, n) >= pow(m-1, n):
            return 'first-fails'
        # At the tested cutoffs there are no small candidates reaching here.
        return 'pair' if sum(pow(k, n) for k in range(1, m)) > pow(m, n) else 'second-fails'
    d_lo = F(m*(2*m-3), 2) - m*n/L
    d_hi = F(m*(2*m-3), 2) - m*n/U
    # |G_i| <= 1/i, hence for i>=3 also <= 1/3 (Gregory series).
    x = F(1, m-1)
    h_lo = m*x / 12
    h_hi = h_lo + m*x*x / (3*(1-x))
    if d_lo >= h_hi:
        return 'first-fails'
    if d_hi > h_lo:
        raise ArithmeticError(f'Unresolved first sign at {(m, n)}')
    gamma_lo = F(25, 12) - 3*U - F(87, m)
    gamma_hi = F(25, 12) - 3*L + F(116, m)
    if d_lo >= gamma_hi:
        return 'pair'
    if d_hi <= gamma_lo:
        return 'second-fails'
    raise ArithmeticError(f'Unresolved second sign at {(m, n)}')


def census(e):
    Q = 2 * 10**e - 5  # largest possible 2m-3 under strict cutoff
    d = 2*e + 80
    scale, low, high, k = log2_fixed(d)
    L, U = F(low, scale), F(high, scale)
    if not (0 < L < U < F(25, 36)):
        raise ArithmeticError('cannot justify multiplier bound')
    cf = quotients(low, high, scale)
    aout, rows, pairs = [], [], []
    pprev, p = 1, 0
    qprev, q = 0, 1
    a = next(cf)
    if a != 0:
        raise ArithmeticError('unexpected integer part')
    for j, a_next in enumerate(cf):
        aout.append(a)
        if q > Q:
            break
        if j % 2 == 0 and p > 0 and p % 2 == 0 and q % 2 == 1:
            # t^2 < (a_next+2)/2 iff t^2 <= floor((a_next+1)/2).
            cap = min(Q//q, isqrt((a_next+1)//2))
            outcomes = []
            for t in range(1, cap+1, 2):
                m, n = (t*q+3)//2, t*p//2
                verdict = decision(m, n, L, U)
                outcomes.append(verdict)
                if verdict == 'pair':
                    pairs.append((m, n, j, t))
            rows.append([j, cap, outcomes])
        pprev, p = p, a_next*p+pprev
        qprev, q = q, a_next*q+qprev
        a = a_next
    else:
        raise ArithmeticError('not enough certified quotients')
    pairs.sort()
    return dict(cutoff_exponent=e, log_scale_exponent=d, log_terms=k,
                log_lower=str(low), log_upper=str(high), q_cap=str(Q),
                stop_index=len(aout)-1, stop_q=str(q), cf=aout, rows=rows), pairs


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('exponent', type=int)
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    if args.exponent < 1:
        ap.error('exponent must be positive')
    cert, pairs = census(args.exponent)
    if args.output:
        base = args.output
        base.with_suffix('.json').write_text(json.dumps(cert, indent=2) + '\n')
        with base.with_suffix('.tsv').open('w') as out:
            out.write('m\tn\tj\tt\n')
            for row in pairs:
                out.write('\t'.join(map(str, row)) + '\n')
    rows = cert['rows']
    print(f"10^{args.exponent}: stop j={cert['stop_index']} (q has {len(cert['stop_q'])} digits); "
          f"{len(rows)} parity-compatible positive convergents; "
          f"{sum(len(row[2]) for row in rows)} candidates; {len(pairs)} pairs")


if __name__ == '__main__':
    main()
