#!/usr/bin/env python3
"""Count Erdős largest-term pairs by odd-multiplier intervals (exact arithmetic)."""

import argparse
import json
from fractions import Fraction
from math import ceil, floor, isqrt
from pathlib import Path

from census import decision, quotients
from verify import independent_log2, require

Q_MIN = 10**6
ENDPOINT_GUARD = Fraction(1, 4)
ROOT_SCALE = 16


def root_interval(lower, upper):
    scaled_lower = floor(lower * ROOT_SCALE**2)
    scaled_upper = floor(upper * ROOT_SCALE**2)
    left = Fraction(isqrt(scaled_lower), ROOT_SCALE)
    right = Fraction(isqrt(scaled_upper) + 1, ROOT_SCALE)
    require(0 <= right - left <= Fraction(1, 2), 'need more precision at square-root endpoint')
    return left, right


def odd_span(left, right, cap):
    """Return the first and last positive odds in a closed interval and their count."""
    first = max(1, left) | 1
    last = (min(cap, right) - 1) | 1
    return (first, last, (last - first) // 2 + 1) if first <= last else (0, 0, 0)


def odd_bulk(a_root, b_root, cap):
    a_low, a_high = a_root
    b_low, b_high = b_root
    first, last, size = odd_span(floor(a_high + ENDPOINT_GUARD) + 1,
                                 ceil(b_low - ENDPOINT_GUARD) - 1, cap)
    fringe = set()
    for low, high in (a_root, b_root):
        start, end, count = odd_span(ceil(low - ENDPOINT_GUARD), floor(high + ENDPOINT_GUARD), cap)
        require(count <= 1, 'a guard band should contain at most one odd multiplier')
        if count:
            fringe.add(start)
            require(start == end and (not size or start < first or start > last), 'invalid fringe')
    return (first, last, size), sorted(fringe)


def certificate(exponent):
    q_cap = 2 * 10**exponent - 5
    bits = 7 * exponent + 256
    low, high = independent_log2(bits)
    require(Fraction(69314718, 10**8) < low < high < Fraction(69314719, 10**8), 'log constants')
    a_low = 4 * low * (Fraction(25, 12) - 3 * high)
    a_high = 4 * high * (Fraction(25, 12) - 3 * low)
    require(Fraction(1, 100) < a_low < a_high < low / 3 < high / 3 < Fraction(1, 4), 'threshold constants')
    require(2 * 1000**2 < (Q_MIN * Fraction(1, 100) * ENDPOINT_GUARD)**2, 'guard radius')

    # The independent log enclosure is dyadic, so its denominators divide 2**bits.
    scale = 1 << bits
    cf = quotients(int(low * scale), int(high * scale), scale)
    quotient = next(cf)
    require(quotient == 0, 'log has zero integer part')
    p_prev, p, q_prev, q = 1, 0, 0, 1
    rows = []
    for j, a_next in enumerate(cf):
        if q > q_cap:
            stop = j
            break
        if j % 2 == 0 and p > 0 and p % 2 == 0 and q % 2 == 1:
            cap = min(q_cap // q, isqrt((a_next + 1) // 4))
            if q < Q_MIN:
                core = (0, 0, 0)
                fringe = range(1, cap + 1, 2)
            elif cap == 0:
                core = (0, 0, 0)
                fringe = []
            else:
                eta_low = q * (q * low - p)
                eta_high = q * (q * high - p)
                require(0 < eta_low < eta_high, 'need more precision for approximation coefficient')
                a_root = root_interval(a_low / eta_high, a_high / eta_low)
                b_root = root_interval((low / 3) / eta_high, (high / 3) / eta_low)
                core, fringe = odd_bulk(a_root, b_root, cap)
            checks = [[t, decision((t * q + 3) // 2, t * p // 2, low, high)] for t in fringe]
            count = core[2] + sum(outcome == 'pair' for _, outcome in checks)
            rows.append({'j': j, 'digit': a_next, 'cap': cap, 'core': list(core), 'checks': checks, 'count': count})
        p_prev, p, q_prev, q = p, a_next * p + p_prev, q, a_next * q + q_prev
    else:
        raise ValueError('certified continued-fraction prefix stops too early')
    return {'exponent': exponent, 'log_bits': bits, 'stop_index': stop, 'rows': rows,
            'count': sum(row['count'] for row in rows)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('exponents', type=int, nargs='+')
    parser.add_argument('--output-dir', type=Path)
    args = parser.parse_args()
    for exponent in args.exponents:
        require(exponent >= 1, 'exponent must be positive')
        cert = certificate(exponent)
        rows = cert['rows']
        tested = sum(len(row['checks']) for row in rows)
        bulk = sum(row['core'][2] for row in rows)
        candidates = sum((row['cap'] + 1) // 2 for row in rows)
        occupied = sum(row['count'] > 0 for row in rows)
        print(f"10^{exponent}: stop={cert['stop_index']}; parity rows={len(rows)}; "
              f"occupied={occupied}; quarter-cap trials={candidates}; exact sign checks={tested}; "
              f"bulk positives={bulk}; pairs={cert['count']}")
        if args.output_dir is not None:
            path = args.output_dir / f'bulk-{exponent}.json'
            path.write_text(json.dumps(cert, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
