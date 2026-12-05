#!/usr/bin/env python3
"""Independently enumerate every pair and compare with the stored bulk certificates."""

import argparse
import csv
import json
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import sys

from stage2_bulk import certificate, odd_bulk, root_interval

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'redteam'))
from independent import check_expansion_constants, scan_large, scan_small


def compact_pairs(cert):
    pairs = []
    for row in cert['rows']:
        first, last, size = row['core']
        core = list(range(first, last + 1, 2)) if size else []
        assert len(core) == size
        successes = [t for t, outcome in row['checks'] if outcome == 'pair']
        odd_multipliers = core + successes
        assert len(set(odd_multipliers)) == row['count']
        assert all(0 < t <= row['cap'] and t % 2 for t in odd_multipliers)
        pairs.extend((row['j'], t) for t in odd_multipliers)
    assert len(pairs) == cert['count']
    return sorted(pairs)


def check_boundaries():
    # Deliberately centre a guard band on an odd integer, clip a core at an
    # even cutoff, and ensure the arithmetic can handle a huge digit interval.
    a_root = (Fraction(3), Fraction(3))
    b_root = (Fraction(11), Fraction(11))
    assert odd_bulk(a_root, b_root, 11) == ((5, 9, 3), [3, 11])
    assert odd_bulk(a_root, b_root, 8) == ((5, 7, 2), [3])
    assert odd_bulk(a_root, b_root, 2) == ((0, 0, 0), [])
    huge = 10**80
    b_root = root_interval(Fraction(huge**2), Fraction(huge**2))
    assert odd_bulk(a_root, b_root, huge) == ((5, huge - 1, huge // 2 - 2), [3])
    print('PASS guard bands, clipped and empty intervals, and 80-digit bulk endpoint', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-largest-tsv', type=Path)
    args = parser.parse_args()
    check_boundaries()
    check_expansion_constants()
    scan_small()
    previous = []
    for exponent in (399, 1000, 3000):
        cert_path = ROOT / 'data' / 'stage2' / f'bulk-{exponent}.json'
        cert = json.loads(cert_path.read_text())
        assert cert == certificate(exponent)
        pairs = scan_large(exponent)
        assert compact_pairs(cert) == sorted((j, t) for _, _, j, t in pairs)
        assert pairs[:len(previous)] == previous
        if exponent < 3000:
            with (ROOT / 'data' / f'census-{exponent}.tsv').open(newline='') as src:
                rows = csv.reader(src, delimiter='\t')
                assert next(rows) == ['m', 'n', 'j', 't']
                assert [tuple(map(int, row)) for row in rows] == pairs
        previous = pairs
    if args.write_largest_tsv is not None:
        with args.write_largest_tsv.open('w', newline='') as out:
            writer = csv.writer(out, delimiter='\t', lineterminator='\n')
            writer.writerow(('m', 'n', 'j', 't'))
            writer.writerows(previous)
    counts = Counter(j for _, _, j, _ in previous)
    by_j = defaultdict(list)
    for m, n, j, t in previous:
        by_j[j].append((m, n, t))
    _, _, first_j, first_t = previous[130]
    _, _, final_j, final_t = previous[-1]
    print(f'PASS all exact rows and nested cutoffs. New interval: {len(previous)-130} pairs; '
          f'first (j,t)=({first_j},{first_t}); last (j,t)=({final_j},{final_t})')
    print(f'{len(counts)} occupied convergents; {sum(t > 1 for _, _, _, t in previous)} nonprimitive pairs; '
          f'largest group size {max(counts.values())}')
    print(f'Historical noninjectivity witness j=108: {by_j[108]}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    main()
