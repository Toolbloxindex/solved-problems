#!/usr/bin/env python3
"""Collect order-eight fits with distinct positive-order quantum parameters."""

import argparse
import concurrent.futures
import json
from pathlib import Path
import subprocess

PRIME = 65537


def fibre(k, evaluator, interpolator, prime, generator):
    stride = 2 if prime == PRIME else 6
    a = pow(generator, stride*k+1, prime)
    q = pow(a, -4, prime)
    assert pow(q, (prime-1)//8, prime) == prime-1
    colors = subprocess.check_output([evaluator, '77', str(a), '640', 'fast'])
    fit = json.loads(subprocess.check_output(
        [interpolator, str(a), '4', '8', '600', '32', 'coefficients'], input=colors))
    candidates = [row['entries'] for row in fit['basis']
                  if row['degree'] == 59 and row['holdout_errors'] == 0]
    return {'k': k, 'q': q, 'A': a, 'coefficients': candidates[0] if len(candidates) == 1 else None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('evaluator')
    parser.add_argument('interpolator')
    parser.add_argument('output', type=Path)
    parser.add_argument('count', type=int)
    parser.add_argument('--workers', type=int, default=2, choices=range(1, 5))
    parser.add_argument('--prime', type=int, default=PRIME)
    parser.add_argument('--generator', type=int, default=3)
    args = parser.parse_args()
    existing = set()
    if args.output.exists():
        existing = {json.loads(line)['k'] for line in args.output.read_text().splitlines()}
    pending = [k for k in range(args.count) if k not in existing]
    with args.output.open('a', buffering=1) as output:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            futures = {pool.submit(fibre, k, args.evaluator, args.interpolator, args.prime, args.generator): k for k in pending}
            for future in concurrent.futures.as_completed(futures):
                result = future.result()
                output.write(json.dumps(result, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
