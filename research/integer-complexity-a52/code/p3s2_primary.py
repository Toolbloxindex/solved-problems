"""Record the Stage 1 generator and normalized search as P3S2 certificates."""

import argparse
from collections import Counter
from contextlib import nullcontext
import gzip
from hashlib import sha256
import json
from pathlib import Path
import runpy
from time import process_time

stage1 = runpy.run_path(str(Path(__file__).with_name('low_defect.py')))


def inspect_pair(tree, cost, a, work):
    n = 2**a
    allowance = 2*a - 1
    unit, valuation = stage1['strip_three'](tree[0])
    if n % unit:
        return ['root']
    if not tree[1]:
        if unit == n and cost - 3*valuation <= allowance:
            return ['witness', valuation, []]
        return ['constant']

    coefficients, degree = stage1['coefficients'](tree)
    mask = (1 << degree) - 1
    low, high = coefficients[mask], sum(coefficients.values())
    shifts = []
    shift = (cost - allowance + 2) // 3
    while True:
        numerator = n * 3 ** max(0, shift)
        denominator = 3 ** max(0, -shift)
        if numerator > high * denominator:
            break
        if numerator > low * denominator:
            shifts.append(shift)
            terms = {mask ^ m: c * denominator for m, c in coefficients.items()}
            bits = tuple(1 << i for i in range(degree))
            solution = stage1['normalized_solution'](terms, numerator, bits, {}, work)
            if solution is not None:
                exponents = [solution[bit] for bit in bits]
                t = shift + sum(exponents)
                assert t >= 0
                assert stage1['evaluate'](tree, iter(3**k for k in exponents)) == n * 3**t
                assert cost - 3*shift <= allowance
                return ['witness', t, exponents]
        shift += 1
    return ['searched', *shifts] if shifts else ['interval']


def run(start, last, out):
    out.mkdir(parents=True, exist_ok=True)
    factor_layers = {1: []}
    for a in range(10, last + 1):
        begin = process_time()
        level = a - 9
        if level == 1:
            cover = {stage1['constant'](3): 3}
            candidates, products, addends = 1, 0, []
        else:
            cover, factor_layers[level], candidates, products = stage1['build_layer'](level, factor_layers)
            addends = stage1['solid_addends'](level)
        cover_hash = sha256(b'[')
        case_hash = sha256()
        counts = Counter()
        work = [0]
        witness = None
        case_path = out / f'cases-{a}.jsonl.gz'
        destination = case_path.open('wb') if a >= start else nullcontext(None)
        with destination as raw:
            zipped = gzip.GzipFile(filename='', fileobj=raw, mode='wb', compresslevel=3, mtime=0) if raw else nullcontext(None)
            with zipped as cases:
                for index, (tree, cost) in enumerate(sorted(cover.items())):
                    pair = json.dumps((tree, cost), separators=(',', ':')).encode('ascii')
                    if index:
                        cover_hash.update(b',')
                    cover_hash.update(pair)
                    if cases is None:
                        continue
                    reason = inspect_pair(tree, cost, a, work)
                    counts[reason[0]] += 1
                    if reason[0] == 'searched':
                        counts['shifts'] += len(reason) - 1
                    if reason[0] == 'witness' and witness is None:
                        witness = [tree, cost, *reason[1:]]
                    row = pair[:-1] + b',' + json.dumps(reason, separators=(',', ':')).encode('ascii') + b']\n'
                    case_hash.update(row)
                    cases.write(row)
        cover_hash.update(b']')
        print(json.dumps({
            'a': a, 'level': level, 'saving_cost': 2*a - 1, 'solid_addends': addends,
            'pairs': len(cover), 'candidate_trees': candidates, 'product_attempts': products,
            'cover_sha256': cover_hash.hexdigest(), 'case_counts': dict(counts),
            'cases_sha256': case_hash.hexdigest() if a >= start else None,
            'witness': witness, 'search_nodes': work[0],
            'cpu_s': round(process_time() - begin, 3),
        }, sort_keys=True), flush=True)
        if witness is not None:
            return 1
    return 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if not 10 <= args.first <= args.last <= 52:
        parser.error('require 10 <= first <= last <= 52')
    raise SystemExit(run(args.first, args.last, args.output))
