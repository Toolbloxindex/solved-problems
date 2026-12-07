"""Validate complete replay outputs, and report exact extrema and growth."""

import argparse
import csv
from collections import Counter
from fractions import Fraction
from pathlib import Path


def rows(path):
    with path.open(newline='') as stream:
        return list(csv.reader(stream))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(directory):
    ranks = {}
    exact = {}
    obstruction = None
    direct_rows = []
    versions = []
    for row in rows(directory / 'gap-counts.csv'):
        kind = row[0]
        if kind == 'GAP':
            versions.append(row[1])
        elif kind == 'obstruction':
            obstruction = tuple(map(int, row[2:]))
            exact[row[1]] = 6, obstruction[1], obstruction[0]
        elif kind == 'direct':
            direct_rows.append(row[1:])
        elif kind == 'rank':
            _, name, n, p, dimension, fibres, order, count, ms, histogram = row
            n, p, dimension, fibres, order, count, ms = map(
                int, (n, p, dimension, fibres, order, count, ms))
            hist = list(map(int, histogram.split(':')))
            require(len(hist) == dimension + 2 and sum(hist) == fibres,
                    f'{name}: inconsistent histogram')
            require(order == fibres * p**dimension, f'{name}: inconsistent order')
            require(count == sum(hist[r] * p**(dimension-r) for r in range(dimension+1)),
                    f'{name}: inconsistent count')
            require(count == order or (order-count) * 2**n >= order,
                    f'{name}: violates metabelian theorem')
            require(name not in exact, f'{name}: duplicate name')
            ranks[name] = n, fibres, order, count, ms
            exact[name] = n, count, order
        else:
            raise ValueError(f'Unexpected GAP row {row!r}')
    for name, order, count, _ in direct_rows:
        require(exact[name][1:] == (int(count), int(order)), f'{name}: direct mismatch')
    require(obstruction == (24, 18, 4, 4, 6, 6), 'incorrect S4 obstruction')

    shift_pairs = 0
    identity_rows = 0
    for row in rows(directory / 'gap-identity-checks.csv'):
        if row[0] == 'GAP':
            versions.append(row[1])
            continue
        tag, name, n, order, derived, count, pairs, support, steps = row
        n, order, derived, count, pairs, support, steps = map(
            int, (n, order, derived, count, pairs, support, steps))
        require(tag == 'identity' and pairs == order**2 and order % derived == 0,
                f'{name}: malformed identity check')
        require(0 <= steps < n and support * 2**(n-1) >= order,
                f'{name}: bad shift-support check')
        exact.setdefault(name, (n, count, order))
        shift_pairs += pairs
        identity_rows += 1
    references = rows(directory / 'python-counts.csv')
    for name, n, count, order in references:
        require(exact[name] == (int(n), int(count), int(order)), f'{name}: Python mismatch')

    require(len(versions) == 2 and len(set(versions)) == 1, 'GAP versions disagree')
    require(len(ranks) == 217, 'incorrect number of extended fixtures')
    require(identity_rows == 7 and len(references) == 8 and len(direct_rows) == 37,
            'incomplete controls')
    counts_by_n = Counter(n for n, *_ in ranks.values())
    direct_elements = sum(int(order) for _, order, _, _ in direct_rows)
    print(f'GAP {versions[0]} | {len(ranks)} matrix fixtures | '
          f'{len(direct_rows)} fixtures with direct fibre checks ({direct_elements:,} elements) | '
          f'{len(references)} Python controls | {shift_pairs:,} shift identities')
    for n in sorted(counts_by_n):
        eligible = [(Fraction(count, order), name) for name, (m, _, order, count, _)
                    in ranks.items() if m == n and count < order]
        maximum = max(ratio for ratio, _ in eligible)
        witnesses = ', '.join(name for ratio, name in eligible if ratio == maximum)
        print(f'n={n}: {counts_by_n[n]} cases, {len(eligible)} proper, max={maximum}: {witnesses}')
    print('name,quotient_order,group_order,rank_cpu_ms,direct_cpu_ms')
    direct_time = {name: ms for name, _, _, ms in direct_rows}
    for name, (_, fibres, order, _, ms) in ranks.items():
        if name.startswith('rank-growth-') or name.startswith('vector-growth-'):
            print(name, fibres, order, ms, direct_time.get(name, '-'), sep=',')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', nargs='?', default=Path('data'), type=Path)
    check(parser.parse_args().directory)
