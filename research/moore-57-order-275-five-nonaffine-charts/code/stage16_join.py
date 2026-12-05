#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Join complete leaf profiles to the compressed matrices."""
from collections import Counter
import json
from itertools import product
from pathlib import Path

from stage15_leaf_replay import singleton_domains
from stage16_inputs import MULTIPLIERS, inputs


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data/stage16'


def profiles(mu):
    q = tuple(pow(mu, s, 11) for s in range(5))
    lookup = singleton_domains(q)
    path = DATA / f'replay-{mu}.txt'
    result = {}
    coverage = []
    for line in path.read_text().splitlines():
        if line.startswith('coverage '):
            coverage.append(list(map(int, line.split()[1:])))
            continue
        tag, multiplier, *terms = line.split()
        assert tag == 'solution' and int(multiplier) == mu
        terms = list(map(int, terms))
        cubic = tuple(tuple(terms[j:j + 4]) for j in range(0, 16, 4))
        bins = [[set() for _ in range(4)] for _ in (1, 2)]
        for a, coefficients in enumerate(cubic, 1):
            values = [sum(b * q[e * s % 5] for e, b in enumerate(coefficients, 1)) % 11
                      for s in range(5)]
            for step in (1, 2):
                for s in range(5):
                    d = a * ((s + step)**3 - s**3) * pow(step, -1, 5) % 5
                    value = q[-s % 5] * (values[(s + step) % 5] - values[s]) % 11
                    assert value not in bins[step - 1][d - 1]
                    bins[step - 1][d - 1].add(value)
        domains = []
        for first, second in zip(*bins):
            assert len(first) == len(second) == 5
            key = tuple(sum(1 << x for x in part) for part in (first, second))
            domains.append(sorted((k, (beta + k) % 11, *higher)
                                  for k, beta, *higher in lookup[key]))
        assert cubic not in result
        result[cubic] = domains
    assert len(coverage) == 1 and coverage[0][0] == mu and coverage[0][-1] == len(result) == 32
    return dict(sorted(result.items()))


def orbit_join(mu, profiles_by_cubic, placements):
    rho = (1 + pow(mu, 2, 11) + pow(mu, -2, 11)) % 11
    counts = Counter()
    for profile_number, (cubic, domains) in enumerate(profiles_by_cubic.items(), 1):
        rich = sum(sum(x != 0 for x in chart[1:]) >= 2 for chart in cubic)
        assert rich in (0, 4)
        moments = [sorted({(k, beta) for k, beta, *_ in options}) for options in domains]
        for values in product(*moments):
            anchors, singleton_beta = zip(*values)
            unshifted = tuple(chart[0] for chart in cubic) + singleton_beta
            shift = -sum(unshifted) * pow(8, -1, 11) % 11
            beta = (0, 0) + tuple((x + shift) % 11 for x in unshifted)
            k = tuple((x + shift) % 11 for x in anchors)
            counts[rich, 'vectors'] += 1
            for line, indices, cubic_slots, singleton_slots, mixed, moving in placements:
                if any(((2 + rho) * k[i] + 5 * sum(x*y for x, y in zip(v, beta))) % 11
                       for i, v in enumerate(mixed)):
                    continue
                counts[rich, 'stabilized'] += 1
                if any((rho * beta[j] + sum(x * y for x, y in zip(row, beta))
                        + sum(v[j] * u for v, u in zip(mixed, k))) % 11
                       for j, row in enumerate(moving)):
                    continue
                counts[rich, 'moving'] += 1
                if rich:
                    print('survivor', json.dumps((mu, profile_number, line, indices, cubic_slots,
                                                  singleton_slots, shift, values)))
    for rich in (0, 4):
        print('coverage', mu, rich, sum(
            sum(sum(x != 0 for x in a[1:]) >= 2 for a in c) == rich for c in profiles_by_cubic
        ), *(counts[rich, field] for field in ('vectors', 'stabilized', 'moving')))


def main():
    placements = inputs()
    assert len(placements) == 2936 and len({x[0] for x in placements}) == 28
    print('placements', len(placements), 'matrices', *sorted({x[0] for x in placements}))
    for mu in MULTIPLIERS:
        chart_profiles = profiles(mu)
        orbit_join(mu, chart_profiles, placements)


if __name__ == '__main__':
    main()
