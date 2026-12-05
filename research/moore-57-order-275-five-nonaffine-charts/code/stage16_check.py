#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare the two leaf enumerations and replay the moment join in input coordinates."""
from collections import Counter
import json
from itertools import product

from stage15_audit import load_matrices
from stage16_join import DATA, MULTIPLIERS, profiles


def primary_profiles():
    observed = {}
    files = {0: 'leaf-zero.txt', 1: 'leaf-one.txt', 2: 'leaf-two.txt',
             3: 'leaf-three.txt', 4: 'leaf-four.txt'}
    for modes, filename in files.items():
        coverage, solutions = {}, Counter()
        for line in (DATA / filename).read_text().splitlines():
            tag, *fields = line.split()
            mu, mask, *fields = list(map(int, fields))
            assert mask.bit_count() == modes and mu in MULTIPLIERS
            if tag == 'coverage':
                assert (mu, mask) not in coverage and fields[0] == 539
                coverage[mu, mask] = fields[-1]
                continue
            assert tag == 'solution'
            solutions[mu, mask] += 1
            cubic = tuple(tuple(fields[k:k+4]) for k in range(0, 16, 4))
            assert mask == sum(1 << j for j, a in enumerate(cubic)
                               if sum(x != 0 for x in a[1:]) >= 2)
            offset, domains = 16, []
            for _ in range(4):
                size = fields[offset]
                offset += 1
                domains.append([tuple(fields[k:k+5]) for k in range(offset, offset + 5*size, 5)])
                offset += 5 * size
            assert offset == len(fields)
            assert (mu, cubic) not in observed
            observed[mu, cubic] = domains
        assert set(coverage) == {(mu, mask) for mu in MULTIPLIERS
                                 for mask in range(16) if mask.bit_count() == modes}
        assert all(total == solutions[key] for key, total in coverage.items())
    return observed


def moment_test(mu, beta, k, case, mixed, moving):
    _, indices, _, cubic, pair, singleton, _ = case
    u_r = (pow(mu, 2, 11) + pow(mu, -2, 11)) % 11
    # Use the graph's regular-orbit order and model first harmonics as
    # differences of endpoint sums at phases 1 and 0, with constants removed.
    delta = mu - 1
    moving_delta = [0] * 10
    for j, b in zip(cubic + singleton, beta):
        moving_delta[j] = delta * b
    anchor_delta = [delta * k[i - 1] for i in indices]
    if sum(degree * value for degree, value in zip(moving[pair[0]], moving_delta)) % 11:
        return 0
    residual = [(1 + u_r) * moving_delta[j]
                + sum(degree * value for degree, value in zip(row, moving_delta))
                + sum(v[j] * m for v, m in zip(mixed, anchor_delta))
                for j, row in enumerate(moving)]
    assert all(residual[j] % 11 == 0 for j in pair)
    if any(x % 11 for x in residual):
        return 1
    for row, value in zip(mixed, anchor_delta):
        residual_u = (3 + u_r) * value + 5 * sum(n * x for n, x in zip(row, moving_delta))
        if residual_u % 11:
            return 2
    return 3


def main():
    observed = primary_profiles()
    comparison = {(mu, c): domains for mu in MULTIPLIERS for c, domains in profiles(mu).items()}
    assert len(observed) == 128 and observed == comparison
    print('full equality: 128 cubic profiles and every singleton spectrum')
    matrices = load_matrices()
    case_path = DATA.parent / 'stage15/cases.jsonl'
    cases = [json.loads(line) for line in case_path.read_text().splitlines()]
    assert len(cases) == 2936
    assert len({case[0] for case in cases}) == 28
    for mu in MULTIPLIERS:
        k_beta = set()
        for (root, cubic), domains in observed.items():
            if mu == root and all(sum(x != 0 for x in a[1:]) >= 2 for a in cubic):
                for values in product(*[sorted({a[:2] for a in opts}) for opts in domains]):
                    k, b = zip(*values)
                    k_beta.add((tuple(a[0] for a in cubic) + b, k))
        counts = Counter()
        for beta, anchors in sorted(k_beta):
            for shift in range(11):
                actual_beta = [(x + shift) % 11 for x in beta]
                actual_anchors = [(x + shift) % 11 for x in anchors]
                for case in cases:
                    counts[moment_test(mu, actual_beta, actual_anchors, case,
                                            *matrices[case[0]])] += 1
        assert counts[3] == 0
        assert sum(counts.values()) == 11 * len(k_beta) * len(cases)
        print('moment replay', mu, len(k_beta), counts[0], counts[1], counts[2], counts[3])


if __name__ == '__main__':
    main()
