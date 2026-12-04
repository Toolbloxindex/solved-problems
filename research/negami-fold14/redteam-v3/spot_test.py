#!/usr/bin/env python3
"""Independent checks for the Negami fold-18 computational archive."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
import json
from math import factorial, prod
from pathlib import Path
import runpy


PORTS = tuple((p, s) for p in (1, 2, 3) for s in (0, -1, -2, -3) if p != -s)
SOURCES = (0, -1, -2, -3)


@cache
def assignments(slot_masks, available):
    """Count assignments of distinguishable slots to distinct core vertices."""
    if not slot_masks:
        return int(not available)
    choices = slot_masks[0] & available
    count = 0
    while choices:
        bit = choices & -choices
        choices ^= bit
        count += assignments(slot_masks[1:], available ^ bit)
    return count


def quota_factors(labels, boundaries, occupancy):
    sizes = [len(labels) // 4 - sum(occupancy), *occupancy]
    divisor = prod(map(factorial, sizes))
    for source in SOURCES:
        ids = {v: i for i, v in enumerate(v for v, label in enumerate(labels) if label == source)}
        masks = [sum(1 << ids[v] for v in face if v in ids) for face in boundaries]
        slots = [mask for count, mask in zip(sizes, masks, strict=True) for _ in range(count)]
        slots.sort(key=lambda mask: (mask.bit_count(), mask))
        count, remainder = divmod(assignments(tuple(slots), (1 << len(ids)) - 1), divisor)
        assert not remainder
        yield count


def check_quotas(inventory, expand, check):
    records = {(h, core, color, tuple(vector)): tuple(factors)
               for (h, core, color, vector), factors in inventory['records']}
    assert len(records) == len(inventory['records'])
    cases = {}
    counts = Counter()
    for core, (h, code) in enumerate(inventory['cores']):
        for color, (labels, boundaries) in enumerate(expand(code)):
            check()
            assert all(len(face) % 3 == 0 and len(face) == len(set(face)) for face in boundaries)
            m = len(boundaries[0]) // 3
            assert 2 <= m <= h
            capacities = [range((2 * len(face) - 3) // 9 + 1) for face in boundaries[1:]]
            for vector in product(*capacities):
                t = sum(vector)
                if h + t not in (12, 13) or t > h or 6 * t < 2 * (3 * h - 2 * m):
                    continue
                key = (h, core, color, vector)
                counts['vectors'] += 1
                factors = tuple(quota_factors(labels, boundaries, vector))
                assert records.pop(key) == factors, key
                if all(factors):
                    counts['cases'] += 1
                    cases[key] = (labels, boundaries)
    assert not records
    print('Independent face-slot matching:', dict(counts), flush=True)
    return cases


@cache
def disjoint_path_quartets(components):
    # The internal vertices on a leaf path are its endpoints' branch
    # vertices and, for paths between branches, the hub.
    paths = []
    for component in range(components):
        for i, j in combinations(range(9), 2):
            branch_i, branch_j = i // 3, j // 3
            internal = {4 * component + branch_i, 4 * component + branch_j}
            if branch_i != branch_j:
                internal.add(4 * component + 3)
            paths.append((9 * component + i, 9 * component + j, internal))
    return [(a, b, c, d) for (a, b, x), (c, d, y) in combinations(paths, 2)
            if x.isdisjoint(y)]


def path_oracle(layout, boundary):
    sites = defaultdict(list)
    for i, v in enumerate(sum(tuple(map(tuple, layout)), ())):
        sites[v].append(i)
    assert sites.keys() <= set(boundary)
    for split in product(*(permutations(sites[v]) for v in boundary if v in sites)):
        positions = [0] * (9 * len(layout))
        for pos, leaf in enumerate(sum(split, ())):
            positions[leaf] = pos
        for a, b, c, d in disjoint_path_quartets(len(layout)):
            lo, hi = sorted((positions[a], positions[b]))
            if (lo < positions[c] < hi) != (lo < positions[d] < hi):
                break
        else:
            return True
    return False


def exhaustive_two_tree_disk(face, expected, check):
    options = [{frozenset(option) for option in group} for group in face['options']]
    pools = [sorted(set().union(*group)) for group in options]
    boundary = face['boundary']
    candidates = []
    for i, tree in enumerate(product(*pools)):
        if i % 1024 == 0:
            check()
        if path_oracle((tree,), boundary):
            candidates.append(tree)
    assert len(candidates) == expected['counts']['fitting_single_trees']
    accepted = []
    for a, b in combinations(candidates, 2):
        if all(frozenset((v, w)) in group for v, w, group in zip(a, b, options, strict=True)):
            if path_oracle((a, b), boundary):
                accepted.append([list(a), list(b)])
    assert accepted == expected['layouts']
    return len(candidates), len(accepted)


def check_disks_and_joins(inventory, decisions, cores, split_tests, check):
    sampled = {(151, 108, (1, 2, 1, 1), 2), (182, 75, (2, 2, 1), 1)}
    counts = Counter()
    for case, decision in zip(inventory['cases'], decisions['cases'], strict=True):
        check()
        h, core, color, vector = case['key']
        labels, boundaries = cores[h, core, color, tuple(vector)]
        assert decision['key'] == case['key']
        choices = []
        for face, result in zip(case['faces'], decision['disks'], strict=True):
            f = face['face']
            assert f == result['face'] and tuple(face['boundary']) == tuple(boundaries[f])
            assert face['triangles'] == vector[f - 1]
            sample_key = (core, color, tuple(vector), f)
            if sample_key in sampled:
                sampled.remove(sample_key)
                print('Exhaustive two-tree disk:', case['key'], f,
                      exhaustive_two_tree_disk(face, result, check), flush=True)
            port_sets = set()
            for layout in result['layouts']:
                used = []
                for (p, s), ends, allowed in zip(PORTS, zip(*layout), face['options'], strict=True):
                    assert sorted(ends) in allowed and all(labels[v] == s for v in ends)
                    assert all(v in boundaries[f] for v in ends)
                    used.extend((v, p) for v in ends)
                assert len(set(used)) == len(used) == 9 * vector[f - 1]
                port_sets.add(frozenset(used))
                if len(layout) == 3:
                    counts['three_tree_positives'] += 1
                    boundary = boundaries[f]
                    for order in (boundary, boundary[4:] + boundary[:4], boundary[::-1]):
                        assert path_oracle(layout, order)
                        assert all(test(layout, order) for test in split_tests)
                    rejects = 0
                    for a, b in combinations(range(3), 2):
                        for slot in range(9):
                            variant = [tree.copy() for tree in layout]
                            variant[a][slot], variant[b][slot] = variant[b][slot], variant[a][slot]
                            accepted = path_oracle(variant, boundary)
                            assert all(test(variant, boundary) == accepted for test in split_tests)
                            rejects += not accepted
                    counts['three_tree_mutations_rejected'] += rejects
                    assert rejects > 0
            choices.append(port_sets)
        counts['nonempty_cases'] += all(choices)
        products = 0
        required = {(v, p) for v, s in enumerate(labels) for p in (1, 2, 3)
                    if p != -s and v not in boundaries[0]}
        for selection in product(*choices):
            products += 1
            usage = Counter(port for face in selection for port in face)
            assert max(usage.values()) > 1 or not required <= usage.keys()
        assert products == decision['mask_products'] and not decision['joins']
        counts['products'] += products
    assert not sampled
    assert counts['three_tree_positives'] == 2
    assert counts['nonempty_cases'] == 74 and counts['products'] == 544
    print('Independent disk and join checks:', dict(counts), flush=True)


def check_pair_regression(archive):
    old = runpy.run_path(str(archive / 'p1s5/verify.py'))['port_pair_count']
    fixed = runpy.run_path(str(archive / 'p1s7/verify_disks.py'))['port_pair_count']
    trees = [(0,) * 9, (1,) * 9]
    partners = [{0: {1, 2}, 1: {0, 2}, 2: {0, 1}} for _ in range(9)]
    try:
        old(trees, partners)
    except RuntimeError as error:
        assert 'dictionary changed size during iteration' in str(error)
    else:
        raise AssertionError('The old pair counter failed to reproduce the exception')
    brute = sum(all(b in allowed[a] for a, b, allowed in zip(first, second, partners, strict=True))
                for first, second in combinations(trees, 2))
    assert fixed(trees, partners) == brute == 1
    print('Pair-count regression: shipped v2 raises RuntimeError, v3 counts the one real pair', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, help='unpacked fold-18 computational archive')
    parser.add_argument('--baseline', type=float)
    parser.add_argument('--deadline', type=float)
    args = parser.parse_args()
    archive = args.archive.resolve()
    certificate = archive / 'p1s7/cert'
    if (args.baseline is None) != (args.deadline is None):
        parser.error('specify --baseline and --deadline together')
    probe = runpy.run_path(str(archive / 'p1s4/probe.py'))
    check = lambda: None
    if args.baseline is not None:
        check = probe['budget_check'](args.deadline, args.baseline)
    check_pair_regression(archive)
    expand = runpy.run_path(str(archive / 'code/ports.py'))['expansions']
    inventory = json.loads((certificate / 'inventory.json').read_text())
    decisions = json.loads((certificate / 'decisions.json').read_text())
    cores = check_quotas(inventory, expand, check)
    checker = runpy.run_path(str(archive / 'p1s5/verify.py'))
    split_tests = (probe['split_fits'], checker['split_exists'])
    check_disks_and_joins(inventory, decisions, cores, split_tests, check)


if __name__ == '__main__':
    main()
