#!/usr/bin/env python3
"""Independent inverse search from planar ribbon-tree contours to spoke assignments."""

import argparse
from collections import Counter
from functools import lru_cache
import gzip
from itertools import combinations, permutations, product
import json
from math import factorial, prod
from pathlib import Path
import runpy
import time


HERE = Path(__file__).resolve().parent
# The forward program supplies only runtime limits and the fixed control inputs.
SETUP = runpy.run_path(str(HERE / 'search.py'))
VERIFY_EXPANSIONS = runpy.run_path(str(HERE / 'check_expansions.py'))['verify_expansions']
LABELS = (0, -1, -2, -3)


def ribbon_tree(joins, orientations, divisions):
    """List a contour of a plane tree, using labelled leaves and an optional bridge.

    Node names are tuples (component, kind, branch, leaf). In the bridged
    tree the bridge ends subdivide one selected spoke in each component.
    """
    rotations = {}
    leaf_labels = {}
    t = len(orientations)
    for component, order in enumerate(orientations):
        hub = (component, 'hub')
        branches = [(component, 'branch', i) for i in range(3)]
        rotations[hub] = [branches[i] for i in order]
        for branch in range(3):
            legs = [(component, 'leaf', branch, j) for j in range(3)]
            for leaf in legs:
                leaf_labels[leaf] = 3 * component + branch
                rotations[leaf] = [branches[branch]]
            if t == 2 and joins[component][0] == branch:
                spoke = joins[component][1]
                division = (component, 'division')
                other_division = (1 - component, 'division')
                rotations[legs[spoke]] = [division]
                rotation = [branches[branch], legs[spoke], other_division]
                rotations[division] = rotation[::divisions[component]]
                legs[spoke] = division
            rotations[branches[branch]] = [hub, *legs]
    start = ((0, 'hub'), (0, 'branch', 0))
    first, second = start
    word = []
    perimeter = 0
    while True:
        if second in leaf_labels:
            word.append(leaf_labels[second])
        around = rotations[second]
        first, second = second, around[(around.index(first) + 1) % len(around)]
        perimeter += 1
        if (first, second) == start:
            break
    assert perimeter == 2 * (len(rotations) - 1) and len(word) == 9 * t
    return tuple(word)


@lru_cache(maxsize=2)
def contours(t):
    center = ((0, 1, 2), (0, 2, 1))
    if t == 1:
        words = (ribbon_tree((), (orientation,), ()) for orientation in center)
    elif t == 2:
        bridge_ends = tuple(product(range(3), repeat=2))
        words = (ribbon_tree(joins, orders, turns)
                 for joins in product(bridge_ends, repeat=2)
                 for orders in product(center, repeat=2)
                 for turns in product((1, -1), repeat=2))
    else:
        raise ValueError('Only one or two trees are supported')
    return sorted({word[i:] + word[:i] for word in words for i in range(len(word))})


def inverse_layouts(face):
    """Return rank -> contour split among boundary vertices, by reading planar words."""
    options = face['options']
    vertices = face['boundary']
    t = face['triangles']
    assert len(set(vertices)) == len(vertices)
    options_rank = [{tuple(row): i for i, row in enumerate(group)} for group in options]
    assert all(len(rows) == len(by_rank) for rows, by_rank in zip(options, options_rank))
    # For every boundary site, record which of the nine port types could be
    # used by a leaf symbol, with each symbol specifying triangle and branch.
    access = {v: {} for v in vertices}
    for port, group in enumerate(options):
        for row in group:
            for triangle, v in enumerate(row):
                symbol = 3 * triangle + port // 3
                assert access[v].setdefault(symbol, port) == port
    seen = [[None] * t for _ in options]
    placed = [[] for _ in vertices]
    accepted = {}

    def fill(vertex_index, word_index):
        if word_index == len(word):
            rank = 0
            for group, ranks in zip(seen, options_rank):
                digit = ranks.get(tuple(group))
                if digit is None:
                    return
                rank = rank * len(ranks) + digit
            accepted.setdefault(rank, tuple(tuple(cluster) for cluster in placed))
            return
        if vertex_index == len(vertices):
            return
        # All leaves at this vertex occur consecutively in the boundary
        # contour. An unused vertex consumes no leaves.
        fill(vertex_index + 1, word_index)
        v = vertices[vertex_index]
        for symbol in word[word_index:]:
            port = access[v].get(symbol)
            if port is None or v in seen[port]:
                break
            triangle = symbol // 3
            if seen[port][triangle] is not None:
                break
            seen[port][triangle] = v
            placed[vertex_index].append(symbol)
            fill(vertex_index + 1, word_index + len(placed[vertex_index]))
        for symbol in placed[vertex_index]:
            seen[access[v][symbol]][symbol // 3] = None
        placed[vertex_index].clear()

    for word in contours(t):
        fill(0, 0)
    return accepted


def allocations(labels, boundaries, occupancy, target):
    """Fill face quotas by choosing subsets face-first and leaving exterior last."""
    pool = frozenset(i for i, label in enumerate(labels) if label == target)
    boundary_sets = tuple(map(frozenset, boundaries))

    def visit(face, unused):
        if face == 0:
            if unused <= boundary_sets[0]:
                yield ()
            return
        for chosen in combinations(sorted(unused & boundary_sets[face], reverse=True),
                                   occupancy[face - 1]):
            for earlier in visit(face - 1, unused.difference(chosen)):
                yield (*earlier, chosen)

    return tuple(visit(len(occupancy), pool))


@lru_cache(maxsize=131072)
def cyclic_two_blocks(a, b):
    """Whether expanding shared sites can give a two-run component word."""
    shared = (a & b).bit_count()
    if shared > 2:
        return False
    for shared_orders in product(((0, 1), (1, 0)), repeat=shared):
        splits = iter(shared_orders)
        seen = []
        remaining = a | b
        while remaining:
            site = remaining & -remaining
            remaining ^= site
            if a & b & site:
                seen.extend(next(splits))
            else:
                seen.append(int(bool(b & site)))
        if sum(x != y for x, y in zip(seen, seen[1:] + seen[:1])) == 2:
            return True
    return False


def independent_separation_failures(face):
    """Count failed support pairs by accumulating multiplicities in reverse port order."""
    if face['triangles'] == 1:
        return 0
    bit = {v: 1 << i for i, v in enumerate(face['boundary'])}
    support_counts = {(0, 0): 1}
    for options in reversed(face['options']):
        next_counts = Counter()
        digit_bits = [(bit[a], bit[b]) for a, b in options]
        for (used_a, used_b), count in support_counts.items():
            for a, b in digit_bits:
                next_counts[used_a | a, used_b | b] += count
        support_counts = next_counts
    assert sum(support_counts.values()) == prod(map(len, face['options']))
    return sum(count for (a, b), count in support_counts.items() if not cyclic_two_blocks(a, b))


def independently_project(case):
    occupancy = case['occupancy']
    alloc = [allocations(case['labels'], case['boundaries'], occupancy, label) for label in LABELS]
    patterns = prod(len(rows) ** (3 if i == 0 else 2) for i, rows in enumerate(alloc))
    patterns *= prod(factorial(n) ** 9 for n in occupancy)
    assert patterns == case['labeled_global_inputs']
    for label, rows in zip(LABELS, alloc):
        group = sorted(option for row in rows
                       for option in product(*(permutations(part) for part in row)))
        assert [[list(part) for part in option] for option in group] == case['global_options_by_source'][str(label)]
    for face in reversed(case['faces']):
        i = face['face'] - 1
        proposals = [sorted({p for layout in rows for p in permutations(layout[i])})
                     for rows in alloc]
        independent = [proposals[j] for positive in (1, 2, 3)
                       for j, label in enumerate(LABELS) if label != -positive]
        assert face['options'] == [[list(row) for row in group] for group in independent]
        yield face


def check_accounting(directory, cases):
    cores = json.loads((directory / 'cores.json').read_text())['folds']
    by_core = {(row['h'], index): core for row in cores
               for index, core in enumerate(row['survivors'])}
    accounting = json.loads((directory / 'port-accounting.json').read_text())
    counts = {}
    seen_cases = set()
    case_of = {tuple(case['key']): case for case in cases}
    assert len(case_of) == len(cases)
    assert {(row['h'], row['core_index']) for row in accounting} == by_core.keys()
    assert len(accounting) == len(by_core)
    for row in reversed(accounting):
        key = (row['h'], row['core_index'])
        core = by_core[key]
        eligible = max(core['inner_lengths']) >= 12 and key[0] + core['min_positive_triangles'] <= 10
        assert eligible == ('colorings' in row)
        if not eligible:
            continue
        colored = VERIFY_EXPANSIONS(core['map'], key[0], row['colorings'])
        counts[key] = Counter(colored_expansions=colored)
        for expansion_id in reversed(range(colored)):
            expansion = row['colorings'][expansion_id]
            labels = expansion['labels']
            boundaries = expansion['boundaries']
            visited = set()
            for occ in reversed(expansion['occupancies']):
                layout = tuple(occ['counts'])
                assert layout not in visited
                visited.add(layout)
                lo = (3 * key[0] - 2 * (len(boundaries[0]) // 3) + 2) // 3
                if not lo <= sum(layout) <= 10 - key[0]:
                    assert 'port_assignments' not in occ
                    continue
                counts[key]['triangle_count_vectors'] += 1
                amount = {str(label): len(allocations(labels, boundaries, layout, label))
                          for label in reversed(LABELS)}
                assert amount == occ['port_assignments']
                if all(amount.values()):
                    counts[key]['vectors_with_ports'] += 1
                    patterns = prod(n ** (3 if label == '0' else 2) for label, n in amount.items())
                    patterns *= prod(factorial(n) ** 9 for n in layout)
                    assert patterns == occ['labeled_global_inputs']
                    counts[key]['labeled_incidence_patterns'] += patterns
                    case_key = (*key, occ['vector'])
                    assert case_key not in seen_cases
                    seen_cases.add(case_key)
                    case = case_of[case_key]
                    assert case['expansion'] == expansion_id
                    assert (case['labels'], case['boundaries'], tuple(case['occupancy']),
                            case['labeled_global_inputs']) == (labels, boundaries, layout, patterns)
                else:
                    assert 'vector' not in occ
            expected = prod((2 * (len(boundary) // 3) - 1) // 3 + 1
                            for boundary in boundaries[1:])
            assert all(all(0 <= n < (2 * (len(boundary) // 3) - 1) // 3 + 1
                           for n, boundary in zip(layout, boundaries[1:], strict=True))
                       for layout in visited)
            assert len(visited) == expected
    expected_ports = json.loads((HERE.parent / 'data/ports-limit-10.json').read_text())['cases']
    assert counts == {(row['h'], row['index']): row['counts'] for row in expected_ports}
    assert sum(row['vectors_with_ports'] for row in counts.values()) == len(cases)
    assert seen_cases == case_of.keys()
    return [{'h': h, 'core_index': i, 'counts': row} for (h, i), row in sorted(counts.items())]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--started', type=float)
    parser.add_argument('--baseline', type=float, default=90)
    args = parser.parse_args()
    started_cpu = time.process_time()
    directory = args.directory
    cases = json.loads((directory / 'disk-inputs.json').read_text())
    results = json.loads((directory / 'decisions.json').read_text())
    forward = {tuple(case['key']): case for case in results['cases']}
    assert len(forward) == len(cases) == len(results['cases'])
    accounting = check_accounting(directory, cases)
    controls = []
    for face, expect in SETUP['control_disks']():
        accepted = inverse_layouts(face)
        assert accepted.keys() == ({0} if expect else set())
        controls.append({'name': face['name'], 'planar': bool(accepted)})
    assert controls == results['controls']
    entries = []
    for case in reversed(cases):
        key = tuple(case['key'])
        rows = []
        for face in independently_project(case):
            SETUP['budget'](args.started, args.baseline)
            accepted = inverse_layouts(face)
            i = face['face']
            primary = forward[key]['faces'][i - 1]
            assert primary['face'] == i
            options = face['options']
            count = prod(map(len, options))
            trace = gzip.decompress((directory / primary['trace']).read_bytes())
            assert len(trace) == count == primary['inputs']
            assert set(trace) <= {0, 1, 2}
            inseparable = independent_separation_failures(face)
            blocked_tree = count - len(accepted) - inseparable
            assert trace.count(1) == primary['nonplanar_tree'] == blocked_tree
            assert trace.count(2) == primary['inseparable'] == inseparable
            assert sorted(accepted) == primary['accepted']
            assert trace.count(0) == len(accepted) and all(trace[r] == 0 for r in accepted)
            rows.append({'face': i, 'inputs': count, 'rejected': count - len(accepted),
                         'nonplanar_tree': blocked_tree, 'inseparable': inseparable,
                         'accepted': sorted(accepted.items())})
        empty = sorted(row['face'] for row in rows if not row['accepted'])
        assert empty and empty == forward[key]['join']['empty_faces']
        assert forward[key]['join']['candidates'] == 0 and forward[key]['join']['accepted'] == 0
        entries.append({'key': key, 'faces': rows, 'empty_faces': empty,
                        'global_patterns_rejected': case['labeled_global_inputs']})
        print(key, [(r['inputs'], len(r['accepted'])) for r in rows], flush=True)
    output = {'cases': entries, 'controls': controls, 'core_port_counts': accounting,
              'rotation_contours': {t: len(contours(t)) for t in (1, 2)}}
    with (directory / 'independent-disks.json').open('w', encoding='utf-8') as file:
        json.dump(output, file, sort_keys=True, separators=(',', ':'))
        file.write('\n')
    print(f'Independent disk run CPU seconds: {time.process_time() - started_cpu:.3f}', flush=True)


if __name__ == '__main__':
    main()
