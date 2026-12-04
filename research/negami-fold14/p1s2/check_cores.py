#!/usr/bin/env python3
"""Independent core-map enumeration and fold-12 integer reproduction."""

import argparse
from collections import Counter, defaultdict
import gzip
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def matching_matrices(a):
    """Use a union of three perfect matchings to enumerate the row-sorted domain."""
    orders = tuple(permutations(range(a)))
    matrices = set()
    for first, second in product(orders, repeat=2):
        triples = list(zip(range(a), first, second))
        if any(len(set(triple)) == 1 for triple in triples):
            continue
        for column_order in orders:
            matrix = tuple(sorted(tuple(triple.count(j) for j in column_order)
                                  for triple in triples))
            matrices.add(matrix)
    yield from sorted(matrices, reverse=True)


def incidence(matrix):
    a = len(matrix)
    lists = [[] for _ in range(2 * a)]
    adjacency = [set() for _ in lists]
    for (i, row) in enumerate(matrix):
        for j, entry in enumerate(row, a):
            if entry:
                adjacency[i].add(j)
                adjacency[j].add(i)
            for _ in range(entry):
                d = sum(map(len, lists))
                lists[i].append(d)
                lists[j].append(d + 1)
    reached = set()
    frontier = [0]
    while frontier:
        v = frontier.pop()
        if v not in reached:
            reached.add(v)
            frontier.extend(adjacency[v] - reached)
    return lists if len(reached) == 2 * a else None


def order_darts(incidences, signs):
    result = {}
    for darts, sign in zip(incidences, signs):
        assert len(darts) == 3
        cyclic = darts[::sign]
        result.update(zip(cyclic, cyclic[1:] + cyclic[:1]))
    return result


def face_partition(order):
    """Connected classes of directed edge sides after gluing at vertices."""
    parent = list(range(len(order)))

    def root(dart):
        while dart != parent[dart]:
            dart = parent[dart]
        return dart

    for incoming in reversed(range(len(order))):
        leaving = order[incoming ^ 1]
        parent[root(leaving)] = root(incoming)
    sets = defaultdict(set)
    for dart in order:
        sets[root(dart)].add(dart)
    return sorted(map(frozenset, sets.values()), key=min, reverse=True)


def code(order, weights, exterior):
    """Canonical weighted ribbon graph, with an apex-side root and marked face."""
    solutions = []
    for root in reversed(range(0, len(order), 2)):
        numbered = {root: 0}
        level = [root]
        while level:
            new_level = []
            for dart in level:
                for neighbor in (dart ^ 1, order[dart]):
                    if neighbor not in numbered:
                        numbered[neighbor] = len(numbered)
                        new_level.append(neighbor)
            level = new_level
        assert len(numbered) == len(order)
        solutions.append(tuple((numbered[d ^ 1], numbered[order[d]],
                                weights[d // 2], int(d in exterior)) for d in numbered))
    return min(solutions)


def verify(expected, emit):
    work_counts = defaultdict(Counter)
    fold_counts = defaultdict(Counter)
    weighted_maps = defaultdict(dict)
    unweighted_maps = set()
    for a in range(4, 1, -1):
        counter = work_counts[a]
        for matrix_number, matrix in enumerate(matching_matrices(a)):
            counter['matrices'] += 1
            incident = incidence(matrix)
            emit(['matrix', a, matrix_number, matrix, 'connected' if incident else 'disconnected'])
            if incident is None:
                continue
            for turns in product((-1, 1), repeat=2 * a):
                counter['rotations'] += 1
                order = order_darts(incident, turns)
                faces = face_partition(order)
                if len(faces) != a + 2:
                    emit(['rotation', a, matrix_number, turns, 'positive genus'])
                    continue
                counter['spherical_rotations'] += 1
                canonical = code(order, [0] * (3 * a), ())
                if canonical in unweighted_maps:
                    emit(['rotation', a, matrix_number, turns, 'isomorphic spherical map'])
                    continue
                unweighted_maps.add(canonical)
                counter['unique_maps'] += 1
                emit(['rotation', a, matrix_number, turns, 'first spherical representative',
                      [sorted(darts) for darts in faces]])
                edges = [frozenset(d // 2 for d in face) for face in faces]
                assert all(len(e) == len(f) and not len(e) % 2 for e, f in zip(edges, faces))
                for h in range(7, a + 2, -1):
                    for placed in combinations_with_replacement(range(3 * a), h - a):
                        weights = [placed.count(i) for i in range(3 * a)]
                        sizes = [len(e) // 2 + sum(weights[i] for i in e) for e in edges]
                        for outside in reversed(range(a + 2)):
                            prefix = ['weighted', a, matrix_number, turns, h, placed, outside]
                            count = fold_counts[h]
                            count['rooted_weight_trials'] += 1
                            perimeter = sizes[outside]
                            inside = [i for i in range(len(faces)) if i != outside]
                            if perimeter < 2 or perimeter > h or any(sizes[i] < 3 for i in inside):
                                emit([*prefix, 'face length'])
                                continue
                            count['face_lengths'] += 1
                            witness = None
                            for i, j in combinations(inside, 2):
                                common = sum(weights[e] for e in edges[i] & edges[j])
                                if common + 2 == max(sizes[i], sizes[j]):
                                    witness = (i, j, common)
                                    break
                            if witness is not None:
                                emit([*prefix, 'ANP25 Proposition 2', witness])
                                continue
                            count['shared_bead_rule'] += 1
                            key = code(order, weights, faces[outside])
                            status = 'isomorphic weighted map' if key in weighted_maps[h] else 'new weighted map'
                            emit([*prefix, status, key])
                            weighted_maps[h][key] = (a, perimeter * 3, sorted(sizes[i] * 3 for i in inside),
                                                     -(-(3 * h - 2 * perimeter) // 3))
    for a_row in expected['work']:
        assert dict(work_counts[a_row['a']]) == a_row['counts']
    for row in expected['folds']:
        h = row['h']
        survivors = {tuple(map(tuple, core['map'])):
                     (core['a'], core['outer_length'], core['inner_lengths'],
                      core['min_positive_triangles']) for core in row['survivors']}
        assert weighted_maps[h] == survivors
        counts = fold_counts[h]
        counts['bound_2025_maps'] = len(survivors)
        counts['with_2026_prune'] = sum(max(inner) >= 12 for _, _, inner, _ in survivors.values())
        assert dict(counts) == row['counts']
    assert all(not weighted_maps[h] for h in range(1, 6))
    assert min(minimum for _, _, _, minimum in weighted_maps[6].values()) >= 3
    # Every h>=7 gives at least ceil(h/3)>=3. For n=12, two disjoint
    # extractions use at least 2*(6+3) of each opposite label pair.
    upper = 4 * 3 * (2 * 12 - (6 + 3) - (6 + 3))
    lower = 6 * 12 + 1
    assert lower > upper
    assert expected['reproduction'][-1] == {'n': 12, 'max_long_cycle_length_sum': upper,
                                             'min_long_cycle_length_sum': lower}
    return {'unweighted': work_counts, 'weighted': fold_counts,
            'fold_12': {'lower_long_length': lower, 'upper_long_length': upper}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    directory = args.directory
    expected = json.loads((directory / 'cores.json').read_text())
    trace = directory / 'independent-cores.jsonl.gz'
    with trace.open('wb') as stream, gzip.GzipFile(filename='', fileobj=stream, mode='wb', mtime=0) as writer:
        def emit(row):
            writer.write((json.dumps(row, separators=(',', ':')) + '\n').encode('utf-8'))
        counts = verify(expected, emit)
    with (directory / 'independent-core-counts.json').open('w', encoding='utf-8') as file:
        json.dump(counts, file, sort_keys=True, separators=(',', ':'))
        file.write('\n')
    print(json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
