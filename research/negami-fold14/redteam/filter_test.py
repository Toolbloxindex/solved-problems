#!/usr/bin/env python3
"""Revisit the short, low-score cores pruned only by ANP25 Proposition 2."""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product
import json
from math import prod
from pathlib import Path
import runpy


CAMPAIGN = Path(__file__).resolve().parents[1]
SOURCES = (0, -1, -2, -3)
PORT_TYPES = tuple((p, s) for p in (1, 2, 3) for s in SOURCES if p != -s)


def extra_cores(core, known):
    seen_maps = set()
    extra = {}
    for a in range(2, 5):
        for matrix in core['matching_matrices'](a):
            incidence = core['incidence'](matrix)
            if incidence is None:
                continue
            for turns in product((1, -1), repeat=2 * a):
                order = core['order_darts'](incidence, turns)
                faces = core['face_partition'](order)
                if len(faces) != a + 2:
                    continue
                edge_count = 3 * a
                key = core['code'](order, (0,) * edge_count, ())
                if key in seen_maps:
                    continue
                seen_maps.add(key)
                for h in range(a + 3, 8):
                    for beads in combinations_with_replacement(range(edge_count), h - a):
                        weights = tuple(beads.count(e) for e in range(edge_count))
                        lengths = [len(face) // 2 + sum(weights[d // 2] for d in face)
                                   for face in faces]
                        for outside, m in enumerate(lengths):
                            minimum = (3 * h - 2 * m + 2) // 3
                            if (not 2 <= m <= h or h + minimum > 10
                                    or min(lengths[:outside] + lengths[outside + 1:]) < 3):
                                continue
                            tagged = core['code'](order, weights, faces[outside])
                            if (h, tagged) not in known:
                                extra[h, tagged] = minimum
    return extra


def disk_inputs(alloc, boundaries, occupancy):
    for i, size in enumerate(occupancy):
        if size:
            yield {'boundary': boundaries[i + 1], 'triangles': size,
                   'options': [sorted({row[i] for row in alloc[s]}) for _, s in PORT_TYPES]}


def options_by_source(alloc, labels, boundaries, occupancy):
    """Use the checker’s face-first quotas, then number triangles per face."""
    return {s: [option for rows in alloc(labels, boundaries, occupancy, s)
                for option in product(*(permutations(part) for part in rows))] for s in SOURCES}


def ports_at_rank(face, rank):
    used = set()
    for (p, _), group in zip(reversed(PORT_TYPES), reversed(face['options']), strict=True):
        rank, i = divmod(rank, len(group))
        used.update((v, p) for v in group[i])
    assert rank == 0
    return used


def count_completions(checker, alloc, labels, boundaries, occupancy):
    choices = []
    for face in disk_inputs(alloc, boundaries, occupancy):
        choices.append([ports_at_rank(face, r) for r in checker['inverse_layouts'](face)])
        if not choices[-1]:
            return 0, 0
    required = {(v, p) for v, label in enumerate(labels) if v not in boundaries[0]
                for p in (1, 2, 3) if p != -label}
    accepted = 0
    for used in product(*choices):
        united = set.union(*used)
        accepted += len(united) == sum(map(len, used)) and required <= united
    return prod(map(len, choices)), accepted


def main():
    core = runpy.run_path(str(CAMPAIGN / 'p1s2/check_cores.py'))
    checker = runpy.run_path(str(CAMPAIGN / 'p1s2/check_disks.py'))
    search = runpy.run_path(str(CAMPAIGN / 'p1s2/search.py'))
    folds = json.loads((CAMPAIGN / 'p1s2/cert/cores.json').read_text())['folds']
    known = {(r['h'], tuple(map(tuple, c['map']))) for r in folds for c in r['survivors']}
    counts = {h: Counter() for h in (5, 6, 7)}
    for (h, weighted), minimum in extra_cores(core, known).items():
        totals = counts[h]
        totals['cores'] += 1
        for labels, boundaries in search['PORTS']['expansions'](weighted):
            totals['colorings'] += 1
            ranges = [range((2 * (len(face) // 3) - 1) // 3 + 1) for face in boundaries[1:]]
            for occupancy in product(*ranges):
                if not minimum <= sum(occupancy) <= 10 - h:
                    continue
                totals['occupancies'] += 1
                alloc = options_by_source(checker['allocations'], labels, boundaries, occupancy)
                if not all(alloc.values()):
                    continue
                totals['quota_feasible'] += 1
                candidates, joined = count_completions(checker, alloc, labels, boundaries, occupancy)
                totals['local_products'] += candidates
                totals['joined'] += joined
    for h, row in counts.items():
        print(h, dict(row), flush=True)
    assert [row['cores'] for row in counts.values()] == [4, 8, 2]
    assert [row['quota_feasible'] for row in counts.values()] == [0, 12, 0]
    assert all(row['joined'] == 0 for row in counts.values())


if __name__ == '__main__':
    main()
