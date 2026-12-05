#!/usr/bin/env python3
"""Replay a strict integer support certificate for the 14-vertex construction."""
import json
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / 'data'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay():
    p = [tuple(row) for row in json.loads((DATA / 'witness14-small.json').read_text())['points']]
    require(len(p) == len(set(p)) == 14 and all(len(row) == 4 for row in p), 'point count or dimension')
    require(all(type(x) is int for row in p for x in row), 'nonintegral coordinate')
    require(p[:4] == [tuple(18 * (i == j) for j in range(4)) for i in range(4)], 'rank check')
    require(p[7:] == [tuple(-x for x in row) for row in p[:7]], 'not antipodal')
    supports = json.loads((DATA / 'witness14-small-supports.json').read_text())['supports']
    edges = set()
    for i, j, h, *normal in supports:
        require(len(normal) == 4 and all(type(x) is int for x in [i, j, h] + normal), 'nonintegral support entry')
        require(0 <= i < j < 14 and h > 0 and j != i + 7, 'invalid target edge or height')
        edge, opposite = (i, j), tuple(sorted(((i + 7) % 14, (j + 7) % 14)))
        require(edge not in edges and opposite not in edges, 'repeated antipodal edge orbit')
        for k, row in enumerate(p):
            v = sum(a * b for a, b in zip(normal, row, strict=True))
            require(v == h if k in edge else v < h, f'strict exposure check failed for {edge} at {k}')
        edges.update((edge, opposite))
    require(len(edges) == 76 and {i for e in edges for i in e} == set(range(14)), 'coverage')
    return edges


if __name__ == '__main__':
    replay()
    print('76 distinct strictly exposed edges (38 antipodal orbits); all 14 vertices extreme, rank 4')
