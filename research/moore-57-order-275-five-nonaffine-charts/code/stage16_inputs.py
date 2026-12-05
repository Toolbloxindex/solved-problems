#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Load and reorder the complete four-chart placement ledger."""
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
MULTIPLIERS = (3, 4, 5, 9)


def inputs():
    matrices = []
    for line in (ROOT / 'data/stage13/all-0.txt').read_text().splitlines():
        matching, key, *flat = line.split()
        assert matching == '0'
        mixed = [list(map(int, key[i:i + 10])) for i in range(0, 40, 10)]
        moving = [list(map(int, flat[i:i + 10])) for i in range(0, 100, 10)]
        matrices.append((mixed, moving))
    candidates = []
    for line in (ROOT / 'data/stage15/cases.jsonl').read_text().splitlines():
        number, indices, doubled, cubic, pair, singleton, count = json.loads(line)
        assert doubled == count == 0 and pair == [0, 1]
        mixed, moving = matrices[number - 1]
        for j in pair:
            assert not any(row[j] for row in mixed)
            assert all(moving[j][b] == 5 for b in range(10) if b not in pair)
        columns = pair + cubic + singleton
        rows = [indices.index(i) for i in range(1, 5)]
        candidates.append((
            number, tuple(indices), tuple(cubic), tuple(singleton),
            tuple(tuple(mixed[i][j] for j in columns) for i in rows),
            tuple(tuple(moving[i][j] for j in columns) for i in columns),
        ))
    return candidates
