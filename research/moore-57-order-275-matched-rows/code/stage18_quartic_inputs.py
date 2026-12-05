#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Join the complete Stage 17 image ledger to the Stage 13 mixed blocks."""
import json
from stage17_quartic import DATA, matrices, rank
from stage17_image import reduction, preimage

blocks = {(m, n): (b, v) for m, n, b, v in matrices() if m == 2}
count = 0
for line in (DATA / 'quartic-vectors.jsonl').read_text().splitlines():
    matching, index, vectors = json.loads(line)
    if matching != 2:
        continue
    b, v = blocks[matching, index]
    pivots = reduction(b)
    for q in map(tuple, vectors):
        x = preimage(q, pivots)
        if x is None or (rank(b) == 4 and sum(a*c for a, c in zip(q, x)) % 5):
            continue
        assert rank(b) == 3 and sum(x != 0 for x in q) == 4
        print(index, *(x for row in v for x in row), *q)
        count += 1
assert count == 12
