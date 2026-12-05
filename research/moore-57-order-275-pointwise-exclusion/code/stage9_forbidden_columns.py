#!/usr/bin/env python3
"""Check low positive mixed columns using only the compressed orbit equations."""

from functools import cache
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path
import runpy

import numpy as np


ROOT = Path(__file__).resolve().parents[1]
STAGE6 = runpy.run_path(str(ROOT / "code/stage6_independent.py"))
N = 10
PIVOTS = list(combinations(range(N), 5))


def domains(v):
    """Enumerate each column by a norm bound and five exact linear equations."""
    s = v.sum(axis=0)
    a = np.vstack((np.ones(N, dtype=np.int64), v - 1))
    b = np.vstack((52 - s, s - 2 - 3 * v))
    center = a.T @ b
    complement = 10 - (a * a).sum(axis=0)

    @cache
    def solve_for(free):
        pivot = tuple(i for i in range(N) if i not in free)
        inverse = STAGE6["inverse"](a[:, pivot])
        if inverse is not None:
            return pivot, *inverse
        return None

    for j in range(N):
        target = 306 - 5 * int(v[:, j] @ v[:, j])
        shifted = center[:, j]
        radius = 100 * target - int(shifted @ shifted)
        # 10 * (10*c_k - center_k)^2 <= radius * complement_k.
        candidates = [
            [x for x in range(isqrt(target) + 1)
             if 10 * (10 * x - int(shifted[k])) ** 2 <= radius * int(complement[k])]
            for k in range(N)
        ]
        if not all(candidates):
            yield np.empty((0, N), dtype=np.int64)
            continue
        for free in sorted(PIVOTS, key=lambda inds: prod(len(candidates[k]) for k in inds)):
            solution = solve_for(free)
            if solution is not None:
                pivot, inv, scale = solution
                break
        else:
            raise AssertionError("The five linear equations must have full rank.")
        y = np.array(list(product(*(candidates[k] for k in free))), dtype=np.int64)
        remaining = (b[:, j] - y @ a[:, free].T) @ inv.T
        integral = (remaining % scale == 0).all(axis=1)
        cols = np.empty((int(integral.sum()), N), dtype=np.int64)
        cols[:, free] = y[integral]
        cols[:, pivot] = remaining[integral] // scale
        valid = (cols >= 0).all(axis=1) & (((cols * cols).sum(axis=1) + cols[:, j]) == target)
        yield cols[valid]


def feasible(v):
    """Intersect possible columns by symmetry and every off-diagonal identity."""
    pair_targets = 250 - 5 * (v.T @ v)

    def visit(remaining):
        if not remaining:
            return True
        i = min(remaining, key=lambda k: len(remaining[k]))
        for col in remaining[i]:
            rest = {}
            for j, options in remaining.items():
                if j == i:
                    continue
                matching = (options[:, i] == col[j]) & (
                    options @ col == pair_targets[i, j] - col[j]
                )
                if not matching.any():
                    break
                rest[j] = options[matching]
            else:
                if visit(rest):
                    return True
        return False

    return visit(dict(enumerate(domains(v))))


def main():
    count, keys = STAGE6["reconstruct_v"]()
    tested = 0
    survivors = []
    for key in sorted(keys):
        v = STAGE6["decode"](key)
        if any(int(total) in (1, 2) for total in v.sum(axis=0)):
            tested += 1
            if feasible(v):
                survivors.append(key)
    print(f"column-sorted mixed blocks: {count}")
    print(f"canonical mixed blocks: {len(keys)}")
    print(f"canonical mixed blocks with a column sum of 1 or 2: {tested}")
    print(f"compatible mixed blocks: {len(survivors)}")
    for key in survivors:
        print(key)
    assert (count, len(keys), tested, survivors) == (3205, 159, 146, [])


if __name__ == "__main__":
    main()
