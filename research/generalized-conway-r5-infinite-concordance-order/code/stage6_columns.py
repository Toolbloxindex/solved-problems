"""Compute the horizontal-smoothing column in Figure 2 left over F_3."""

import argparse
from collections import defaultdict
from itertools import combinations, product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'code'))
from stage5_tangle import H, V, add_scaled, apply_surface, closure, rank
from compute import budget


def lower_boxes(r):
    # Positive braid boxes start at the through resolution. The mirror
    # complexes have their through resolution at the opposite endpoint.
    def positive(length):
        return [(V, 0), *((H, 1-2*i) for i in range(1, length+1))]

    def negative(length):
        return [*((H, length-1-2*i) for i in range(length)), (V, -length)]

    return positive(r+1), negative(r), negative(r+1), positive(r)


def column(r, check_budget):
    terms = lower_boxes(r)
    groups = defaultdict(list)
    shapes = {}
    marked = {}
    for i, state in enumerate(product(*(range(len(box)) for box in terms))):
        if i % 512 == 0:
            check_budget()
        diagram, shifts = zip(*(box[j] for box, j in zip(terms, state, strict=True)), strict=True)
        shapes[state] = diagram + (H,)
        circles = closure(shapes[state])[0]
        mark = next(i for i, circle in enumerate(circles) if 0 in circle)
        marked[state] = mark
        h = sum(state) - (2*r+1)
        # The column's upper turnback has shift -1 at local degree zero.
        q = sum(shifts) + 2*r - len(circles) + 1
        free = [i for i in range(len(circles)) if i != mark]
        for count in range(len(circles)):
            groups[h, q+2*count].extend(
                (state, sum(1 << i for i in labels)) for labels in combinations(free, count))
    indices = {degree: {label: i for i, label in enumerate(group)} for degree, group in groups.items()}

    def arrows(state):
        for box, degree in enumerate(state):
            end = len(terms[box]) - 1
            if degree == end:
                continue
            target = state[:box] + (degree+1,) + state[box+1:]
            sign = (-1)**sum(state[:box])
            if shapes[state][box] != shapes[target][box]:
                yield target, (0,)*5, sign
                continue
            if box in (0, 3):
                dots = ((1, 1), (2, (-1)**degree))
            else:
                dots = ((1, -(-1)**(end-degree-2)), (2, 1))
            for dot, coefficient in dots:
                yield target, (0,)*box + (dot,) + (0,)*(4-box), sign*coefficient

    matrices = {}
    for h, q in groups:
        check_budget()
        columns = []
        dst = indices.get((h+1, q), {})
        for state, labels in groups[h, q]:
            image = {}
            for target, dots, sign in arrows(state):
                for out, c in apply_surface(shapes[state], shapes[target], dots, labels).items():
                    if not out & (1 << marked[target]):
                        add_scaled(image, {dst[target, out]: c}, sign)
            columns.append(image)
        matrices[h, q] = columns
    ranks = {degree: rank(columns) for degree, columns in matrices.items()}
    support = []
    for (h, q), columns in sorted(matrices.items()):
        next_columns = matrices.get((h+1, q), [])
        for image in columns:
            composition = {}
            for i, c in image.items():
                add_scaled(composition, next_columns[i], c)
            assert not composition
        dim = len(columns) - ranks[h, q] - ranks.get((h-1, q), 0)
        assert dim >= 0
        if dim:
            support.append([h, q, dim])
    return {'r': r, 'chain_dimension': sum(map(len, groups.values())), 'support': support}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('r', type=int, nargs='+')
    parser.add_argument('--start-meter', type=float, required=True)
    parser.add_argument('--deadline', type=float, required=True)
    args = parser.parse_args()
    for r in args.r:
        print(json.dumps(column(r, lambda: budget(args.start_meter, args.deadline)),
                         separators=(',', ':')), flush=True)


if __name__ == '__main__':
    main()
