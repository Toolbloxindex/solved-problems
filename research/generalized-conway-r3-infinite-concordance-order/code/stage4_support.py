"""Check reduced Khovanov dimensions from a five-box complex and the Frobenius TQFT."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compute import ROOT, budget
from stage4_verify import add, rank

sys.path.insert(0, str(ROOT / "redteam-v2"))
from figure2 import NE, NW, SE, SW, WIRES

NAMES = "ABCDT"
THROUGH = ((NW, SW), (NE, SE))
TURNBACK = ((NW, NE), (SW, SE))
BASE = 4 * NAMES.index("A") + NW
P = 3


@lru_cache(maxsize=None)
def partition(through):
    parent = list(range(20))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    def join(a, b):
        parent[max(root(a), root(b))] = min(root(a), root(b))

    for (a, i), (b, j) in WIRES:
        join(4*NAMES.index(a) + i, 4*NAMES.index(b) + j)
    for box, is_through in enumerate(through):
        for i, j in THROUGH if is_through else TURNBACK:
            join(4*box + i, 4*box + j)
    labels = tuple(root(i) for i in range(20))
    return labels, frozenset(labels)


def pass_labels(dots, before, after):
    return sum(1 << after[i] for i in before if dots >> i & 1)


def saddle(dots, source, target):
    """Apply m or Delta to dot labels and kill outputs dotted at the base."""
    before, old = source
    after, new = target
    if len(new) < len(old):
        image = defaultdict(set)
        for a, b in zip(before, after, strict=True):
            image[b].add(a)
        (joined,) = (group for group in image.values() if len(group) == 2)
        if all(dots >> i & 1 for i in joined):
            return
        renamed = 0
        for b, group in image.items():
            if any(dots >> i & 1 for i in group):
                renamed |= 1 << b
        if not (renamed >> after[BASE] & 1):
            yield renamed
        return

    assert len(new) == len(old) + 1
    image = defaultdict(set)
    for a, b in zip(before, after, strict=True):
        image[a].add(b)
    (split,) = (a for a, group in image.items() if len(group) == 2)
    left, right = sorted(image[split])
    renamed = pass_labels(dots, old - {split}, after)
    if dots >> split & 1:
        outputs = (renamed | 1 << left | 1 << right,)
    else:
        outputs = (renamed | 1 << left, renamed | 1 << right)
    for result in outputs:
        if not (result >> after[BASE] & 1):
            yield result


def summands(twist):
    """The ordinary local complex, before writhe shifts, indexed by cube degree."""
    k = abs(twist)
    if twist < 0:
        return [(j == k, -k if j == k else k-1-2*j) for j in range(k+1)]
    return [(j == 0, 0 if j == 0 else 1-2*j) for j in range(k+1)]


def reduced_dimensions(n, start_meter, deadline):
    twists = (4, -3, -4, 3, 2*n)
    local = [summands(twist) for twist in twists]
    d = defaultdict(dict)
    grades = {}
    ranges = [range(len(table)) for table in local]
    for index, state in enumerate(product(*ranges)):
        if index % 512 == 0:
            budget(start_meter, deadline)
        kinds, q_shifts = zip(*(table[j] for table, j in zip(local, state, strict=True)))
        source = partition(kinds)
        part, circles = source
        unbased = sorted(circles - {part[BASE]})
        moves = []
        prefix = 0
        for box, (twist, j) in enumerate(zip(twists, state, strict=True)):
            if j < abs(twist):
                dst = state[:box] + (j+1,) + state[box+1:]
                through, _ = local[box][j+1]
                sign = (-1)**prefix
                if through != kinds[box]:
                    new_kinds = kinds[:box] + (through,) + kinds[box+1:]
                    moves.append((dst, sign, partition(new_kinds), ()))
                else:
                    exponent = abs(twist)-j-2 if twist < 0 else j-1
                    dot_terms = ((part[4*box+SE], sign), (part[4*box+NW], -sign*(-1)**exponent))
                    moves.append((dst, sign, None, dot_terms))
            prefix += j
        for mask in range(1 << len(unbased)):
            dots = sum(1 << circle for i, circle in enumerate(unbased) if mask >> i & 1)
            key = state, dots
            grades[key] = (sum(state)-7, sum(q_shifts)+7-2*abs(n)+2*mask.bit_count()-len(unbased))
            column = d[key]
            for dst, sign, target, terms in moves:
                if target is not None:
                    for mask_out in saddle(dots, source, target):
                        add(column, (dst, mask_out), sign, P)
                else:
                    for circle, value in terms:
                        if circle != part[BASE] and not (dots >> circle & 1):
                            add(column, (dst, dots | 1 << circle), value, P)

    grouped = defaultdict(list)
    for index, (key, column) in enumerate(d.items()):
        if index % 4096 == 0:
            budget(start_meter, deadline)
        h, q = grades[key]
        second = {}
        for target, coefficient in column.items():
            assert grades[target] == (h+1, q)
            for dst, value in d[target].items():
                add(second, dst, coefficient*value, P)
        assert not second
        grouped[h, q].append(column)

    ranks = {}
    for grade, columns in sorted(grouped.items()):
        budget(start_meter, deadline)
        ranks[grade] = rank(columns, P)
    homology = []
    for (h, q), columns in sorted(grouped.items()):
        dim = len(columns) - ranks[h, q] - ranks.get((h-1, q), 0)
        assert dim >= 0
        if dim:
            homology.append([h, q, dim])
    return homology, len(d)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="+", type=int)
    parser.add_argument("--start-meter", type=float, required=True)
    parser.add_argument("--deadline", type=float, required=True)
    args = parser.parse_args()
    for n in args.n:
        assert n < 0
        begin = time.process_time()
        homology, chain_dim = reduced_dimensions(n, args.start_meter, args.deadline)
        diagonal = Counter()
        for h, q, dim in homology:
            diagonal[2*h+q] += dim
        print(json.dumps(dict(id=f"C_3_{n:+d}", field=P, chain_dim=chain_dim, diagonal=diagonal,
                              homology=homology, cpu_s=round(time.process_time()-begin, 2)),
                         separators=(",", ":"), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
