"""Generate certificates for cyclic-cut orders of 12-cycle exteriors with bridges."""

import argparse
import sys
from functools import cache, lru_cache
from itertools import accumulate, combinations, product


TOPOLOGIES = ((5, 7, 0), (6, 6, 0), (5, 6, 1))


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def words():
    """Use a two-state minimum-cut recurrence on the cycle."""
    for a, b, middle in TOPOLOGIES:
        allowed = []
        for left in combinations(range(12), a):
            left = set(left)
            for marked in ([None] if not middle else sorted(set(range(12)) - left)):
                word = tuple(0 if i in left else 2 if i == marked else 1 for i in range(12))
                cuts = (0, 1) if middle else (None,)
                if min(cut_size(word, label) for label in cuts) >= 6:
                    allowed.append(word)
        seen = set()
        for word in sorted(allowed):
            if word in seen:
                continue
            images = [word, word[::-1]]
            if a == b:
                swapped = tuple(1 - label for label in word)
                images.extend((swapped, swapped[::-1]))
            orbit = {img[i:] + img[:i] for img in images for i in range(12)}
            seen |= orbit
            yield (a, b, middle), word, len(orbit)


def cut_size(word, middle_side):
    """A and B are separated, and the optional middle block is fixed."""
    labels = tuple(middle_side if label == 2 else label for label in word)
    best = 30
    for first in (0, 1):
        cost = [30, 30]
        cost[first] = int(labels[0] != first)
        for label in labels[1:]:
            cost = [min(cost[0], cost[1] + 1) + label, min(cost[1], cost[0] + 1) + (1 - label)]
        best = min(best, cost[first], cost[1 - first] + 1)
    return best + 1  # Exactly one bridge across any such cut.


def closure_partitions(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for size in (1, 2):
        for others in combinations(rest, size):
            for tail in closure_partitions(tuple(v for v in rest if v not in others)):
                yield ((first, *others), *tail)


def incidence_partitions(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for n in range(1, len(vertices)):
        for block in combinations(rest, n):
            part = (first, *block)
            for tail in incidence_partitions(tuple(v for v in rest if v not in block)):
                yield part, *tail


def rank(rows, stop):
    pivots = {}
    for row in rows:
        while row:
            h = row.bit_length()
            if h in pivots:
                row ^= pivots[h]
            else:
                pivots[h] = row
                if len(pivots) == stop:
                    return stop
                break
    return len(pivots)


@cache
def incidence(spokes, bridge):
    states = boundary_states(spokes, bridge)
    options = list(incidence_partitions(tuple(range(spokes + 1))))
    blocks = set(block for partition in options for block in partition)
    entries = []
    for state in states:
        vals = (*state, bridge)
        z = {part: sum(vals[p] for p in part) % 5 == 0 for part in blocks}
        entries.append(sum(1 << j for j, p in enumerate(options) if all(z[b] for b in p)))
    n = spokes + 1
    dim = (4 ** n + 10 * 2 ** n + 20 + 44 * (-1) ** n) // 120
    assert rank(entries, dim) == dim
    return entries, dim


@cache
def boundary_states(spokes, bridge):
    states = []
    for initial in product(range(1, 5), repeat=spokes - 1):
        last = (-sum(initial) - bridge) % 5
        if last:
            states.append((*initial, last))
    return states


@cache
def closures(spokes, bridge):
    states = boundary_states(spokes, bridge)
    obligations = []
    for partition in sorted(closure_partitions(tuple(range(spokes + 1)))):
        support = 0
        for i, state in enumerate(states):
            values = (*state, bridge)
            if all(sum(values[j] for j in block) % 5 == 0 for block in partition):
                support |= 1 << i
        obligations.append((partition, support))
    return obligations


def prefix_rows(word, side, states):
    rows = []
    for state in states:
        it = iter(state)
        rows.append(tuple(x % 5 for x in accumulate(next(it) if label == side else 0 for label in word)))
    return rows


def incompatible_rows(own_rows, other_rows, own_scales, other_scales, offsets):
    other_mask = (1 << len(other_rows)) - 1
    by_residue = []
    for column in zip(*other_rows):
        bucket = [0] * 5
        for i, value in enumerate(column):
            bucket[value] |= 1 << i
        by_residue.append(bucket)
    rows = []
    for own_row in own_rows:
        still_incompatible = other_mask
        for own_scale, other_scale, shift in zip(own_scales, other_scales, offsets):
            inverse = pow(other_scale, -1, 5)
            own_shifted = [(own_scale * x + delta) % 5 for x, delta in zip(own_row, shift)]
            for start in range(1, 5):
                possible = still_incompatible
                for values, x in zip(by_residue, own_shifted):
                    possible &= ~values[(-start - x) * inverse % 5]
                    if not possible:
                        break
                still_incompatible ^= possible
        rows.append(still_incompatible)
    return rows


class SearchLimit(Exception):
    pass


def certify(counts, word, max_nodes):
    a, b, middle = counts
    specs = ((a, 1), (b, 4))
    states = [boundary_states(*spec) for spec in specs]
    left, right = (prefix_rows(word, i, v) for i, v in enumerate(states))
    scales = (2, 3, 4) if middle else (1,)
    offsets = [[(1 - t) % 5 if 2 in word[:i + 1] else 0 for i in range(12)] for t in scales]
    ones = [1] * len(scales)
    incompatible = (
        incompatible_rows(left, right, ones, scales, offsets),
        incompatible_rows(right, left, scales, ones, offsets),
    )
    incidence_spaces = [incidence(*spec) for spec in specs]
    totals = [(1 << len(v)) - 1 for v in states]
    obligations = [closures(*spec) for spec in specs]
    nodes = 0

    @lru_cache(maxsize=120_000)
    def full(side, mask):
        rows, dimension = incidence_spaces[side]
        if mask.bit_count() < dimension:
            return False
        return rank((rows[i] for i in indices(mask)), dimension) == dimension

    def terminal(available, use_closures):
        for side in range(2):
            if full(side, totals[side] ^ available[side]):
                return ("R", side)
            if use_closures:
                for partition, support in obligations[side]:
                    if not available[side] & support:
                        return ("C", side, partition, [])
        return None

    def visit(available, selected, use_closures, depth):
        nonlocal nodes
        nodes += 1
        if depth > 12 or nodes > max_nodes:
            raise SearchLimit("branch limit")
        exclusions = []
        while True:
            last_count = len(exclusions)
            if use_closures and (end := terminal(available, True)):
                return exclusions, end
            for side in range(2):
                other = 1 - side
                for i in indices(available[side] & ~selected[side]):
                    remaining = available[other] & incompatible[side][i]
                    if full(other, totals[other] ^ remaining):
                        available[side] ^= 1 << i
                        exclusions.append((side, i))
                if use_closures:
                    end = terminal(available, True)
                else:
                    end = ("R", side) if full(side, totals[side] ^ available[side]) else None
                if end:
                    return exclusions, end
            if len(exclusions) == last_count:
                break
        if not use_closures:
            return None
        options = [
            (choices.bit_count(), side, index, choices)
            for side in range(2)
            for index, (_, support) in enumerate(obligations[side])
            if not selected[side] & support
            for choices in (available[side] & support,)
        ]
        if not options:
            raise SearchLimit("remaining supports hit every closure")
        _, side, index, choices = min(options)
        children = []
        for i in indices(choices):
            assumed = list(selected)
            assumed[side] |= 1 << i
            narrowed = list(available)
            narrowed[1 - side] &= incompatible[side][i]
            children.append(visit(narrowed, assumed, True, depth + 1))
        return exclusions, ("C", side, obligations[side][index][0], children)

    return visit(list(totals), [0, 0], False, 0) or visit(list(totals), [0, 0], True, 0)


def emit(root):
    exclusions, (rule, side, *args) = root
    print(len(exclusions))
    for excluded_side, index in exclusions:
        print(excluded_side, index)
    if rule == "R":
        print(rule, side)
    else:
        partition, children = args
        print(rule, side, len(partition), *(sum(1 << i for i in block) for block in partition))
        for child in children:
            emit(child)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-nodes", type=int, default=500)
    parser.add_argument("--word", action="append", help="Investigate individual orbit representatives")
    args = parser.parse_args()
    print("stage5-v1")
    for counts, word, orbit in sorted(words(), key=lambda case: case[1]):
        label = "".join(map(str, word))
        if args.word and label not in args.word:
            continue
        try:
            proof = certify(counts, word, args.max_nodes)
        except SearchLimit as stop:
            print(label, "X", flush=True)
            print(f"{label} ({orbit} orders): {stop}", file=sys.stderr, flush=True)
        else:
            print(label, "P")
            emit(proof)
            sys.stdout.flush()
            print(f"{label} ({orbit} orders): proved", file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
