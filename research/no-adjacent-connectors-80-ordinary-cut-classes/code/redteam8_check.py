#!/usr/bin/env python3
"""Independent Stage 8 replay from the text certificate protocol."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path


@cache
def partitions(remaining):
    if not remaining:
        return ((),)
    lead, *tail = remaining
    return tuple(
        ((lead,) + group,) + rest
        for size in range(1, len(remaining))
        for group in combinations(tail, size)
        for rest in partitions(tuple(i for i in tail if i not in group))
    )


def insert(pivots, row):
    while row:
        high = row.bit_length() - 1
        if high not in pivots:
            pivots[high] = row
            return
        row ^= pivots[high]


def masks(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits -= bit


class Boundaries:
    def __init__(self, m):
        self.full = (1 << m) - 1
        self.states = [
            (1,) + inner + (last,)
            for inner in product(range(1, 5), repeat=m - 2)
            if (last := -(1 + sum(inner)) % 5)
        ]
        blocks = [tuple(masks(mask)) for mask in range(1 << m)]
        self.balances = [
            sum(1 << mask for mask, block in enumerate(blocks)
                if sum(state[i] for i in block) % 5 == 0)
            for state in self.states
        ]
        columns = [sum(1 << sum(1 << i for i in block) for block in part)
                   for part in partitions(tuple(range(m)))]
        rows = [sum(1 << j for j, column in enumerate(columns) if balanced & column == column)
                for balanced in self.balances]
        pivots = {}
        for row in rows:
            insert(pivots, row)
        trace = sum((sum(i == x for i, x in enumerate(p)) - 1) ** m
                    for p in permutations(range(5)))
        self.rank, residue = divmod(trace, 120)
        assert residue == 0 and len(pivots) == self.rank
        self.rows = [sum(1 << i for i, j in enumerate(pivots) if row >> j & 1)
                     for row in rows]


def orbits(m):
    result = Counter()
    for zeros in combinations(range(12), m):
        word = ''.join('0' if i in zeros else '1' for i in range(12))
        # For each possible side of the first cycle vertex, minimize the cut
        # over sides of the subsequent vertices by a two-state recurrence.
        best = 100
        for start in range(2):
            cost = [abs(start - int(word[0])) if s == start else 100 for s in range(2)]
            for symbol in map(int, word[1:]):
                cost = [min(cost[s], cost[1-s] + 1) + abs(s-symbol) for s in range(2)]
            best = min(best, cost[start], cost[1-start] + 1)
        if best < 4:
            continue
        orbit = [word[i:] + word[:i] for i in range(12)]
        orbit += [w[::-1] for w in orbit]
        if m == 6:
            orbit += [w.translate(str.maketrans('01', '10')) for w in orbit]
        result[min(orbit)] += 1
    return result


def cycle_relation(word, ends):
    def prefixes(side, state):
        partial = 0
        values = iter(state)
        walk = [0]
        for symbol in word[:-1]:
            if int(symbol) == side:
                partial = (partial + next(values)) % 5
            walk.append(partial)
        return walk

    left, right = ([prefixes(side, s) for s in end.states] for side, end in enumerate(ends))
    scaled = [[[(t * b) % 5 for b in walk] for t in range(1, 5)] for walk in right]
    result = [[0] * len(walks) for walks in (left, right)]
    for i, a in enumerate(left):
        for j, four_walks in enumerate(scaled):
            good = 0
            for b in four_walks:
                seen = 0
                for x, y in zip(a, b):
                    seen |= 1 << ((x + y) % 5)
                    if seen == 31:
                        break
                else:
                    good += 1
                    if good == 2:
                        result[0][i] |= 1 << j
                        result[1][j] |= 1 << i
                        break
    return [[(bits, tuple(masks(bits))) for bits in side] for side in result]


def forest(endside, blocks, splits):
    assert len(set(splits)) == len(splits) and all(0 < s <= endside.full for s in splits)
    union = 0
    for block in blocks:
        assert 0 < block <= endside.full and block.bit_count() >= 2 and not union & block
        union |= block
    assert union == endside.full
    unused = set(splits)
    for block in blocks:
        if block.bit_count() == 2:
            continue
        root = block & -block
        top = block ^ root
        clusters = {1 << i for i in masks(top)}
        sub = sorted((s for s in splits if s & top == s), key=int.bit_count)
        for node in sub + [top]:
            children = {c for c in clusters if c & node == c}
            assert len(children) == 2
            x, y = children
            assert x ^ y == node and not x & y
            clusters.difference_update(children)
            clusters.add(node)
        assert clusters == {top}
        unused.difference_update(sub)
    assert not unused
    needs = sum(1 << b for b in blocks)
    forbidden = sum(1 << s for s in splits)
    return [i for i, balance in enumerate(endside.balances)
            if balance & needs == needs and not balance & forbidden]


def replay(tokens, ends, compatible, totals):
    def mark(side, bits, knowledge):
        zero, span = knowledge[side]
        for i in masks(bits & ~zero):
            insert(span, ends[side].rows[i])
        knowledge[side] = zero | bits, span

    def prove(knowledge):
        totals['nodes'] += 1
        while True:
            rule, side = next(tokens), int(next(tokens))
            assert side in (0, 1)
            other = 1 - side
            if rule != 'F':
                break
            row = int(next(tokens))
            assert 0 <= row < len(ends[side].rows) and not (knowledge[side][0] >> row & 1)
            zero, known = knowledge[other]
            trial = known.copy()
            target = ends[other].rank
            for index in compatible[side][row][1]:
                if len(trial) == target:
                    break
                if not (zero >> index & 1):
                    insert(trial, ends[other].rows[index])
            assert len(trial) == target, 'conditional rank fails'
            mark(side, 1 << row, knowledge)
            totals['force'] += 1
        if rule == 'R':
            assert len(knowledge[side][1]) == ends[side].rank
            totals['leaves'] += 1
            return
        assert rule in ('C', 'T')
        count = int(next(tokens))
        assert 1 <= count <= 4
        blocks = [int(next(tokens)) for _ in range(count)]
        if rule == 'C':
            assert all(b.bit_count() <= 3 for b in blocks)
            splits = []
        else:
            count = int(next(tokens))
            assert 1 <= count <= 5
            splits = [int(next(tokens)) for _ in range(count)]
        possible = forest(ends[side], blocks, splits)
        children = [row for row in possible if not (knowledge[side][0] >> row & 1)]
        if not children:
            totals['leaves'] += 1
        for row in children:
            branch = [(zero, span.copy()) for zero, span in knowledge]
            mark(other, compatible[side][row][0], branch)
            prove(branch)

    prove([(0, {}), (0, {})])


def short_path_check():
    # Orient every path edge along the return path. Use actual before/after
    # incidence imbalances at the two endpoints and the internal vertices.
    sharp = set()
    checked = 0
    for length in (1, 2):
        for p, q, *path in product(range(1, 5), repeat=length+2):
            old = [p - path[-1]] + [path[-1] - p] if length == 1 else (
                [p - path[-1], path[-1] - path[0], path[0] - p])
            bad = set()
            for t in range(1, 5):
                changed = [(t * v + q - t * p) % 5 for v in path]
                new = [q - changed[-1], changed[-1] - q] if length == 1 else (
                    [q - changed[-1], changed[-1] - changed[0], changed[0] - q])
                assert all((n - t * o) % 5 == 0 for n, o in zip(new, old))
                if 0 in changed:
                    bad.add(t)
                checked += 1
            assert len(bad) <= length
            if len(bad) == length:
                sharp.add(length)
    assert sharp == {1, 2}
    print(f'Path correction: {checked} scale tests; bound attained at lengths 1 and 2')


def run(path, split):
    tokens = iter(path.read_text().split())
    assert [next(tokens) for _ in range(3)] == ['stage8-short-path-v1', str(split), '2']
    ends = Boundaries(split), Boundaries(12 - split)
    orders = orbits(split)
    expected_classes, expected_labelled = {4: (23, 387), 5: (33, 684), 6: (31, 816)}[split]
    assert (len(orders), sum(orders.values())) == (expected_classes, expected_labelled)
    actual = Counter()
    totals = Counter()
    for op in tokens:
        if op == 'end':
            break
        assert op == 'case'
        word, weight = next(tokens), int(next(tokens))
        assert word in orders and word not in actual and orders[word] == weight
        actual[word] = weight
        replay(tokens, ends, cycle_relation(word, ends), totals)
    else:
        raise ValueError('missing archive end')
    assert next(tokens, None) is None
    remaining = set(orders) - set(actual)
    assert remaining == {
        4: {'010101011111', '010101101111'},
        5: {'000101101111', '000110011111', '000110101111', '001010011111'},
        6: {'000010101111'},
    }[split]
    print(f'{split}+{12-split}: {len(actual)}/{len(orders)} classes, '
          f'{sum(actual.values())}/{sum(orders.values())} labelled, '
          f'ranks {ends[0].rank},{ends[1].rank}, {dict(totals)}')
    print('Unresolved:', ' '.join(f'{word}({orders[word]})' for word in sorted(remaining)))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('split', type=int, choices=(4, 5, 6))
    parser.add_argument('archive', type=Path)
    args = parser.parse_args()
    short_path_check()
    run(args.archive, args.split)
