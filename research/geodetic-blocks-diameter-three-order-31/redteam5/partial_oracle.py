"""Exact completion checks on narrow intervals around diameter-three controls."""

from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
import subprocess


def edge(u, v):
    return min(u, v), max(u, v)


def decode(code):
    n = ord(code[0]) - 63
    bits = ''.join(f'{ord(c) - 63:06b}' for c in code[1:])
    pairs = ((u, v) for v in range(1, n) for u in range(v))
    return n, {pair for pair, flag in zip(pairs, bits) if flag == '1'}


def neighbors(n, edges):
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    return adjacency


def exact_predicate(n, edges, minimum, maximum):
    adjacency = neighbors(n, edges)
    if any(not minimum <= len(row) <= maximum for row in adjacency):
        return False
    diameter = 0
    for u, v in combinations(range(n), 2):
        if v in adjacency[u]:
            continue
        paths = len(adjacency[u] & adjacency[v])
        if paths:
            if paths != 1:
                return False
            diameter = max(diameter, 2)
            continue
        # A three-edge walk for a pair with no shorter path is simple.
        if sum(len(adjacency[x] & adjacency[v]) for x in adjacency[u]) != 1:
            return False
        diameter = 3
    if diameter != 3:
        return False
    for deleted in range(n):
        seed = int(deleted == 0)
        seen = {deleted, seed}
        pending = [seed]
        while pending:
            added = adjacency[pending.pop()] - seen
            seen.update(added)
            pending.extend(added)
        if len(seen) != n:
            return False
    return True


def rooted(n, edges, root):
    adjacency = neighbors(n, edges)
    labels = [root]
    parents = [-1]
    depths = [0]
    seen = {root}
    for index, u in enumerate(labels):
        for v in sorted(adjacency[u] - seen):
            seen.add(v)
            labels.append(v)
            parents.append(index)
            depths.append(depths[index] + 1)
    relabel = {old: new for new, old in enumerate(labels)}
    graph = {edge(relabel[u], relabel[v]) for u, v in edges}
    tree = {edge(parents[v], v) for v in range(1, n)}
    lateral = {edge(u, v) for u, v in combinations(range(n), 2) if depths[u] == depths[v]}
    assert tree <= graph <= tree | lateral
    siblings = [(p, q) for p, q in combinations(range(1, n), 2)
                if p not in parents and q not in parents and parents[p] == parents[q]]
    return parents, tree, lateral, graph - tree, siblings


def trial_cases():
    rng = Random(31)
    controls = ('Fh_Gg', 'IiE@GCCAW', 'IhM?GSCCG',
                'LiOK?c@Go?_O@J', 'LhK{?CD?_O_OC@', 'MiC[?CD?_OcO?B?H?')
    for code in controls:
        n, graph = decode(code)
        degree = list(map(len, neighbors(n, graph)))
        minimum, maximum = min(degree), n - 1
        assert exact_predicate(n, graph, minimum, maximum)
        for root, d in enumerate(degree):
            if d != minimum:
                continue
            parents, tree, lateral, present, siblings = rooted(n, graph, root)
            for _ in range(5):
                free = set(rng.sample(sorted(lateral), min(7, len(lateral))))
                fixed = present - free
                yield n, maximum, parents, tree | fixed, free, 'control'
                for pair in sorted(lateral - free)[:2]:
                    yield n, maximum, parents, tree | (fixed ^ {pair}), free, 'toggled'
            for p, q in siblings:
                # Free every edge whose status disagrees with that of its image,
                # so the interval admits the sibling transposition itself.
                flip = {p: q, q: p}
                swapped = {edge(flip.get(u, u), flip.get(v, v)) for u, v in present}
                free = present ^ swapped
                if not free or len(free) > 10:
                    continue
                fixed = present - free
                yield n, maximum, parents, tree | fixed, free, 'symmetric'
                pair = min(present & free)
                yield n, maximum, parents, tree | fixed | {pair}, free - {pair}, 'required boundary'
                yield n, maximum, parents, tree | fixed, free - {pair}, 'forbidden boundary'


def main():
    rows, expected = [], []
    cases, positives = Counter(), Counter()
    assignments = 0
    for n, maximum, parents, known, free, label in trial_cases():
        minimum = parents.count(0)
        verdict = False
        for size in range(len(free) + 1):
            for subset in combinations(sorted(free), size):
                verdict |= exact_predicate(n, known | set(subset), minimum, maximum)
                assignments += 1
        values = [2 if (u, v) in known else int((u, v) in free)
                  for v in range(1, n) for u in range(v)]
        rows.append(' '.join(map(str, [n, maximum, *parents[1:], *values])))
        expected.append(str(int(verdict)))
        cases[label] += 1
        positives[label] += verdict
    assert positives['symmetric'] > 0
    assert 0 < sum(positives.values()) < len(expected)
    batch = '\n'.join(rows) + '\n'
    for name in ('partial-primary', 'partial-independent'):
        executable = Path('.scratch/redteam5') / name
        actual = subprocess.check_output([executable], input=batch, text=True).splitlines()
        assert len(actual) == len(expected), (name, len(actual), len(expected))
        for index, (got, want) in enumerate(zip(actual, expected)):
            assert got == want, (name, index, rows[index], got, want)
        print(f'{name}: all {len(expected)} states agree with exact subset enumeration')
    print(f'{assignments:,} completed assignments tested per oracle batch')
    for label in sorted(cases):
        print(f'{label}: {cases[label]} states, {positives[label]} positive')


if __name__ == '__main__':
    main()
