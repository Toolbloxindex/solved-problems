"""Recheck clause semantics, small colorings and reported extremal graphs."""

from collections import Counter
import itertools
from math import comb, isqrt
from pathlib import Path
import json
import re
import sys


def has_copy(host, pattern_order, edges):
    """Generic adjacency backtracking, also used to check red clause shapes."""
    neighbors = [set() for _ in range(pattern_order)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    order = sorted(range(pattern_order), key=lambda v: -len(neighbors[v]))
    image = {}

    def visit(i, unused):
        if i == pattern_order:
            return True
        v = order[i]
        candidates = unused
        for w in neighbors[v] & image.keys():
            candidates = candidates & host[image[w]]
        for x in candidates:
            if len(host[x]) < len(neighbors[v]):
                continue
            image[v] = x
            found = visit(i + 1, unused - {x})
            del image[v]
            if found:
                return True
        return False

    return visit(0, set(range(len(host))))


def graph(n, edges):
    rows = [set() for _ in range(n)]
    for a, b in edges:
        rows[a].add(b)
        rows[b].add(a)
    return rows


def complement(rows):
    return [set(range(len(rows))) - {a} - row for a, row in enumerate(rows)]


def path(n):
    return [(v, v + 1) for v in range(n - 1)]


def cycle(n):
    return [*path(n), (n - 1, 0)]


def connected(rows, vertices):
    pending = [min(vertices)]
    visited = set(pending)
    for v in pending:
        for w in rows[v] - visited:
            visited.add(w)
            pending.append(w)
    return visited == vertices


def clauses(pathname, N, m, n, tree):
    labels = [None, *((a, b) for b in range(N) for a in range(b))]
    with open(pathname) as source:
        header = source.readline().split()
        assert header[:2] == ["p", "cnf"]
        assert int(header[2]) == comb(N, 2)
        count = 0
        for line in source:
            terms = list(map(int, line.split()))
            assert terms[-1] == 0
            terms.pop()
            assert len(set(terms)) == len(terms) and all(0 < abs(x) < len(labels) for x in terms)
            edges = [labels[abs(x)] for x in terms]
            vertices = {v for edge in edges for v in edge}
            rows = graph(N, edges)
            if all(x > 0 for x in terms):
                assert len(vertices) == m and len(edges) == m
                assert all(len(rows[v]) == 2 for v in vertices) and connected(rows, vertices)
            else:
                assert all(x < 0 for x in terms)
                assert len(vertices) == n and len(edges) == n - 1 and has_copy(rows, n, tree)
            count += 1
        assert count == int(header[3])
    return count


def verify_patterns(n, m, log, trees):
    N = 2 * n - 2
    counts = Counter()
    seen = 0
    for line in Path(log).read_text().splitlines():
        case = re.fullmatch(r"m\d+-n\d+-N\d+-t(\d+)", line)
        if case:
            tree = trees[str(n)][int(case[1])]
        end = re.match(r">Z (\d+) graphs generated ", line)
        if end:
            expected = int(end[1])
            seen = 0
        if line.startswith("red"):
            host = graph(N, (tuple(map(int, entry.split("-"))) for entry in line.split()[1:]))
            blue = complement(host)
            assert not has_copy(host, n, tree)
            assert not has_copy(blue, m, cycle(m))
            red_cliques = sorted(map(len, host)) == [n - 2] * N and all(host[w] | {w} == host[0] | {0} for w in host[0])
            clique = any(all(b in blue[a] for a, b in itertools.combinations(group, 2))
                         for group in itertools.combinations(range(N), m - 1))
            kind = "two_red_cliques" if red_cliques else "blue_clique" if clique else "other"
            counts[kind] += 1
            seen += 1
        if line.startswith("complete"):
            assert seen == expected
    return dict(counts)


def exhaustive_counts(filename):
    by_case = {}
    for line in Path(filename).read_text().splitlines():
        case = re.fullmatch(r"(m\d+-n\d+-N\d+-t\d+)(?:\.tree)?", line)
        if case:
            layer_counts = by_case.setdefault(case[1], {})
        layer = re.match(r"order=(\d+) examined=\d+ kept=(\d+)", line)
        if layer:
            layer_counts[int(layer[1])] = int(layer[2])
    return by_case


def compare_exhaustive(m, n, expected):
    main_counts = exhaustive_counts(f"data/exhaustive-m{m}-n{n}.log")
    other_counts = exhaustive_counts(f"data/extensions-m{m}-n{n}.log")
    # geng can bypass PRUNE at an early order with only one graph.
    complete = 0
    N = 2 * n - 1
    for case, other in other_counts.items():
        main = main_counts[case]
        if N not in main or N not in other:
            continue
        assert main[N] == other[N] == 0
        assert all(main[i] == other[i] for i in main.keys() & other.keys()), case
        complete += 1
    assert complete == expected
    print("exhaustive layer agreement", m, n, complete)


def main():
    trees = json.loads(Path("data/trees.json").read_text())
    for m in range(5, 16, 2):
        s = (2 * m + 1) // 3
        n = s - 1
        a = n // 2 - 1
        N = m - 1 + a
        red = graph(N, ((u, v) for u, v in itertools.combinations(range(N), 2) if u < a))
        assert not has_copy(red, n, path(n))
        # The blue graph is K_{m-1} with isolated vertices by construction.
        blue = complement(red)
        assert sorted(map(len, blue)) == [0] * a + [m - 2] * (m - 1)
        assert N >= 2 * n - 1
        print("path lower", m, n, N)
    for N in (4, 5):
        labels = list(itertools.combinations(range(N), 2))
        survivors = 0
        for mask in range(1 << len(labels)):
            red = graph(N, (edge for i, edge in enumerate(labels) if (mask >> i) & 1))
            survivors += not has_copy(red, 3, path(3)) and not has_copy(complement(red), 5, cycle(5))
        assert survivors == {4: 10, 5: 0}[N]
        print("labeled P3 vs C5", N, 1 << len(labels), survivors)
    for m, n in [(7, 5), (9, 6)]:
        print("extremal", m, n, verify_patterns(n, m, f"data/extremal-m{m}-n{n}.log", trees))
    for m in range(5, 20002, 2):
        x = (isqrt(8 * m + 9) - 1) // 4
        n = m - 1 - x
        assert 2 * x * x + x <= m + 1 < 2 * (x + 1) ** 2 + x + 1
        assert n >= (2 * m + 1) // 3
        assert comb(m - 1, 2) + comb(2 * n - m + 1, 2) == n * (n - 1) + x * x
        assert x * x <= n // 2 + 1 and n - x >= n // 2
    print("density arithmetic", 9999, "odd m from 5 through 20001")
    compare_exhaustive(9, 6, 6)
    compare_exhaustive(11, 7, 9)
    for filename in sys.argv[1:]:
        case = re.fullmatch(r"m(\d+)-n(\d+)-N(\d+)-t(\d+)\.cnf", Path(filename).name)
        m, n, N, index = map(int, case.groups())
        print("semantic clauses", Path(filename).name, clauses(filename, N, m, n, trees[str(n)][index]))


if __name__ == "__main__":
    main()
