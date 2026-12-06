"""Independent finite checks for the tree–odd-cycle threshold review."""

from itertools import combinations_with_replacement, permutations, product
from math import comb
from pathlib import Path
import json
import re


def adjacency(edges):
    vertices = {v for edge in edges for v in edge}
    graph = {v: set() for v in vertices}
    for u, v in edges:
        assert u != v and u not in graph[v]
        graph[u].add(v)
        graph[v].add(u)
    return graph


def connected(graph):
    reached = {next(iter(graph))}
    while True:
        expanded = reached | set().union(*(graph[v] for v in reached))
        if expanded == reached:
            return len(reached) == len(graph)
        reached = expanded


def tree_shape(graph):
    def rooted(v, parent):
        return tuple(sorted(rooted(w, v) for w in graph[v] if w != parent))

    return min(rooted(v, None) for v in graph)


def free_trees(n):
    representatives = {}
    for word in product(range(n), repeat=n - 2):
        remaining = set(range(n))
        edges = []
        for i, v in enumerate(word):
            leaf = min(remaining - set(word[i:]))
            edges.append((leaf, v))
            remaining.remove(leaf)
        edges.append(tuple(remaining))
        graph = adjacency(edges)
        representatives.setdefault(tree_shape(graph), graph)
    return representatives


def check_clauses(trees):
    for path in sorted(Path("data/certificates").glob("*.cnf")):
        m, n, order, index = map(
            int, re.fullmatch(r"m(\d+)-n(\d+)-N(\d+)-t(\d+)\.cnf", path.name).groups()
        )
        expected_tree = tree_shape(adjacency(trees[str(n)][index]))
        labels = [(a, b) for b in range(1, order) for a in range(b)]
        lines = path.read_text().splitlines()
        assert lines[0].split() == ["p", "cnf", str(comb(order, 2)), str(len(lines) - 1)]
        for line in lines[1:]:
            literals = [int(token) for token in line.split()]
            assert literals.pop() == 0 and literals
            indices = [abs(literal) for literal in literals]
            assert len(set(indices)) == len(indices)
            assert all(1 <= i <= len(labels) for i in indices)
            graph = adjacency([labels[i - 1] for i in indices])
            assert connected(graph)
            if literals[0] > 0:
                assert min(literals) > 0 and len(graph) == m
                assert {len(row) for row in graph.values()} == {2}
            else:
                assert max(literals) < 0 and len(graph) == n and len(literals) == n - 1
                assert tree_shape(graph) == expected_tree
        print(f"{path.name}: {len(lines) - 1} independently checked clauses")


def check_arithmetic():
    equality = []
    x = 1
    for m in range(5, 20002, 2):
        while 2 * (x + 1) ** 2 + x + 1 <= m + 1:
            x += 1
        for offset in range(1, x + 1):
            n = m - 1 - offset
            order = 2 * n - 1
            floor_blue = (n * order) // 2 + 1
            extremal = comb(m - 1, 2) + comb(order - m + 2, 2)
            assert m <= order <= 2 * m - 5
            assert order - (m - 1) >= n // 2
            assert order - (m - 1) // 2 >= n
            assert extremal == n * (n - 1) + offset ** 2 <= floor_blue
            if extremal == floor_blue:
                equality.append((m, n))
        n = m - 2 - x
        assert 2 * (m - 1 - n) ** 2 > n + 2
        n = (2 * m + 1) // 3 - 1
        assert m - 2 + n // 2 >= 2 * n - 1
        assert 2 * (n // 2 - 1) + 1 < n
    assert equality[:4] == [(9, 6), (21, 17), (35, 30), (55, 49)]
    print(f"Arithmetic through m=20001: {len(equality)} equality pairs, first {equality[:4]}")


def ear_models():
    clique = set(range(7))
    # Path components of the forest, specified by their edge counts.
    for lengths in ((), (1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1)):
        used = 0
        edges = []
        internals = set()
        end_classes = []
        for length in lengths:
            path = list(range(used, used + length + 1))
            used += len(path)
            edges.extend(zip(path, path[1:]))
            internals.update(path[1:-1])
            end_classes.append({path[0], path[-1]})
        end_classes.extend({v} for v in range(used, 7))
        for sizes in product(range(1, 4), repeat=len(edges)):
            if sum(sizes) > 3:
                continue
            next_vertex = 7
            ear_neighbors = {v: set() for v in internals}
            for (u, v), size in zip(edges, sizes):
                if u in internals:
                    ear_neighbors[u].add(next_vertex)
                if v in internals:
                    ear_neighbors[v].add(next_vertex + size - 1)
                next_vertex += size
            rows = set()
            end_sets = {frozenset()}
            for group in end_classes:
                end_sets.update(frozenset({v}) for v in group)
                end_sets.add(frozenset(group))
            for flags in product((False, True), repeat=len(internals)):
                inside = {v for v, bit in zip(sorted(internals), flags) if bit}
                forced = set().union(*(ear_neighbors[v] for v in inside))
                for ends in end_sets:
                    rows.add(frozenset((clique - inside - ends) | forced))
            yield sorted(rows, key=lambda row: sorted(row))


def bipartition(tree):
    color = {next(iter(tree)): 0}
    steps = list(color)
    for v in steps:
        for w in tree[v] - color.keys():
            color[w] = 1 - color[v]
            steps.append(w)
    parts = [[v for v in tree if color[v] == side] for side in (0, 1)]
    return sorted(parts, key=len)


def embeds(tree, left, right, rows):
    def assign(candidates, used):
        if not candidates:
            return True
        first, *rest = candidates
        return any(assign(rest, used | {v}) for v in first - used)

    for assignment in permutations(rows):
        choices = dict(zip(left, assignment))
        candidates = [set.intersection(*(set(choices[v]) for v in tree[w])) for w in right]
        if assign(sorted(candidates, key=len), set()):
            return True
    return False


def check_ear_models(trees):
    models = list(ear_models())
    checked = 0
    for tree in trees.values():
        left, right = bipartition(tree)
        if len(left) == 1:  # Star branch uses pancyclicity directly.
            continue
        for options in models:
            for rows in combinations_with_replacement(options, len(left)):
                assert embeds(tree, left, right, rows), (tree, rows)
                checked += 1
    print(f"C11 ear-forest check: {len(models)} length patterns, {checked} tree/row pairs")


def main():
    supplied = json.loads(Path("data/trees.json").read_text())
    for n, count in [(3, 1), (5, 3), (6, 6), (7, 11)]:
        trees = free_trees(n)
        assert len(trees) == count
        assert set(trees) == {tree_shape(adjacency(edges)) for edges in supplied[str(n)]}
    print("Independent Prüfer enumeration: 1, 3, 6, 11 free trees")
    check_clauses(supplied)
    check_arithmetic()
    check_ear_models(trees)


if __name__ == "__main__":
    main()
