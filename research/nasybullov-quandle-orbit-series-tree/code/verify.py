"""Independently check witness tables and count several small fixed trees."""

import argparse
from collections import Counter
import itertools
import json
from pathlib import Path
from time import perf_counter


def shape_of(table, subset):
    # Connected components of the undirected graph y -- (x ▷ y).
    if len(subset) == 1:
        return ()
    components = {y: {y} for y in subset}
    for x in subset:
        for y in subset:
            z = table[x][y]
            if components[y] is not components[z]:
                joined = components[y] | components[z]
                for point in joined:
                    components[point] = joined
    parts = {tuple(sorted(part)) for part in components.values()}
    assert len(parts) > 1, "an orbit series stabilized outside a singleton"
    return tuple(sorted(shape_of(table, part) for part in parts))


def validate(table, shape):
    n = len(table)
    for x, row in enumerate(table):
        assert len(row) == n and set(row) == set(range(n))
        assert row[x] == x
        for y in range(n):
            for z in range(n):
                assert row[table[y][z]] == table[row[y]][row[z]]
    assert shape_of(table, range(n)) == shape


def isomorphic(a, b):
    n = len(a)
    def describe(table):
        seen = set()
        parts = []
        sizes = {}
        for x in range(n):
            if x in seen:
                continue
            part = [x]
            seen.add(x)
            for y in part:
                for row in table:
                    if row[y] not in seen:
                        seen.add(row[y])
                        part.append(row[y])
            parts.append(part)
            sizes.update((y, len(part)) for y in part)

        def cycles(row, part):
            pending = set(part)
            lengths = []
            while pending:
                y = next(iter(pending))
                length = 0
                while y in pending:
                    pending.remove(y)
                    y = row[y]
                    length += 1
                lengths.append(length)
            return tuple(sorted(lengths))

        return [
            (sizes[x], tuple(sorted(cycles(table[x], part) for part in parts)),
             tuple(sorted(sum(table[y][x] == x for y in part) for part in parts)))
            for x in range(n)
        ]

    signatures = [describe(table) for table in (a, b)]
    if Counter(signatures[0]) != Counter(signatures[1]):
        return False

    mapping = {}
    unused = set(range(n))
    choices = [[u for u in range(n) if signatures[0][x] == signatures[1][u]]
               for x in range(n)]
    point_order = sorted(range(n), key=lambda x: len(choices[x]))

    def search():
        if not unused:
            return True
        x = point_order[len(mapping)]
        for u in choices[x]:
            if u not in unused:
                continue
            mapping[x] = u
            unused.remove(u)
            consistent = True
            for i, a_image in mapping.items():
                for j, b_image in mapping.items():
                    source = a[i][j]
                    target = b[a_image][b_image]
                    if ((source in mapping and mapping[source] != target)
                            or (source not in mapping and target not in unused)):
                        consistent = False
                        break
                if not consistent:
                    break
            if consistent and search():
                return True
            unused.add(u)
            del mapping[x]
        return False

    return search()


def immutable(value):
    return tuple(map(immutable, value))


def verify_witnesses(folder):
    result = []
    for path in sorted(folder.glob("order-*.json")):
        data = json.loads(path.read_text())
        high = [bucket for bucket in data["trees"] if bucket["height"] >= 3]
        for bucket in high:
            a, b = [item["table"] for item in bucket["witnesses"]]
            shape = immutable(bucket["shape"])
            validate(a, shape)
            validate(b, shape)
            assert not isomorphic(a, b)
        result.append((data["order"], len(high)))
    return result


def partitions(shape, counter):
    if not shape:
        point = next(counter)
        return (point,), []
    children = [partitions(child, counter) for child in shape]
    leaves = tuple(x for part, _ in children for x in part)
    return leaves, [(leaves, [part for part, _ in children])] + [
        node for _, nodes in children for node in nodes
    ]


def search_tree(shape):
    leaves, nodes = partitions(shape, itertools.count())
    top_parts = nodes[0][1]
    permutations = itertools.product(*(itertools.permutations(p) for p in top_parts))
    levels = {}
    for part, children in nodes:
        levels.setdefault(len(part), set()).add(part)
    candidates = [set() for _ in leaves]
    for pieces in permutations:
        perm = tuple(itertools.chain.from_iterable(pieces))
        if any(tuple(sorted(perm[y] for y in block)) not in blocks
               for blocks in levels.values() for block in blocks):
            continue
        for x in leaves:
            if perm[x] == x and all(
                all(set(map(perm.__getitem__, child)) == set(child) for child in children)
                for part, children in nodes if x in part
            ):
                candidates[x].add(perm)

    roots = []
    labelled = 0
    visited = 0

    def assign(table, x, row):
        table[x] = row
        before = -1
        while before != len(table):
            before = len(table)
            assigned = tuple(table.items())
            for a, first in assigned:
                for b, second in assigned:
                    conjugate = [0] * len(leaves)
                    for i in leaves:
                        conjugate[first[i]] = first[second[i]]
                    image = first[b]
                    implied = tuple(conjugate)
                    if implied not in candidates[image]:
                        return False
                    if image in table and table[image] != implied:
                        return False
                    table[image] = implied
        return True

    def search(assigned):
        nonlocal labelled, visited
        visited += 1
        if len(assigned) == len(leaves):
            table = tuple(assigned[x] for x in leaves)
            try:
                computed = shape_of(table, leaves)
            except AssertionError:
                return
            if computed != shape:
                return
            labelled += 1
            if not any(isomorphic(table, rep) for rep in roots):
                roots.append(table)
            return
        x = min((x for x in leaves if x not in assigned), key=lambda x: len(candidates[x]))
        for row in sorted(candidates[x]):
            updated = assigned.copy()
            if assign(updated, x, row):
                search(updated)

    search({})
    return {"classes": len(roots), "labelled": labelled, "nodes": visited,
            "row_domain_sizes": list(map(len, candidates))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    args = parser.parse_args()
    print(json.dumps({"witness_trees_checked": verify_witnesses(args.data)}), flush=True)
    s2 = ((), ())
    s3 = ((), (), ())
    a4 = (s2, s2)
    for name, root, expected in (
        ("order-6", (s2, a4), 2),
        ("order-7", ((), s2, a4), 4),
        ("order-7-with-odd-partner", (s3, a4), 0),
        ("order-9-with-odd-trivial-orbit", (s2, s3, a4), 16),
    ):
        start = perf_counter()
        result = search_tree(root)
        assert result["classes"] == expected
        print(json.dumps({"case": name, "wall_seconds": perf_counter() - start, **result}),
              flush=True)


if __name__ == "__main__":
    main()
