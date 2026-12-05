"""Check graph6 witnesses and replay small published census counts independently."""

import argparse
import itertools
import subprocess
from collections import Counter
from pathlib import Path

# Stober–Weiß (2026), Table 2, order 3 through 13.
BLOCKS = dict(enumerate((1, 1, 2, 1, 3, 1, 3, 4, 3, 1, 9), start=3))
CONNECTED = {3: 2, 4: 4, 5: 10, 6: 23}


def pairs(n):
    return [(u, v) for v in range(1, n) for u in range(v)]


def graph6(word):
    n = ord(word[0]) - 63
    if not 1 <= n < 63:
        raise ValueError("expected short graph6")
    widths = [(ord(char) - 63) for char in word[1:]]
    if any(not 0 <= code < 64 for code in widths):
        raise ValueError("invalid graph6 characters")
    bits = [(code >> shift) & 1 for code in widths for shift in range(5, -1, -1)]
    edges = pairs(n)
    if not len(edges) <= len(bits) < len(edges) + 6 or any(bits[len(edges):]):
        raise ValueError("invalid graph6 length or padding")
    return adjacency(n, (edge for edge, flag in zip(edges, bits) if flag))


def adjacency(n, edges):
    graph = [set() for _ in range(n)]
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    return graph


def metric(graph):
    """Floyd–Warshall and shortest path counts in increasing distance order."""
    n = len(graph)
    dist = [[0 if u == v else 1 if v in graph[u] else n for v in range(n)] for u in range(n)]
    for w in range(n):
        for u in range(n):
            for v in range(n):
                dist[u][v] = min(dist[u][v], dist[u][w] + dist[w][v])
    if any(n in row for row in dist):
        return None
    for root, row in enumerate(dist):
        ways = [0] * n
        ways[root] = 1
        for v in sorted(range(n), key=row.__getitem__)[1:]:
            ways[v] = sum(ways[u] for u in graph[v] if row[u] + 1 == row[v])
            if ways[v] != 1:
                return None
    return min(map(max, dist)), max(map(max, dist))


def connected_after_removal(graph, excluded):
    target = set(range(len(graph))) - {excluded}
    frontier = {min(target)}
    visited = set()
    while frontier:
        visited |= frontier
        frontier = set().union(*(graph[u] for u in frontier)) & (target - visited)
    return visited == target


def block(graph):
    return all(connected_after_removal(graph, v) for v in range(len(graph)))


def canonical_small(graph):
    # All n! permutations, for the independent labeled search at n <= 6.
    return min(
        tuple(order[v] in graph[order[u]] for u, v in pairs(len(graph)))
        for order in itertools.permutations(range(len(graph)))
    )


def isomorphic(left, right):
    def signature(graph, u):
        return len(graph[u]), tuple(sorted(len(graph[v]) for v in graph[u]))

    options = [
        [v for v in range(len(right)) if signature(right, v) == signature(left, u)]
        for u in range(len(left))
    ]
    order = sorted(range(len(left)), key=lambda u: len(options[u]))
    assigned = {}

    def visit(i, used):
        if i == len(order):
            return True
        u = order[i]
        for v in options[u]:
            if v in used or any((x in left[u]) != (y in right[v]) for x, y in assigned.items()):
                continue
            assigned[u] = v
            if visit(i + 1, used | {v}):
                return True
            del assigned[u]
        return False

    return visit(0, set())


def known_witnesses(folder):
    histograms = {}
    for n, expected in BLOCKS.items():
        lines = (folder / f"n{n}.tsv").read_text().splitlines()
        witnesses = []
        counts = Counter()
        for row in lines:
            fields = row.split("\t")
            if fields[0] != "graph":
                continue
            _, d, word = fields
            graph = graph6(word)
            distances = metric(graph)
            assert len(graph) == n and distances is not None and distances[1] == int(d)
            assert block(graph) and not any(isomorphic(graph, other) for other in witnesses)
            counts[int(d)] += 1
            witnesses.append(graph)
        recorded = next(row.split("\t") for row in lines if row.startswith("done\t"))
        assert len(witnesses) == expected == int(recorded[13])
        histograms[n] = dict(sorted(counts.items()))
        print(f"published blocks n={n}: {expected}, diameter histogram {histograms[n]}")
    return histograms


def check_centered(folder, histograms, binary):
    for n in range(4, 15):
        lines = (folder / f"centered-n{n}.tsv").read_text().splitlines()
        graphs = [graph6(row.split("\t")[2]) for row in lines if row.startswith("graph\t")]
        expected = histograms[n].get(3, 0) if n in histograms else 1  # Table 4's h(3,2,0).
        assert len(graphs) == expected
        for graph in graphs:
            assert metric(graph) == (3, 3) and block(graph)
        if binary:
            command = ["nice", "-n", "10", binary, str(n), "3", "2", str(n - 1),
                       "0", "0", "1", "centered-fast-list"]
            optimized = subprocess.check_output(command, text=True).splitlines()
            assert [row for row in optimized if row.startswith("graph\t")] == [
                row for row in lines if row.startswith("graph\t")
            ]
    print("diameter-3 pruning reproduces the diameter-3 subcensus through n=14")
    if binary:
        print("optimized pruning reproduces every diameter-3 witness through n=14")


def brute_small():
    for n, expected in CONNECTED.items():
        edges = pairs(n)
        connected, blocks = set(), set()
        for mask in range(1 << len(edges)):
            if mask.bit_count() < n - 1:
                continue
            graph = adjacency(n, (edge for i, edge in enumerate(edges) if mask & (1 << i)))
            if any(not neighbors for neighbors in graph) or metric(graph) is None:
                continue
            key = canonical_small(graph)
            connected.add(key)
            if block(graph):
                blocks.add(key)
        assert len(connected) == expected and len(blocks) == BLOCKS[n]
        print(f"independent labeled brute force n={n}: {len(connected)} connected, {len(blocks)} blocks")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--brute", action="store_true")
    parser.add_argument("--binary")
    args = parser.parse_args()
    histograms = known_witnesses(args.folder)
    check_centered(args.folder, histograms, args.binary)
    if args.brute:
        brute_small()


if __name__ == "__main__":
    main()
