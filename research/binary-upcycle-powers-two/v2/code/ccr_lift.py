#!/usr/bin/env python3
"""Complemented cycling register lift, replayable without solver dependencies."""
import argparse
from collections import Counter, deque
from pathlib import Path
from time import perf_counter

from upcycle import DATA, balance, cube_edge, cube_matching, euler_components, load, verify


COMPLEMENT = str.maketrans("01", "10")


def step(word):
    return word[1:] + complement(word[0])


def complement(word):
    return word.translate(COMPLEMENT)


def xor(left, right):
    assert len(left) == len(right)
    return "".join(str(int(a != b)) for a, b in zip(left, right))


def ccr_matching(contexts, n):
    edges = set()
    for context in contexts:
        word = context + "*"
        for _ in range(2 * n):
            edge = cube_edge(word)
            assert edge not in edges
            edges.add(edge)
            word = step(word)
        assert word == context + "*"
    cube_matching(edges, n)
    return edges


def spanning_tree(contexts):
    start = min(contexts)
    children = Counter()
    seen = {start}
    todo = deque([start])
    tree = []
    width = len(start)
    while todo:
        vertex = todo.popleft()
        for i in range(width):
            neighbor = vertex[:i] + complement(vertex[i]) + vertex[i + 1:]
            if neighbor in contexts and neighbor not in seen:
                tree.append((vertex, neighbor, i))
                seen.add(neighbor)
                children[vertex] += 1
                todo.append(neighbor)
    assert seen == contexts
    assert {i for _, _, i in tree} == set(range(width))
    # A nonroot leaf in this rooted tree is also a leaf of the undirected tree.
    leaf = min(vertex for vertex in seen - {start} if not children[vertex])
    return tree, leaf


def double(contexts, m):
    _, leaf = spanning_tree(contexts)
    lifted = set()
    for b in sorted(contexts):
        for value in range(1 << (m - 1)):
            p = format(value, f"0{m - 1}b")
            lifted.add(p + "0" + xor(p, b))
    # In the t=0 layer remove the context (0,0,leaf) and retain its opposite sign.
    removed = "0" * m + leaf
    lifted.remove(removed)
    lifted.add(complement(removed))
    assert len(lifted) == len(contexts) * (1 << (m - 1))
    return lifted, leaf


def orbit_id(word, n):
    words = []
    for _ in range(2 * n):
        words.append(word)
        word = step(word)
    assert len(set(words)) == 2 * n
    return min(words)


def audit(contexts, n):
    start = perf_counter()
    edges = ccr_matching(contexts, n)
    match_time = perf_counter() - start
    tree, _ = spanning_tree(contexts)
    assert balance(edges, n) == (Counter(), Counter())
    cycles = euler_components(edges, n)
    assert len(cycles) == 1
    cycle = cycles[0]
    count = verify(cycle, n)
    total = perf_counter() - start
    print(f"n={n} contexts={len(contexts)} windows={len(cycle)} words={count} "
          f"tree_edges={len(tree)} components=1 matching_s={match_time:.6f} "
          f"audit_s={total:.6f}", flush=True)
    return cycle


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    load("witness-n4", 4)
    load("witness-n8", 8)
    load("workshop-n8", 8)
    seed = set((DATA / "ccr-seed-n8.txt").read_text().split())
    tree, _ = spanning_tree(seed)
    for vertex, neighbor, coordinate in tree:
        print(f"seed tree {vertex} {neighbor} coordinate={coordinate + 1}")
    for b in sorted(seed):
        print(f"seed orbits {b} {orbit_id(b+'0', 8)} {orbit_id(b+'1', 8)}")
    audit(seed, 8)
    start = perf_counter()
    lifted, leaf = double(seed, 8)
    print(f"lift_s={perf_counter() - start:.6f} base_leaf={leaf}")
    cycle = audit(lifted, 16)
    if args.out:
        args.out.write_text(cycle + "\n")


if __name__ == "__main__":
    main()
