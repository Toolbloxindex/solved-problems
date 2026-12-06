"""Generate one representative per free tree by adding a leaf."""

import argparse
import json
from pathlib import Path


def shape(order, edges):
    neighbors = [[] for _ in range(order)]
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)

    def rooted(v, parent):
        return "(" + "".join(sorted(rooted(w, v) for w in neighbors[v] if w != parent)) + ")"

    return min(rooted(v, -1) for v in range(order))


def trees_up_to(limit):
    trees = {"()": ()}
    for order in range(2, limit + 1):
        next_trees = {}
        for edges in trees.values():
            for parent in range(order - 1):
                child = (*edges, (parent, order - 1))
                next_trees.setdefault(shape(order, child), child)
        trees = dict(sorted(next_trees.items()))
        yield order, trees


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("--geng", help="compare representatives with this nauty binary")
    parser.add_argument("--output", type=Path, default=Path("data/trees.json"))
    args = parser.parse_args()
    tables = {}
    for n, trees in trees_up_to(args.limit):
        tables[n] = list(trees.values())
        if args.geng:
            from subprocess import check_output

            independent = set()
            for row in check_output([args.geng, "-cq", str(n), f"{n - 1}:{n - 1}"], text=True).splitlines():
                assert ord(row[0]) - 63 == n
                bits = "".join(f"{ord(c) - 63:06b}" for c in row[1:])
                pairs = ((a, b) for b in range(n) for a in range(b))
                edges = [edge for edge, bit in zip(pairs, bits) if bit == "1"]
                independent.add(shape(n, edges))
            assert trees.keys() == independent, n
        print(n, len(trees))
    args.output.write_text(json.dumps(tables, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
