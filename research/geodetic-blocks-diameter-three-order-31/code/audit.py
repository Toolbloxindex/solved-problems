"""Check and package search audits, including an independent count of root trees."""

import argparse
import gzip
import io
import itertools
import json
import math
import statistics
import subprocess
import tarfile
from collections import Counter
from pathlib import Path


def multisets(types, weight, cap):
    """Coefficients of the product of (1 - y*x**size)**(-multiplicity)."""
    table = Counter({(0, 0): 1})
    for size, multiplicity in types.items():
        updated = Counter()
        for (used, total), old in table.items():
            maximum = min(cap - used, (weight - total) // size)
            for copies in range(maximum + 1):
                choices = math.comb(multiplicity + copies - 1, copies)
                updated[used + copies, total + size * copies] += old * choices
        table = updated
    return table


def rooted_counts(order, height, min_degree, max_degree, root_degree):
    types = {1: 1}
    totals = [0]
    for _ in range(height):
        root_min = root_degree or min_degree
        root_max = min(root_degree or max_degree, (order - 2) // 2 if height >= 3 else order)
        root = multisets(types, order - 1, root_max)
        totals.append(sum(root[k, order - 1] for k in range(root_min, root_max + 1)))
        child = multisets(types, order - 2, max_degree - 1)
        next_types = Counter()
        for (_, weight), count in child.items():
            next_types[weight + 1] += count
        types = {size: count for size, count in sorted(next_types.items()) if count}
    return totals[height] - totals[height - 1]


def canonical(depths, n, height, lo, hi, root_degree):
    if len(depths) != n or depths[0] != "0":
        raise ValueError(f"invalid tree {depths}")
    stack = [0]
    children = [[] for _ in depths]
    for v, raw_depth in enumerate(depths[1:], 1):
        depth = int(raw_depth)
        if not 0 < depth <= min(height, len(stack)):
            raise ValueError(f"invalid preorder depth: {depths}")
        stack = stack[:depth]
        children[stack[-1]].append(v)
        stack.append(v)
    root_children = len(children[0])
    if (
        not lo <= root_children <= hi
        or (root_degree != 0 and root_degree != root_children)
        or (height >= 3 and 2 + 2 * root_children > n)
        or any(len(kids) >= hi for kids in children[1:])
        or max(map(int, depths)) != height
    ):
        raise ValueError(f"out-of-scope tree {depths}")

    def code(v):
        return "(" + "".join(sorted(code(w) for w in children[v])) + ")"

    return code(0)


def load_audits(folder):
    all_trees = set()
    shards_seen = set()
    scope = None
    completed = []
    skipped = []
    for path in sorted(folder.glob("*.tsv")):
        timing = path.with_suffix(".time").read_text().strip().splitlines()[-1].split("\t")
        if timing[0] != "guard":
            raise ValueError(f"missing guard summary in {path}")
        status, cpu, wall, rss = int(timing[1]), float(timing[2]), float(timing[3]), int(timing[4])
        rows = [line.split("\t") for line in path.read_text().splitlines()]
        if status != 0:
            skipped.append({"file": path.name, "status": status, "cpu": cpu, "wall": wall})
            continue
        done = rows[-1]
        if done[0] != "done":
            raise ValueError(f"missing completion row in {path}")
        n, h, lo, hi, root, s, partitions, trees, seen, nodes, leaves, matches, _ = map(int, done[1:-1])
        new_scope = (n, h, lo, hi, root, partitions, trees)
        if scope is None:
            scope = new_scope
            assert rooted_counts(n, h, lo, hi, root) == trees
        assert new_scope == scope and s not in shards_seen
        shards_seen.add(s)
        ids = []
        totals = Counter()
        for row in rows[:-1]:
            if row[0] != "tree":
                assert row[0] == "graph"
                continue
            _, tree_id, depths, visited, finalists, found = row
            ids.append(int(tree_id))
            signature = canonical(depths, n, h, lo, hi, root)
            assert signature not in all_trees
            all_trees.add(signature)
            visited, finalists, found = map(int, (visited, finalists, found))
            assert visited > 0 and visited % 2 == 1 and 0 <= found <= finalists <= (visited + 1) // 2
            totals.update(nodes=visited, leaves=finalists, matches=found)
        assert ids == list(range(s, trees, partitions))
        assert (len(ids), totals["nodes"], totals["leaves"], totals["matches"]) == (seen, nodes, leaves, matches)
        assert bool(matches) == any(row[0] == "graph" for row in rows)
        completed.append(dict(shard=s, roots=seen, nodes=nodes, leaves=leaves, matches=matches,
                              cpu=cpu, wall=wall, rss_kib=rss))
    if scope is None:
        raise ValueError("no completed shards")
    return scope, completed, skipped


def durable_logs(folder, output):
    # Portable gzip with a zero timestamp and no temporary path in the header.
    with output.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as zipped:
        with tarfile.open(fileobj=zipped, mode="w") as archive:
            for path in sorted(folder.iterdir()):
                if path.suffix not in {".tsv", ".time"}:
                    continue
                payload = path.read_bytes()
                member = tarfile.TarInfo(path.name)
                member.size = len(payload)
                archive.addfile(member, io.BytesIO(payload))


def replay(binary, folder, count, mode):
    completed = (path for path in sorted(folder.glob("*.tsv"))
                 if "\n" in path.with_suffix(".time").read_text()
                 and path.with_suffix(".time").read_text().splitlines()[-1].startswith("guard\t0\t"))
    for path in itertools.islice(completed, count):
        rows = path.read_text().splitlines()
        done = rows[-1].split("\t")
        assert done[0] == "done"
        command = ["nice", "-n", "10", binary, *done[1:8], mode]
        actual = subprocess.check_output(command, text=True).splitlines()
        assert rows[:-1] == actual[:-1] and rows[-1].rsplit("\t", 1)[0] == actual[-1].rsplit("\t", 1)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--logs", type=Path)
    parser.add_argument("--binary")
    parser.add_argument("--mode", choices=("centered-audit", "centered-fast-audit"), default="centered-audit")
    parser.add_argument("--replay", type=int, default=0)
    parser.add_argument("--require-full", action="store_true")
    args = parser.parse_args()
    scope, runs, skipped = load_audits(args.folder)
    full = sorted(run["shard"] for run in runs) == list(range(scope[5]))
    if args.require_full and (not full or skipped):
        parser.error("the bundle does not contain every completed shard")
    if not 0 <= args.replay <= len(runs):
        parser.error("--replay must be between zero and the number of completed shards")
    if args.replay:
        if not args.binary:
            parser.error("--replay requires --binary")
        replay(args.binary, args.folder, args.replay, args.mode)
    if args.logs:
        durable_logs(args.folder, args.logs)
    cpu = [run["cpu"] for run in runs]
    observed = [*cpu, *(run["cpu"] for run in skipped)]
    summary = dict(scope=scope, complete=len(runs), full_coverage=full, replayed=args.replay, skipped=skipped, runs=runs,
                   cpu_mean=statistics.mean(cpu), cpu_max=max(cpu),
                   cpu_stdev=statistics.stdev(cpu) if len(cpu) > 1 else None,
                   projected_capped_cpu=statistics.mean(observed) * scope[5],
                   extrapolated_cpu=statistics.mean(cpu) * scope[5] if not skipped else None)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
