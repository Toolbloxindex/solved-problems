#!/usr/bin/env python3
"""Run the Stage 3 rational cover and record every input leaf result."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import resource
import subprocess
import sys
from time import monotonic

from replay_stage2 import COUNTERS, STATES, partition, require


def projected_partitions(source):
    """Reconstruct closed leaf boxes from the portable list of dyadic splits."""
    split_by_family = {family: {} for family in STATES}
    with gzip.open(source, "rt") as stream:
        for line in stream:
            family_text, path, axis, middle_text = line.rstrip("\n").split("\t")
            family = int(family_text)
            splits = split_by_family[family]
            require(path not in splits, f"F{family}: duplicate split path {path}")
            splits[path] = (axis, int(middle_text))
    result = {}
    for family, splits in split_by_family.items():
        _, axes, count, _ = STATES[family]
        root = ((0, 65536),) * len(axes)
        pending = [("root", root)]
        leaves = {}
        volume = 0
        while pending:
            path, box = pending.pop()
            split = splits.pop(path, None)
            if split is None:
                leaves[path] = " ".join(str(x) for bounds in box for x in bounds)
                volume += prod(hi - lo for lo, hi in box)
                continue
            axis, middle = split
            dimension = axes.index(axis)
            lo, hi = box[dimension]
            require(lo < middle < hi, f"F{family}: invalid split at {path}")
            pending.append((path + "R", box[:dimension] + ((middle, hi),) + box[dimension + 1:]))
            pending.append((path + "L", box[:dimension] + ((lo, middle),) + box[dimension + 1:]))
        require(not splits and len(leaves) == count and volume == 65536**len(axes),
                f"F{family}: incomplete split projection")
        result[family] = leaves
    return result


def run_shard(args, family, index, entries):
    ratio = 2 * args.area
    command = [str(args.binary.resolve()), str(family), str(ratio.numerator),
               str(ratio.denominator), str(args.depth), str(args.local),
               str(args.assignments), "1", str(args.passes), str(args.partial)]
    output = args.outdir / f"F{family}.{index}.txt"
    with output.open("w") as stream:
        subprocess.run(command, input="".join(f"{p} {b}\n" for p, b in entries),
                       text=True, stdout=stream, check=True)
    observed = {}
    for line in output.read_text().splitlines():
        path, closed, *fields = line.split()
        require(path not in observed and closed in ("0", "1")
                and len(fields) >= len(COUNTERS), f"{output}: bad row {path}")
        counters = tuple(map(int, fields[:len(COUNTERS)]))
        require(all(n >= 0 for n in counters)
                and (counters[-1] == 0) == (closed == "1")
                and (len(fields) == len(COUNTERS)) == (closed == "1"),
                f"{output}: invalid counters or residual {path}")
        observed[path] = counters
    require(observed.keys() == {path for path, _ in entries}, f"{output}: missing or foreign paths")
    return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("split_source", type=Path, help="directory of original ZIPs, or a portable split TSV.gz")
    parser.add_argument("outdir", type=Path)
    parser.add_argument("area", type=Fraction)
    parser.add_argument("--families", nargs="+", type=int, choices=STATES, default=list(STATES))
    parser.add_argument("--workers", type=int, choices=range(1, 6), default=5)
    parser.add_argument("--depth", type=int, default=10)
    parser.add_argument("--local", type=int, default=300)
    parser.add_argument("--assignments", type=int, default=1200)
    parser.add_argument("--passes", type=int, default=2)
    parser.add_argument("--partial", type=int, default=2)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--sample", type=int)
    group.add_argument("--residual", type=Path)
    args = parser.parse_args()
    args.outdir.mkdir(parents=True, exist_ok=False)
    portable = args.split_source.is_file()
    if portable:
        projections = projected_partitions(args.split_source)
        digest = sha256(args.split_source.read_bytes()).hexdigest()
    open_count = 0
    for family in args.families:
        if portable:
            entries = list(projections[family].items())
            provenance = {"split_projection_sha256": digest}
        else:
            entries = list(partition(family, args.split_source).items())
            provenance = {"root_tree_source_sha256": STATES[family][3]}
        if args.sample:
            entries = entries[::max(1, len(entries) // args.sample)][:args.sample]
        if args.residual:
            earlier = {}
            for source in sorted(args.residual.glob(f"F{family}.*.txt")):
                for line in source.read_text().splitlines():
                    path, closed, *_ = line.split()
                    require(path not in earlier and closed in ("0", "1"), "invalid residual receipt")
                    earlier[path] = closed
            require(earlier.keys() == dict(entries).keys(), "incomplete or foreign residual receipts")
            entries = [(p, b) for p, b in entries if earlier[p] == "0"]
        start = monotonic()
        cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            jobs = [pool.submit(run_shard, args, family, i, entries[i::args.workers])
                    for i in range(args.workers)]
            rows = {path: counts for job in jobs for path, counts in job.result().items()}
        end = resource.getrusage(resource.RUSAGE_CHILDREN)
        residual = [path for path, counts in rows.items() if counts[-1]]
        open_count += len(residual)
        print(json.dumps({
            "family": family, "checked": len(rows), "open_leaves": len(residual),
            "area": str(args.area), **provenance,
            "wall_seconds": round(monotonic() - start, 2),
            "child_cpu_seconds": round(end.ru_utime + end.ru_stime - cpu.ru_utime - cpu.ru_stime, 2),
            **dict(zip(COUNTERS, map(sum, zip(*rows.values())))),
        }, sort_keys=True), flush=True)
    return bool(open_count)


if __name__ == "__main__":
    sys.exit(main())
