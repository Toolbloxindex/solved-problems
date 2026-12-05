#!/usr/bin/env python3
"""Replay the eleven-point proof from Panorias's outer split trees alone."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import resource
import subprocess
from time import monotonic
from zipfile import ZipFile

STATES = {
    4: ("results/global_cover", "bf", 240, "206f6b7ddafc471e0a092e2f52cd225c6ff1fcb7398daae8f2eebe081df5f345"),
    5: ("results/global_cover", "bdef", 838, "f5433d55bcc5bafc89bf8be5beb8b6632e1eb8a895857420be76a056b474685c"),
    6: ("results/global_cover_v3_ordered", "abcdef", 2607, "0204acb6c7612e6393766ac2fb48ece89c9e9df2cabb9a5a7a73a1536717e8c9"),
}
COUNTERS = ("outer", "direct", "graph", "color", "full_assignments", "local", "graph_closed", "unresolved")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def partition(family, archive_dir):
    directory, axis, count, digest = STATES[family]
    filename = archive_dir / f"Heilbronn10_Certificates_M{family}_v1.1.zip"
    with ZipFile(filename) as archive:
        raw = archive.read(f"M{family}/{directory}/cover_state.json")
    require(sha256(raw).hexdigest() == digest, f"F{family}: unexpected partition data")
    state = json.loads(raw)
    root = {name: [0, 65536] for name in axis}
    require(state["family"] == f"F{family}" and state["denominator"] == 65536
            and state["root"] == root, f"F{family}: incorrect root")
    records = state["splits"]
    split = {record["path"]: record for record in records}
    require(len(split) == len(records), "duplicate split path")

    pending = [("root", root)]
    leaves = {}
    while pending:
        path, box = pending.pop()
        if path not in split:
            leaves[path] = " ".join(str(x) for name in axis for x in box[name])
            continue
        record = split.pop(path)
        v, m = record["var"], record["mid"]
        lo, hi = box[v]
        require(type(m) is int and lo < m < hi, f"bad split at {path}")
        pending.append((path + "R", box | {v: [m, hi]}))
        pending.append((path + "L", box | {v: [lo, m]}))
    require(not split and len(leaves) == count, f"F{family}: incomplete tree")
    return leaves


def run_shard(binary, outdir, family, index, entries, color):
    command = [str(binary), str(family), "221", "2500", "10", "300", "1200", str(color), "2", "2"]
    out = outdir / f"F{family}.{index}.txt"
    with out.open("w") as stream:
        subprocess.run(command,
                       input="".join(f"{path} {box}\n" for path, box in entries),
                       text=True, stdout=stream, check=True)
    observed = {}
    for line in out.read_text().splitlines():
        path, closed, *fields = line.split()
        require(path not in observed and closed == "1" and len(fields) == len(COUNTERS),
                f"{out}: invalid or unresolved result for {path}")
        observed[path] = tuple(map(int, fields))
        require(all(n >= 0 for n in observed[path]) and observed[path][-1] == 0,
                f"{out}: invalid counters or unresolved leaf for {path}")
    require(observed.keys() == {path for path, _ in entries}, f"{out}: omitted or foreign paths")
    return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("archive_dir", type=Path)
    parser.add_argument("outdir", type=Path)
    parser.add_argument("--workers", type=int, choices=range(1, 6), default=5)
    parser.add_argument("--no-color", action="store_true")
    args = parser.parse_args()
    args.outdir.mkdir(parents=True, exist_ok=False)
    for family in STATES:
        entries = list(partition(family, args.archive_dir).items())
        wall = monotonic()
        cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            jobs = [
                pool.submit(run_shard, args.binary.resolve(), args.outdir, family, i,
                            entries[i::args.workers], int(not args.no_color))
                for i in range(args.workers)
            ]
            rows = {path: counts for job in jobs for path, counts in job.result().items()}
        require(len(rows) == len(entries), f"F{family}: incomplete replay")
        end = resource.getrusage(resource.RUSAGE_CHILDREN)
        print(json.dumps({
            "family": family, "checked": len(rows),
            "root_tree_source_sha256": STATES[family][3],
            "wall_seconds": round(monotonic() - wall, 2),
            "child_cpu_seconds": round(end.ru_utime + end.ru_stime - cpu.ru_utime - cpu.ru_stime, 2),
            **dict(zip(COUNTERS, map(sum, zip(*rows.values())))),
        }, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
