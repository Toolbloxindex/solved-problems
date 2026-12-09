#!/usr/bin/env python3
"""Replay a bounded sequential sweep with per-point results written as JSONL."""

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
CAMPAIGN = HERE.parent
METER = Path("/var/lib/conjecture-bridge-send/meter.json")


def remaining():
    return float(json.loads(METER.read_text())["windows"][0]["remaining"])


def guard(args):
    with (CAMPAIGN / "PLAN.md").open() as plan:
        plan.readline()
        header = []
        for line in plan:
            if line.strip() == "---":
                break
            header.append(line)
    if "status: active\n" not in header:
        raise SystemExit("campaign inactive")
    if args.deadline and time.time() >= args.deadline:
        raise SystemExit("wall clock cap reached")
    if args.start_meter is not None and remaining() <= args.start_meter - 3:
        raise SystemExit("shared meter cap reached")


def mem_available():
    with Path("/proc/meminfo").open() as mem:
        return next(int(line.split()[1]) for line in mem if line.startswith("MemAvailable:"))


def compute(args, path, output, timing):
    command = [
        "nice", "-n", "10",
        "/usr/bin/time", "-f", "%e %U %S %M", "-o", str(timing),
        str(HERE / "local-singular.sh"), "-q", str(path),
    ]
    clock = time.monotonic()
    with output.open("w") as log, subprocess.Popen(
        command, stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
    ) as process:
        stopped = False
        try:
            while process.poll() is None:
                guard(args)
                if time.monotonic() - clock > args.seconds:
                    return "timeout"
                low_memory = mem_available() < 6 * 1024**2
                if low_memory != stopped:
                    os.killpg(process.pid, signal.SIGSTOP if low_memory else signal.SIGCONT)
                    stopped = low_memory
                time.sleep(0.05)
            return "finished" if process.returncode == 0 else f"exit_{process.returncode}"
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGKILL)


def result(log, row):
    integers = ("PATCHSIZE", "TRIANGULAR", "ELIMINATED", "INITIAL_CI", "JETDIM", "STDSIZE", "CONESIZE", "DIMENSION",
                "SQUAREFREE_DP", "PARAMDIM", "PD", "COMPACT_PD", "DEPTH")
    lines = log.splitlines()
    for line in lines:
        key, _, value = line.partition(" ")
        if key in integers:
            row[key.lower()] = int(value)
        if key in {"H", "PARAMH"}:
            row[key.lower()] = [int(x) for x in value.split(",")]
            while row[key.lower()] and not row[key.lower()][-1]:
                row[key.lower()].pop()
    if "G_BEGIN" in lines and "G_END" in lines:
        row["basis"] = log.split("G_BEGIN\n", 1)[1].split("\nG_END", 1)[0].splitlines()
    if "BETTI" in lines and "DONE" in lines:
        row["betti"] = [list(map(int, line.split()))
                        for line in lines[lines.index("BETTI") + 1:lines.index("DONE")]]
    if any(line.lstrip().startswith("?") for line in lines):
        row["status"] = "singular_error"
        row["diagnostics"] = [line.strip() for line in lines if line.lstrip().startswith("?")][:6]
    if row["status"] != "finished":
        return
    n = row["n"]
    if "DONE" not in lines and row.get("jetdim", n - 1) > n - 1:
        row["status"] = "inconclusive"
        return
    if ("DONE" not in lines or row.get("dimension") != n - 1
            or row.get("patchsize") != math.comb(n - 1, 2)):
        row["status"] = "invalid"
        return
    if row["paramdim"] == 0:
        row["cm_parameter_test"] = row["paramh"] == row["h"]
    row["multiplicity"] = sum(row["h"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", nargs="+", type=int)
    parser.add_argument("--masks", nargs="+", type=int, default=[0])
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--exclude-identity", action="store_true")
    parser.add_argument("--prime", type=int, default=0)
    parser.add_argument("--route", choices=("local", "homogenized", "weighted", "rees"), default="local")
    parser.add_argument("--resolution", action="store_true")
    parser.add_argument("--basis", action="store_true")
    parser.add_argument("--unreduced-id", action="store_true")
    parser.add_argument("--no-linear-elimination", action="store_true")
    parser.add_argument("--slim", action="store_true")
    parser.add_argument("--hilbert-driven", action="store_true")
    parser.add_argument("--quantum", action="store_true")
    parser.add_argument("--q-first", action="store_true")
    parser.add_argument("--fast", action="store_true")
    parser.add_argument("--jet-bound", type=int, default=0)
    parser.add_argument("--inverse-equations", action="store_true")
    parser.add_argument("--cell-seed", type=int, default=0)
    parser.add_argument("--seconds", type=float, default=10)
    parser.add_argument("--start-meter", type=float)
    parser.add_argument("--deadline", type=int)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    scratch = CAMPAIGN / ".scratch" / args.output.stem
    scratch.mkdir(parents=True, exist_ok=True)
    if args.output.exists():
        parser.error("output already exists")
    with args.output.open("x", buffering=1) as output:
        for n in args.sizes:
            masks = range(2 ** (n - 1)) if args.all else args.masks
            for mask in masks:
                if mask == 0 and args.exclude_identity:
                    continue
                guard(args)
                stem = scratch / f"n{n}-{mask}"
                program, raw, timing = (stem.with_suffix(f".{extension}")
                                        for extension in ("sing", "log", "time"))
                options = [
                    str(n), "--prime", str(args.prime), "--route", args.route,
                    "--mask", str(mask), "--cell-seed", str(args.cell_seed),
                    "--jet-bound", str(args.jet_bound),
                ]
                for enabled, flag in ((args.basis, "--basis"), (args.resolution, "--resolution"),
                                      (args.unreduced_id, "--unreduced-id"),
                                      (args.no_linear_elimination, "--no-linear-elimination"),
                                      (args.slim, "--slim"), (args.quantum, "--quantum"),
                                      (args.q_first, "--q-first"), (args.fast, "--fast"),
                                      (args.hilbert_driven, "--hilbert-driven"),
                                      (args.inverse_equations, "--inverse-equations")):
                    if enabled:
                        options.append(flag)
                with program.open("w") as stream:
                    subprocess.run([sys.executable, "-B", str(HERE / "patch.py"), *options],
                                   stdout=stream, check=True)
                row = dict(n=n, mask=mask, prime=args.prime, route=args.route,
                           seed=args.cell_seed, unreduced_id=args.unreduced_id,
                           slim=args.slim, no_linear_elimination=args.no_linear_elimination,
                           quantum=args.quantum, q_first=args.q_first, fast=args.fast, jet_bound=args.jet_bound,
                           hilbert_driven=args.hilbert_driven, inverse_equations=args.inverse_equations,
                           input_sha256=hashlib.sha256(program.read_bytes()).hexdigest())
                row["status"] = compute(args, program, raw, timing)
                result(raw.read_text(errors="replace"), row)
                if timing.exists() and row["status"] == "finished":
                    wall, user, system, rss = timing.read_text().split()
                    row.update(wall_s=float(wall), cpu_s=float(user)+float(system), peak_kib=int(rss))
                output.write(json.dumps(row, separators=(",", ":")) + "\n")
                if row["status"] not in {"finished", "inconclusive"} or row.get("cm_parameter_test") is False:
                    print({key: value for key, value in row.items() if key != "basis"}, flush=True)


if __name__ == "__main__":
    main()
