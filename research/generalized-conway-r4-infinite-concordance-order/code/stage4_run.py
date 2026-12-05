"""Regenerate the cut-complex matrices on the frozen Stage 4 diagrams."""

import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compute import ROOT, budget, digest, memory


def run(row, args):
    profile = ROOT / ".scratch/stage4" / f"{args.output.name}.{row['id']}.time"
    command = ["/usr/bin/time", "-f", "%U %S %e %M", "-o", str(profile),
               str(args.backend), str(args.field)]
    if args.reverse:
        command.append("reverse-ties")
    diagram = "".join(" ".join(map(str, crossing)) + "\n" for crossing in row["pd"])
    env = dict(os.environ, RAYON_NUM_THREADS="1")
    started = time.monotonic()
    with subprocess.Popen(command, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, start_new_session=True, env=env) as child:
        try:
            while True:
                budget(args.start_meter, args.deadline)
                if memory() < 6 * 1024**2:
                    os.killpg(child.pid, signal.SIGSTOP)
                    while memory() < 6 * 1024**2:
                        budget(args.start_meter, args.deadline)
                        time.sleep(2)
                    os.killpg(child.pid, signal.SIGCONT)
                if time.monotonic() - started > args.case_cap:
                    raise RuntimeError(f"per-case timeout on {row['id']}")
                try:
                    output, err = child.communicate(diagram, timeout=1)
                    break
                except subprocess.TimeoutExpired:
                    diagram = None
        except BaseException:
            os.killpg(child.pid, signal.SIGKILL)
            child.communicate()
            raise
    if child.returncode:
        raise RuntimeError(f"{row['id']}, F{args.field}: {err}")
    data = {"v": [], "d": [], "e": []}
    for line in output.splitlines():
        key, *values = line.split()
        data[key].append(list(map(int, values)))
    user, sys_time, wall, rss = profile.read_text().split()
    return dict(id=row["id"], pd_sha256=digest(row["pd"]), field=args.field,
                reverse_ties=args.reverse, cpu_s=round(float(user) + float(sys_time), 2),
                wall_s=float(wall), peak_rss_kib=int(rss), **data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--field", type=int, choices=(3, 5), required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--id", action="append")
    parser.add_argument("--reverse", action="store_true")
    parser.add_argument("--start-meter", type=float, required=True)
    parser.add_argument("--deadline", type=float, required=True)
    parser.add_argument("--case-cap", type=float, default=120)
    parser.add_argument("--diagrams", type=Path, default=ROOT / "data/stage4-diagrams.json")
    parser.add_argument("--backend", type=Path,
                        default=ROOT / ".scratch/yui/target/release/examples/lts_stage4_cut")
    args = parser.parse_args()
    budget(args.start_meter, args.deadline)
    (ROOT / ".scratch/stage4").mkdir(parents=True, exist_ok=True)
    rows = json.loads(args.diagrams.read_text())
    if args.id is not None:
        assert set(args.id) <= {row["id"] for row in rows}
        rows = [row for row in rows if row["id"] in args.id]
    with args.output.open("x", encoding="utf-8") as file:
        for row in rows:
            record = run(row, args)
            print(json.dumps(record, separators=(",", ":")), file=file, flush=True)
            print(row["id"], len(record["v"]), len(record["d"]), len(record["e"]),
                  record["cpu_s"], flush=True)


if __name__ == "__main__":
    main()
