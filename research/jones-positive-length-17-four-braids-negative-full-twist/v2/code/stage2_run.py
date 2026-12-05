"""Run finite Stage 2 shards with durable logs and campaign budget checks."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
METER = Path("/var/lib/conjecture-bridge-send/meter.json")
SUMMARY = re.compile(r"^(left|right) n=(\d+) k=(\d+) (first|last)=(\d+) .+ forms=(\d+) knots=(\d+) hits=(\d+)$")


def check_campaign(deadline, baseline):
    plan_path = ROOT / "PLAN.md"
    if plan_path.exists() or deadline is not None or baseline is not None:
        plan = plan_path.read_text().split("---", 2)[1]
        if not re.search(r"^status: active\s*$", plan, re.MULTILINE):
            raise SystemExit("Campaign status is no longer active")
    if deadline and time.time() >= deadline:
        raise SystemExit("Computation deadline reached")
    if baseline is not None:
        current = json.loads(METER.read_text())["windows"][0]["remaining"]
        if baseline - current >= 3:
            raise SystemExit(f"Campaign meter limit reached: {baseline} to {current}")


def valid_log(path, side, n, k, shard):
    try:
        log = path.read_text().splitlines()
    except FileNotFoundError:
        return False
    if not log or not (m := SUMMARY.fullmatch(log[-1])):
        return False
    return (m[1], int(m[2]), int(m[3]), int(m[5]), int(m[8])) == (
        side, n, k, shard, len(log) - 1
    ) and all(re.fullmatch(rf"hit [123]{{{n}}}", line) for line in log[:-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("side", choices=["left", "right"])
    parser.add_argument("binary", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument("--workers", type=int, choices=range(1, 6), default=3)
    parser.add_argument("--deadline", type=int)
    parser.add_argument("--baseline", type=float)
    args = parser.parse_args()
    args.destination.mkdir(parents=True, exist_ok=True)
    jobs = {}
    pending = list(range(1, 24))
    # Heaviest single-letter roots tend to be early and late. Start both ends.
    pending = [1, 7, 2, 6, 14, 3, 5, 4] + [
        i for i in pending if i not in {1, 7, 2, 6, 14, 3, 5, 4}
    ]
    try:
        while jobs or pending:
            check_campaign(args.deadline, args.baseline)
            while pending and len(jobs) < args.workers:
                shard = pending.pop(0)
                final = args.destination / f"{args.side}-{shard:02}.txt"
                if valid_log(final, args.side, args.n, args.k, shard):
                    continue
                temp = final.with_suffix(".partial")
                with temp.open("w") as stream:
                    proc = subprocess.Popen(
                        [str(args.binary.resolve()), str(args.n), str(args.k), str(shard)],
                        stdout=stream,
                    )
                jobs[proc] = shard, temp, final
            for proc, (shard, temp, final) in list(jobs.items()):
                if proc.poll() is None:
                    continue
                if proc.returncode or not valid_log(temp, args.side, args.n, args.k, shard):
                    raise SystemExit(f"Shard {shard} failed with status {proc.returncode}")
                temp.replace(final)
                del jobs[proc]
                print(final.read_text().splitlines()[-1], flush=True)
            if jobs:
                time.sleep(2)
    finally:
        for proc in jobs:
            if proc.poll() is None:
                proc.terminate()
        for proc in jobs:
            proc.wait()


if __name__ == "__main__":
    main()
