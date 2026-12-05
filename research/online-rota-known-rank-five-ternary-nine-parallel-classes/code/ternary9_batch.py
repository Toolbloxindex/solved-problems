"""Generate the Stage 10 certificates, keeping a durable per-host receipt."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
from pathlib import Path
import subprocess
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "data/stage10/census.tsv"
WORK = ROOT / "scratch/stage10"
DEST = ROOT / "data/stage10/policies"
METER = Path("/var/lib/conjecture-bridge-send/meter.json")
STOP = threading.Event()


def guard(start_meter, deadline):
    header = (ROOT / "PLAN.md").read_text().split("---", 2)[1]
    status = next(line for line in header.splitlines() if line.startswith("status:"))
    meter = float(json.loads(METER.read_text())["windows"][0]["remaining"])
    return status == "status: active" and meter > start_meter - 3 and time.time() < deadline


def run(cmd, stdin=None):
    with subprocess.Popen(cmd, stdin=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as child:
        while not STOP.is_set():
            try:
                stdout, stderr = child.communicate(timeout=1)
                if child.returncode:
                    raise RuntimeError(f"{cmd[0]} returned {child.returncode}: {stderr.strip()}")
                return stdout
            except subprocess.TimeoutExpired:
                continue
        child.terminate()
        try:
            child.communicate(timeout=2)
        except subprocess.TimeoutExpired:
            child.kill()
            child.communicate()
        raise RuntimeError("batch stopped by current PLAN or budget")


def produce(host):
    stem = f"{host:03d}"
    raw = WORK / f"{stem}.policy"
    temporary = WORK / f"{stem}.policy.zst"
    archive = DEST / f"{stem}.zst"
    started = time.monotonic()
    receipt = run([str(WORK / "generate"), str(TABLE), str(host), str(raw)]).strip()
    run(["zstd", "-q", "--single-thread", "-3", "-f", str(raw), "-o", str(temporary)])
    temporary.replace(archive)
    raw.unlink()
    return f"{receipt}\t{archive.stat().st_size}\t{time.monotonic() - started:.2f}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start-meter", type=float, required=True)
    parser.add_argument("--deadline", type=float, required=True)
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=3)
    parser.add_argument("--omit", type=int, action="append", default=[])
    args = parser.parse_args()
    DEST.mkdir(exist_ok=True)
    ids = [tuple(map(int, row.split()[:3])) for row in TABLE.read_text().splitlines()]
    jobs = iter(host for host, _, _ in sorted(ids, key=lambda row: -row[2])
                if host not in args.omit and not (DEST / f"{host:03d}.zst").exists())
    with ThreadPoolExecutor(args.workers) as pool:
        pending = set()
        try:
            while guard(args.start_meter, args.deadline):
                while len(pending) < args.workers and (host := next(jobs, None)) is not None:
                    pending.add(pool.submit(produce, host))
                if not pending:
                    return
                done, pending = wait(pending, timeout=1, return_when=FIRST_COMPLETED)
                for job in done:
                    print(job.result(), flush=True)
            raise RuntimeError("PLAN status or session budget stopped batch")
        finally:
            STOP.set()


if __name__ == "__main__":
    main()
