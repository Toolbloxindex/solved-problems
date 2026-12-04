"""Run one probe computation at nice 10, with the P3S1 wall/meter/memory guard."""

import argparse
import json
import os
from pathlib import Path
import signal
import sys
import subprocess
import time

METER = Path("/var/lib/conjecture-bridge-send/meter.json")
MEMINFO = Path("/proc/meminfo")
DRIVE = Path("/mnt/e/WSL/Ubuntu")


def memory_low():
    available_kib = next(
        int(line.split()[1])
        for line in MEMINFO.read_text().splitlines()
        if line.startswith("MemAvailable:")
    )
    if available_kib >= 6 * 1024**2:
        return False
    return subprocess.run(
        ["systemctl", "is-active", "--quiet", "lts-factory-scheduler.service"],
        check=False,
    ).returncode == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=float, required=True, help="probe start in Unix seconds")
    parser.add_argument("--baseline", type=float, required=True, help="initial account remaining")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        parser.error("provide a command after --")

    def budget_check():
        if not DRIVE.is_dir():
            raise SystemExit("WSL E: path is unavailable")
        remaining = json.loads(METER.read_text())["windows"][0]["remaining"]
        if time.time() >= args.start + 3 * 3600 or args.baseline - remaining >= 3:
            raise SystemExit(f"probe budget exhausted (remaining={remaining})")

    while True:
        budget_check()
        if not memory_low():
            break
        time.sleep(2)

    with subprocess.Popen(["nice", "-n", "10", *command], start_new_session=True) as job:
        paused = False
        try:
            while job.poll() is None:
                budget_check()
                pause_now = memory_low()
                if paused != pause_now:
                    os.killpg(job.pid, signal.SIGSTOP if pause_now else signal.SIGCONT)
                    print("memory pause" if pause_now else "memory resume", file=sys.stderr, flush=True)
                    paused = pause_now
                time.sleep(0.25)
        finally:
            if job.poll() is None:
                os.killpg(job.pid, signal.SIGKILL)
        return job.returncode


if __name__ == "__main__":
    raise SystemExit(main())
