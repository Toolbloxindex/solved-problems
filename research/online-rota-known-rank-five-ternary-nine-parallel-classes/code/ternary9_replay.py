"""Replay the complete ternary census and every available policy in manifest order."""
import argparse
from pathlib import Path
import subprocess
import threading
import time

# Isolated-mode execution does not put this script's directory on sys.path.
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from ternary9_batch import DEST, STOP, TABLE, WORK, guard, run


def replay(checker, archive, host):
    with subprocess.Popen(["zstd", "-qdc", str(archive)], stdout=subprocess.PIPE) as stream:
        try:
            row = run([str(checker), str(TABLE), str(host)], stdin=stream.stdout)
            stream.stdout.close()
            if stream.wait() != 0:
                raise RuntimeError(f"decompression failed for {archive.name}")
            return row.strip()
        finally:
            if stream.poll() is None:
                stream.terminate()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start-meter", type=float)
    parser.add_argument("--deadline", type=float)
    parser.add_argument("--follow", action="store_true")
    parser.add_argument("--hall", action="store_true")
    args = parser.parse_args()
    checker = WORK / ("check-hall" if args.hall else "check")
    expected = {int(row.split()[0]) for row in TABLE.read_text().splitlines()}
    ids = expected.copy()
    if (args.start_meter is None) != (args.deadline is None):
        parser.error("--start-meter and --deadline must be supplied together")

    def active():
        return args.start_meter is None or guard(args.start_meter, args.deadline)

    def watch():
        while not STOP.wait(1):
            if not active():
                STOP.set()

    threading.Thread(target=watch, daemon=True).start()
    while ids and not STOP.is_set() and active():
        ready = {int(path.stem) for path in DEST.glob("*.zst")}
        if not ready <= expected:
            raise RuntimeError("unexpected policy file")
        pending = sorted(ids & ready, reverse=True)
        if not pending and not args.follow:
            raise RuntimeError(f"{len(ids)} missing policy files")
        for host in pending:
            if not active():
                STOP.set()
                break
            started = time.monotonic()
            row = replay(checker, DEST / f"{host:03d}.zst", host)
            print(f"{row}\t{time.monotonic() - started:.2f}", flush=True)
            ids.remove(host)
        if not pending:
            STOP.wait(1)
    if ids:
        raise RuntimeError(f"replay stopped with {len(ids)} outstanding hosts")


if __name__ == "__main__":
    main()
