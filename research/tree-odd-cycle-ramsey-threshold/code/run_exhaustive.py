"""Enumerate counterexample colourings up to isomorphism."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("--host", type=int)
    parser.add_argument("--seconds", type=int, default=90)
    parser.add_argument("--samples", type=int, default=0)
    parser.add_argument("--geng", default=".work/geng-ramsey")
    parser.add_argument("--only", type=int, nargs="+")
    args = parser.parse_args()
    N = 2 * args.n - 1 if args.host is None else args.host
    trees = json.loads(Path("data/trees.json").read_text())[str(args.n)]
    work = Path(".work/exhaustive")
    work.mkdir(parents=True, exist_ok=True)
    for index, tree in enumerate(trees):
        if args.only is not None and index not in args.only:
            continue
        tree_input = work / f"m{args.m}-n{args.n}-N{N}-t{index}.tree"
        tree_input.write_text("".join(f"{a} {b}\n" for a, b in tree))
        env = dict(os.environ, RAMSEY_TREE=str(tree_input), RAMSEY_CYCLE=str(args.m),
                   RAMSEY_SAMPLES=str(args.samples))
        start = time.monotonic()
        command = ["/usr/bin/time", "-f", "cpu=%U rss_kib=%M", args.geng, "-u", str(N)]
        print(tree_input.stem, flush=True)
        try:
            run = subprocess.run(command, env=env, timeout=args.seconds,
                                 capture_output=True, text=True, check=True)
        except subprocess.TimeoutExpired:
            print(f"timeout seconds={time.monotonic() - start:.6f}", flush=True)
            continue
        print(run.stderr, end="")
        print(run.stdout, end="")
        print(f"complete wall_seconds={time.monotonic() - start:.6f}", flush=True)


if __name__ == "__main__":
    main()
