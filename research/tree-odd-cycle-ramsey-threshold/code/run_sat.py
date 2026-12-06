"""Run a bounded series of incremental SAT probes."""

import argparse
import json
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("--host", type=int)
    parser.add_argument("--seconds", type=int, default=30)
    parser.add_argument("--relabelings", type=int, default=16)
    parser.add_argument("--solver", default=".work/cegis")
    parser.add_argument("--output", type=Path, default=Path(".work/sat"))
    args = parser.parse_args()
    N = 2 * args.n - 1 if args.host is None else args.host
    trees = json.loads(Path("data/trees.json").read_text())[str(args.n)]
    args.output.mkdir(parents=True, exist_ok=True)
    for index, tree in enumerate(trees):
        prefix = args.output / f"m{args.m}-n{args.n}-N{N}-t{index}"
        tree_input = prefix.with_suffix(".tree")
        tree_input.write_text("".join(f"{a} {b}\n" for a, b in tree))
        run = subprocess.run(
            [args.solver, str(N), str(args.m), str(args.n), str(tree_input),
             str(prefix), str(args.seconds), str(args.relabelings)],
            check=True, capture_output=True, text=True,
        )
        print(prefix.name, run.stdout.strip(), flush=True)


if __name__ == "__main__":
    main()
