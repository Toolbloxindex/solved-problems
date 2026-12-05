"""Regenerate Stage 5 finite ranks and optionally the YUI matrix exports."""
import argparse
import json
from pathlib import Path
import os
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT / name) for name in ('code', 'redteam-5')]
import spotcheck
from stage5_tangle import invariants


def yui(backend):
    diagrams = {row['id']: row['pd'] for row in json.loads((ROOT / 'data/stage5-diagrams.json').read_text())}
    for filename, extra in [('data/stage5-yui.jsonl', []), ('redteam-5/yui-reverse.jsonl', ['reverse-ties'])]:
        for row in map(json.loads, (ROOT / filename).read_text().splitlines()):
            coordinates = '\n'.join(' '.join(map(str, crossing)) for crossing in diagrams[row['id']]) + '\n'
            run = subprocess.run([str(backend), '3', *extra], input=coordinates, text=True, capture_output=True,
                                 check=True, timeout=240, env=os.environ | {'RAYON_NUM_THREADS': '1'})
            generated = {'v': [], 'd': [], 'e': []}
            for line in run.stdout.splitlines():
                kind, *values = line.split()
                generated[kind].append(list(map(int, values)))
            if any(row[key] != value for key, value in generated.items()):
                raise ValueError(f'{filename}: changed matrix for {row["id"]}')
            print(f'{filename}: {row["id"]} exact match', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('five-box', 'review', 'yui'))
    parser.add_argument('--backend', type=Path, default=ROOT / '.scratch/yui/target/release/examples/lts_stage4_cut')
    parser.add_argument('--managed', nargs=2, type=float, metavar=('METER', 'DEADLINE'),
                        help='Use the campaign admission checks with the supplied baseline and Unix deadline.')
    args = parser.parse_args()
    if args.mode == 'yui':
        yui(args.backend.resolve(strict=True))
        return
    if args.managed:
        baseline, deadline = args.managed
    else:
        baseline, deadline = 0.0, time.time() + 900

        def public_budget(_, stop):
            if time.time() >= stop:
                raise TimeoutError('Portable replay reached its 15-minute limit')

        spotcheck.budget = public_budget
    if args.mode == 'review':
        sys.argv[1:] = ['--start-meter', str(baseline), '--deadline', str(deadline)]
        spotcheck.main()
        return
    for n in range(-1, -13, -1):
        result = invariants(4, n, lambda: spotcheck.budget(baseline, deadline))
        print(json.dumps(result, separators=(',', ':')), flush=True)


if __name__ == '__main__':
    main()
