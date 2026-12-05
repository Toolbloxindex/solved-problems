"""Regenerate the archived Stage 6 finite checks outside the campaign host."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT / name) for name in ('code', 'redteam-6')]
from stage5_tangle import invariants
from stage6_columns import column


def review(check):
    import seed_replay as raw

    print('port traces by parity:', [raw.diagram(r, -1)[-1] for r in (4, 5)], flush=True)
    results = []
    for n in (-1, -2, -3, -4, 1, 3):
        check()
        case = raw.reducer.calculate(n)
        results.append(case)
        print(f"n={n}: all {len(case['paths'])} bidegrees agree, {case['chain_dimension']} chain generators", flush=True)
    paths = {n: case['paths'] for n, case in zip((-1, -2, -3, -4, 1, 3), results, strict=True)}
    expected = {item['n']: item['paths'] for item in map(json.loads, (ROOT / 'data/stage6-tangle.jsonl').read_text().splitlines())}
    for n, actual in paths.items():
        reference = expected[-abs(n)]
        if n > 0:
            degrees = {(h, q): (dim, e, e2) for h, q, dim, e, e2 in reference}
            reference = sorted([-h, -q, dim, degrees.get((h+2, q-4), (0, 0, 0))[1],
                                degrees.get((h+4, q-8), (0, 0, 0))[2]] for h, q, dim, _, _ in reference)
        assert reference == actual
    check()
    low = raw.local_paths(-3)
    assert low == raw.local_paths(-4)
    print('full, quotient and k=6 -> 8 diagonal-zero [dim, E, E^2] paths:', low)


def yui(backend, check):
    diagrams = {row['id']: row['pd'] for row in json.loads((ROOT / 'data/stage6-diagrams.json').read_text())}
    for row in map(json.loads, (ROOT / 'data/stage6-yui.jsonl').read_text().splitlines()):
        check()
        coordinates = '\n'.join(' '.join(map(str, crossing)) for crossing in diagrams[row['id']]) + '\n'
        run = subprocess.run([backend, '3'], input=coordinates, text=True, capture_output=True,
                             check=True, timeout=240, env=os.environ | {'RAYON_NUM_THREADS': '1'})
        generated = {'v': [], 'd': [], 'e': []}
        for line in run.stdout.splitlines():
            kind, *values = line.split()
            generated[kind].append(list(map(int, values)))
        assert all(row[key] == value for key, value in generated.items()), row['id']
        print(row['id'], 'exact match', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('columns', 'five-box', 'review', 'yui'))
    parser.add_argument('--backend', type=Path, default=ROOT / '.scratch/yui/target/release/examples/lts_stage4_cut')
    parser.add_argument('--managed-plan', type=Path)
    parser.add_argument('--baseline', type=float)
    parser.add_argument('--deadline', type=float, default=time.time() + 900)
    args = parser.parse_args()

    def check():
        if time.time() >= args.deadline:
            raise TimeoutError('Replay deadline reached')
        if args.managed_plan:
            fields = args.managed_plan.read_text().split('---', 2)[1].splitlines()
            meter = json.loads(Path('/var/lib/conjecture-bridge-send/meter.json').read_text())
            if 'status: active' not in fields or meter['windows'][0]['remaining'] <= args.baseline - 3:
                raise RuntimeError('Managed campaign guard stopped replay')

    check()
    if args.mode == 'review':
        review(check)
    elif args.mode == 'yui':
        yui(args.backend.resolve(strict=True), check)
    elif args.mode == 'columns':
        for r in range(2, 9):
            print(json.dumps(column(r, check), separators=(',', ':')), flush=True)
    else:
        for n in (-1, -2, -3, -4):
            print(json.dumps(invariants(5, n, check), separators=(',', ':')), flush=True)


if __name__ == '__main__':
    main()
