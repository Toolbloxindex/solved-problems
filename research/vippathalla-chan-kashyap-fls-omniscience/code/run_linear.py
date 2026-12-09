"""Reproduce the linear search data on the fixed campaign fixtures."""
import json
from pathlib import Path

from probe import analyze


def main():
    jobs = [('paper1', 2, 1), ('paper2', 2, 1)]
    jobs += [(family, q, 1)
             for family in ('triangle', 'cycle4', 'complements4', 'xor3', 'mixed3')
             for q in (2, 3)]
    jobs += [(family, q, 2) for family in ('xor3', 'triangle') for q in (2, 3)]
    output = Path(__file__).resolve().parents[1] / 'data' / 'linear.jsonl'
    with output.open('w', buffering=1) as out:
        for job in jobs:
            row = analyze(*job)
            out.write(json.dumps(row, sort_keys=True) + '\n')
            print(*job, row['finite']['subspaces'], row['finite']['key'],
                  row['cpu_seconds'], flush=True)


if __name__ == '__main__':
    main()
