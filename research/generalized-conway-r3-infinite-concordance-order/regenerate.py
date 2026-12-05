"""Recompute the ten mod-three cut matrices under both saved schedules."""
import argparse
import json
import os
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--backend', type=Path,
                    default=root / '.scratch/yui/target/release/examples/lts_stage4_cut')
args = parser.parse_args()
backend = args.backend.resolve(strict=True)

for diagrams, records, reverse in (
    ('stage4-diagrams.json', ['stage4-f3.jsonl', 'stage4-tail-f3.jsonl'], False),
    ('stage4-alt-diagrams.json', ['stage4-alt-f3.jsonl'], True),
):
    expected = {}
    for filename in records:
        for line in (root / 'data' / filename).read_text().splitlines():
            row = json.loads(line)
            if row['id'].startswith('C_3_'):
                expected[row['id']] = {key: row[key] for key in ('v', 'd', 'e')}
    assert len(expected) == 10
    for row in json.loads((root / 'data' / diagrams).read_text()):
        key = row['id']
        if key not in expected:
            continue
        command = ['nice', '-n', '10', str(backend), '3']
        if reverse:
            command.append('reverse-ties')
        coordinates = '\n'.join(' '.join(map(str, crossing)) for crossing in row['pd']) + '\n'
        result = subprocess.run(command, input=coordinates, text=True, capture_output=True,
                                check=True, timeout=180, env=os.environ | {'RAYON_NUM_THREADS': '1'})
        generated = {'v': [], 'd': [], 'e': []}
        for line in result.stdout.splitlines():
            kind, *values = line.split()
            generated[kind].append(list(map(int, values)))
        if expected.pop(key) != generated:
            raise ValueError(f'{diagrams}: changed matrix for {key}')
        print(f'{diagrams}: {key} exact match', flush=True)
    assert not expected
