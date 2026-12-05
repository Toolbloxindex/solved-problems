"""Regenerate the archived action matrices using the pinned YUI backend."""
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / 'code'))
from compute import digest, measures

diagrams = json.loads((root / 'data/stage3-diagrams.json').read_text())
backend = root / '.scratch/yui/target/release/examples/lts_sano'
for prime, tie_order in ((3, []), (5, ['reverse-ties'])):
    records = (root / f'data/stage3-f{prime}.jsonl').read_text().splitlines()
    for diagram, line in zip(diagrams, records, strict=True):
        expected = json.loads(line)
        pd = diagram['independent_pd' if prime == 3 else 'pd']
        inputs = ''.join(' '.join(map(str, crossing)) + '\n' for crossing in pd)
        result = subprocess.run(
            [backend, str(prime), *tie_order], input=inputs, capture_output=True,
            text=True, timeout=240, check=True, env=os.environ | {'RAYON_NUM_THREADS': '1'},
        )
        head, *entries = result.stdout.splitlines()
        tag, *values = head.split()
        dims = list(map(int, values))
        sparse = [list(map(int, entry.split())) for entry in entries]
        assert tag == 'dims' and dims == expected['dims']
        assert digest(pd) == expected['pd_sha256'] and diagram['id'] == expected['id']
        assert sparse == expected['entries'] and measures(dims, sparse, prime) == expected['ranks']
    print(f'F{prime}: regenerated {len(diagrams)} action matrices and ranks.')
