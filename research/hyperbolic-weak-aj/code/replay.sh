#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
sha256sum --check --quiet data/SHA256SUMS
scratch=$(mktemp -d .replay.XXXXXXXX)
trap 'rm -rf -- "$scratch"' EXIT
for input in '4_1 5 3' '5_2 7 3' '7_4 15 11' '7_7 21 13' '8_11 27 19'; do
    read -r knot p q <<< "$input"
    nice -n 10 python3 -B code/classical.py "$p" "$q" "$scratch/classical-$knot.json"
    cmp "data/classical-$knot.json" "$scratch/classical-$knot.json"
done
nice -n 10 python3 -B code/compare.py "$scratch/comparison.json"
cmp data/comparison.json "$scratch/comparison.json"
nice -n 10 python3 -B code/modular.py "$scratch/modular.json"
nice -n 10 python3 -I - "$scratch/modular.json" <<'PY'
import json
from pathlib import Path
import sys

expected, actual = [json.loads(Path(path).read_text()) for path in ('data/modular.json', sys.argv[1])]
for result in (expected, actual):
    for row in result['synthetic_exterior']:
        del row['minors_cpu_s'], row['rank_cpu_s']
assert actual == expected
PY
printf '%s\n' 'Exact identities, finite-field witnesses, and recorded ranks replayed.'
