#!/bin/sh
set -eu
scratch=$(mktemp -d .replay.XXXXXXXX)
trap 'rm -r -- "$scratch"' EXIT
sha256sum -c SHA256SUMS
for twists in -3 -5; do
    python3 -B code/cap_trivial_controls.py "$twists" > "$scratch/integral.json"
    cmp "$scratch/integral.json" "data/cap-trivial-minus${twists#-}.json"
    printf 'Integral replay matched for m=%s\n' "$twists"
done
for twists in infinity 0 1 -4; do
    python3 -B code/cap_trivial_controls.py "$twists" --reduced-only > "$scratch/framing-$twists.json"
done
python3 -I -B - "$scratch" <<'PY'
import json
from pathlib import Path
import sys

paths = [Path(sys.argv[1]) / f'framing-{slope}.json' for slope in ('infinity', 0, 1, -4)]
expected = json.loads(Path('data/cap-trivial-framing.json').read_text())
actual = [json.loads(path.read_text()) for path in paths]
assert actual == expected
print('Four framing controls matched')
PY
echo '5fbf9e6118ebec426f06d4c8630c20dea28285bbe0133c2db4fdd5c7d6f3cd3c  source-T_4_1.html' | sha256sum -c -
python3 -I -B redteam-2/figure_eight_check.py source-T_4_1.html > "$scratch/independent.json"
cmp "$scratch/independent.json" redteam-2/figure-eight-check.json
echo 'Independent rank and framing replay matched'
