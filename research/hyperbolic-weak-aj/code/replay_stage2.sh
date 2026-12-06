#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if (( $# > 1 )) || [[ $# -eq 1 && "$1" != --reconstruct ]]; then
    printf '%s\n' 'usage: bash code/replay_stage2.sh [--reconstruct]' >&2
    exit 2
fi
sha256sum --check --quiet data/STAGE-2-SHA256SUMS
scratch=$(mktemp -d "$PWD/data/.stage2-replay.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
for program in jones77 recurrence_rank77 interpolate77; do
    nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic "code/$program.cpp" -o "$scratch/$program"
done
for A in 3 27; do
    nice -n 10 "$scratch/jones77" 77 "$A" 1630 fast > "$scratch/colors-$A"
    nice -n 10 "$scratch/recurrence_rank77" "$A" 2 7 200 1 < "$scratch/colors-$A" > "$scratch/rank-$A.json"
    nice -n 10 "$scratch/interpolate77" "$A" 2 7 1608 15 < "$scratch/colors-$A" > "$scratch/basis-$A.json"
done
nice -n 10 python3 -B code/classical.py 21 13 "$scratch/classical77.json"
cmp data/classical-7_7.json "$scratch/classical77.json"
nice -n 10 python3 -B code/compare.py "$scratch/comparison.json"
cmp data/comparison.json "$scratch/comparison.json"
nice -n 10 python3 -I - "$scratch" <<'PY'
import json
from pathlib import Path
import sys
scratch = Path(sys.argv[1])
for base, determinant in [(3, 45265), (27, 10717)]:
    with (scratch / f'rank-{base}.json').open() as source:
        certificate = json.load(source)
    assert certificate['rank'] == certificate['columns'] == 1608
    assert certificate['determinant'] == determinant
    with (scratch / f'basis-{base}.json').open() as source:
        basis = json.load(source)['basis']
    assert len(basis) == 8 and all(row['degree'] == 201 for row in basis)
    print(json.dumps(certificate, separators=(',', ':')))
PY
for program in jones77 interpolate77; do
    nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -DJONES_PRIME=1179649 "code/$program.cpp" -o "$scratch/$program-p3"
done
nice -n 10 python3 -B code/fibres77.py "$scratch/jones77-p3" "$scratch/interpolate77-p3" \
    "$scratch/fibres-p3.jsonl" 16 --prime 1179649 --generator 19 --workers 4
nice -n 10 python3 -B code/verify_stage2.py "$scratch/jones77" "$scratch" --third-fibres "$scratch/fibres-p3.jsonl"
nice -n 10 python3 -B code/monodromy77.py data/stage2-candidate77-mod65537.json
if [[ $# -eq 1 ]]; then
    for program in jones77 interpolate77; do
        nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -DJONES_PRIME=786433 "code/$program.cpp" -o "$scratch/$program-p2"
    done
    nice -n 10 python3 -B code/fibres77.py "$scratch/jones77" "$scratch/interpolate77" \
        "$scratch/fibres.jsonl" 620 --workers 4
    nice -n 10 python3 -B code/reconstruct77.py "$scratch/fibres.jsonl" "$scratch/mod65537.json"
    cmp data/stage2-candidate77-mod65537.json "$scratch/mod65537.json"
    nice -n 10 python3 -B code/fibres77.py "$scratch/jones77-p2" "$scratch/interpolate77-p2" \
        "$scratch/fibres-p2.jsonl" 270 --prime 786433 --generator 10 --workers 4
    nice -n 10 python3 -B code/lift77.py "$scratch/mod65537.json" "$scratch/fibres-p2.jsonl" \
        data/comparison.json "$scratch/integer.json"
    cmp data/stage2-candidate77.json "$scratch/integer.json"
fi
