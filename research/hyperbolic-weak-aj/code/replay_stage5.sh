#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
sha256sum --check --quiet data/SHA256SUMS data/STAGE-2-SHA256SUMS data/STAGE-5-SHA256SUMS
scratch=$(mktemp -d "$PWD/data/.stage5-replay.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
nice -n 10 python3 -B code/factor_span77.py
nice -n 10 python3 -B code/classical.py 21 13 "$scratch/classical77.json"
cmp data/classical-7_7.json "$scratch/classical77.json"
nice -n 10 python3 -B code/compare.py "$scratch/comparison.json"
cmp data/comparison.json "$scratch/comparison.json"
nice -n 10 python3 -B - <<'PY'
import json
from pathlib import Path
import sys
sys.path.insert(0, 'code')
from lift77 import as_terms, classical
operator = json.loads(Path('data/stage2-candidate77.json').read_text())
assert classical(as_terms(operator), Path('data/comparison.json')) == operator['specialization_q1']
print('integer q=1 cross-products: all nine equal')
PY
for program in jones77 recurrence_rank77 interpolate77; do
    nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic "code/$program.cpp" -o "$scratch/$program"
done
for bracket in 3 27; do
    nice -n 10 "$scratch/jones77" 77 "$bracket" 1776 fast > "$scratch/knot-$bracket"
    nice -n 10 python3 -B code/generate_p77.py "$bracket" 1776 "$scratch/knot-$bracket" > "$scratch/generated-$bracket"
    cmp "$scratch/knot-$bracket" "$scratch/generated-$bracket"
    nice -n 10 "$scratch/recurrence_rank77" "$bracket" 2 7 220 1 < "$scratch/generated-$bracket" > "$scratch/rank-$bracket.json"
    nice -n 10 "$scratch/interpolate77" "$bracket" 2 7 1768 1 < "$scratch/generated-$bracket" > "$scratch/basis-$bracket.json"
done
nice -n 10 python3 -I - "$scratch" <<'PY'
import json
from pathlib import Path
import sys
scratch = Path(sys.argv[1])
for bracket, determinant in ((3, 15998), (27, 11371)):
    rank = json.loads((scratch / f'rank-{bracket}.json').read_text())
    assert rank['rank'] == rank['columns'] == 1768 and rank['determinant'] == determinant
    basis = json.loads((scratch / f'basis-{bracket}.json').read_text())['basis']
    assert [row['degree'] for row in basis] == [221] * 8
    print(json.dumps(rank, separators=(',', ':')))
print('independent interpolation degrees: 221 in all eight positions at both bracket points')
print('generated and recoupled colors agree at both bracket points through color 1776')
PY
