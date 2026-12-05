#!/usr/bin/env bash
# Run from the campaign, during active Stage 3. An optional persistent directory
# for fresh shard receipts (or resume) is relative to the campaign unless absolute.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
mode=${1:-quick}
dest=${2:-cache/stage3/replay}
[[ "$mode" == quick || "$mode" == full ]]
[[ -n "$(sed -n '1,/^---$/p' <(tail -n +2 PLAN.md) | grep -x 'status: active')" ]]
sha256sum -c --quiet data/stage3/SHA256SUMS
mkdir -p "$dest"
nice -n 10 g++ -std=c++17 -O3 -Wall -Wextra -mavx2 -o "$dest/join" code/stage3_join.cpp
nice -n 10 python3 code/stage3_check.py "$dest/join" | diff -u data/stage3/control-run.log -
nice -n 10 python3 code/stage3_witness.py | diff -u data/stage3/witness.json -
nice -n 10 python3 code/stage3_prune_count.py 41 0 | diff -u data/stage3/prune-count.txt -
nice -n 10 python3 code/stage3_prune_count.py 41 1 | diff -u data/stage3/prune-count-1.txt -
if [[ "$mode" == quick ]]; then
    n=17 k=1 splits=(8 8) seconds=120
else
    n=41 k=3 splits=(18 20) seconds=${STAGE3_MAX_SECONDS_PER_COVER:-1800}
fi
for side in 0 1; do
    nice -n 10 python3 code/stage3_reduced.py "$n" "$k" "${splits[$side]}" "$side" "${STAGE3_WORKERS:-5}" "$seconds" "$dest/join" "$dest/$mode-$side" | tee "$dest/$mode-$side.log"
    if [[ "$mode" == full ]]; then diff -rq "data/stage3/reduced-$side" "$dest/$mode-$side"; fi
done
printf 'Stage 3 %s replay passed.\n' "$mode"
