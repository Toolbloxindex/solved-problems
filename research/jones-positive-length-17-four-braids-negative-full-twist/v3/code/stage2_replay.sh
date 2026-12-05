#!/usr/bin/env bash
# Quick replay checks counts, trace identity, witness, and small exact controls.
# Pass "full" to re-enumerate both length-29 covers from scratch.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-quick}
[[ "$mode" == quick || "$mode" == full ]]
mkdir -p cache/stage2
work=$(mktemp -d cache/stage2/replay.XXXXXXXX)
sha256sum -c data/stage2/SHA256SUMS
cxx=${CXX:-g++}
python=${PYTHON:-python3}
nice -n 10 "$cxx" -std=c++17 -O3 -Wno-return-type code/stage2_left.cpp -o "$work/left"
nice -n 10 "$cxx" -std=c++17 -O3 code/stage2_right.cpp -o "$work/right"
nice -n 10 "$cxx" -std=c++17 -O3 code/tl_scan.cpp -o "$work/tl"
nice -n 10 "$cxx" -std=c++17 -O3 code/tensor_scan.cpp -o "$work/tensor"
nice -n 10 "$python" -I code/stage2_check.py data/stage2 > "$work/counts.txt"
nice -n 10 "$python" -I code/stage2_witness.py > "$work/witness.json"
nice -n 10 "$python" -I code/stage2_trace.py "$work/witness.json" "$work/tl" \
    "$work/right" "$work/tensor" > "$work/trace-check.txt"
nice -n 10 "$python" -I code/control.py "$work/tl" "$work/right" "$work/markov.jsonl" \
    > "$work/small-controls.json"
for item in counts.txt witness.json trace-check.txt small-controls.json; do
    cmp "$work/$item" "data/stage2/$item"
done
cmp "$work/markov.jsonl" data/control-markov.jsonl

if [[ "$mode" == full ]]; then
    guard=()
    if [[ -v STAGE2_BASELINE ]]; then guard+=(--baseline "$STAGE2_BASELINE"); fi
    if [[ -v STAGE2_DEADLINE ]]; then guard+=(--deadline "$STAGE2_DEADLINE"); fi
    for side in left right; do
        /usr/bin/time -f 'elapsed=%e user=%U system=%S peak_rss_kb=%M' \
            -o "$work/$side.time" nice -n 10 "$python" -I code/stage2_run.py "$side" \
            "$work/$side" "$work/shards" 29 2 --workers 3 "${guard[@]}"
        cat "$work/$side.time"
        for path in data/stage2/"$side"-*.txt; do
            cmp "$path" "$work/shards/${path##*/}"
        done
    done
    nice -n 10 "$python" -I code/stage2_check.py "$work/shards"
fi
printf 'Replay passed (%s). Working directory: %s\n' "$mode" "$work"
