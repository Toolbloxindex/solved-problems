#!/usr/bin/env bash
# Replay the Stage 4 upper-bound queries and independently verify the lower witness.
# Use argument "logs" to validate the archived receipts without redoing the search.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == logs ]]; then
  nice -n 10 python3 -I -B code/stage4_manifest.py
else
  mkdir -p .scratch/stage4
  d=$(mktemp -d "$PWD/.scratch/stage4/replay.XXXXXX")
  nice -n 10 g++ -std=c++20 -O3 -mpopcnt -Wall -Wextra -Wpedantic code/stage4_intervals.cpp -o "$d/check"
  while read -r claim t k o a b log; do
    [[ -z $claim || $claim == \#* ]] && continue
    [[ -e $d/$log ]] && continue
    /usr/bin/time -f 'wall=%e user=%U rss_kb=%M exit=%x' nice -n 10 "$d/check" 6 "$t" "$k" 2 0 1 0 "$o" "$a" "$b" > "$d/$log" 2>&1
    grep '^EXHAUSTED ' "$d/$log"
  done < data/stage4/upper.tsv
  nice -n 10 python3 -I -B code/stage4_manifest.py "$d"
fi
nice -n 10 python3 -I -B code/stage4_witness.py 6 5 11519 data/stage4/n6-t5-k11519.ids
