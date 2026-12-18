#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../codex_step2"
work=$(mktemp -d)
trap 'python3 -c "import shutil,sys;shutil.rmtree(sys.argv[1])" "$work"' EXIT
build_exact(){
    g++ -std=c++17 -O3 -march=native -UNDEBUG "$1.cpp" -o "$work/$2"
}
small_tables(){
    build_exact check localcheck
    "$work/localcheck" 5 5 2 4 1 tuza.cert
    "$work/localcheck" 5 7 2 3 1 five.cert
    for n in 4 5 6
    do
        "$work/localcheck" 5 "$n" 2 3 1 "probe$n.txt"
    done
    build_exact neighborhood neighborhood
    "$work/neighborhood" "$work/leaves"
    python3 symmetry.py "$work/leaves"
    head -n 512 "$work/leaves" > "$work/reps"
    build_exact recheck recheck
    "$work/recheck" six.cert < "$work/reps"
}
all_patterns(){
    build_exact census census
    bash tally.sh "$work"
}
nine_ten(){
    build_exact verify verify
    "$work/verify" "$work/tenth"
    python3 reports.py "$work/tenth"
}
exception(){
    python3 "$here/inputs.py"
    build_exact "$here/bridge" bridge
    "$work/bridge"
    python3 jointstats.py
    python3 "$here/projections.py"
    build_exact "$here/polar_count" polar_count
    "$work/polar_count"
}
last_rounds(){
    build_exact "$here/check" finalcheck
    local -a pids=()
    local shard pid
    for shard in {0..5}
    do
        "$work/finalcheck" "$shard" 6 "$here"/round{1..9}.cert > "$work/shard$shard" &
        pids+=("$!")
    done
    for pid in "${pids[@]}"; do wait "$pid"; done
    python3 "$here/totals.py" "$work"/shard?
}
# All stages check fixed files. Their conclusions are used in logical order.
jobs=(small_tables all_patterns nine_ten exception last_rounds)
pids=()
for job in "${jobs[@]}"
do
    "$job" > "$work/$job.log" 2>&1 &
    pids+=("$!")
done
ok=yes
for pid in "${pids[@]}"
do
    if ! wait "$pid"; then ok=no; fi
done
for job in "${jobs[@]}"; do cat "$work/$job.log"; done
test "$ok" = yes
echo 'All checks passed. No projected nine-matching remains.'
echo 'For five-partite five-uniform H, nu(H) <= 2 implies tau(H) <= 8.'
