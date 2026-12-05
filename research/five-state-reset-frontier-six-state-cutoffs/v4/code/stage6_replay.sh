#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
mkdir -p .scratch
run_dir=$(mktemp -d "$PWD/.scratch/stage6-replay.XXXXXX")
export TMPDIR="$run_dir"
cp data/stage6/upper.tsv "$run_dir/upper.tsv"
compile() {
    nice -n 10 g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic \
        "code/stage6_$1.cpp" -o "$run_dir/$1"
}
compile pairs
compile pair_images
compile cutoff
nice -n 10 "$run_dir/pair_images" "$run_dir/pairs-exact" | tee "$run_dir/pair-images.log"
rg -q '^EXHAUSTED graphs=156 anchors=572 relevant=558 replayed=24 best_sync=2519 best_nonsync=3129$' "$run_dir/pair-images.log"
for kind in sync all; do
    cmp "$run_dir/pairs-exact-$kind.ids" "data/stage6/pairs-exact-$kind.ids"
done
nice -n 10 "$run_dir/pairs" 4 2520 sync | tee "$run_dir/pairs-4-2520-sync.log"
rg -q '^EXHAUSTED threshold=4 cutoff=2520 labeled=32768 sync=1 graphs=156 roots=572' "$run_dir/pairs-4-2520-sync.log"
nice -n 10 "$run_dir/pairs" 4 3130 | tee "$run_dir/pairs-4-3130.log"
rg -q '^EXHAUSTED threshold=4 cutoff=3130 labeled=32768 sync=0 graphs=156 roots=572' "$run_dir/pairs-4-3130.log"
nice -n 10 python3 -IB code/stage6_witnesses.py | tee "$run_dir/witness-replay.log"
while read -r cutoff rank first last collections shared masks log; do
    [[ -z "$cutoff" || "$cutoff" == \#* ]] && continue
    nice -n 10 "$run_dir/cutoff" "$cutoff" 3119 0 1 "$first" "$last" 0 1 3 1 "$rank" 1 1 "$collections" "$shared" "$masks" \
        >"$run_dir/$log" 2>&1
    rg "^EXHAUSTED K=$cutoff .* processed=$((last-first+1)) " "$run_dir/$log"
    diff -u <(rg '^EXHAUSTED K=' "data/stage6/$log") <(rg '^EXHAUSTED K=' "$run_dir/$log")
done < "$run_dir/upper.tsv"
printf 'Replay logs in %s\n' "$run_dir"
