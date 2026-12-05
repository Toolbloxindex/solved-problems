#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
command -v g++ >/dev/null
mkdir -p .scratch
run_dir=$(mktemp -d "$PWD/.scratch/stage5-replay.XXXXXX")
export TMPDIR="$run_dir"
compile() {
    nice -n 10 g++ -std=c++20 -O3 -mpopcnt -Wall -Wextra -Wpedantic "$1" -o "$2"
}
compile code/stage5_rank.cpp "$run_dir/rank"
compile code/stage4_intervals.cpp "$run_dir/intervals"
if rg -q '^(bounded|anchor-bounded) ' data/stage5/upper.tsv; then
    patch -s -o "$run_dir/bounded.cpp" code/stage4_intervals.cpp code/stage5_bounded.patch
    compile "$run_dir/bounded.cpp" "$run_dir/bounded"
fi
if rg -q '^anchor-bounded ' data/stage5/upper.tsv; then
    nice -n 10 g++ -std=c++20 -O3 -mpopcnt -Wall -Wextra -Wpedantic -DSTAGE5_USE_RANK_CAP \
        -I "$run_dir" code/stage5_anchor.cpp -o "$run_dir/anchor-bounded"
fi
nice -n 10 python3 -IB code/stage5_witness.py
nice -n 10 "$run_dir/rank" 6 3120 "$run_dir/one-above" 1 >"$run_dir/rank6-image-3120.log"
nice -n 10 "$run_dir/rank" 6 3119 "$run_dir/ties" 1 all >"$run_dir/rank6-image-3119-all.log"
while read -r solver threshold cutoff options first last name; do
    [[ -z "$solver" || "$solver" == \#* ]] && continue
    if [[ "$solver" == anchor-bounded ]]; then
        nice -n 10 "$run_dir/$solver" 6 "$cutoff" 0 1 0 "$first" "$last" >"$run_dir/$name" 2>&1
    else
        nice -n 10 "$run_dir/$solver" 6 "$threshold" "$cutoff" 2 0 1 0 "$options" "$first" "$last" \
            >"$run_dir/$name" 2>&1
    fi
done < data/stage5/upper.tsv
nice -n 10 python3 -IB code/stage5_audit.py "$run_dir"
printf 'Replay logs in %s\n' "$run_dir"
