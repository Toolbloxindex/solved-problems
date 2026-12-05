#!/usr/bin/env bash
set -euo pipefail

sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/certificate.py | diff -u data/certificate.json -
nice -n 10 python3 -I -B code/partitions.py | diff -u data/control-checks.json -
nice -n 10 python3 -I -B redteam-1/check.py | diff -u redteam-1/independent.txt -
nice -n 10 python3 -I -B stage-2/check_high.py | diff -u stage-2/check-high.txt -
nice -n 10 python3 -I -B stage-3/check_six.py | diff -u stage-3/check_six.txt -
nice -n 10 python3 -I -B stage-4/make_inputs.py 6 --stage-4-only | diff -u stage-4/six.input -
nice -n 10 python3 -I -B stage-4/seed_five.py --input | diff -u stage-4/five-seeded.input -
nice -n 10 python3 -I -B stage-4/seed_forced.py 4 | diff -u stage-4/forced-four.jsonl -
nice -n 10 python3 -I -B stage-4/seed_forced.py 3 | diff -u stage-4/forced-three.jsonl -
nice -n 10 python3 -I -B stage-4/forced_input.py stage-4/forced-four.jsonl | diff -u stage-4/four-strong.input -
nice -n 10 python3 -I -B stage-4/forced_input.py stage-4/forced-three.jsonl | diff -u stage-4/three-packed.input -
nice -n 10 python3 -I -B redteam-4/independent_roots.py | diff -u redteam-4/roots.log -
nice -n 10 python3 -I -B -c 'import runpy, sys; sys.path.insert(0, "redteam-4"); runpy.run_path("redteam-4/point_bounds.py", run_name="__main__")' | diff -u redteam-4/points.log -

work=$(mktemp -d "$PWD/replay.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic stage-4/check.cpp -o "$work/check"
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic stage-4/quads.cpp -o "$work/quads"

shards() {
    local name=$1 count=$2 pids=() pid
    for shard in 0 1 2; do
        awk -v shard="$shard" '(NR-1)%3==shard' "stage-4/$name.input" > "$work/shard-$shard.input"
        nice -n 10 "$work/check" --forced-count "$count" < "$work/shard-$shard.input" > "$work/shard-$shard.out" &
        pids+=("$!")
    done
    for pid in "${pids[@]}"; do wait "$pid"; done
    nice -n 10 python3 -I -B stage-4/audit_runs.py "stage-4/$name.input" "$work"/shard-{0,1,2} --complete
    awk 'FNR==1 {shard++} {print (FNR-1)*3+shard, $0}' "$work"/shard-{0,1,2}.out |
        sort -n | cut -d' ' -f2- | diff -u "stage-4/$3-results.out" -
}

shards four-strong 2 four
shards three-packed 3 three
nice -n 10 "$work/check" --seeded < stage-4/five-seeded.input | diff -u <(cat stage-4/seeded-{1,2,3}.out) -
nice -n 10 "$work/check" < stage-4/six.input | diff -u stage-4/six-alt.out -
nice -n 10 "$work/quads" < stage-4/six.input | diff -u stage-4/six-primary.out -
for seed in 1 2 3; do
    nice -n 10 "$work/quads" --seeded < "stage-4/seeded-$seed.input" | diff -u "stage-4/seeded-$seed-primary.out" -
done
