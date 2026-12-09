#!/bin/bash
set -euo pipefail

campaign=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$campaign"
mkdir -p .scratch
build_dir=$(mktemp -d .scratch/replay.XXXXXXXX)
trap 'rm -rf -- "$build_dir"' EXIT
nice -n 10 "${CC:-cc}" -std=c17 -O3 -march=native -Wall -Wextra -Werror \
    code/gray_histogram.c -o "$build_dir/gray_histogram"
nice -n 10 python3 -I code/replay.py --binary "$build_dir/gray_histogram" --max-m 6 \
    > "$build_dir/replay.jsonl"
nice -n 10 python3 -I code/replay.py --binary "$build_dir/gray_histogram" --cap 36 \
    --min-m 7 > "$build_dir/length-128.jsonl"
nice -n 10 python3 -I code/replay.py --binary "$build_dir/gray_histogram" \
    --min-m 7 --only-t 7 > "$build_dir/rank-43.jsonl"
{
    head -n 6 "$build_dir/length-128.jsonl"
    cat "$build_dir/rank-43.jsonl"
    tail -n +8 "$build_dir/length-128.jsonl"
} >> "$build_dir/replay.jsonl"
cmp data/replay.jsonl "$build_dir/replay.jsonl"
nice -n 10 python3 -I code/check_evidence.py "$build_dir/replay.jsonl"
nice -n 10 python3 -I code/check_published.py "$build_dir/replay.jsonl" data/desaki-tables-4.2-4.4.tsv
