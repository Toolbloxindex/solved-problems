#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
scratch=$(mktemp -d data/.replay.XXXXXXXX)
trap 'rm -rf -- "$scratch"' EXIT
nice -n 10 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic code/hhl.cpp -o "$scratch/hhl"
for n in {1..10}; do
    nice -n 10 /usr/bin/time -f "$n %e %U %M" -o "$scratch/hhl-times.txt" -a \
        "$scratch/hhl" "$n" > "$scratch/.hhl-$n.tsv"
done
cat "$scratch/hhl-times.txt"
nice -n 10 /usr/bin/time -f 'elapsed=%e user=%U sys=%S max_rss_kib=%M' \
    python3 -I code/probe.py "$scratch" "$scratch/cumulants-n10.jsonl.gz"
nice -n 10 /usr/bin/time -f 'elapsed=%e user=%U sys=%S max_rss_kib=%M' \
    python3 -I code/check.py "$scratch" "$scratch/cumulants-n10.jsonl.gz"
# Compare uncompressed records to allow differences between zlib versions.
gzip -dc data/cumulants-n10.jsonl.gz > "$scratch/reference.jsonl"
gzip -dc "$scratch/cumulants-n10.jsonl.gz" > "$scratch/replay.jsonl"
cmp "$scratch/reference.jsonl" "$scratch/replay.jsonl"
sha256sum "$scratch/replay.jsonl"
