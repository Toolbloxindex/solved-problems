#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c data/stage2/SHA256SUMS
sha256sum -c reviewed.sha256
mkdir -p .scratch
nice -n 10 python3 -Bu code/stage2_checks.py --write-largest-tsv .scratch/official.tsv
nice -n 10 python3 -I -Bu redteam-v2/threshold_census.py .scratch/independent.tsv
cmp .scratch/official.tsv .scratch/independent.tsv
printf '%s\n' '3bf1dd2971cf1c37bc96ee784c142d1aa7f4ddea2309ac8c0e07cb87c6dcee79  .scratch/official.tsv' | sha256sum -c -
cmp .scratch/official.tsv data/census-3000.tsv
