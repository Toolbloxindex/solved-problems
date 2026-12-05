#!/bin/sh
# Run from campaign root. This script uses one computation process at a time.
mkdir -p .scratch
set -eu
date -u +'%Y-%m-%dT%H:%M:%SZ'; uname -sr; python3 -VV; nproc; grep -m1 'model name' /proc/cpuinfo; grep -E '^(MemTotal|MemAvailable):' /proc/meminfo
for e in 100 399 1000; do
  for retry in 1 2 3; do
    printf 'generate e=%s trial=%s\n' "$e" "$retry"
    /usr/bin/time -f 'real=%es user=%Us sys=%Ss RSS=%MkB' nice -n 10 python3 -B code/census.py "$e" --output ".scratch/census-$e"
  done
  printf 'verify e=%s\n' "$e"
  /usr/bin/time -f 'real=%es user=%Us sys=%Ss RSS=%MkB' nice -n 10 python3 -B code/verify.py --data .scratch "$e"
done
for e in 399 1000; do
  for ext in json tsv; do cmp "data/census-$e.$ext" ".scratch/census-$e.$ext"; done
done
echo 'PASS: same generator outputs byte for byte (399 and 1000)'
