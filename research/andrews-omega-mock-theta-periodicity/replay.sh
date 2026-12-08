#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/verify.py
nice -n 10 python3 -I -B redteam/spot_check.py
work=$(mktemp -d ./.replay.XXXXXX)
trap 'rm -rf "$work"' EXIT
nice -n 10 cc -std=c17 -O3 -Wall -Wextra -Wpedantic code/scan.c -o "$work/scan"
nice -n 10 "$work/scan" 50000 "$work" > "$work/scan.log"
for file in data/*.u8; do
    cmp "$file" "$work/$(basename "$file")"
done
printf '%s\n' 'All 15 coefficient and certificate arrays match.'
