#!/usr/bin/env bash
set -euo pipefail
b=$(mktemp)
trap 'rm -f "$b"' EXIT
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic redteam-6/orbit_census.cpp -o "$b"
/usr/bin/time -f 'orbit census: %U user s; %e wall s; RSS %M KiB' timeout 115 nice -n 10 "$b" < redteam-6/orbit-input.txt
# Duplicate the first representative in an otherwise syntactically valid input.
w=$(mktemp)
trap 'rm -f "$b" "$w"' EXIT
if { head -1 redteam-6/orbit-input.txt; echo 2; sed -n '3p;3p' redteam-6/orbit-input.txt; } | nice -n 10 "$b" > "$w" 2>&1; then
    echo 'negative control passed incorrectly'; exit 1
fi
grep -Fx 'representative repeats an orbit' "$w"
echo 'negative control rejected'
