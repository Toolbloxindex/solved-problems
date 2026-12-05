#!/usr/bin/env bash
# Run from campaign root. Pass group (small or six); omit for both.
set -euo pipefail
mode=${1:-all}
case "$mode" in all|small|six) ;; *) exit 2 ;; esac
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
for x in images frontier middle paths check; do
    nice -n 10 g++ -std=c++20 -O3 -mpopcnt -Wall -Wextra "code/stage3_$x.cpp" -o "$b/$x"
done
upper() {
    local tool=$1; shift
    nice -n 10 "$b/$tool" "$@" >"$b/log"
    tail -1 "$b/log"
    grep -Eq ' leaves=0 best=0 capped=0$' "$b/log"
}
control() {
    local n=$1 want=$2
    nice -n 10 "$b/images" "$n" >"$b/log"
    head -1 "$b/log"
    grep -Eq "^n=$n nonempty_upsets=[0-9]+ best=$want winners=[0-9]+$" "$b/log"
}
nice -n 10 python3 code/stage3_witness.py
if [[ $mode != six ]]; then
    control 3 9
    control 4 167
    control 5 2219
    nice -n 10 "$b/check" 5 3 2220
    nice -n 10 "$b/check" 4 4 60
    nice -n 10 "$b/check" 5 4 1320
    upper frontier 5 1320 0
    upper middle 4 42 0
    upper middle 5 408 0
    upper paths 5 408 0 5 0 1
    upper paths 4 18 0 6 1 0
    upper paths 5 216 0 6 0 0
    upper paths 5 204 0 6 1 0
fi
if [[ $mode != small ]]; then
    control 6 35027
    nice -n 10 "$b/check" 6 3 35028
    upper frontier 6 15552 0
    nice -n 10 "$b/check" 6 4 15552
fi
