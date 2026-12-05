#!/usr/bin/env bash
# Run from any directory. The working files are local to the campaign.
set -euo pipefail
cd "$(dirname "$0")/.."
upper=${1:-100000001}
cap=${2:-1061}
build=$(mktemp -d "$PWD/data/replay.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
for method in sieve verify; do
    nice -n 10 g++ -O3 -Wall -Wextra -std=c++17 "code/range_$method.cpp" -o "$build/$method"
    /usr/bin/time -f 'seconds elapsed %e user %U sys %S RSS_KiB %M' nice -n 10 "$build/$method" "$upper" "$cap" primes |
        nice -n 10 sha256sum > "$build/$method.sha256"
done
diff -u "$build/sieve.sha256" "$build/verify.sha256"
if [[ $upper == 100000001 && $cap == 1061 ]]; then
    diff -u data/sieve-primes-100000001-cap1061.sha256 "$build/sieve.sha256"
fi
cat "$build/sieve.sha256"
nice -n 10 python3 -I code/split_probe.py
