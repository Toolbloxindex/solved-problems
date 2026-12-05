#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
if ! grep -qx 'status: active' PLAN.md; then echo 'Campaign is not active' >&2; exit 1; fi
if [ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -lt 6291456 ]; then echo 'Less than 6 GiB available; not running.' >&2; exit 1; fi
trap 'rm -f data/local-bin' EXIT
nice -n 10 g++ -std=c++17 -O3 -Wall -Wextra -pedantic code/psl2_local.cpp -o data/local-bin
: > data/timing.tsv
: > data/local.txt
for q in 5 7 9 17 23 31 41 49 81 97 127 193 241; do
    /usr/bin/time -a -o data/timing.tsv -f "$q\t%e\t%U\t%S\t%M" nice -n 10 data/local-bin "$q" >> data/local.txt
done
