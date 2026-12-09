#!/usr/bin/env bash
set -euo pipefail

campaign=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$campaign"
workspace=$(mktemp -d "$campaign/data/replay.XXXXXX")
trap 'rm -rf -- "$workspace"' EXIT

nice -n 10 python3 -B code/verify_results.py
TMPDIR="$workspace" nice -n 10 g++ -std=c++17 -O3 -Wall -Wextra -pedantic \
    code/independent_q5.cpp -o "$workspace/q5"
nice -n 10 "$workspace/q5" > "$workspace/q5.txt"
cmp data/independent-q5.txt "$workspace/q5.txt"
nice -n 10 python3 -B code/stress.py
bash code/lean/replay.sh
