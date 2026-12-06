#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c data/STAGE-4-SHA256SUMS
work=$(mktemp -d data/.stage4-replay.XXXXXX)
trap 'rm -rf -- "$work"' EXIT
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic code/bridge_grid77.cpp -o "$work/bridge_grid77"
nice -n 10 python3 -B code/certify_boundary77.py
nice -n 10 python3 -B code/certify_bridge77.py "$work/bridge_grid77" --smoke
nice -n 10 python3 -B code/certify_bridge77.py "$work/bridge_grid77" --jobs "${1:-5}"
