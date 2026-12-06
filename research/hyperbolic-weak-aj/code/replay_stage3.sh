#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --exact ) ]]; then
    echo 'Usage: bash code/replay_stage3.sh [--exact]' >&2
    exit 2
fi
scratch=$(mktemp -d "$PWD/.stage3-replay.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR="$scratch"
sha256sum -c data/STAGE-3-SHA256SUMS
for prime in 65537 786433 1179649; do
    nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -DJONES_PRIME="$prime" code/jones77.cpp -o "$scratch/jones-$prime"
    if [[ $prime != 1179649 ]]; then
        nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -DJONES_PRIME="$prime" code/interpolate77.cpp -o "$scratch/fit-$prime"
    fi
done
nice -n 10 python3 -B code/fit_habiro77.py "$scratch/jones-65537" "$scratch/fit-65537" "$scratch/habiro-p1.json"
nice -n 10 python3 -B code/fit_habiro77.py "$scratch/jones-786433" "$scratch/fit-786433" "$scratch/habiro-p2.json" --prime 786433 --generator 10 --stride 6
nice -n 10 python3 -B code/check_habiro_bridge77.py data/stage2-candidate77.json "$scratch/habiro-p1.json" "$scratch/habiro-p2.json" "$scratch/habiro.json"
cmp data/stage3-habiro77.json "$scratch/habiro.json"
nice -n 10 python3 -B code/verify_habiro_fibres77.py "$scratch/habiro.json" "$scratch/jones-1179649"
if [[ $# -eq 1 ]]; then
    nice -n 10 python3 -B code/exact_habiro77.py "$scratch/habiro.json" --windows 8
fi
