#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
sha256sum -c data/SHA256SUMS
# Deterministic results; exclude the host-dependent CPU timing suffix.
observed=$(nice -n 10 python3 -B code/check.py --bench | sed 's/ CPU-seconds=.*//')
expected=$(sed 's/ CPU-seconds=.*//' data/check.txt)
[ "$observed" = "$expected" ]
printf '%s\n' 'Exact tensor, branch controls and 9,200 sampled relation normalizations match.'
