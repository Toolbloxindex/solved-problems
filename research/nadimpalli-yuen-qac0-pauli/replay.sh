#!/bin/sh
set -eu
scratch=$(mktemp -d .replay.XXXXXXXX)
trap 'rm -rf -- "$scratch"' EXIT HUP INT TERM
sha256sum -c SHA256SUMS
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
if [ -d /usr/lib/x86_64-linux-gnu/blas ] && [ -d /usr/lib/x86_64-linux-gnu/lapack ]; then
  export LD_LIBRARY_PATH="/usr/lib/x86_64-linux-gnu/blas:/usr/lib/x86_64-linux-gnu/lapack${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
fi
nice -n 10 python3 -B code/probe.py > "$scratch/calibrations.json"
diff -u data/calibrations.json "$scratch/calibrations.json"
nice -n 10 python3 -B code/summarize.py data/sweep.jsonl --replay > "$scratch/summary.json"
diff -u data/summary.json "$scratch/summary.json"
echo 'Calibration and all eight recorded extrema reproduced.'
