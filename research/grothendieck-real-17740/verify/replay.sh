#!/bin/sh
set -eu
export TMPDIR=/var/tmp
ulimit -v 1600000
DIR="$(cd "$(dirname "$0")" && pwd)"
echo "=== Stage 1: Primary exact dyadic-interval verifier (codex_step4, H=2^288) ==="
bash "$DIR/certificate/replay.sh"
echo "=== Stage 2: Independent clean-room blind verifier (verify_kg177457_blind.py, S=2^352) ==="
python3 -E -s -B "$DIR/verify_kg177457_blind.py" "$DIR/certificate"
