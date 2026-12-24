#!/bin/sh
set -eu
export TMPDIR=/var/tmp
ulimit -v 1600000
DIR="$(cd "$(dirname "$0")" && pwd)"
echo "=== Stage 1: Primary exact integer-interval verifier (codex_step3, SCALE=10^48) ==="
bash "$DIR/certificate/replay.sh"
echo "=== Stage 2: Independent clean-room blind verifier (verify_leb_step3_blind.py, S=2^320) ==="
python3 -I -B -W error "$DIR/verify_leb_step3_blind.py" "$DIR/certificate/proper.xz"
