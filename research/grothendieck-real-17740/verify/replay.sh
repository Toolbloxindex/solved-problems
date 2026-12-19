#!/usr/bin/env bash
set -euo pipefail
export TMPDIR=/var/tmp
HERE="$(cd "$(dirname "$0")" && pwd)"
echo "=== Stage 1: Primary zero-float replay (codex_step3/replay.sh, 440,933 pivots) ==="
bash "$HERE/certificate/replay.sh"
echo "=== Stage 2: Clean-room blind referee full replay (verify_kg17745_blind.py, S=2^320) ==="
python3 -I -B "$HERE/verify_kg17745_blind.py" "$HERE/certificate"
