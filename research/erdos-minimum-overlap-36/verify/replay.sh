#!/usr/bin/env bash
set -euo pipefail
export TMPDIR=/var/tmp
HERE="$(cd "$(dirname "$0")" && pwd)"
echo "=== Stage 1: Patched primary zero-float replay (verify/certificate/verify.py, e = ceil(18*BASE*error)) ==="
bash "$HERE/certificate/replay.sh"
echo "=== Stage 2: Clean-room blind referee full replay (verify_overlap_blind.py, 4 workers) ==="
python3 -I -O -B "$HERE/verify_overlap_blind.py" "$HERE/certificate" 4
