#!/usr/bin/env bash
set -euo pipefail
export TMPDIR=/var/tmp
HERE="$(cd "$(dirname "$0")" && pwd)"
echo "=== Stage 1: Primary exact integer verifier (verify.py) ==="
bash "$HERE/certificate/replay.sh"
echo "=== Stage 2: Clean-room blind referee verifier (verify_leb_upper_blind.py) ==="
python3 -I -B "$HERE/verify_leb_upper_blind.py"
