#!/usr/bin/env bash
set -euo pipefail
export TMPDIR=/var/tmp
HERE="$(cd "$(dirname "$0")" && pwd)"
echo "=== Stage 1: Certificate replay (check.py) ==="
bash "$HERE/certificate/replay.sh"
echo "=== Stage 2: Clean-room blind referee replay (verify_moser_blind.py) ==="
python3 -I -B "$HERE/verify_moser_blind.py" "$HERE/certificate"
