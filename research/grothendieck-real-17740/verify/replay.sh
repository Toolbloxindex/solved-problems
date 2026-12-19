#!/usr/bin/env bash
set -euo pipefail
export TMPDIR=/var/tmp
HERE="$(cd "$(dirname "$0")" && pwd)"
echo "=== Stage 1: Primary zero-float replay (codex_step2/replay.sh) ==="
bash "$HERE/certificate/replay.sh"
echo "=== Stage 2: Clean-room blind referee negative controls (verify_kg_blind.py --controls-only) ==="
echo "    (Full H=2^384 single-process blind replay: python3 -I -B verify/verify_kg_blind.py verify/certificate)"
python3 -I -B "$HERE/verify_kg_blind.py" --controls-only "$HERE/certificate"
