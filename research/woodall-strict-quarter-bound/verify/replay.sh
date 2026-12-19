#!/bin/sh
set -eu
ROOT="$(cd "$(dirname "$0")" && pwd)"
export PYTHONHASHSEED=0
unset PYTHONOPTIMIZE PYTHONPATH PYTHONHOME

echo "=== Stage 1: Core exact audit (core/audit.py) ==="
(cd "$ROOT/core" && python3 -B -S -u audit.py)

echo "=== Stage 2: Clean-room adversarial stress audit (stress_audit.py) ==="
python3 -B -S -u "$ROOT/stress_audit.py"

echo "=== Stage 3: Theorem 2(c) D_s density family (verify_ds_family.py) ==="
python3 -B -S -u "$ROOT/verify_ds_family.py"

echo "ALL VERIFICATION STAGES PASSED"
