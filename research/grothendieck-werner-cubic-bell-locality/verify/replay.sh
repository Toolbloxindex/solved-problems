#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "[1/2] Running primary exact integer/rational certificate suite (verify/certificate/verify.py)..."
(
  cd "${ROOT}/certificate"
  ulimit -v 1600000
  python3 -E -s -B verify.py
)

echo "[2/2] Running independent clean-room zero-float verifier (verify/verify_grothendieck_werner_blind.py)..."
(
  cd "${ROOT}"
  ulimit -v 1600000
  python3 -E -s -B verify_grothendieck_werner_blind.py "${ROOT}/certificate"
)

echo "ALL VERIFICATION STAGES PASSED"
