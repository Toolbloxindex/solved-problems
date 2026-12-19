#!/usr/bin/env bash
set -euo pipefail
export PYTHONHASHSEED=0
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

echo "=== CHECK 0: Zero-Float & Hygiene AST Gate ==="
python3 -B - <<'PY'
import ast
from pathlib import Path

files = sorted(Path(".").rglob("*.py"))
assert len(files) == 8, f"expected 8 python files, got {len(files)}"
for p in files:
    src = p.read_text(encoding="utf-8")
    assert "\u2014" not in src, f"em dash in {p}"
    assert (chr(45) * 3) not in src, f"triple hyphen in {p}"
    assert ("/var/" + "tmp") not in src, f"scratch path in {p}"
    tree = ast.parse(src, filename=str(p))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"float literal {node.value!r} in {p}:{node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"float ref in {p}:{node.lineno}")
print(f"AST gate PASS across {len(files)} Python modules (0 floats, 0 em dashes, 0 scratch paths).")
PY

echo "=== CHECK 1: Star Packing, 195 Exact LLL Bands, Moment Checks, Kempe Transfers & Constructive Suite ==="
(
  cd "$ROOT/step2"
  python3 -B packing.py
  python3 -B bound.py
  python3 -B checks.py
  python3 -B transfers.py
  python3 -B construct.py
)

echo "=== CHECK 2: Step 1 Precoloring Pairs, Four-Row Multisets & Regular Constructive Suite ==="
(
  cd "$ROOT/step1"
  python3 -B verify.py
  python3 -B construct.py
)

echo "=== CHECK 3: Independent Clean-Room Blind Referee Verifier ==="
python3 -B "$ROOT/verify_strong_edge_blind.py"

echo "ALL VERIFICATION CHECKS PASSED"
