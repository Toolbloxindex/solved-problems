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
assert len(files) == 10, f"expected 10 python files, got {len(files)}"
for p in files:
    src = p.read_text()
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

echo "=== CHECK 1: Core One-Copy Constructions, Rank-6 Tight-Set, Profile Census, and Obstructions ==="
(
  cd "$ROOT/step2"
  python3 -B check.py
  python3 -B scan.py
)

echo "=== CHECK 2: Universal 2-Fold Decomposition, All-Even Theorem, and Step-1 Audits ==="
(
  cd "$ROOT/step1"
  python3 -B verify.py
  python3 -B audit.py
)

echo "=== CHECK 3: Independent Clean-Room Matroid Oracle, Rank-5 Proof, and Double-Factorial Verifier ==="
python3 -B "$ROOT/verify_rota_blind.py"

echo "ALL VERIFICATION CHECKS PASSED"
