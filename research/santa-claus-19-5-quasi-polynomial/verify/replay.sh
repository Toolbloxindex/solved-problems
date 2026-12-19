#!/usr/bin/env bash
set -euo pipefail
export PYTHONHASHSEED=0
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

echo "=== STAGE 0: Zero-Float & Hygiene AST Gate ==="
python3 -B - <<'PY'
import ast
from pathlib import Path

root = Path(".")
files = sorted(root.rglob("*.py"))
assert len(files) == 13, f"expected 13 python files, got {len(files)}"
for p in files:
    src = p.read_text()
    assert "\u2014" not in src, f"em dash in {p}"
    assert "---" not in src, f"triple hyphen in {p}"
    assert "/var/tmp" not in src, f"absolute scratch path in {p}"
    tree = ast.parse(src, filename=str(p))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"float literal {node.value!r} in {p}:{node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"float call/ref in {p}:{node.lineno}")
print(f"AST gate PASS across {len(files)} Python modules (0 floats, 0 em dashes, 0 scratch paths).")
PY

echo "=== STAGE 1: Core 19/5 Certificate, Sharpness, Search, Gated Tower, and Batching Obstructions ==="
(
  cd "$ROOT/step2"
  python3 -B prices.py
  python3 -B pairs.py
  python3 -B audit.py
  python3 -B gated.py
)

echo "=== STAGE 2: Step 1 99/26 Search, Conditional 3.9, All-Phase 13/4 Schedule Barrier, and Homology ==="
(
  cd "$ROOT/step1"
  python3 -B tests.py
  python3 -B batch.py
  python3 -B pairs.py
  python3 -B caps.py
  python3 -B topology.py
  python3 -B tower.py
)

echo "=== STAGE 3: Independent Clean-Room Exact Gaussian Vertex & Adversarial Stress Suite ==="
python3 -B "$ROOT/verify_blind.py"

echo "ALL VERIFICATION STAGES PASSED"
