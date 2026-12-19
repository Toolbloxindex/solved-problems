#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
ulimit -v 1600000

echo "[1/3] Static zero-float and hygiene AST gate across both Python modules..."
python3 -I -B - <<'PY'
import ast, pathlib

files = [pathlib.Path("certificate/check.py"), pathlib.Path("verify_dp_reed_blind.py")]
assert len(files) == 2, f"Expected 2 Python files, found {len(files)}"
em = "\u2014"
th = "-" * 3
vt = "/var/" + "tmp"
for p in files:
    src = p.read_text(encoding="utf-8")
    assert em not in src, f"Em dash found in {p}"
    assert th not in src, f"Triple hyphen found in {p}"
    assert vt not in src, f"Scratch path found in {p}"
    tree = ast.parse(src, filename=str(p))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal in {p}:{node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"float reference in {p}:{node.lineno}")
print(f"AST hygiene gate PASSED across {len(files)} modules (zero float, zero em dash, zero scratch paths).")
PY

echo "[2/3] Primary exact rational certificate (certificate/check.py)..."
python3 -ISB certificate/check.py

echo "[3/3] Independent clean-room zero-shared-code Taylor verifier (verify_dp_reed_blind.py)..."
python3 -ISB verify_dp_reed_blind.py

echo "ALL CORRESPONDENCE (DP-) COLORING REED & LOCALLY SPARSE EXACT RATIONAL VERIFICATION CHECKS PASSED."
