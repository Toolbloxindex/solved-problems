#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
ulimit -v 1600000

echo "[1/4] Static zero-float and hygiene AST gate across all 7 Python modules..."
python3 -I -B - <<'PY'
import ast, pathlib

files = sorted(pathlib.Path("certificate").glob("*.py")) + [pathlib.Path("verify_bk279_blind.py")]
assert len(files) == 7, f"Expected 7 Python files, found {len(files)}"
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

echo "[2/4] Primary exact rational certificate: lower numerical boundary check (D <= 278)..."
python3 -I -B certificate/check.py boundary

echo "[3/4] Primary exact rational certificate: full Borodin-Kostochka verification at D = 279..."
python3 -I -B certificate/check.py

echo "[4/4] Independent clean-room zero-shared-code verifier (verify_bk279_blind.py)..."
python3 -I -B verify_bk279_blind.py

echo "ALL BORODIN-KOSTOCHKA (Delta >= 279) EXACT RATIONAL VERIFICATION CHECKS PASSED."
