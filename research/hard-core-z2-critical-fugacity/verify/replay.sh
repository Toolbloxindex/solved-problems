#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
ulimit -v 1600000

echo "[1/3] Static zero-float and hygiene AST gate across all 5 Python modules..."
python3 -I -B - <<'PY'
import ast, pathlib

files = sorted(pathlib.Path("certificate").glob("*.py")) + [pathlib.Path("verify_hardcore_z2_blind.py")]
assert len(files) == 5, f"Expected 5 Python files, found {len(files)}"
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

echo "[2/3] Primary exact integer certificates (certificate/{boxes,low,high}.py)..."
(
  cd certificate
  python3 -E -s -B boxes.py
  python3 -E -s -B low.py
  python3 -E -s -B high.py
)
echo "PRIMARY INTERVAL CERTIFICATES PASSED (0 <= lambda <= 139/50 and lambda >= 189/40)."

echo "[3/3] Independent clean-room zero-shared-code verifier (verify_hardcore_z2_blind.py)..."
python3 -E -s -B verify_hardcore_z2_blind.py certificate

echo "ALL 2D HARD-CORE LATTICE GAS (2.780 / 4.725) EXACT INTEGER VERIFICATION CHECKS PASSED."
