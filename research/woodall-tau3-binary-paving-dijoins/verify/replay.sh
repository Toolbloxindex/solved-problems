#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE PYTHONPATH
export PYTHONDONTWRITEBYTECODE=1

python3 -B -c 'assert __debug__ and (7).bit_count() == 3'

echo "=== [1/5] All-Rank Paving Verification (Theorem 2) ==="
python3 -B verify_paving.py

echo "=== [2/5] Small Rank-3 Line-System Prescriptions (n = 5..9) ==="
python3 -B small.py

echo "=== [3/5] Named Matroid Diagnostics (GF(3) / GF(4)) ==="
python3 -B diagnostics.py

echo "=== [4/5] Exhaustive Finite-Field Census (Theorem 3(vi)) ==="
python3 -B census.py

echo "=== [5/5] Realizations, Sharpness, Phase Transition & Repaired Parity ==="
python3 -B verify_realizations_and_sharpness.py

echo "=== Hygiene & Zero-Float AST Verification ==="
python3 -B - <<'PY'
import ast
import json
import re
from pathlib import Path

def invalid(v):
    raise ValueError(v)

files = [p for p in Path('.').rglob('*') if p.is_file() and p.suffix != '.gz']
for p in files:
    s = p.read_text(encoding='utf-8')
    assert chr(0x2014) not in s, f"Em dash in {p}"
    assert '-' * 3 not in s, f"Triple hyphen in {p}"
    if p.suffix == '.py':
        for node in ast.walk(ast.parse(s)):
            assert not isinstance(node, ast.Div), f"Division operator in {p}"
            if isinstance(node, ast.Constant):
                assert not isinstance(node.value, (float, complex)), f"Float constant in {p}"
    if p.suffix == '.cpp':
        assert not re.search(r'\b(float|double)\b', re.sub(r'"[^"]*"', '', s)), f"Float in {p}"
    if p.suffix == '.json':
        json.loads(s, parse_float=invalid, parse_constant=invalid)
print(f"Verified {len(files)} bundle files: ZERO floats, ZERO division operators, ZERO em dashes, ZERO triple hyphens.")
print("ALL STANDALONE VERIFICATION CHECKS PASSED.")
PY
