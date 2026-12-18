#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE

HERE="$(cd "$(dirname "$0")" && pwd)"

echo "=== STAGE 1: ZERO-FLOAT AND HYGIENE AUDIT ==="
python3 - "$HERE" <<'PY'
import ast
import pathlib
import re
import sys

root = pathlib.Path(sys.argv[1])
code_exts = {".py", ".cpp", ".hpp", ".sh"}
checked = 0
for p in sorted(root.rglob("*")):
    if not p.is_file() or p.suffix not in code_exts:
        continue
    checked += 1
    txt = p.read_text(encoding="utf-8")
    if "\u2014" in txt:
        raise RuntimeError(f"Em dash found in {p}")
    if (chr(45) * 3) in txt:
        raise RuntimeError(f"Triple hyphen found in {p}")
    if p.suffix in {".cpp", ".hpp"}:
        if re.search(r"\b(float|double|long\s+double)\b", txt):
            raise RuntimeError(f"Floating-point type found in {p}")
    elif p.suffix == ".py":
        tree = ast.parse(txt, filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise RuntimeError(f"Float literal in {p}")
            if isinstance(node, ast.Div):
                raise RuntimeError(f"Floating-point division operator in {p}")
print(f"HYGIENE PASS: {checked} source files checked (0 floats, 0 ast.Div, 0 em dashes, 0 triple hyphens).")
PY

echo "=== STAGE 2: PRIMARY FULL END-TO-END REPLAY (STEP 2 + STEP 3) ==="
bash "$HERE/codex_step3/replay.sh"

echo "=== STAGE 3: ZERO-SHARED-CODE INDEPENDENT STEP 3 RE-VERIFIER (EXPLICIT KUHN CHECK) ==="
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
g++ -std=c++17 -O3 -march=native -UNDEBUG \
    "$HERE/independent/indep_verify_step3.cpp" -o "$WORK/indep_verify_step3"
pids=()
for shard in 0 1 2 3 4 5; do
    "$WORK/indep_verify_step3" "$shard" 6 "$HERE/codex_step2/" "$HERE/codex_step3/" \
        > "$WORK/indep_$shard.out" 2> "$WORK/indep_$shard.err" &
    pids+=("$!")
done
for pid in "${pids[@]}"; do
    wait "$pid"
done
cat "$WORK"/indep_*.err
python3 - "$WORK" <<'PY'
import pathlib, sys

work = pathlib.Path(sys.argv[1])
seen = {}
for shard in range(6):
    for line in (work / f"indep_{shard}.out").read_text().splitlines():
        parts = line.split()
        if parts[0] != "indep_verified":
            raise RuntimeError(f"Unexpected line: {line}")
        vals = [int(x) for x in parts[1:]]
        rnd, pid, s, d, e, rep, h, coll, loc, kuhn = vals
        if pid in seen:
            raise RuntimeError(f"Duplicate id {pid}")
        seen[pid] = vals

if set(seen) != set(range(1, 311)):
    raise RuntimeError(f"Incomplete coverage: {len(seen)} != 310")

tot_single = sum(v[2] for v in seen.values())
tot_pair = sum(v[3] for v in seen.values())
tot_empty = sum(v[4] for v in seen.values())
tot_replies = sum(v[5] for v in seen.values())
max_h = max(v[6] for v in seen.values())
tot_coll = sum(v[7] for v in seen.values())
tot_local = sum(v[8] for v in seen.values())

# Sum Kuhn verified rejections per shard from stderr
tot_kuhn = 0
for shard in range(6):
    err = (work / f"indep_{shard}.err").read_text()
    for tok in err.split():
        if tok.startswith("kuhn_verified_rejects="):
            tot_kuhn += int(tok.split("=")[1])

expected = (277436, 19859, 19408, 240353, 14, 516, 3189, 4345)
actual = (tot_single, tot_pair, tot_empty, tot_replies, max_h, tot_coll, tot_local, tot_kuhn)
if actual != expected:
    raise RuntimeError(f"Mismatch: actual={actual} vs expected={expected}")
print(
    f"INDEPENDENT VERIFIER PASS: 310/310 closed, total_queries={tot_single + tot_pair} "
    f"(single={tot_single}, pair={tot_pair}, nonempty_pair={tot_pair - tot_empty}, "
    f"pair_replies={tot_replies}, max_height={max_h}, collisions_retained={tot_coll}, "
    f"local_queries={tot_local}, kuhn_verified_rejects={tot_kuhn}/4345)."
)
PY

echo "=== STAGE 4: SHARPNESS WITNESS VERIFICATION (2 x AG(2, 4)) ==="
python3 "$HERE/verify_ag24_sharpness.py"
echo "ALL FOUR STAGES PASSED: RYSER (5, 2) (tau <= 8, SHARP) VERIFIED END-TO-END."
