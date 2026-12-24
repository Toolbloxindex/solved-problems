#!/bin/sh
set -eu
DIR="$(cd "$(dirname "$0")" && pwd)"
echo "=== Stage 1: Primary exact verifier (verify_ea_shannon_op.py, 235 MB cap, normal & -O) ==="
OUT1="$(prlimit --as=235000000:235000000 python3 -I -B "$DIR/verify_ea_shannon_op.py")"
OUT2="$(prlimit --as=235000000:235000000 python3 -I -B -O "$DIR/verify_ea_shannon_op.py")"
test "$OUT1" = "$OUT2"
printf '%s\n' "$OUT1"
echo "=== Stage 2: Clean-room blind verifier (verify_ea_shannon_blind.py, 0 imports, 235 MB cap, normal & -O) ==="
OUT3="$(prlimit --as=235000000:235000000 python3 -I -B "$DIR/verify_ea_shannon_blind.py")"
OUT4="$(prlimit --as=235000000:235000000 python3 -I -B -O "$DIR/verify_ea_shannon_blind.py")"
test "$OUT3" = "$OUT4"
printf '%s\n' "$OUT3" | tail -n 15
