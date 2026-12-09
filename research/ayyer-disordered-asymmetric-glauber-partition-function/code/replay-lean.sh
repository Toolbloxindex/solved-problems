#!/usr/bin/env bash
set -euo pipefail
campaign=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
fc=${GLAUBER_FC_ROOT:-/srv/conjecture-tools/lefttosolve-fc}
lean=${GLAUBER_LEAN:-/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}
paths=()
for package in "$fc"/.lake/packages/*; do
    paths+=("$package/.lake/build/lib/lean")
done
export LEAN_PATH=$(IFS=:; printf '%s' "${paths[*]}")
nice -n 10 "$lean" --version
git -C "$fc/.lake/packages/mathlib" rev-parse HEAD
exec nice -n 10 "$lean" "$campaign/code/Residue.lean"
