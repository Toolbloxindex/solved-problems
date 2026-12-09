#!/usr/bin/env bash
# Replay with the existing read-only Mathlib checkout for Lean 4.33.1.
set -euo pipefail
cd "$(dirname "$0")/.."
toolchain=${LTS_LEAN_TOOLCHAIN:-/root/.elan/toolchains/leanprover--lean4---v4.33.1}
packages=${LTS_LEAN_PACKAGES:-/srv/lts-research/lean/.lake/packages}
export LEAN_PATH="$packages/mathlib/.lake/build/lib/lean"
for package in "$packages"/*; do
    if [[ -d "$package/.lake/build/lib/lean" ]]; then
        LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
    fi
done
exec nice -n 10 "$toolchain/bin/lean" -j 1 "${1:-code/Reduction.lean}"
