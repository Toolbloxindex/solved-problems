#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
math_root=${CUBE_LEAN_PACKAGES:-/srv/lts-research/lean/.lake/packages}
lean_bin=${CUBE_LEAN_BIN:-/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}
paths=()
for package in "$math_root"/*; do
    if [[ -d "$package/.lake/build/lib/lean" ]]; then
        paths+=("$package/.lake/build/lib/lean")
    fi
done
export LEAN_PATH
LEAN_PATH=$(IFS=:; echo "${paths[*]}")
nice -n 10 "$lean_bin" --version
for proof in "$here"/*.lean; do
    nice -n 10 "$lean_bin" -DwarningAsError=true "$proof"
done
