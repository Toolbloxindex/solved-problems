#!/bin/bash
set -euo pipefail

cache=${LTS_LEAN_CACHE:-/srv/lts-research/lean}
lean_bin=${LEAN_BIN:-/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}
cd -- "$(dirname -- "$0")/.."
mkdir -p .scratch/lean
export LEAN_PATH="$PWD/.scratch/lean"
for package in "$cache"/.lake/packages/*; do
    LEAN_PATH+=":$package/.lake/build/lib/lean"
done
if (( $# == 0 )); then
    set -- Certificates Quartic Density
fi
for module in "$@"; do
    nice -n 10 "$lean_bin" -j 1 -o ".scratch/lean/$module.olean" "code/$module.lean"
done
