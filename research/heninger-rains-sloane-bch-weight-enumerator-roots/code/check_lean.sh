#!/bin/bash
set -euo pipefail

# Set MATHLIB_WORKSPACE to the pinned workspace with built dependencies.
campaign=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$campaign"
mathlib_workspace=${MATHLIB_WORKSPACE:-/srv/lts-research/lean}
lean_bin=${LEAN_BIN:-/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}
mkdir -p .scratch
build_dir=$(mktemp -d .scratch/lean.XXXXXXXX)
trap 'rm -rf -- "$build_dir"' EXIT
export LEAN_PATH="$campaign/$build_dir"
for pkg in "$mathlib_workspace"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$pkg"
done
for module in OrbitComparison PowerSeriesRoot BCHStatement BinaryComparison; do
    nice -n 10 "$lean_bin" --threads=1 -o "$build_dir/$module.olean" "code/$module.lean"
done
