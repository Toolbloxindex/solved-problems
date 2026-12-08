#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail

src=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
packages=${1:-/srv/lts-research/lean/.lake/packages}
compiler=${UPCYCLE_LEAN:-lean}
mathlib_pin=0df444a360eaa60ab8c11dca51a86af692955474
cd "$src"
packages=$(cd -- "$packages" && pwd)
if [[ $(nice -n 10 "$compiler" --short-version) != 4.33.1 ]]; then
    echo "Expected Lean 4.33.1. Set UPCYCLE_LEAN to the pinned compiler." >&2
    exit 1
fi
if [[ $(git -C "$packages/mathlib" rev-parse HEAD) != "$mathlib_pin" ]]; then
    echo "Expected Mathlib commit $mathlib_pin." >&2
    exit 1
fi

mkdir -p ../.scratch
build=$(mktemp -d "$src/../.scratch/lean-replay.XXXXXX")
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
for package in "$packages"/*; do
    lib="$package/.lake/build/lib/lean"
    if [[ -d "$lib" && ${package##*/} != formal_conjectures ]]; then
        LEAN_PATH="$LEAN_PATH:$lib"
    fi
done

nice -n 10 "$compiler" --version
echo "Mathlib $mathlib_pin"
for module in UpcycleBasic UpcycleMatching UpcycleConnected OverlapTour UpcycleBase UpcycleEuler BinaryUpcycles; do
    echo "Checking $module.lean"
    nice -n 10 "$compiler" -j1 -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
