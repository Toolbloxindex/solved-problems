#!/usr/bin/env bash
set -euo pipefail

research_lean_root=${RESEARCH_LEAN_ROOT:-/srv/lts-research/lean}
lean_bin=${LEAN_BIN:-/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}
script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

leanpath=""
for dependency in "$research_lean_root"/.lake/packages/*; do
    leanpath="$leanpath${leanpath:+:}$dependency/.lake/build/lib/lean"
done
exec nice -n 10 env LEAN_PATH="$leanpath" "$lean_bin" "$script_dir/KeyLemmas.lean"
