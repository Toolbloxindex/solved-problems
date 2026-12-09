#!/bin/sh
# Use an existing Singular on PATH or the copy extracted inside the campaign.
set -eu
if command -v Singular >/dev/null 2>&1; then
    exec Singular "$@"
fi
campaign=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
prefix="$campaign/.scratch/cas/usr"
export LD_LIBRARY_PATH="$prefix/lib/x86_64-linux-gnu/singular/MOD:$prefix/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export SINGULAR_PROCS_DIR="$prefix/lib/x86_64-linux-gnu/singular/MOD"
export SINGULARPATH="$prefix/share/singular/LIB:$prefix/lib/x86_64-linux-gnu/singular/MOD"
exec "$prefix/bin/Singular" "$@"
