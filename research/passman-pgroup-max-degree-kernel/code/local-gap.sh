#!/bin/bash
set -eu
cd -- "$(dirname -- "$0")/.."
local_root="$PWD/.scratch/gap/usr"
export LD_LIBRARY_PATH="$local_root/lib/x86_64-linux-gnu"
export TMPDIR="$PWD/.scratch"
exec nice -n 10 "$local_root/lib/x86_64-linux-gnu/gap/gap" -l "$local_root/share/gap" -r -A -q -b --quitonbreak "$@"
