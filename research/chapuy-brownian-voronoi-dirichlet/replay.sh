#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
mkdir -p replay-output
run() {
    local expected="$1"
    shift
    local actual="replay-output/$(basename "$expected")"
    nice -n 10 /usr/bin/python3 -I -B "$@" | tee "$actual"
    cmp "$expected" "$actual"
}
run data/stage2-kernel.txt code/check_kernel.py
run data/stage2-residues.txt code/check_stage2_residues.py
run redteam-2/scheme-replay.txt redteam-2/check_schemes.py
run data/stage2-specialization.txt code/check_stage2_endpoints.py 4 5 6
run data/stage2-symbolic.txt code/check_stage2_endpoints.py
