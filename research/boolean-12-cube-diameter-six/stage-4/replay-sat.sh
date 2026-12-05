#!/usr/bin/env bash
# Run from the campaign root, after verify.py --emit DIR.
set -euo pipefail
input=${1:?expected a directory containing the DIMACS/RUP pairs}
checker=${2:-redteam-1/drat-trim}
for i in {0..8}; do
    printf '=== r%s ===\n' "$i"
    log=$(nice -n 10 "$checker" "$input/r$i.cnf" "$input/r$i.rup" -U -t 90 | tr '\r' '\n')
    printf '%s\n' "$log"
    grep -qx 's VERIFIED' <<< "$log"
done
