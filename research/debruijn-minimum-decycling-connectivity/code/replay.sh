#!/usr/bin/env bash
# From the campaign root, pass the path to the pinned DRAT-trim executable.
set -euo pipefail

drat_trim=$(realpath "${1:?usage: bash code/replay.sh path/to/drat-trim}")
work=.scratch/replay
mkdir -p "$work"
export TMPDIR="$PWD/$work"

nice -n 10 sha256sum -c data/SHA256SUMS
nice -n 10 g++ -O3 -Wall -Wextra -std=c++20 code/quotient.cpp -o "$work/quotient"
nice -n 10 g++ -O3 -Wall -Wextra -std=c++20 code/verify_tree.cpp -o "$work/verify_tree"
for k in 4 5 6 7 8; do
    nice -n 10 python3 -B code/construct.py "$k" > "$work/seed-$k.txt"
    cmp "data/mykkeltveit-$k.txt" "$work/seed-$k.txt"
    nice -n 10 "$work/quotient" "$k" "data/mykkeltveit-$k.txt" "$work/tree-$k.tsv"
done
nice -n 10 python3 -B code/controls.py "$work/tree-4.tsv" "$work/tree-5.tsv"
nice -n 10 gzip -dc data/order8-tree.tsv.gz > "$work/pinned-tree-8.tsv"
cmp "$work/tree-8.tsv" "$work/pinned-tree-8.tsv"
nice -n 10 "$work/verify_tree" 8 data/mykkeltveit-8.txt "$work/pinned-tree-8.tsv" data/order8-samples.txt
nice -n 10 python3 -B code/coverage_cnf.py 8 data/order8-cycles.txt.gz \
    data/order8-tree.tsv.gz "$work/coverage-8.cnf"
nice -n 10 gzip -dc data/order8-proof.drat.gz > "$work/coverage-8.drat"
nice -n 10 "$drat_trim" "$work/coverage-8.cnf" "$work/coverage-8.drat" | tee "$work/drat.log"
rg -q 's VERIFIED' "$work/drat.log"
