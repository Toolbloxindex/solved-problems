#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c data/SHA256SUMS
out=cache/replay
mkdir -p "$out"
for engine in tl_scan tensor_scan; do
    nice -n 10 g++ -std=c++17 -O3 -Wall -Wextra -Werror "code/$engine.cpp" -o "$out/$engine"
    nice -n 10 "$out/$engine" 17 1 > "$out/$engine.out"
done
diff -u data/tl_n17.out "$out/tl_scan.out"
diff -u data/tensor_n17.out "$out/tensor_scan.out"
nice -n 10 python3 code/control.py "$out/tl_scan" "$out/tensor_scan" "$out/control-markov.jsonl" > "$out/control.json"
nice -n 10 python3 code/check_markov.py "$out/control-markov.jsonl" > "$out/control-check.txt"
for f in control.json control-check.txt control-markov.jsonl; do diff -u "data/$f" "$out/$f"; done
nice -n 10 "$out/tl_scan" neck 17 1 > "$out/neck_n17.out"
diff -u data/neck_n17.out "$out/neck_n17.out"
nice -n 10 python3 code/count_words.py > "$out/word-counts.txt"
diff -u data/word-counts.txt "$out/word-counts.txt"
printf 'Both exhaustive scans, small control, and necklace cross-check reproduced.\n'
