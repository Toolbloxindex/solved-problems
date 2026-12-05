# Stage 20 replay

Run from the campaign directory. Starting research HEAD was `a77687ef2d2e268c1c219e8d27a6073bc00c3784`. The host was an Intel Core i5-10400 with Python 3.14.4, GCC 15.2.0 and Lean 4.33.1. OpenAI Codex (GPT-6) derived the proof and wrote both implementations in one session. Computations used niceness 10 and stayed within six processes.

## Exact finite calculation

The common input is the complete compressed ledger from Stages 10 and 13. Stage 18 independently reviewed the use of this input with the rank and matched-row bounds. Of 134 raw matrices the cap and rank-three test retain 45, 7 and 4 by matching size. Both checks verify the mixed-row image pattern, the compressed orthogonality used in the proof and the coverage of both stabilized labelings. The Python check uses row reduction and the closed-form central derivative histograms. The C++ replay uses explicit actual-column spans and direct polynomial evaluation. Their 2,126 transcript lines agree byte for byte. Counts index the matching size, compressed matrix line, second stabilized index, displacement index and cubic and quadratic counts. They count moment pairs in the necessary relaxation. A pair may pass for multiple displacement indices.

```sh
set -e
mkdir -p .scratch/stage20-replay
export TMPDIR="$PWD/.scratch/stage20-replay"
sha256sum -c data/stage13/SHA256SUMS
sha256sum -c data/stage18/SHA256SUMS
sha256sum -c data/stage19/SHA256SUMS
sha256sum -c data/stage20/SHA256SUMS
patch -o "$TMPDIR/compressed.cpp" code/stage10_rotating.cpp < code/stage13_all.patch
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror "$TMPDIR/compressed.cpp" -o "$TMPDIR/compressed"
for m in 0 1 2; do
  nice -n 10 "$TMPDIR/compressed" "$m" > "$TMPDIR/all-$m.txt"
  cmp "$TMPDIR/all-$m.txt" "data/stage13/all-$m.txt"
done
nice -n 10 python3 -B code/stage20_cubic.py > "$TMPDIR/coset-scan.txt"
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage20_cubic_replay.cpp -o "$TMPDIR/cubic-replay"
nice -n 10 "$TMPDIR/cubic-replay" > "$TMPDIR/coset-replay.txt"
cmp "$TMPDIR/coset-scan.txt" data/stage20/coset-scan.txt
cmp "$TMPDIR/coset-scan.txt" "$TMPDIR/coset-replay.txt"
```

The placement replay measures the improvement against the project's own previous necessary tests. It regenerates the earlier 33,440 two-edge five-chart placements and rejects each of the 28,640 with residue rank three. The 160 distinct cubic vectors are indexed by matrix and stabilized labeling. The new direct scan proves the same exclusion without relying on the placement generator or its local histogram cuts.

```sh
patch -o "$TMPDIR/low.cpp" code/stage17_low_degree.cpp < code/stage18_low_degree.patch
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror "$TMPDIR/low.cpp" -o "$TMPDIR/low"
cat data/stage17/charts.txt data/stage18/low-degree-input.txt |
  nice -n 10 "$TMPDIR/low" > "$TMPDIR/low-degree.txt" 2> "$TMPDIR/placements.txt"
cmp "$TMPDIR/low-degree.txt" data/stage18/low-degree.txt
nice -n 10 python3 -B code/stage20_cubic.py "$TMPDIR/placements.txt" > "$TMPDIR/rejected-placements.txt"
cmp "$TMPDIR/rejected-placements.txt" data/stage20/rejected-placements.txt
```

## Lean and limitations

Lean checks four scalar identities and implications. The graph-to-ledger reduction, the local-ring rank argument, the matrix data and the general enumeration are outside Lean.

```sh
(
  flock -n -x 9 || exit 75
  awk '/^MemAvailable:/ {exit !($2 >= 8388608)}' /proc/meminfo || exit 76
  LEAN_NUM_THREADS=2 nice -n 10 /root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean code/Stage20Cubic.lean
) 9</var/lib/lts-factory/locks/lean-slot-1
```
