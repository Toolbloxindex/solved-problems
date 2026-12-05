# Stage 19 replay

Run from the campaign directory. Starting research HEAD was `f93a6a64ca584a8b5892c5a9993a44411bb4acfa`. The host was an Intel Core i5-10400 with Python 3.14.4, GCC 15.2.0 and Lean 4.33.1. OpenAI Codex (GPT-6) wrote both implementations. They are independent algorithms from the same session. All computation used niceness 10 and stayed within six processes.

## Compressed input and two degree checks

The shared compressed inputs have 45, 50 and 39 completions at matching sizes 0, 1 and 2. Stages 10 and 13 describe the complete generation and the exact matrix constraints. Stage 18 independently reviewed the use of these inputs with the rank and matched-row caps. Python uses modular row reduction and the closed-form moment of the normalized chart; C++ adjoins actual columns to an explicit span with preimages and tabulates histograms from direct chart values. The reported counts refer to $(a,m)$ pairs after testing the central histogram, the lower bound of five and, when there are no cubics, existence of a square root in the kernel. A count is indexed by the two possible row orders. The `profile_125` column is a bit including the diagonal cap. The `profile_85` column is the number of admissible exceptional indices among 1 through 4. Both zero means the pair fails the new displacement tests. These are counts of a necessary relaxation.

```sh
set -e
mkdir -p .scratch/stage19-replay
export TMPDIR="$PWD/.scratch/stage19-replay"
sha256sum -c data/stage13/SHA256SUMS
sha256sum -c data/stage19/SHA256SUMS
patch -o "$TMPDIR/compressed.cpp" code/stage10_rotating.cpp < code/stage13_all.patch
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror "$TMPDIR/compressed.cpp" -o "$TMPDIR/compressed"
for m in 0 1 2; do
  nice -n 10 "$TMPDIR/compressed" "$m" > "$TMPDIR/all-$m.txt"
  cmp "$TMPDIR/all-$m.txt" "data/stage13/all-$m.txt"
done
nice -n 10 python3 -B code/stage19_sectors.py > "$TMPDIR/degree-three.txt"
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage19_sectors_replay.cpp -o "$TMPDIR/replay"
nice -n 10 "$TMPDIR/replay" > "$TMPDIR/degree-three-replay.txt"
cmp "$TMPDIR/degree-three.txt" data/stage19/degree-three.txt
cmp "$TMPDIR/degree-three.txt" "$TMPDIR/degree-three-replay.txt"
```

## Stage 18 placement join

This reproduces the order-four displacement test on all 4,800 five-quadratic placements among the 33,440 earlier indexed placements. The wider degree check above independently verifies the two-edge norm pattern without requiring this placement ledger. The remaining files and C++ source in the following command are Stage 18 dependencies.

```sh
patch -o "$TMPDIR/low.cpp" code/stage17_low_degree.cpp < code/stage18_low_degree.patch
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror "$TMPDIR/low.cpp" -o "$TMPDIR/low"
cat data/stage17/charts.txt data/stage18/low-degree-input.txt |
  nice -n 10 "$TMPDIR/low" > "$TMPDIR/low-degree.txt" 2> "$TMPDIR/placements.txt"
cmp "$TMPDIR/low-degree.txt" data/stage18/low-degree.txt
nice -n 10 python3 -B code/stage19_sectors.py "$TMPDIR/placements.txt" > "$TMPDIR/five-quadratic.txt"
cmp "$TMPDIR/five-quadratic.txt" data/stage19/five-quadratic.txt
```

## Lean and limitations

Lean checks the five scalar and matrix-witness statements listed in [the receipt](lean.txt). The determinant lemma is an identity over `Int` given the sum and product identities, with their cyclotomic application supplied in the written proof. The witness uses the literal residue matrix and target. The graph-to-ledger reduction and the character-sector, Schur-complement and exhaustive degree arguments remain written or exact-computation results.

```sh
(
  flock -n -x 9 || exit 75
  awk '/^MemAvailable:/ {exit !($2 >= 8388608)}' /proc/meminfo || exit 76
  LEAN_NUM_THREADS=2 nice -n 10 /root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean code/Stage19Sectors.lean
) 9</var/lib/lts-factory/locks/lean-slot-1
```
