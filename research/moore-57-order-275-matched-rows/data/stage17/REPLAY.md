# Stage 17 replay

Run from the campaign directory. Receipts used Python 3.14.4, GCC 15.2.0 and an Intel Core i5-10400. Starting research HEAD was `653e6c946a3e3bc8581412d6718bfb2b789da091`. Computations ran at niceness 10 and within the six-process limit. Both implementations of each finite test were written in this session by OpenAI Codex (GPT-6). The graph and local-ring proof have had no independent mathematics review.

## Compressed input and central charts

The fresh generator reproduced all three Stage 13 compressed lists byte for byte, in about 224, 76 and 6 seconds for matching sizes 0, 1 and 2. The prior manifest passed. This reproduces the inherited enumeration and does not replace its written completeness argument. The rank cut is checked against all 134 Stage 13 rows, including the 43 of rank five. [Inherited enumeration](../stage13/REPLAY.md) · [Fresh hashes](compressed-replay.txt) · [Inherited manifest check](stage13-manifest.txt)

```sh
set -e
sha256sum -c data/stage17/SHA256SUMS
mkdir -p .scratch/stage17
export TMPDIR="$PWD/.scratch/stage17"
patch -o .scratch/stage17/rebuilt.cpp code/stage10_rotating.cpp < code/stage13_all.patch
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror .scratch/stage17/rebuilt.cpp -o .scratch/stage17/all
for m in 0 1 2; do
  nice -n 10 .scratch/stage17/all "$m" > ".scratch/stage17/compressed-$m.txt"
  cmp ".scratch/stage17/compressed-$m.txt" "data/stage13/all-$m.txt"
done
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage17_charts.cpp -o .scratch/stage17/charts
nice -n 10 .scratch/stage17/charts > .scratch/stage17/charts.txt
cmp .scratch/stage17/charts.txt data/stage17/charts.txt
nice -n 10 python3 -B code/stage17_central.py > .scratch/stage17/central-replay.txt
cmp .scratch/stage17/central-replay.txt data/stage17/central-replay.txt
```

The direct search enumerates normalized chart values. The separate search enumerates closed cyclic increment words and uses a pair-plus-triple histogram join against all allowed affine multiplicities. It compares all 24,380 chart rows with the direct output. An output row gives the affine slope multiplicities followed by a sorted multiset of five canonical words.

## Quartic image and inverse-norm test

```sh
nice -n 10 python3 -B code/stage17_quartic.py > .scratch/stage17/quartic.txt
cmp .scratch/stage17/quartic.txt data/stage17/quartic.txt
nice -n 10 python3 -B code/stage17_image.py > .scratch/stage17/image.txt
cmp .scratch/stage17/image.txt data/stage17/image.txt
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage17_image_replay.cpp -o .scratch/stage17/image-replay
cat data/stage17/charts.txt data/stage13/all-{0,1,2}.txt |
  nice -n 10 .scratch/stage17/image-replay > .scratch/stage17/image-replay.txt
cmp .scratch/stage17/image-replay.txt data/stage17/image-replay.txt
awk '$1 ~ /^[0-2]$/ && NF==6 {print $1,$2,$3,$5,$6} $1=="unrestricted" {print}' \
  .scratch/stage17/image.txt > .scratch/stage17/image-projection.txt
tail -n +4 .scratch/stage17/image-replay.txt | cmp .scratch/stage17/image-projection.txt -
```

The first command regenerates `data/stage17/quartic-vectors.jsonl`. Its rows give matching size, original matrix line, and sorted ten-vectors compatible with the exactly-five chart profiles and the kernel conditions. The Python image test reduces each such vector, checks all 360 isotropic support-two vectors on each of the 91 eligible matrices, and generates the unrestricted image support counts via row reduction. The C++ replay builds the span from independent original columns, tests each member directly, and retains the coefficients on those columns as a preimage for the inverse-norm check. Its first lines give counts for ranks 3, 4 and at least 5. The unrestricted rows of both receipts give counts by support 1 through 10, with the zero vector omitted.

## Cubic and quadratic pilot

The 100 central profiles of degree at most three give 56 profiles with five quadratics, 40 with one quadratic and four cubics, and four with five cubics. This exact pilot is a single implementation. It assigns the highest coefficients to the ten columns and applies the endpoint first moment. In a centered chart with coefficients `l,b,a` of degree 1, 2 and 3, the negative second sum after subtracting `d s` is `2a(l-d)+b²`. A regular row sums the central endpoint squares across all five target phases after subtracting `d s`, so that this vector is in the kernel of `B`. The cubic coefficient vector already lies in the kernel, so testing at `d=0` suffices for that condition. A stabilized row at index `i` instead tests its row of `V` against the negative second sum at `d=i`, since the five phases through one label vary at fixed target phase. The ramified second-moment cut follows [the written proof](../../ORDER275-QUARTIC-CHARTS.md#a-second-moment-cut-when-q0).

Next the pilot assigns the five affine slopes and uses the stabilized central row-histogram relaxation with within-column offset-bin caps from [Stage 14 §4](../../ORDER275-FOUR-CHART-MATCHING.md#4-exact-finite-test-and-scope). The final output columns count the highest coefficient placements, moving square cut, stabilized square cut after both row indexings, ramified cut for at least one displacement class, and final central histogram survivors. There are positive final counts in every cubic-count family and every matching size. No `C11` chart cover follows from these placements.

```sh
nice -n 10 python3 -B - <<'PY' > .scratch/stage17/matrices.txt
import sys
sys.path.insert(0, 'code')
from stage17_quartic import MATRICES, matrices, rank

flags = {}
for m in range(3):
    for n, line in enumerate((MATRICES / f'all-{m}.txt').read_text().splitlines(), 1):
        c = list(map(int, line.split()[2:]))
        flags[m, n] = all(c[11*i] <= 8 for i in range(10))
for m, n, b, v in matrices():
    if rank(b) <= 4:
        print(m, n, int(flags[m,n]), *(x for row in b+v for x in row))
PY
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage17_low_degree.cpp -o .scratch/stage17/low-degree
cat data/stage17/charts.txt .scratch/stage17/matrices.txt |
  nice -n 10 .scratch/stage17/low-degree > .scratch/stage17/low-degree.txt
cmp .scratch/stage17/low-degree.txt data/stage17/low-degree.txt
```

## Lean

Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` checked four finite arithmetic facts only. The session used the pre-existing Lean slot lock and 8 GiB admission threshold. The difference-square identity has no axioms and the three other declarations use only `propext`. [Receipt](lean.txt)

```sh
(
  flock -n -x 9 || exit 75
  awk '/^MemAvailable:/ {exit !($2 >= 8388608)}' /proc/meminfo || exit 76
  LEAN_NUM_THREADS=2 nice -n 10 /root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean code/Stage17Quartic.lean
) 9</var/lib/lts-factory/locks/lean-slot-0
```
