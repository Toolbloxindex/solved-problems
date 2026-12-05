# Stage 18 verification and replay

Run from the campaign directory. Receipts used Python 3.14.4, GCC 15.2.0 and Lean 4.33.1 on an Intel Core i5-10400. Starting research HEAD was `653e6c946a3e3bc8581412d6718bfb2b789da091`. OpenAI Codex (GPT-6) performed the proof, implementation and verification without delegation. Computations used niceness 10 and stayed within six processes.

## Compressed input and quartic support

The refreshed Stage 13 generator reproduced the 50 one-edge and 39 two-edge entries byte for byte. The full Stage 13 manifest passed. The new primary script uses the independently reviewed Stage 17 integer identity checker and a symmetric principal interpolation. The separate replay starts with raw input, adjoins original columns to an explicit span and retains a preimage on those columns. They agree on all 91 per-matrix rows of data. The two replays check the new finite implication on the inherited exhaustive list. The [Stage 10 coverage argument](../../ORDER275-ROTATING-QUOTIENT.md#finite-search-completeness-and-replay) justifies that list.

```sh
set -e
sha256sum -c data/stage13/SHA256SUMS
sha256sum -c data/stage18/SHA256SUMS
mkdir -p .scratch/stage18-replay
export TMPDIR="$PWD/.scratch/stage18-replay"
patch -o "$TMPDIR/compressed.cpp" code/stage10_rotating.cpp < code/stage13_all.patch
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror "$TMPDIR/compressed.cpp" -o "$TMPDIR/compressed"
for m in 1 2; do
  nice -n 10 "$TMPDIR/compressed" "$m" > "$TMPDIR/all-$m.txt"
  cmp "$TMPDIR/all-$m.txt" "data/stage13/all-$m.txt"
done
nice -n 10 python3 -B code/stage18_span.py > "$TMPDIR/span.txt"
cmp "$TMPDIR/span.txt" data/stage18/span.txt
nice -n 10 python3 -B code/stage18_span_replay.py > "$TMPDIR/span-replay.txt"
cmp "$TMPDIR/span-replay.txt" data/stage18/span-replay.txt
head -n 91 "$TMPDIR/span.txt" | cmp - "$TMPDIR/span-replay.txt"
```

Lean enumerates the coefficient tuples on the selected actual columns of each of the 19 surviving one- or two-edge matrices. The chosen columns and indices below are generated from the exact integer input. Completeness of these bases is checked by the Python replays. Lean checks the finite support conclusions on the literal column data and the three-label difference-bin fact. Lean does not check the graph implications or derive the ledger. [Axiom receipt](lean.txt)

```sh
nice -n 10 python3 -B code/stage18_lean_data.py > "$TMPDIR/lean-data.txt"
sed -n '/^def matching1 /,/^def coefficients /p' code/Stage18Matched.lean |
  head -n -1 | cmp - "$TMPDIR/lean-data.txt"
(
  flock -n -x 9 || exit 75
  awk '/^MemAvailable:/ {exit !($2 >= 8388608)}' /proc/meminfo || exit 76
  LEAN_NUM_THREADS=2 nice -n 10 /root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean code/Stage18Matched.lean
) 9</var/lib/lts-factory/locks/lean-slot-0
```

## Exploratory exactly-five calculations

The initial nonzero-quartic scan used the 12 Stage 17 quartic vectors with two stabilized edges, their compatible central chart multisets and all permitted chart placements. With the new capacities, **69,811,200** placements reduce to **20,473,344**, **18,323,616**, 0 and 0 as the four rows are imposed. The graph-only cap subsumes this scan and applies at every chart count.

```sh
nice -n 10 python3 -B code/stage18_quartic_inputs.py > "$TMPDIR/quartic-inputs.txt"
cmp "$TMPDIR/quartic-inputs.txt" data/stage18/quartic-inputs.txt
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage18_quartic_rows.cpp -o "$TMPDIR/quartic-rows"
cat data/stage17/charts.txt "$TMPDIR/quartic-inputs.txt" |
  nice -n 10 "$TMPDIR/quartic-rows" > "$TMPDIR/quartic-rows.txt"
cmp "$TMPDIR/quartic-rows.txt" data/stage18/quartic-rows.txt
```

For zero quartic support and two matching edges, the [Stage 17 cubic and quadratic pilot](../stage17/REPLAY.md#cubic-and-quadratic-pilot) with the stronger capacities retains 33,440 indexed placements. Their cubic counts are 0, 4 and 5, with counts 4,800, 23,832 and 4,808. The input format is the same as the Stage 17 pilot, filtered to the nine two-edge matrices. Rebuild it directly from the primary matrix files.

```sh
nice -n 10 python3 -B - <<'PY' > "$TMPDIR/low-degree-input.txt"
import sys
sys.path.insert(0, 'code')
from stage17_quartic import MATRICES, matrices, rank
flags = {
    n: all(c[11*i] <= 8 for i in range(10))
    for n, line in enumerate((MATRICES / 'all-2.txt').read_text().splitlines(), 1)
    for c in (list(map(int, line.split()[2:])),)
}
for m, n, b, v in matrices():
    if m == 2 and rank(b) <= 4 and all(max(row) <= 2 for row in v):
        print(m, n, int(flags[n]), *(x for row in b+v for x in row))
PY
cmp "$TMPDIR/low-degree-input.txt" data/stage18/low-degree-input.txt
patch -o "$TMPDIR/low-degree.cpp" code/stage17_low_degree.cpp < code/stage18_low_degree.patch
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror "$TMPDIR/low-degree.cpp" -o "$TMPDIR/low-degree"
cat data/stage17/charts.txt "$TMPDIR/low-degree-input.txt" |
  nice -n 10 "$TMPDIR/low-degree" > "$TMPDIR/low-degree.txt" 2> "$TMPDIR/placements.txt"
cmp "$TMPDIR/low-degree.txt" data/stage18/low-degree.txt
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage18_linear_join.cpp -o "$TMPDIR/linear-join"
nice -n 10 "$TMPDIR/linear-join" data/stage13/all-2.txt < "$TMPDIR/placements.txt" > "$TMPDIR/linear-join.txt"
cmp "$TMPDIR/linear-join.txt" data/stage18/linear-join.txt
```

For the join, let $\kappa_j(s)$ be the $C_{11}$ chart values with $\kappa_j(0)=0$, and $k_i$ the four stabilized anchors. In each normalized central bin $d$ for each step $h=1,2$ sum the eleven $C_{11}$ endpoint forms. Each sum must be zero. The moving terms are $\mu^{-s}(\kappa_j(s+h)-\kappa_j(s))$ in their respective bins. The distinguished endpoint in bin $d$ is $(\mu^h-1)k_d$ with $k_0=0$. Since an affine-center singleton contributes $5(\mu^h-1)\beta_d$, these ten linear sums are equivalent to the two scaled bin-sum relations from Stage 17. Here $\beta_j=5^{-1}\sum_s\mu^{-s}\kappa_j(s)$ in $\mathbf F_{11}$.

Also add the two orbit equations $(2+\rho)k+5Xk+5V\beta=0$ and $V^\top k+(C+\rho I)\beta=0$ with $\rho=1+\mu^2+\mu^{-2}$. The matched partner contributes five chart harmonics, giving $5Xk$. The terms from other neighbor types are as in [the Stage 16 first-harmonic calculation](../../ORDER275-FIVE-NONAFFINE-CHARTS.md#compressed-first-harmonics). For each bin, reduce its eleven linear forms modulo the equation row space. Two equal remainders would give a repeated endpoint on every solution and rule out the placement. All 133,760 combinations of placement and multiplier have distinct remainders in every bin. The 44-variable system has rank 13–16 after the join. Distinct linear forms on the solution space do not imply that one evaluation has all endpoints distinct. This is a linear test only, with one implementation. [Receipt](linear-join.txt)
