# Stage 13 verification and replay

## What was enumerated

Use the compressed integer system in [Stage 10’s proof](../../ORDER275-ROTATING-QUOTIENT.md#compressed-orbit-matrix-test). Its prescribed matching and canonical mixed-key symmetries are retained; there is no additional quotient by symmetries of `C` preserving a key. Each line of `all-m.txt` is `(m, key, C)` with the 100 entries of `C` in row-major order. The patch emits all leaves instead of returning at the first one. All retained leaves have each scalar identity checked independently in Python, including the two diagonal-2 markers. The two positive/rejection count streams use separately derived safe coordinate bounds but share the C++ row builder, meet-in-the-middle column generator and backtracking. They are a bound-ablation replay, not two independent exhaustive solvers. Stage 10 independently generated the canonical mixed-row domains.

`audit-m.jsonl` attaches rank and one diagonal inventory witness per admitted `(multiplier, displacement profile, swap)` for each line. Profile 0 is `(125;10,10,10,10)`, profile 1 is `(50;85,10,10,10)` up to position of 85. A diagonal witness selects local shape counts and a phase-zero type, not a coherent phase matrix or a graph. The diagonal triples (phase-zero valency and the two inverse phase valencies) are constrained by the exact diagonal autocorrelation tests in Stage 10 (these tests treat other rows independently). `minor-certificate.jsonl` stores the chosen principal positions, actual determinant and matrix for each rank-five obstruction. Checked independently by exact Laplace expansion and modular inverse verification in Lean. The Lean declarations do not model the graph, the matrix enumeration, or the Fourier argument.

## Cayley shape check

In a moving regular orbit, the internal adjacency labels form an inverse-closed set `S` in `G`. The identity, `S`, and the endpoint list of non-backtracking ordered length-two paths from the identity are pairwise disjoint, with no repeats within either list, by girth five. Conversely these conditions give girth at least five for the internal Cayley graph. Use coordinates `(u,c,r)` with product `(u+mu^r u',c+c',r+r')`. In phase `r=1,2` the only central coordinates are `0` (low) and `r` (high), where the high class is scaled to 1 in profile 1. The totals in the four buckets are `(4,0,4,0)` and `(1,3,1,3)`. The phase-zero internal label inventory is three none, one central color each, one order-11 pair, and two order-55 pairs at each absolute central color. Indeed the H-label inventory has two moving cycles with central pairs, one with a K pair (ten nonidentity K labels used once each among the five H rows), and four with order-55 pairs (one occurrence for each of the 40 order-55 labels); for each absolute central color the last case has 20 labels and hence two cycles. A `K`-scale and choice of the member of the inverse pair normalize the phase-zero pair as in the code. Conjugation by `K` fixes that pair and normalizes the first positive-phase label’s `K` coordinate to zero. Enumerating subsets in increasing bucket and residue order therefore loses no *shapes*. The Python implementation incrementally maintains disjoint occupied endpoints. The C++ implementation rebuilds every candidate endpoint list in a different encoding and checks all walks directly. There are 532 nonzero indexed counts; these are not isomorphism counts. The final inventory check uses exact remaining multiplicities and diagonal budgets, taking both assignments of marker colors.

## Commands

From the campaign directory (Python 3.14.4, GCC 15.2.0, Intel i5‑10400; Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`):

```sh
mkdir -p .scratch/stage13
patch -o .scratch/stage13/rebuilt.cpp code/stage10_rotating.cpp < code/stage13_all.patch
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Werror .scratch/stage13/rebuilt.cpp -o .scratch/stage13/all
for m in 0 1 2; do
    nice -n 10 .scratch/stage13/all "$m" > "data/stage13/all-$m.txt"
    nice -n 10 .scratch/stage13/all "$m" norm > "data/stage13/norm-$m.txt"
done
nice -n 10 python3 -B code/stage13_cayley.py > data/stage13/cayley.jsonl
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Werror code/stage13_cayley_replay.cpp -o .scratch/stage13/cayley-replay
nice -n 10 .scratch/stage13/cayley-replay > data/stage13/cayley-replay.txt
OPENBLAS_NUM_THREADS=1 nice -n 10 python3 -B code/stage13_audit.py
nice -n 10 python3 -B code/stage13_certify.py
OPENBLAS_NUM_THREADS=1 nice -n 10 python3 -B code/stage13_replay.py
nice -n 10 "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" code/Stage13Minors.lean
```

Full compressed runs took 193.66, 78.72 and 7.36 s wall; the separate norm-bound runs have times in `norm-*.log`. One sweep uses at most three simultaneous enumeration processes. These were OpenAI Responses API, gpt-6.2-sol high implementations and mathematical checks, without delegation or human expert review. No publication or graph-existence claim.
