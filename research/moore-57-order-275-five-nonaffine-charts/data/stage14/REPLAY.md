# Stage 14: exact replay and limits

From the campaign directory, create scratch outputs and replay the new result:

```sh
mkdir -p .scratch/stage14
nice -n 10 python3 -B code/stage14_charts.py > .scratch/stage14/charts-check.txt
cmp .scratch/stage14/charts-check.txt data/stage14/charts.txt
nice -n 10 python3 -B code/stage14_slots.py > .scratch/stage14/slots-check.txt
cmp .scratch/stage14/slots-check.txt data/stage14/slots.txt
nice -n 10 python3 -B code/stage14_slots.py --inputs > .scratch/stage14/slots-input-check.txt
cmp .scratch/stage14/slots-input-check.txt data/stage14/slots-input.txt
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage14_slot_replay.cpp -o .scratch/stage14/slot-replay
nice -n 10 .scratch/stage14/slot-replay < data/stage14/slots-input.txt > .scratch/stage14/slots-replay-check.txt
cut -d' ' -f1-6 data/stage14/slots.txt > .scratch/stage14/slots-prefix.txt
cmp .scratch/stage14/slots-replay-check.txt .scratch/stage14/slots-prefix.txt
nice -n 10 python3 -B code/stage14_slots.py --last > .scratch/stage14/slots-last-check.txt
cmp .scratch/stage14/slots-last-check.txt data/stage14/slots-last.txt
nice -n 10 "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" code/Stage14Central.lean
```

`slots.txt` columns: matching size, one-based line number of the Stage 13 `all-m.txt` input, rank over F5, number of cubic placements after (1)–(3) with only the phase-independent cuts in force, number after adding the doubled pair (4), number after (5), number of placements surviving the additional central histogram test, number of full indexed assignments (including labels of all six affine slopes but not actual residues) surviving that test. `slots-last.txt`: matching size two survivors immediately before (5), with source line, four row indices, doubled slope, four cubic columns in coefficient order, two doubled columns, and two corresponding V entries in row d. Column positions in this file are zero-based. There are 32 lines and the last two entries are always `0 2`. The C++ replay reproduces the first six fields via a kernel parameterization and explicit span rather than the primary support enumeration and remainder calculation. It does not reproduce the optional histogram filter in fields seven and eight. Neither implementation is an independent reviewer.

Stage 13's complete indexed matrix enumeration and its scope are in [its replay note](../stage13/REPLAY.md). Stage 14 recomputes the ranks of all 134; the earlier alternative-bounds replay shares the Stage 13 generator. The [Stage 12 red-team check](../../code/redteam12_check.py) independently validated the central histogram profiles. The Stage 14 direct re-enumeration adds the cubic normal forms. The Lean check covers the cube permutation, shifted square moment, and two scalar identities only, not the graph reduction, rank argument, or matrix enumeration. Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, GNU C++ 15.2.0 and Python 3.14.4 were used. Primary slots run took 8.64 s wall and C++ certificate replay 0.02 s wall. All runs at niceness 10, no more than two simultaneous computational jobs in any sweep.

## Diagnostic phase relaxation (not needed for the theorem)

For an off-diagonal phase word $p$, let $q_r=\sum_s p_s p_{s+r}$, $r=0,1,2$. Both incident rows use the same triple. The three diagonal convolution identities fix the sums of these triples after removing the diagonal word and the stabilized block contribution. The two real embeddings of the fifth root field give principal two-by-two determinant tests for $7I-E$ and $8I+E$. Exact arithmetic uses $\tau^2+\tau=1$ with $|E_{ij}|^2=(q_0-q_2)+(q_1-q_2)\tau$, where $\tau=\zeta+\zeta^{-1}$. Nonnegative entries are at most seven, at most six if both phase-zero diagonals are two by the two-row Rayleigh bound for $D$. The local and arc tests use prefix/suffix exact sum-support propagation. The full test joins shared triples by branching, without enforcing between-row convolution. **All 171 matrix–profile pairs pass** even the exact joint test. A separate Python checker evaluates each explicit witness directly. These are not full phase matrix or graph witnesses. Do not infer an unrestricted phase lift.

```sh
OPENBLAS_NUM_THREADS=1 nice -n 10 python3 -B code/stage14_input.py > .scratch/stage14/diag-check.txt
nice -n 10 gzip -dc data/stage14/diagonal.txt.gz > .scratch/stage14/diag-old.txt
cmp .scratch/stage14/diag-check.txt .scratch/stage14/diag-old.txt
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage14_marginals.cpp -o .scratch/stage14/marginals
nice -n 10 .scratch/stage14/marginals full < .scratch/stage14/diag-check.txt > .scratch/stage14/shared-check.txt
cmp .scratch/stage14/shared-check.txt data/stage14/shared.txt
nice -n 10 python3 -B code/stage14_verify.py
```

OpenAI Responses API, gpt-6.2-sol high, produced the implementations, replays, literature refresh and derivations without delegation. No human expert check and no publication. Workspace base commit `b2035e3002cdb3844370086944fd858101add116`; [hash manifest](SHA256SUMS) identifies these worktree bytes and necessary inputs.
