# Replaying Stage 15

From the campaign directory, use Python 3.14.4, GCC 15.2.0 and Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). All computations ran at niceness 10 on an Intel Core i5-10400, within the six-process limit. The Lean run held a shared factory slot exclusively and checked the 8 GiB admission threshold. The proof and all replay implementations are from OpenAI Codex (GPT-6) in a single session. The independent replays use distinct representations or traversal and provide a computational cross-check. The written reduction awaits independent mathematical review and human expert verification.

```sh
mkdir -p .scratch/stage15
export TMPDIR="$PWD/.scratch/stage15"
nice -n 10 python3 -B code/stage15_cases.py > .scratch/stage15/cases-replay.jsonl
cmp .scratch/stage15/cases-replay.jsonl data/stage15/cases.jsonl
nice -n 10 python3 -B code/stage15_cases_replay.py
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage15_leaf.cpp -o .scratch/stage15/leaf
nice -n 10 .scratch/stage15/leaf > .scratch/stage15/leaf-replay.txt
cmp .scratch/stage15/leaf-replay.txt data/stage15/leaf.txt
nice -n 10 python3 -B code/stage15_leaf_replay.py > .scratch/stage15/leaf-replay.jsonl
cmp .scratch/stage15/leaf-replay.jsonl data/stage15/leaf-replay.jsonl
nice -n 10 python3 -B code/stage15_audit.py > .scratch/stage15/audit-replay.txt
cmp .scratch/stage15/audit-replay.txt data/stage15/audit.txt
nice -n 10 python3 -B code/stage15_local.py > .scratch/stage15/local-replay.jsonl
cmp .scratch/stage15/local-replay.jsonl data/stage15/local.jsonl
nice -n 10 python3 -B code/stage15_local_check.py
sha256sum -c data/stage15/SHA256SUMS
```

On the shared host acquire an existing Lean slot and check `MemAvailable` against `factory.toml` before running `LEAN_NUM_THREADS=2 nice -n 10 /root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean code/Stage15Leaf.lean`. The receipt gives the exact declaration axioms. Lean covers four scalar claims.

- `cases.jsonl` gives the one-based Stage 13 matrix line, four stabilized row indices, doubled slope, four cubic columns in coefficient order, two doubled columns, singleton columns in increasing slope order, and the mixed degree sum in the row at the doubled slope (zero when that row is absent). Positions within a matrix are zero-based. The first replay uses the Stage 14 elimination and histogram implementation. The second explicitly generates the image span and joins row histograms by meet-in-the-middle. Both recover the same 2,936 assignments. The complete Stage 13 matrix search used two bounds with a shared generator. [Inherited input replay](../stage13/REPLAY.md)
- `leaf.txt` has one `solution` line per normalized cubic profile. Each cubic is encoded as exponent, amplitude and first Fourier coefficient. The last four fields are bit masks of possible anchors for singleton slopes 1 through 4. `coverage` gives multiplier, lookup size, completions and search counts for depths zero through four. `leaf-replay.jsonl` gives corresponding exact singleton data, with each entry `[anchor, first coefficient relative to anchor, coefficients of modes 2, 3, 4]` and multiplicity. Distinct leaf-difference entry enumerations agree on the profiles.
- `audit.txt` records the square-count check, columns for the asymmetric case after the doubled row, stabilized and moving equations, and the two marker-slot sets. All rejections for the theorem are completed searches. Timings are separate receipts.
- `local.jsonl` contains two positive diagnostic witnesses for the induced model on the two doubled moving orbits and the leaf orbit. The second implementation explicitly constructs each 825-vertex graph, checks triangle and quadrangle absence and checks the doubled leaf differences. The models cover phase-zero and nonzero-phase choices for the noncentral internal pair. They represent only those three orbits. The full compressed graph and the stabilized rows are outside this diagnostic.

The manifest fixes the worktree inputs as well as outputs. The research repository was at `57d6792f60418a2f33e64a92c37e0c1ff8291b76` when the final receipts were assembled. Stage 15 files are local.
