# Stage 16 replay

Run from the campaign directory. The receipt host used GCC 15.2.0, Python 3.14.4 and an Intel Core i5-10400. Every computation ran at niceness 10 with fewer than six computation processes. The starting research HEAD was `ae8ff8fc897fb76f6e139451ce3fd54691bdd032`. The manifest pins active worktree files and all search outputs. Earlier input coverage comes from the complete [Stage 13 quotient search](../stage13/REPLAY.md) and [Stage 15 placement replay](../stage15/REPLAY.md). This session regenerated the 2,936 indexed placements through the independent Stage 15 replay. The full graph proof and enumeration received no new human review in this stage. OpenAI Codex (GPT-6) wrote both Stage 16 enumerations and the two joins in this session.

```sh
sha256sum -c data/stage16/SHA256SUMS
mkdir -p .scratch/stage16
export TMPDIR="$PWD/.scratch/stage16"
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage16_leaf.cpp -o .scratch/stage16/leaf
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Werror code/stage16_replay.cpp -o .scratch/stage16/replay
for stage16_count in 0 1 2 3 4; do
  stage16_words=(zero one two three four)
  stage16_file="leaf-${stage16_words[$stage16_count]}.txt"
  nice -n 10 .scratch/stage16/leaf "$stage16_count" > ".scratch/stage16/$stage16_file"
  cmp ".scratch/stage16/$stage16_file" "data/stage16/$stage16_file"
done
for stage16_mu in 3 4 5 9; do
  stage16_file="replay-$stage16_mu.txt"
  nice -n 10 .scratch/stage16/replay "$stage16_mu" > ".scratch/stage16/$stage16_file"
  cmp ".scratch/stage16/$stage16_file" "data/stage16/$stage16_file"
done
nice -n 10 python3 -B code/stage15_cases_replay.py > .scratch/stage16/placements.txt
cmp .scratch/stage16/placements.txt data/stage16/placements.txt
nice -n 10 python3 -B code/stage15_audit.py > .scratch/stage16/stage15-audit.txt
cmp .scratch/stage16/stage15-audit.txt data/stage16/stage15-audit.txt
nice -n 10 python3 -B code/stage16_join.py > .scratch/stage16/join.txt
cmp .scratch/stage16/join.txt data/stage16/join.txt
nice -n 10 python3 -B code/stage16_check.py > .scratch/stage16/check.txt
cmp .scratch/stage16/check.txt data/stage16/check.txt
```

Lean was run by taking the existing factory Lean slot zero and checking for at least 8 GiB `MemAvailable`. Its pinned compiler is Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The two declaration axiom audits are in [lean.txt](lean.txt).

```sh
LEAN_NUM_THREADS=2 nice -n 10 /root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean code/Stage16Leaf.lean
```

- `leaf-{zero,one,two,three,four}.txt` partition by the number of cubic charts with at least two higher terms. A solution line gives multiplier, a four-bit indicator of those cubic coefficients, then four Fourier coefficients per cubic chart in order $a=1,2,3,4$. For each of slopes 1 through 4 it then gives the number of compatible singleton options, followed by that many five-tuples of anchor and Fourier coefficients. The coverage lines show lookup size, last chart domain size, disjoint first-three tuples, tuples passing the signature, disjoint four-tuples, and complete leaf solutions.
- `replay-*.txt` come from the chart-values search. Solution lines give the multiplier and the four cubic spectra in coefficient order. Coverage gives the first and generic chart domain sizes, completable first pairs and triples, disjoint four-tuples after the signature check, and complete leaf solutions. The Python cross-check reconstructs the singleton domains by cyclic first differences for comparison to the primary output.
- `join.txt` gives the matrix lines of the 2,936 placements, then multiplier, number of cubic charts with multiple higher terms, number of normalized spectra, number of moment choices, and surviving indexed pairs after the stabilized and moving equations.
- `check.txt` checks profile and singleton equality, then scans distinct moment tuples in original orbit order, trying all eleven restoration scalars. Each summary gives multiplier, distinct moment tuples and the counts rejected by the doubled row, remaining moving rows, and stabilized rows, followed by the number satisfying them all.
