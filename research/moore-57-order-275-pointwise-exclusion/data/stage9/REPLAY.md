# Stage 9 computation and Lean replay

## Finite exhaustion

The [six displayed constraints](../../ORDER275-POINTWISE-EXCLUSION.md#the-necessary-orbit-matrices) determine the search. Each row of $V$ consists of ten nonnegative integers of sum 10 and squared norm 20. No entry can reach four, since that entry and the sum of the others contribute at least $16+6=22$ to the norm. Subtracting the sum from the norm leaves only the patterns $(2^5,0^5)$ and $(3,2,2,1,1,1,0,0,0,0)$. Both implementations enumerate the row patterns in every order subject to the mutual dot products and column caps. Sorting columns and then taking the least encoding over all four-row permutations loses no cases. Among 3,205 column-sorted blocks there are 159 canonical blocks, 146 with a column sum equal to one or two.

Let $L$ be the five-row matrix with first row $\mathbf1^\top$ and four remaining rows $V_{r,*}-\mathbf1^\top$. Its rows are orthogonal with squared norm 10. The row-sum and mixed identities give $LC=B$, where the first row of $B$ has entries $52-s_j$ and the remaining rows have entries $s_j-2-3V_{rj}$. Hence each column $c$ of $C$ lies in an affine space with fixed projection $c_0$ onto the row space of $L$, and satisfies $\|c\|^2+c_j=306-5\|V_{*,j}\|^2$.

- **C++ bound.** The row space of $L$ is $C$-invariant because the rows of $B$ lie in it. By symmetry its orthogonal complement is invariant as well. On the complement $C^2+C=56I$, so $\|C+I/2\|=15/2$ there. With $P=I-L^\top L/10$ and $C_0=L^\top B/10$, this gives $|C_{ij}-(C_0)_{ij}+P_{ij}/2|^2\le (15/2)^2P_{ii}P_{jj}$, evaluated after clearing denominators. Cramer's rule solves the other five coordinates for every choice of the free coordinates in those bounds. The [patch](../../code/stage9-relaxed.patch) to the existing [Stage 6 solver](../../code/stage6_c.cpp) removes all trace, color, and independent diagonal-value filters.
- **Python bound.** Dropping the nonnegative $c_j$ term bounds $\|c-c_0\|^2$ from above by $306-5\|V_{*,j}\|^2-\|c_0\|^2$. The Cauchy–Schwarz bound for coordinate $i$ multiplies this radius squared by $P_{ii}$. The [Python solver](../../code/stage9_forbidden_columns.py) then uses rational Gaussian elimination and exact integer-array operations. It reuses the independent Stage 6 mixed-block enumerator and rational inverse routine. It neither reads nor uses C++ column domains or decisions.

In both searches, choosing a nonsingular minor with five columns makes the remaining five coordinates determine the whole column uniquely. The searches keep all nonnegative integral columns with the correct norm equation. They then apply symmetry and the off-diagonal quadratic equation to every pair of chosen columns. The 146 tested blocks had zero compatible completions in both runs. The C++ run on all blocks also found 13 controls, each with a retained $C$ checked directly against the six constraints. A preliminary C++ flag experiment retained a requirement on two diagonal entries. The final patch removes that search predicate entirely, and the reported relaxed result uses the final patch and the independent Python implementation.

## Replay commands

Run from the campaign root. The C++ patch targets the Stage 6 file pinned in the manifest.

```sh
mkdir -p .scratch/stage9/replay
nice -n 10 g++ -O3 -std=c++20 code/stage6_v.cpp -o .scratch/stage9/replay/v
nice -n 10 .scratch/stage9/replay/v > .scratch/stage9/replay/v.txt
nice -n 10 python3 -B -c '
from pathlib import Path
for key in Path(".scratch/stage9/replay/v.txt").read_text().splitlines():
    if any(sum(map(int, key[j::10])) in (1, 2) for j in range(10)):
        print(key)
' > .scratch/stage9/replay/bad-v.txt
nice -n 10 patch -o .scratch/stage9/replay/relaxed.cpp code/stage6_c.cpp code/stage9-relaxed.patch
nice -n 10 g++ -O3 -std=c++20 .scratch/stage9/replay/relaxed.cpp -o .scratch/stage9/replay/relaxed
nice -n 10 .scratch/stage9/replay/relaxed < .scratch/stage9/replay/bad-v.txt > .scratch/stage9/replay/cases.txt
cmp .scratch/stage9/replay/cases.txt data/stage9/relaxed-cpp-cases.txt
OPENBLAS_NUM_THREADS=1 nice -n 10 python3 -B code/stage9_forbidden_columns.py
nice -n 10 /root/.elan/bin/lean +leanprover/lean4:v4.33.1 code/Stage9FixedCopies.lean
sha256sum -c data/stage9/SHA256SUMS
```

The two original Stage 6 runs were also replayed and reproduced the same 20 exact pairs byte for byte. All 20 had two zero columns and eight columns of sum five. Those original runs impose additional conditions and serve as a regression check. [Stage 6 replay](../../ORDER275-POINTWISE-QUOTIENT.md#replay-and-provenance) · [Stage 9 baseline receipt](direct.log)

The relaxed searches took 1.14 seconds (C++) and 52.36 seconds (Python) on an Intel Core i5-10400, using GNU C++ 15.2.0, Python 3.14.4 and NumPy 2.3.5. Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, took 3.03 seconds. Its three declarations check the affine facts, the abstract graph deduction from the given edge, action and common-neighbor hypotheses, and the final copy-count arithmetic. The kernel reported `propext` only. The orbit derivation and matrix exhaustion are checked by written argument and exact computation. All computation commands ran at niceness 10 within the six-process cap. OpenAI Codex (GPT-6 family) authored and replayed the stage on 5 December 2026. [C++ receipt](relaxed-cpp.log) · [Python receipt](relaxed-python.log) · [Positive controls](relaxed-controls.txt) · [Lean audit](lean.log)
