# Strict log-concavity of the longest increasing subsequence distribution of skew-merged permutations

For every positive length $n$, the counts $s_{n,k}$ of skew-merged permutations of length $n$ (those avoiding the patterns $2143$ and $3412$) with longest increasing subsequence length $k$ are strictly log-concave at every interior index $2 \le k \le n - 1$, settling Conjecture 3.3 of Bona, Lackner, and Sagan (*Ann. Comb.* **21**(4), 2017). The formalization also proves Stankova's characterization, Schensted's hook enumeration, the exact closed-form double sum and one-step generating-polynomial recurrence for $L_n(x) = \sum_{k=1}^n s_{n,k} x^k$, and the exact real-rootedness threshold showing that $L_n(x)$ is real-rooted with $n$ simple real roots for $1 \le n \le 28$ and fails to split over $\mathbb{R}$ at $n = 29$ with $27$ simple real roots and one non-real complex-conjugate pair.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25018800](https://doi.org/10.5281/zenodo.25018800) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/bona-lackner-sagan-skew-merged-lis/verify/lean4) · [MIT license](LICENSE)

## Statements

For a permutation $\pi \in S_n$ represented as `Equiv.Perm (Fin n)`, write `IsSkewMerged π` for simultaneous avoidance of `2143` and `3412`, `HasMonotonePartition π` for partition of `Fin n` into one increasing and one decreasing subsequence, `lis π` for the longest increasing subsequence length, and `skewMergedLisCount n k` for $s_{n,k}$. Put $L_n(x) = \sum_{k=1}^n s_{n,k} x^k$ (`lisPoly`) and $H_m(x) = \sum_{j=0}^m \binom{m}{j}^2 x^j$ (`hookPoly`).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `skew_merged_stankova_characterization` | For every `π : Equiv.Perm (Fin n)`, `IsSkewMerged π ↔ HasMonotonePartition π`. |
| `skew_merged_theorem_1_1_closed_form` | For $n \ge 1$ and $1 \le k \le n$, $s_{n,k} + \binom{n-1}{k}^2 + 2 \sum_{i=0}^{k-1} \sum_{j=0}^{n-k-1} \binom{n-2-i-j}{k-1-i}\binom{i+j}{i}^2 = \binom{n}{k}^2$. |
| `skew_merged_theorem_1_1_recurrence` | Over any commutative ring $R$ and every $n \ge 2$, $L_n(x) - (1+x) L_{n-1}(x) = H_n(x) - (2+x) H_{n-1}(x) + (1-x) H_{n-2}(x)$. |
| `skew_merged_theorem_1_2_strict_log_concavity` | For every $n \ge 1$ and $2 \le k \le n - 1$, $s_{n,k-1} s_{n,k+1} < s_{n,k}^2$. |
| `skew_merged_theorem_1_3_real_rootedness_threshold` | For $1 \le n \le 28$, $L_n \in \mathbb{R}[x]$ splits over $\mathbb{R}$, is squarefree, and has $n$ distinct real roots; $L_{29}$ fails to split over $\mathbb{R}$, is squarefree, has $27$ distinct real roots, and has one non-real complex-conjugate root pair. |

[Defs.lean](SkewMergedLIS/Defs.lean) gives the literal permutation definitions and proves Stankova's characterization via the Foldes-Hammer split-graph theorem. [HookRSK.lean](SkewMergedLIS/HookRSK.lean) proves Schensted's hook enumeration via row-1/column-1 hook-RSK insertion. [Enumeration.lean](SkewMergedLIS/Enumeration.lean) proves crossing-block structure, Strehl's recurrence, and Theorem 1.1. [LogConcavity.lean](SkewMergedLIS/LogConcavity.lean) establishes the hypergeometric normalization, correction bounds, and Theorem 1.2. [RealRootedness.lean](SkewMergedLIS/RealRootedness.lean) proves Laguerre's inequality and Theorem 1.3.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-bona-lackner-sagan-skew-merged-lis.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [SkewMergedLIS](SkewMergedLIS.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-bona-lackner-sagan-skew-merged-lis.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
