# The refined Bessis-Moussa-Villani lower bound for all three-letter bidegrees and bidegree (4,4)

In every finite complex dimension $d$ and for all positive integers $n, m$ satisfying $\min(n, m) \le 3$ or $(n, m) = (4, 4)$, the normalized word average $\mathcal{A}_{n, m}(A, B)$ dominates the alternating fractional-power trace $\operatorname{Tr}((A^{n/m} B)^m)$ for all positive semidefinite $d \times d$ matrices $A, B$, with equality for $m \ge 2$ if and only if $A B = B A$ (and identically for $m = 1$). For Hermitian $d \times d$ matrices $\alpha, \beta$ in the same bidegrees, $\mathcal{A}_{n, m}(e^\alpha, e^\beta) \ge \operatorname{Tr}(e^{n\alpha + m\beta})$ with equality if and only if $\alpha \beta = \beta \alpha$. At bidegree $(4, 4)$, the trace bound and equality characterization hold for every positive semidefinite $A$ and every arbitrary Hermitian $B$.

The four compared statements cover Theorem 1(i), Theorem 1(ii), the total-degree $\le 8$ consequence, and Corollary 1.1 of the manuscript. Higher bidegrees with $\min(n, m) \ge 4$ and $\max(n, m) \ge 5$ remain open and outside the scope of this formalization.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25361586](https://doi.org/10.5281/zenodo.25361586) · [Main repository formalization](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/refined-bmv-lower-bound-three-letters-44/verify/lean4) · [MIT license](LICENSE)

## Statements

For $d \times d$ complex matrices $A, B$ and nonnegative integers $n, m$, let $S_{n+m, m}(A, B)$ be the sum of all $\binom{n+m}{m}$ noncommutative words with $n$ copies of $A$ and $m$ copies of $B$, and let

$$
\mathcal{A}_{n, m}(A, B) = \binom{n + m}{m}^{-1} \operatorname{Tr} S_{n+m, m}(A, B).
$$

For positive semidefinite $A$, `matRpow A r` denotes the continuous functional calculus power $A^r$, and `altTrace n m A B` denotes $\operatorname{Tr}((A^{n/m} B)^m)$, as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `refined_bmv_matrix_trace_bound` | For every $d \in \mathbb{N}$, every $n, m \ge 1$ with $\min(n, m) \le 3$ or $(n, m) = (4, 4)$, and all positive semidefinite $A, B$, both traces are real, $\operatorname{Tr}((A^{n/m} B)^m) \le \mathcal{A}_{n, m}(A, B)$, equality for $m \ge 2$ holds iff $AB = BA$, and $m = 1$ is an identity. |
| `refined_bmv_exp_trace_bound` | For the same bidegrees and all Hermitian $\alpha, \beta$, both traces are real and $\operatorname{Tr}(e^{n\alpha + m\beta}) \le \mathcal{A}_{n, m}(e^\alpha, e^\beta)$ (with `NormedSpace.exp`), with equality iff $\alpha\beta = \beta\alpha$. |
| `refined_bmv_degree_le_eight` | Every positive bidegree $(n, m)$ with $n + m \le 8$ satisfies both the matrix trace inequality and the exponential trace inequality with their exact commutation characterizations. |
| `refined_bmv_bidegree_44_hermitian` | For every $d \in \mathbb{N}$, positive semidefinite $A$, and arbitrary Hermitian $B$, $\operatorname{Tr}((AB)^4) \le \mathcal{A}_{4, 4}(A, B)$ with equality iff $AB = BA$. |

The library is organized across 11 modules under [RefinedBMV](RefinedBMV.lean): [Basic.lean](RefinedBMV/Basic.lean) proves the spectral composition expansion and three-letter anchor-kernel criterion; [Case33.lean](RefinedBMV/Case33.lean) and [Case44.lean](RefinedBMV/Case44.lean) settle bidegrees $(3, 3)$ and $(4, 4)$; [KernelRule.lean](RefinedBMV/KernelRule.lean), [SplitM3.lean](RefinedBMV/SplitM3.lean), [UpperAnchorZ.lean](RefinedBMV/UpperAnchorZ.lean), and [LowerAnchorX.lean](RefinedBMV/LowerAnchorX.lean) certify all $n \ge 4, m = 3$; [ALT.lean](RefinedBMV/ALT.lean) establishes Araki-Lieb-Thirring monotonicity and the Lie-Trotter limit; and [Equality.lean](RefinedBMV/Equality.lean) proves the full equality characterizations.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the four proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [RefinedBMV](RefinedBMV.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-refined-bmv-44.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
