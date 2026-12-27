# Sharp dimensional resolution of Zhang-Tepedelenlioglu Conjecture 1 and unconditional minimum-residual peeling rescue

For every integer $n \ge 1$, Conjecture 1 of Yuan Zhang and Cihan Tepedelenlioglu (*IEEE Trans. Inf. Theory* 60(1), 72-83, 2014) asserts that every entrywise nonnegative full-column-rank matrix $G \in \mathbb{R}_{\ge 0}^{m \times n}$ has a column whose unconstrained Euclidean least-squares projection onto the remaining columns has nonnegative coordinates. This formalization proves that the conjecture holds universally if and only if $n \le 3$, characterizes the property via the inverse Gram matrix $P = (G^\top G)^{-1}$, refutes the conjecture for every $n \ge 4$ across four structured matrix classes (unimodular $\{0, 1\}$, doubly stochastic circulant, strictly positive, and $n^2 \times n$ Shannon channel-inclusion dictionaries), and unconditionally rescues Appendix H Lemmas 2-3 and Theorem 7 of Zhang and Tepedelenlioglu for arbitrary full-column-rank real matrices via minimum-residual peeling.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25059924](https://doi.org/10.5281/zenodo.25059924) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/zhang-tepedelenlioglu-nonnegative-projection/verify/lean4) · [MIT license](LICENSE)

## Statements

Definitions of nonnegative and positive matrices (`NonnegMatrix`, `PosMatrix`), linear column independence (`HasIndepCols`), unconstrained Euclidean least-squares minimizers (`sqNorm`, `colSubmatrix`, `submatrixCols`, `IsLSMinimizer`), Conjecture 1 (`SatisfiesConj1`), Gram matrices (`gram`), stochastic and circulant classes (`ColStochastic`, `DoublyStochastic`, `shiftMat`, `IsCirculant`, `IsUnimodularInt`, `unifiedCircMat`), Shannon channel-inclusion dictionaries (`dictMat`), and signal peeling coordinates (`peelCoord`) are given in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `main_conj1_threshold` | For every $n \ge 1$, Conjecture 1 holds for all nonnegative full-column-rank $G \in \mathbb{R}^{m \times n}$ if and only if $n \le 3$. |
| `lemma2_conj1_iff_invGram` | For any full-column-rank $G$, `SatisfiesConj1 G` holds if and only if some column $k$ of $(G^\top G)^{-1}$ has all off-diagonal entries $\le 0$. |
| `theorem1b_complete_disproof` | For every $n \ge 4$, Conjecture 1 fails for $\{0, 1\}$ unimodular matrices, the unified doubly stochastic circulant family $W_n^{(\alpha)}$ ($\alpha \in (0, 1) \setminus \{1/2\}$), strictly positive integer / column-stochastic / doubly stochastic circulant matrices, and $n^2 \times n$ Shannon channel-inclusion dictionaries `dictMat K`. |
| `theorem11a_min_residual_peeling_rule` | For any full-column-rank real matrix $G$ (without nonnegativity or Conjecture 1) and $y \ge 0$, any minimizer $k^*$ of $y_k^2 / P_{kk}$ produces entrywise nonnegative `peelCoord G y k*` (and strictly positive if $y > 0$). |
| `theorem7_zt14_unconditional_rescue` | For any dictionary $A \in \mathbb{R}^{m \times N}$ and signal $h = A_S y$ supported on an $s$-element linearly independent subset $S$ with $y > 0$, there exists an ordering $e : \mathrm{Fin}\, s \simeq S$ with strictly positive prefix least-squares solutions, strictly positive residual correlations at every depth $1 \le t \le s$, and zero residual at depth $s$. |

The proof library lives in [NonnegProj](NonnegProj.lean): [Basic.lean](NonnegProj/Basic.lean) defines the core matrix and least-squares predicates; [SchurProjection.lean](NonnegProj/SchurProjection.lean) proves the Schur-complement projection formula, inverse Gram equivalence, and openness under perturbations; [SmallDimension.lean](NonnegProj/SmallDimension.lean) proves the sharp $n \le 3$ theorem and $2 \times 2$ DMC corollaries; [MinimalFour.lean](NonnegProj/MinimalFour.lean), [InfiniteFamilies.lean](NonnegProj/InfiniteFamilies.lean), and [Disproof.lean](NonnegProj/Disproof.lean) certify all minimal $n = 4$ witnesses and infinite counterexample families for all $n \ge 4$; [PeelingRescue.lean](NonnegProj/PeelingRescue.lean) proves Proposition 10, Theorems 11(a)-(b), the unconditional ZT14 Theorem 7 rescue, and the Remark 3 Algorithm 2 bug repair; and [NonVacuity.lean](NonnegProj/NonVacuity.lean) assembles Theorem 1 and concrete non-vacuity controls.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-zhang-tepedelenlioglu-nonneg-proj.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [NonnegProj](NonnegProj.lean) and prints the axiom dependencies of each proved theorem. The [Comparator configuration](comparator-zhang-tepedelenlioglu-nonneg-proj.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
