# Principal-minor valuations form a valuated delta-matroid when A + A* has rank at most one

This Lean 4 formalization proves that over any field `K` equipped with a real-valued nonarchimedean valuation `ν : AddValuation K (WithTop ℝ)` and a valuation-preserving automorphic involution `σ : K ≃+* K`, the principal-minor valuations `S ↦ ν(det A[S, S])` of any square matrix `A` satisfying `rank(A + A*) <= 1` form a valuated delta-matroid. As corollaries, it settles Conjectures 6.14, 6.17, and 7.3 of Cheung, Chin, Liu, and Vinzant (*Algebraic Combinatorics* 9(5), 2026) in full generality across all characteristics and residue characteristics.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24988265](https://doi.org/10.5281/zenodo.24988265) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/vinzant-valuated-delta-matroids/verify/lean4) · [MIT license](LICENSE)

## Statements

Matrix conjugate transpose `conjTransposeσ`, principal minors `principalMinor`, the minimizing-family valuated delta-matroid predicate `IsValuatedDeltaMatroid`, and the `(2n + 1)`-dimensional Hermitian Witt space definitions (`WittCoord`, `wittHermitianForm`, `IsWittIsotropic`, `transversalMatrixEF`) are defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `vinzant_rank_le_one_valuated_delta_matroid` | Theorem 1: `rank(A + A*) <= 1` implies `S ↦ ν(det A[S, S])` is a valuated delta-matroid over any field `K`, real-valued valuation `ν`, and valuation-preserving involution `σ`. |
| `vinzant_conj_6_14` | Corollary 2(1) / Conjecture 6.14: `A = B + C` with skew-Hermitian `B` and rank-at-most-one Hermitian `C` yields a valuated delta-matroid. |
| `vinzant_conj_6_17` | Corollary 2(2) / Conjecture 6.17: in characteristic 2, `A = B + ω • C` with Hermitian `B, C`, `rank C <= 1`, and `ω + σ ω = 1` yields a valuated delta-matroid. |
| `vinzant_conj_7_3_odd_hermitian_isotropic` | Corollary 3 / Conjecture 7.3: transversal minor valuations of any `n`-dimensional maximal isotropic subspace in a `(2n + 1)`-dimensional nondegenerate Hermitian Witt space form a valuated delta-matroid. |
| `vinzant_conj_7_3_any_col_order` | Column-ordering invariance of Corollary 3 / Conjecture 7.3 under arbitrary per-subset column permutations. |

[VinzantDeltaMatroids/GaussExtension.lean](VinzantDeltaMatroids/GaussExtension.lean) constructs the weighted Gauss valuation and involution on `FractionRing (MvPolynomial (Fin n) K)`. [VinzantDeltaMatroids/PivotAndResidue.lean](VinzantDeltaMatroids/PivotAndResidue.lean) proves the principal pivot formula, integrality, and residue-field symmetric exchange. [VinzantDeltaMatroids/Theorem1AndCor2.lean](VinzantDeltaMatroids/Theorem1AndCor2.lean) and [VinzantDeltaMatroids/Corollary3.lean](VinzantDeltaMatroids/Corollary3.lean) assemble Theorem 1 and Corollaries 2 and 3.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-vinzant-valuated-delta-matroids.json
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for Comparator verification. [Solution.lean](Solution.lean) imports [VinzantDeltaMatroids](VinzantDeltaMatroids.lean) and prints the axiom dependencies of each theorem. The [Comparator configuration](comparator-vinzant-valuated-delta-matroids.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
