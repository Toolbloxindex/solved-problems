module

public import VinzantDeltaMatroids.Defs
public import VinzantDeltaMatroids.PivotAndResidue
public import VinzantDeltaMatroids.GaussExtension
public import VinzantDeltaMatroids.Theorem1AndCor2
public import VinzantDeltaMatroids.Corollary3

/-!
# Valuated Δ-Matroids from Matrices with a Rank-One Hermitian Part

Complete, zero-`sorry`, zero-`axiom` Lean 4 formalization of the algebraic proof settling
Conjectures 6.14, 6.17, and 7.3 of Cheung, Chin, Liu, and Vinzant
(*Algebraic Combinatorics* 9(5), 2026, `doi:10.5802/alco.512`; arXiv:2507.16275v1
Conjectures 6.13, 6.16, and 7.3):

- `VinzantDeltaMatroids.Defs`: conjugate transpose `conjTransposeσ`, principal minors
  `principalMinor`, rank ≤ 1 iff all `2 × 2` minors vanish, symmetric-exchange Δ-matroids and
  lower-face valuated Δ-matroids, invariance under constant shifts and coordinate flips.
- `VinzantDeltaMatroids.PivotAndResidue`: Lemmas 4, 5, and 6 (principal pivot identity and
  defect congruence, entrywise integrality and residue rank preservation, residue symmetric
  exchange).
- `VinzantDeltaMatroids.GaussExtension`: weighted Gauss valuation and involution extension on
  `FractionRing (MvPolynomial (Fin n) K)` for arbitrary real weight vectors `w : Fin n → ℝ`.
- `VinzantDeltaMatroids.Theorem1AndCor2`: Theorem 1 (`rank(A + A*) ≤ 1`) and Corollary 2
  (Conjectures 6.14 and 6.17, including the verbatim characteristic-2 Artin–Schreier statement).
- `VinzantDeltaMatroids.Corollary3`: Corollary 3 (Conjecture 7.3: odd-dimensional nondegenerate
  Hermitian spaces of Witt index `n` and maximal isotropic subspaces, under both transversal
  indexing conventions).
-/

