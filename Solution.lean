module

public import VinzantDeltaMatroids

/-!
# Principal-minor valuations form a valuated delta-matroid when A + A* has rank at most one

This module proves the five theorems matching `Challenge.lean`, backed by the complete
`VinzantDeltaMatroids` library formalizing [the manuscript](https://doi.org/10.5281/zenodo.24988265).
-/

@[expose] public section

open VinzantDeltaMatroids

/-- Theorem 1: Rank-at-most-one Hermitian defect implies valuated Δ-matroid of principal minors. -/
theorem vinzant_rank_le_one_valuated_delta_matroid
    {K : Type*} [Field K] {n : ℕ}
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (A : Matrix (Fin n) (Fin n) K)
    (hrank : (A + conjTransposeσ σ A).rank ≤ 1) :
    IsValuatedDeltaMatroid (principalMinorVal ν A) :=
  VinzantDeltaMatroids.theorem1_rank_le_one_valuated_delta_matroid ν σ hσ hνσ A hrank

/-- Corollary 2(1) / Conjecture 6.14. -/
theorem vinzant_conj_6_14
    {K : Type*} [Field K] {n : ℕ}
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (B C : Matrix (Fin n) (Fin n) K)
    (hB : conjTransposeσ σ B = -B)
    (hC : conjTransposeσ σ C = C)
    (hCrank : C.rank ≤ 1) :
    IsValuatedDeltaMatroid (principalMinorVal ν (B + C)) :=
  VinzantDeltaMatroids.corollary2_part1_conj_6_14 ν σ hσ hνσ B C hB hC hCrank

/-- Corollary 2(2) / Conjecture 6.17. -/
theorem vinzant_conj_6_17
    {K : Type*} [Field K] {n : ℕ} [CharP K 2]
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (B C : Matrix (Fin n) (Fin n) K) (ω : K)
    (hB : conjTransposeσ σ B = B)
    (hC : conjTransposeσ σ C = C)
    (hCrank : C.rank ≤ 1)
    (hω : ω + σ ω = 1) :
    IsValuatedDeltaMatroid (principalMinorVal ν (B + ω • C)) :=
  VinzantDeltaMatroids.corollary2_part2_conj_6_17 ν σ hσ hνσ B C ω hB hC hCrank hω

/-- Corollary 3 / Conjecture 7.3. -/
theorem vinzant_conj_7_3_odd_hermitian_isotropic
    {K : Type*} [Field K] {n : ℕ}
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (α : K) (hα : α ≠ 0)
    (L : Submodule K (WittCoord n → K))
    (hiso : IsWittIsotropic σ α L)
    (B : Module.Basis (Fin n) K L) :
    IsValuatedDeltaMatroid (fun S : Finset (Fin n) => ν (transversalMatrixEF B S).det) :=
  VinzantDeltaMatroids.corollary3_conj_7_3_odd_hermitian_isotropic ν σ hσ hνσ α hα L hiso B

/-- Column-ordering invariance of Corollary 3 / Conjecture 7.3. -/
theorem vinzant_conj_7_3_any_col_order
    {K : Type*} [Field K] {n : ℕ}
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (α : K) (hα : α ≠ 0)
    (L : Submodule K (WittCoord n → K))
    (hiso : IsWittIsotropic σ α L)
    (B : Module.Basis (Fin n) K L)
    (π : Finset (Fin n) → Equiv.Perm (Fin n)) :
    IsValuatedDeltaMatroid
      (fun S : Finset (Fin n) => ν ((transversalMatrixEF B S).submatrix id (π S)).det) :=
  VinzantDeltaMatroids.corollary3_conj_7_3_any_col_order ν σ hσ hνσ α hα L hiso B π

#print axioms vinzant_rank_le_one_valuated_delta_matroid
#print axioms vinzant_conj_6_14
#print axioms vinzant_conj_6_17
#print axioms vinzant_conj_7_3_odd_hermitian_isotropic
#print axioms vinzant_conj_7_3_any_col_order
