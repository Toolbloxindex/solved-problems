module

public import RefinedBMV

/-!
# Refined Bessis-Moussa-Villani Lower Bound for Three-Letter Bidegrees and Bidegree (4,4)

This module proves the four main theorems matching `Challenge.lean`, backed by the
complete `RefinedBMV` formalization of [the manuscript](https://doi.org/10.5281/zenodo.25361586).
-/

@[expose] public section

open scoped ComplexOrder
open RefinedBMV

/-- Theorem 1(i): Matrix trace inequality `(E)` and complete equality characterization in every
finite complex dimension `d` for all positive integers `n, m` with `min n m ≤ 3` or `(n, m) = (4, 4)`
and all positive semidefinite `A, B`. -/
theorem refined_bmv_matrix_trace_bound (d n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4))
    (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (altTrace n m A B).re ≤ (wordAvg n m A B).re ∧
      (altTrace n m A B).im = 0 ∧
      (wordAvg n m A B).im = 0 ∧
      (2 ≤ m → (wordAvg n m A B = altTrace n m A B ↔ A * B = B * A)) ∧
      (m = 1 → wordAvg n m A B = altTrace n m A B) :=
  refined_bmv_theorem1_part1 hn hm hnm hA hB

open scoped Matrix.Norms.L2Operator in
/-- Theorem 1(ii): Exponential trace inequality `(L)` stated directly with Mathlib's
`NormedSpace.exp` (under `L²` operator norm) and complete equality characterization in every
finite complex dimension `d` for all positive integers `n, m` with `min n m ≤ 3` or `(n, m) = (4, 4)`
and all Hermitian `α, β`. -/
theorem refined_bmv_exp_trace_bound (d n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4))
    (α β : Matrix (Fin d) (Fin d) ℂ) (hα : α.IsHermitian) (hβ : β.IsHermitian) :
    (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace.re ≤
      (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β)).re ∧
    (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace.im = 0 ∧
    (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β)).im = 0 ∧
    (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β) =
      (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace ↔ α * β = β * α) := by
  have hnα : ((n : ℝ) • α).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hα.eq]
  have hmβ : ((m : ℝ) • β).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hβ.eq]
  have hmain := refined_bmv_theorem1_part2 hn hm hnm hα hβ
  rw [← matExp_eq_normedSpace_exp hα, ← matExp_eq_normedSpace_exp hβ,
    ← matExp_eq_normedSpace_exp (hnα.add hmβ)]
  exact hmain

open scoped Matrix.Norms.L2Operator in
/-- Total-degree `<= 8` consequence of Theorem 1: for every positive bidegree `(n, m)` with
`n + m ≤ 8` and every finite complex dimension `d`, both `(E)` and `(L)` hold with their exact
equality characterizations. -/
theorem refined_bmv_degree_le_eight (d n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hsum : n + m ≤ 8) :
    (∀ (A B : Matrix (Fin d) (Fin d) ℂ), A.PosSemidef → B.PosSemidef →
      (altTrace n m A B).re ≤ (wordAvg n m A B).re ∧
      (2 ≤ m → (wordAvg n m A B = altTrace n m A B ↔ A * B = B * A))) ∧
    (∀ (α β : Matrix (Fin d) (Fin d) ℂ), α.IsHermitian → β.IsHermitian →
      (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace.re ≤
        (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β)).re ∧
      (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β) =
        (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace ↔ α * β = β * α)) := by
  have hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4) := bidegree_of_total_le_eight hsum
  refine ⟨fun _ _ hA hB => ?_, fun _ _ hα hβ => ?_⟩
  · have h := refined_bmv_theorem1_part1 hn hm hnm hA hB
    exact ⟨h.1, h.2.2.2.1⟩
  · exact refined_bmv_theorem1_part2_normedSpace_exp hn hm hnm hα hβ

/-- Corollary 1.1: At bidegree `(4, 4)`, the inequality `Tr((A B)^4) ≤ A_{4, 4}(A, B)` and
equality characterization `A * B = B * A` hold in every finite complex dimension `d` for every
positive semidefinite `A` and every arbitrary Hermitian `B` (no positivity assumption on `B`). -/
theorem refined_bmv_bidegree_44_hermitian (d : ℕ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (((A * B) ^ 4).trace).re ≤ (wordAvg 4 4 A B).re ∧
      (wordAvg 4 4 A B = ((A * B) ^ 4).trace ↔ A * B = B * A) :=
  refined_bmv_44_hermitian hA hB

#print axioms refined_bmv_matrix_trace_bound
#print axioms refined_bmv_exp_trace_bound
#print axioms refined_bmv_degree_le_eight
#print axioms refined_bmv_bidegree_44_hermitian
