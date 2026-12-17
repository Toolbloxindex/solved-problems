module

public import RefinedBMV.Basic
public import RefinedBMV.Case33
public import RefinedBMV.Case44
public import RefinedBMV.KernelRule
public import RefinedBMV.SplitM3
public import RefinedBMV.UpperAnchorZ
public import RefinedBMV.LowerAnchorX
public import RefinedBMV.ALT
public import RefinedBMV.Equality

@[expose] public section

/-!
# Main Theorems (Theorem 1 and Corollary 1.1)

This file exposes clean, publication-ready statements of Theorem 1 and Corollary 1.1 from
*"The Refined Bessis-Moussa-Villani Lower Bound for All Three-Letter Bidegrees and
Bidegree (4,4) in Every Dimension"* (IQOQI Open Quantum Problem #40) in every finite
complex dimension `d` (`Matrix (Fin d) (Fin d) ℂ`).
-/

namespace RefinedBMV

noncomputable section

open scoped ComplexOrder

/-- Elementary arithmetic lemma: every positive bidegree `(n, m)` of total degree `n + m <= 8`
satisfies `min n m <= 3` or `(n, m) = (4, 4)`. -/
lemma bidegree_of_total_le_eight {n m : ℕ} (hsum : n + m ≤ 8) :
    min n m ≤ 3 ∨ (n = 4 ∧ m = 4) := by
  omega

/-- For `A >= 0`, `altTrace 3 3 A B = Tr((A B)^3)`. -/
lemma altTrace_33_eq {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    altTrace 3 3 A B = ((A * B) ^ 3).trace := by
  unfold altTrace
  have h1 : ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 1 := by norm_num
  rw [h1, matRpow_one hA]

/-- **Proposition 3.1 (Bidegree `(3, 3)` in every finite dimension)**:
For every `d` and all `A, B >= 0`, `Tr((A B)^3) <= A_{3, 3}(A, B)`, with equality iff `A B = B A`. -/
theorem refined_bmv_33 {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (((A * B) ^ 3).trace).re ≤ (wordAvg 3 3 A B).re ∧
      (wordAvg 3 3 A B = ((A * B) ^ 3).trace ↔ A * B = B * A) := by
  refine ⟨bmv_33 hA hB, ?_⟩
  rw [← altTrace_33_eq hA]
  exact bmv_m3_eq_iff (by omega) hA hB

/-- **Corollary 1.1 (Arbitrary Hermitian `B` at bidegree `(4, 4)` in every finite dimension)**:
For every finite complex dimension `d`, every positive semidefinite `A >= 0`, and every
Hermitian `B = Bᴴ`, `Tr((A B)^4) <= A_{4, 4}(A, B)`, with equality iff `A B = B A`. -/
theorem refined_bmv_44_hermitian {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (((A * B) ^ 4).trace).re ≤ (wordAvg 4 4 A B).re ∧
      (wordAvg 4 4 A B = ((A * B) ^ 4).trace ↔ A * B = B * A) := by
  refine ⟨bmv_44_hermitian hA hB, ?_⟩
  constructor
  · intro heq
    exact (bmv_44_hermitian_eq_iff hA hB).mp (congr_arg Complex.re heq).symm
  · intro hcomm
    rw [wordAvg_of_commute 4 4 hcomm, ← altTrace_44_eq hA, altTrace_of_commute (by omega) (by omega) hA hcomm]

/-- **Theorem 1(i) (Matrix trace inequality `(E)` and equality characterization)**:
For every finite complex dimension `d`, all integers `n, m >= 1` with `min n m <= 3` or
`(n, m) = (4, 4)`, and all positive semidefinite `A, B >= 0`:
1. `Tr((A^{n/m} B)^m) <= A_{n, m}(A, B)` (both traces are real);
2. for `m >= 2`, equality holds iff `A * B = B * A`;
3. for `m = 1`, equality holds identically. -/
theorem refined_bmv_theorem1_part1 {d : ℕ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4))
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (altTrace n m A B).re ≤ (wordAvg n m A B).re ∧
      (altTrace n m A B).im = 0 ∧
      (wordAvg n m A B).im = 0 ∧
      (2 ≤ m → (wordAvg n m A B = altTrace n m A B ↔ A * B = B * A)) ∧
      (m = 1 → wordAvg n m A B = altTrace n m A B) := by
  refine ⟨bmv_E_main hn hm hnm hA hB,
    altTrace_im n m hA.isHermitian hB.isHermitian,
    wordAvg_im n m hA.isHermitian hB.isHermitian,
    fun hm2 => bmv_E_eq_iff hn hm2 hnm hA hB,
    fun hm1 => ?_⟩
  subst hm1
  exact bmv_m1_altTrace hn hA B

/-- **Theorem 1(ii) (Exponential trace inequality `(L)` and equality characterization)**:
For every finite complex dimension `d`, all integers `n, m >= 1` with `min n m <= 3` or
`(n, m) = (4, 4)`, and all Hermitian `α, β`:
`Tr(e^{nα + mβ}) <= A_{n, m}(e^α, e^β)` (both traces are real), with equality iff `α * β = β * α`. -/
theorem refined_bmv_theorem1_part2 {d : ℕ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4))
    {α β : Matrix (Fin d) (Fin d) ℂ} (hα : α.IsHermitian) (hβ : β.IsHermitian) :
    (matExp ((n : ℝ) • α + (m : ℝ) • β)).trace.re ≤
      (wordAvg n m (matExp α) (matExp β)).re ∧
    (matExp ((n : ℝ) • α + (m : ℝ) • β)).trace.im = 0 ∧
    (wordAvg n m (matExp α) (matExp β)).im = 0 ∧
    (wordAvg n m (matExp α) (matExp β) = (matExp ((n : ℝ) • α + (m : ℝ) • β)).trace ↔
      α * β = β * α) := by
  have hnα : ((n : ℝ) • α).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hα.eq]
  have hmβ : ((m : ℝ) • β).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hβ.eq]
  exact ⟨bmv_L_main hn hm hnm hα hβ,
    matExp_trace_im (hnα.add hmβ),
    wordAvg_im n m (matExp_isHermitian hα) (matExp_isHermitian hβ),
    bmv_L_eq_iff hn hm hnm hα hβ⟩

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 1(ii) directly stated with Mathlib's `NormedSpace.exp`** (under `L²` operator norm). -/
theorem refined_bmv_theorem1_part2_normedSpace_exp {d : ℕ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4))
    {α β : Matrix (Fin d) (Fin d) ℂ} (hα : α.IsHermitian) (hβ : β.IsHermitian) :
    (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace.re ≤
      (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β)).re ∧
    (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β) =
      (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace ↔ α * β = β * α) := by
  have hnα : ((n : ℝ) • α).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hα.eq]
  have hmβ : ((m : ℝ) • β).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, star_trivial, hβ.eq]
  have hmain := refined_bmv_theorem1_part2 hn hm hnm hα hβ
  rw [← matExp_eq_normedSpace_exp hα, ← matExp_eq_normedSpace_exp hβ,
    ← matExp_eq_normedSpace_exp (hnα.add hmβ)]
  exact ⟨hmain.1, hmain.2.2.2⟩

/-- **Total degree `<= 8` consequence of Theorem 1**:
For every positive bidegree `(n, m)` with `n + m <= 8` and every finite complex dimension `d`,
both `(E)` and `(L)` hold together with their exact equality characterizations. -/
theorem refined_bmv_total_degree_le_eight {d : ℕ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hsum : n + m ≤ 8) :
    (∀ {A B : Matrix (Fin d) (Fin d) ℂ}, A.PosSemidef → B.PosSemidef →
      (altTrace n m A B).re ≤ (wordAvg n m A B).re ∧
      (2 ≤ m → (wordAvg n m A B = altTrace n m A B ↔ A * B = B * A))) ∧
    (∀ {α β : Matrix (Fin d) (Fin d) ℂ}, α.IsHermitian → β.IsHermitian →
      (matExp ((n : ℝ) • α + (m : ℝ) • β)).trace.re ≤
        (wordAvg n m (matExp α) (matExp β)).re ∧
      (wordAvg n m (matExp α) (matExp β) = (matExp ((n : ℝ) • α + (m : ℝ) • β)).trace ↔
        α * β = β * α)) := by
  have hnm := bidegree_of_total_le_eight hsum
  refine ⟨fun hA hB => ?_, fun hα hβ => ?_⟩
  · have h := refined_bmv_theorem1_part1 hn hm hnm hA hB
    exact ⟨h.1, h.2.2.2.1⟩
  · have h := refined_bmv_theorem1_part2 hn hm hnm hα hβ
    exact ⟨h.1, h.2.2.2⟩

end
end RefinedBMV
