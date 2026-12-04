module

public import JacobiNegativeFlank
public import JacobiSourceSeries

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

open scoped PowerSeries

namespace JacobiNegativeGap

open Polynomial JacobiProjective JacobiDiagonalControls

private theorem source_splits_between_negOne_and_zero {u : ℝ} (hl : -1 < u) (hr : u < 0)
    (m : ℕ) : (sourceNumerator u m).Splits := by
  have h : ∀ n : ℕ, (projective u n).Splits ∧ ∀ r ∈ (projective u n).roots, r < 0 := by
    intro n
    induction n with
    | zero =>
      have hp : projective u 0 = C (2 : ℝ)*(X-C (-(1+u)/2)) := by
        have ht : (2 : ℝ)*(-(1+u)/2) = -(1+u) := by ring
        simp only [projective_zero, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one,
          mul_sub, ← map_mul, ht, map_neg, sub_neg_eq_add]
        abel
      rw [hp, roots_C_mul _ (by norm_num : (2 : ℝ) ≠ 0), roots_X_sub_C]
      refine ⟨(Splits.C _).mul (Splits.X_sub_C _), ?_⟩
      intro r hmem
      rw [Multiset.mem_singleton.mp hmem]
      linarith
    | succ m ih =>
      have hm : (0 : ℝ) ≤ m := by positivity
      obtain ⟨hS,hN⟩ := step_splits_negative (a := 1+u) (b := (m : ℝ)+3)
        (by linarith) (by linarith) ih.1 ih.2
      exact step_splits_negative (a := 1) (by norm_num) (by linarith) hS hN
  exact Splits.X.mul (inverse_splits (h m).1 (projective_degree_le u m))

private theorem step_mul_X (a b : ℝ) (p : ℝ[X]) :
    step a b (X*p) = X*step (a+1) (b+1) p := by
  simp [step, derivative_mul]
  ring

private theorem projective_negOne_lift (m : ℕ) :
    ∃ p : ℝ[X], projective (-1) m = X*p ∧ p.Splits ∧ 0 < p.eval 0 ∧
      ∀ r ∈ p.roots, r < 0 := by
  induction m with
  | zero =>
    refine ⟨C 2, ?_, Splits.C _, by norm_num, by simp⟩
    simp only [projective_zero, add_neg_cancel, ← C_mul_X_pow_eq_monomial, pow_one, map_zero, zero_add]
    exact mul_comm _ _
  | succ m ih =>
    obtain ⟨p,hp,hS,h0,hN⟩ := ih
    let b : ℝ := (m : ℝ)+3
    let q := step 1 (b+1) p
    have hm : (0 : ℝ) ≤ m := by positivity
    have h₁ : 1 < b+1 := by dsimp [b]; linarith
    have h₂ : 2 < b+1 := by dsimp [b]; linarith
    have hq := step_splits_negative (a := 1) (by norm_num) h₁ hS hN
    have hq₀ : 0 < q.eval 0 := by simp [q, step_at_zero, h0]
    obtain ⟨hSr,hNr⟩ := step_splits_negative (a := 2) (by norm_num) h₂ hq.1 hq.2
    refine ⟨step 2 (b+1) q, ?_, hSr, ?_, hNr⟩
    · rw [projective_succ, hp, step_mul_X, step_mul_X]
      norm_num [q,b]
    · rw [step_at_zero]
      positivity

/-- At parameter −1, the origin has multiplicity exactly two in each source numerator. -/
theorem sourceNumerator_at_negOne (m : ℕ) :
    ∃ p : ℝ[X], (sourceNumerator (-1) m) = X^2*p ∧ p.Splits ∧ 0 < p.eval 0 := by
  obtain ⟨p,hp,hs,h0,_⟩ := projective_negOne_lift m
  have hdeg : p.natDegree ≤ 2*m := by
    have hbound := projective_degree_le (-1) m
    rw [hp, natDegree_X_mul (show p ≠ 0 by rintro rfl; simp at h0)] at hbound
    omega
  have hX : inverse 1 (X : ℝ[X]) = X := by
    simpa using (inverse_linear (0 : ℝ))
  have hinv : (inverse (2*m) p).eval 0 = p.eval 0 := by
    rw [inverse_eval hdeg (by norm_num : (0 : ℝ) ≠ 1)]
    simp
  refine ⟨inverse (2*m) p, ?_, inverse_splits hs hdeg, hinv.symm ▸ h0⟩
  rw [sourceNumerator, hp, show 2*m+1 = 1+2*m by omega, inverse_mul (by simp) hdeg, hX]
  ring

/-- The sharp lower parameter cutoff for the original Lin–Zeng formal series. -/
theorem sharp_negative_source_series :
    ∃ l ∈ Set.Ioo (-(121/100) : ℝ) (-(6/5)), disc l = 0 ∧
      ∀ u : ℝ, u < 0 →
        ((∀ m : ℕ, ∃ A : ℝ[X], A.Splits ∧
            (A : ℝ⟦X⟧) = (1-PowerSeries.X)^(3*(m+1)+1)*diagonalSeries u m) ↔ l ≤ u) := by
  obtain ⟨l,hl,r,hr,hdl,_,hcut⟩ := JacobiRankTwo.disc_interval
  refine ⟨l,hl,hdl,fun u hu => ?_⟩
  have hright : u ≤ r := by have := hr.1; linarith
  have hdiscr : 0 ≤ disc u ↔ l ≤ u := (hcut u).trans (and_iff_left hright)
  constructor
  · intro h
    obtain ⟨A,hS,hA⟩ := h 1
    have eq : A = sourceNumerator u 1 :=
      Polynomial.coe_injective ℝ (hA.trans (sourceNumerator_series u 1).symm)
    rw [eq, sourceNumerator_two, JacobiRankTwoSource.splits_iff_factors,
      JacobiRankTwo.factors_iff_disc] at hS
    exact hdiscr.mp hS
  · intro hleft m
    refine ⟨sourceNumerator u m, ?_, sourceNumerator_series u m⟩
    rcases lt_trichotomy u (-1) with hflank | rfl | hbetween
    · exact (literal_negative_flank_iff_rank_two hflank).mpr (hdiscr.mpr hleft) m
    · obtain ⟨p,hp,hS,_⟩ := sourceNumerator_at_negOne m
      rw [hp]
      exact (Splits.X.pow 2).mul hS
    · exact source_splits_between_negOne_and_zero hbetween hu m

end JacobiNegativeGap
