module

public import SendovGap

/-!
# Quantitative Sendov bounds

These five consequences of Theorem 1 of
[the manuscript](https://doi.org/10.5281/zenodo.25094553) use the definitions
exported by `SendovGap.Defs`. The two finite-degree witnesses include their
exact squared critical distances and a bound on the gap quotient itself.
-/

@[expose] public section

open scoped Polynomial
open SendovGap

/-- An upper bound in every sufficiently large degree, its limiting bound, and
a strict counterexample to the constant 0.233 in Miller's Conjecture 13. -/
theorem sendov_asymptotic_miller_disproof :
    (∀ n : ℕ, 495926561231892393 ≤ n →
      sendovGapConst n ≤ (29545 : ℝ) / (127912 * (1 - 255824 / (10000 * (n : ℝ)))) ∧
      (29545 : ℝ) / (127912 * (1 - 255824 / (10000 * (n : ℝ)))) < 231 / 1000 ∧
      (231 / 1000 : ℝ) < 233 / 1000) ∧
    Filter.limsup (fun n => (sendovGapConst n : EReal)) Filter.atTop ≤
      ((29545 / 127912 : ℝ) : EReal) ∧
    ∃ n : ℕ, 2 ≤ n ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X],
      IsStrictSendovPoly n a p ∧ 1 - (233 / 1000 : ℝ) * (a * (1 - a)) < critDist p a := by
  obtain ⟨bound, _, limit, _, _, hlt, _⟩ := theorem_1_part1_asymptotic_bound
  refine ⟨?_, limit, refute_miller_conjecture_13.2.1⟩
  intro n hn
  obtain ⟨_, _, hle, hstrict⟩ := bound n hn
  exact ⟨hle, hstrict, hlt⟩

/-- A degree-30 polynomial with all roots in the open unit disk certifies the bound. -/
theorem sendov_c30_record :
    sendovGapConst 30 ≤ 235458217 / 835523196 ∧
    (235458217 / 835523196 : ℝ) < 141 / 500 ∧
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X], IsStrictSendovPoly 30 a p ∧
      a = 45399 / 50000 ∧ critDist p a ^ 2 = 1191828453 / 1250000000 ∧
      (1 - critDist p a) / (a * (1 - a)) ≤ 235458217 / 835523196 := by
  obtain ⟨hp, hd, hle, hlt, _⟩ := theorem_1_part2a_c30
  refine ⟨hle, hlt, 45399 / 50000, ⟨by norm_num, by norm_num⟩, p30_poly, hp, rfl, hd, ?_⟩
  calc
    _ ≤ (1 - 9764541783 / 10000000000 : ℝ) / ((45399 / 50000) * (1 - 45399 / 50000)) :=
      div_le_div_of_nonneg_right (sub_le_sub_left p30_critDist_sq.2 1) (by norm_num)
    _ = 235458217 / 835523196 := by norm_num

/-- A degree-9 polynomial with all roots in the open unit disk certifies the bound. -/
theorem sendov_c9_record :
    sendovGapConst 9 ≤ 739995707 / 2224539591 ∧
    (739995707 / 2224539591 : ℝ) < 1 / 3 ∧
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X], IsStrictSendovPoly 9 a p ∧
      a = 66597 / 100000 ∧ critDist p a ^ 2 = 8574767951 / 10000000000 ∧
      (1 - critDist p a) / (a * (1 - a)) ≤ 739995707 / 2224539591 := by
  obtain ⟨hp, hd, hle, hlt⟩ := theorem_1_part2b_c9
  refine ⟨hle, hlt, 66597 / 100000, ⟨by norm_num, by norm_num⟩, p9_poly, hp, rfl, hd, ?_⟩
  calc
    _ ≤ (1 - 9260004293 / 10000000000 : ℝ) / ((66597 / 100000) * (1 - 66597 / 100000)) :=
      div_le_div_of_nonneg_right (sub_le_sub_left p9_critDist_sq.2 1) (by norm_num)
    _ = 739995707 / 2224539591 := by norm_num

/-- Uniform and limiting bounds for polynomials with at most three distinct critical points. -/
theorem sendov_three_crit_pts :
    (∀ n : ℕ, 2397560 ≤ n → sendovGapConst3Crit n < 2667 / 10000) ∧
    Filter.limsup (fun n => (sendovGapConst3Crit n : EReal)) Filter.atTop ≤
      ((31971 / 119878 : ℝ) : EReal) := by
  obtain ⟨bound, _, limit, _⟩ := theorem_1_part3_three_critical_points
  refine ⟨?_, limit⟩
  intro n hn
  obtain ⟨_, _, _, hle, hstrict⟩ := bound n hn
  exact hle.trans_lt hstrict

/-- The lower and upper bounds for the single-arc class differ by less than 0.000875. -/
theorem sendov_dual_barrier :
    (23 / 100 : ℝ) < 5977559 / 25977559 ∧
    (5977559 / 25977559 : ℝ) ≤ c_bal ∧
    c_bal ≤ 29545 / 127912 ∧
    (29545 / 127912 : ℝ) - 5977559 / 25977559 < 875 / 1000000 := by
  obtain ⟨_, hlo, hstrict, hhi, hgap⟩ := theorem_1_part4_dual_barrier
  exact ⟨hstrict, hlo, hhi, hgap⟩

#print axioms sendov_asymptotic_miller_disproof
#print axioms sendov_c30_record
#print axioms sendov_c9_record
#print axioms sendov_three_crit_pts
#print axioms sendov_dual_barrier
