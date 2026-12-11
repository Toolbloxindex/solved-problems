import SendovGap

/-!
# Independent Axiom and Signature Audit: `SendovGap`

Checks exact theorem signatures and Lean 4 kernel axiom dependencies across every headline
theorem, all 10 manuscript lemmas, pure-kernel computational certificates, and non-vacuity
theorems across all 7 submodules of `SendovGap`.
Every checked declaration must depend strictly on `[propext, Classical.choice, Quot.sound]`
(or a subset thereof), with zero compiler-trust or non-standard axioms.
-/

open scoped Polynomial
open MeasureTheory Set Filter

namespace SendovGap.Audit

-- ============================================================================
-- 1. Headline Theorems (Theorem 1 Parts 1, 2, 3, 4, Combined & Master Chain)
-- ============================================================================

#print axioms SendovGap.theorem_1_sendov_critical_gap
#print axioms SendovGap.master_rational_chain
#print axioms SendovGap.theorem_1_part1_asymptotic_bound
#print axioms SendovGap.refute_miller_conjecture_13
#print axioms SendovGap.theorem_1_part2_finite_records
#print axioms SendovGap.theorem_1_part2a_c30
#print axioms SendovGap.theorem_1_part2b_c9
#print axioms SendovGap.theorem_1_part3_three_critical_points
#print axioms SendovGap.theorem_1_part4_dual_barrier
#print axioms SendovGap.c_bal_le_part1_limit

-- ============================================================================
-- 2. All 10 Manuscript Lemmas (Sections 2, 3, 4)
-- ============================================================================

#print axioms SendovGap.RoucheFamily.lemma_2_1_Q_geom
#print axioms SendovGap.RoucheFamily.lemma_2_2_ibp
#print axioms SendovGap.RoucheFamily.lemma_2_3_exp_factor
#print axioms SendovGap.RoucheFamily.lemma_2_4_nearest_crit
#print axioms SendovGap.RoucheFamily.lemma_2_5_master_rouche
#print axioms SendovGap.RoucheFamily.lemma_2_5_master_rouche_3crit
#print axioms SendovGap.RoucheFamily.lemma_2_6_primal_interval
#print axioms SendovGap.lemma_2_7_exp_bounds
#print axioms SendovGap.lemma_3_1_schur_cohn_step
#print axioms SendovGap.lemma_4_1_weak_duality
#print axioms SendovGap.lemma_4_2_two_region_dual

-- ============================================================================
-- 3. Pure-Kernel Certificates and Core Analytic/Algebraic Machinery
-- ============================================================================

#print axioms SendovGap.part1_intervals_ok
#print axioms SendovGap.part1_N3_ok
#print axioms SendovGap.part1_N4_ok
#print axioms SendovGap.part3_intervals_ok
#print axioms SendovGap.dual_intervals_ok
#print axioms SendovGap.part1_bdy_intervals_ok
#print axioms SendovGap.p30_strictSendov
#print axioms SendovGap.p30_critDist_sq
#print axioms SendovGap.p9_strictSendov
#print axioms SendovGap.p9_critDist_sq
#print axioms SendovGap.all_roots_in_unitDisc_of_schurCohn
#print axioms SendovGap.dual_potential_le_zero
#print axioms SendovGap.expRatLo_le
#print axioms SendovGap.le_expNatHi

-- ============================================================================
-- 4. Foundational Definitions, Non-Vacuity, and Rouche Theorem
-- ============================================================================

#print axioms SendovGap.rouche_unitDisc_of_degree_le
#print axioms SendovGap.isSendovPoly_iff_prod
#print axioms SendovGap.sendovGapConst_eq_sSup_valid
#print axioms SendovGap.sendovGapConst_bddBelow
#print axioms SendovGap.sendovGapConst3Crit_bddBelow
#print axioms SendovGap.sendov_quotient_lower_bound
#print axioms SendovGap.critDist_le_one_at_zero
#print axioms SendovGap.critDist_le_one_at_one
#print axioms SendovGap.Phi_mu_eq_bochner_of_cos_lt_half
#print axioms SendovGap.Phi_mu_pi_div_three_eq_top_of_mass_half

-- ============================================================================
-- 5. Explicit Verbatim Headline Signature Checks
-- ============================================================================

/-- Exact signature check: Theorem 1, Part (1) (all n >= 495926561231892393 & limsup). -/
example :
    (∀ n : ℕ, 495926561231892393 ≤ n →
      IsStrictSendovPoly n (part1Family.a n) (part1Family.p n) ∧
        critDist (part1Family.p n) (part1Family.a n) = 1 - (5909 / 1000 : ℝ) / (n : ℝ) ∧
        sendovGapConst n ≤ (29545 : ℝ) / (127912 * (1 - (255824 : ℝ) / (10000 * (n : ℝ)))) ∧
        (29545 : ℝ) / (127912 * (1 - (255824 : ℝ) / (10000 * (n : ℝ)))) < 231 / 1000) ∧
    (⨅ (n : {n : ℕ // 2 ≤ n}), (sendovGapConst n.1 : EReal)) ≤
        Filter.limsup (fun n => (sendovGapConst n : EReal)) Filter.atTop ∧
    Filter.limsup (fun n => (sendovGapConst n : EReal)) Filter.atTop ≤
        ((29545 / 127912 : ℝ) : EReal) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, sendovGapConst n < 29545 / 127912 + ε) ∧
    ((29545 / 127912 : ℝ) < 231 / 1000 ∧ (231 / 1000 : ℝ) < 233 / 1000 ∧
      (233 / 1000 : ℝ) < 7600 / 26477) :=
  theorem_1_part1_asymptotic_bound

/-- Exact signature check: Unconditional refutation of Miller's Conjecture 13. -/
example :
    (∀ c : ℝ, (29545 / 127912 : ℝ) < c →
      ∃ n : ℕ, 2 ≤ n ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X],
        IsStrictSendovPoly n a p ∧ 1 - c * (a * (1 - a)) < critDist p a) ∧
    (∃ n : ℕ, 2 ≤ n ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X],
      IsStrictSendovPoly n a p ∧ 1 - (233 / 1000 : ℝ) * (a * (1 - a)) < critDist p a) ∧
    (∃ n : ℕ, 2 ≤ n ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ p : ℂ[X],
      IsStrictSendovPoly n a p ∧ 1 - (231 / 1000 : ℝ) * (a * (1 - a)) < critDist p a) :=
  refute_miller_conjecture_13

/-- Exact signature check: Theorem 1, Part (2) (finite-degree Schur-Cohn records). -/
example :
    (IsStrictSendovPoly 30 (45399 / 50000) p30_poly ∧
      critDist p30_poly (45399 / 50000) ^ 2 = 1191828453 / 1250000000 ∧
      sendovGapConst 30 ≤ 235458217 / 835523196 ∧
      (235458217 / 835523196 : ℝ) < 141 / 500 ∧
      (141 / 500 : ℝ) < 7600 / 26477) ∧
    (IsStrictSendovPoly 9 (66597 / 100000) p9_poly ∧
      critDist p9_poly (66597 / 100000) ^ 2 = 8574767951 / 10000000000 ∧
      sendovGapConst 9 ≤ 739995707 / 2224539591 ∧
      (739995707 / 2224539591 : ℝ) < 1 / 3) :=
  ⟨theorem_1_part2a_c30, theorem_1_part2b_c9⟩

example :
    (sendovGapConst 30 ≤ 235458217 / 835523196 ∧
      (235458217 / 835523196 : ℝ) < 141 / 500 ∧
      (141 / 500 : ℝ) < 7600 / 26477) ∧
    (sendovGapConst 9 ≤ 739995707 / 2224539591 ∧
      (739995707 / 2224539591 : ℝ) < 1 / 3) :=
  theorem_1_part2_finite_records

/-- Exact signature check: Theorem 1, Part (3) (3-critical-point all-large-n bound). -/
example :
    (∀ n : ℕ, 2397560 ≤ n →
      IsStrictSendovPoly n (part3Family.a n) (part3Family.p n) ∧
        HasAtMostThreeCritPts (part3Family.p n) ∧
        critDist (part3Family.p n) (part3Family.a n) = 1 - (31971 / 100000 : ℝ) / (n : ℝ) ∧
        sendovGapConst3Crit n ≤ (31971 : ℝ) / (119878 * (1 - (119878 : ℝ) / (100000 * (n : ℝ)))) ∧
        (31971 : ℝ) / (119878 * (1 - (119878 : ℝ) / (100000 * (n : ℝ)))) < 2667 / 10000) ∧
    (⨅ (n : {n : ℕ // 2 ≤ n}), (sendovGapConst3Crit n.1 : EReal)) ≤
        Filter.limsup (fun n => (sendovGapConst3Crit n : EReal)) Filter.atTop ∧
    Filter.limsup (fun n => (sendovGapConst3Crit n : EReal)) Filter.atTop ≤
        ((31971 / 119878 : ℝ) : EReal) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, sendovGapConst3Crit n < 31971 / 119878 + ε) ∧
    ((4 / 15 : ℝ) < 31971 / 119878 ∧ (31971 / 119878 : ℝ) < 2667 / 10000 ∧
      (31971 / 119878 : ℝ) - 4 / 15 < 3 / 100000) :=
  theorem_1_part3_three_critical_points

/-- Exact signature check: Theorem 1, Part (4) (dual barrier & primal-dual bracket). -/
example :
    (∀ (μ : Measure ℝ), IsFiniteMeasure μ → (5977559 / 25977559 : ℝ) ≤ c_mu μ) ∧
    (5977559 / 25977559 : ℝ) ≤ c_bal ∧
    (23 / 100 : ℝ) < 5977559 / 25977559 ∧
    c_bal ≤ 29545 / 127912 ∧
    (29545 / 127912 : ℝ) - 5977559 / 25977559 < 875 / 1000000 :=
  theorem_1_part4_dual_barrier

/-- Exact signature check: Supremum characterization of `c_n` matching Section 1 verbatim. -/
example {n : ℕ} (hn : 2 ≤ n) :
    sendovGapConst n =
      sSup {c : ℝ | ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℂ[X], IsSendovPoly n a p →
        critDist p a ≤ 1 - c * a * (1 - a)} :=
  sendovGapConst_eq_sSup_valid hn

end SendovGap.Audit
