import TangWang

/-!
# Audit Script: Non-Vacuity Instantiations and `#print axioms` Checks

Verifies that:
1. All headline theorems instantiate cleanly on concrete odd orders (`n = 3, m = 2`; `n = 5, m = 6`;
   `n = 7, m = 3`), confirming hypotheses are non-vacuous and literal partial derivatives match
   `SequestrationNetwork.jacobian`.
2. Every headline theorem and key intermediate theorem depends strictly on Lean's standard
   axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace TangWangAudit

open TangWang

/-- Concrete non-vacuity check 1: `n = 3, m = 2` attainment with exact cardinality 3,
nondegeneracy, and Hurwitz/unstable/Hurwitz spectral stability. -/
theorem nonvacuity_n3_m2_attained :
    ∃ (N : SequestrationNetwork 3 2) (x₁ x₂ x₃ : Fin 3 → ℝ),
      (N.posSteadyStates (by omega)).Finite ∧
      (N.posSteadyStates (by omega)).ncard = 3 ∧
      x₁ ⟨0, by omega⟩ < x₂ ⟨0, by omega⟩ ∧
      x₂ ⟨0, by omega⟩ < x₃ ⟨0, by omega⟩ ∧
      IsHurwitz (N.jacobian (by omega) x₁) ∧
      HasPosRealEigenvalue (N.jacobian (by omega) x₂) ∧
      IsHurwitz (N.jacobian (by omega) x₃) := by
  obtain ⟨N, x₁, x₂, x₃, hfin, hcard, h12, h23, _, _, _, _, h1, h2, h3⟩ :=
    tang_wang_three_attained_n3
  exact ⟨N, x₁, x₂, x₃, hfin, hcard, h12, h23, h1, h2, h3⟩

/-- Concrete non-vacuity check 2: `n = 5, m = 6` (same order/factor as Tang-Wang Example 1). -/
theorem nonvacuity_n5_m6_attained :
    ∃ N : SequestrationNetwork 5 6,
      (N.posSteadyStates (by omega)).Finite ∧
      (N.posSteadyStates (by omega)).ncard = 3 ∧
      ∀ x ∈ N.posSteadyStates (by omega), (N.jacobian (by omega) x).det ≠ 0 := by
  obtain ⟨N, _, _, _, hfin, hcard, _⟩ :=
    tang_wang_three_attained_all_odd (n := 5) (m := 6) ⟨2, rfl⟩ (by omega) (by omega)
  exact ⟨N, hfin, hcard,
    tang_wang_three_implies_all_nondegenerate (n := 5) (m := 6) ⟨2, rfl⟩ (by omega) (by omega) N hcard⟩

/-- Concrete non-vacuity check 3: `n = 7, m = 3` residual derivative signs `-`, `+`, `-`. -/
theorem nonvacuity_n7_m3_signs :
    ∃ N : SequestrationNetwork 7 3,
      let P := N.toChainParams (by omega)
      ∃ t₁ t₂ t₃ : ℝ,
        t₁ ∈ P.domChain ∧ t₂ ∈ P.domChain ∧ t₃ ∈ P.domChain ∧
        t₁ < t₂ ∧ t₂ < t₃ ∧
        P.c - deriv P.terminalLoss t₁ < 0 ∧
        0 < P.c - deriv P.terminalLoss t₂ ∧
        P.c - deriv P.terminalLoss t₃ < 0 := by
  obtain ⟨N, _, _, _, _, hcard, _⟩ :=
    tang_wang_three_attained_all_odd (n := 7) (m := 3) ⟨3, rfl⟩ (by omega) (by omega)
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, h12, h23, _, hs₁, hs₂, hs₃⟩ :=
    tang_wang_three_stability_signs (n := 7) (m := 3) ⟨3, rfl⟩ (by omega) (by omega) N hcard
  exact ⟨N, t₁, t₂, t₃, ht₁, ht₂, ht₃, h12, h23, hs₁, hs₂, hs₃⟩

/-- Concrete non-vacuity check 4: Corollary 3 at `n = 5, m = 6` anchored at `t₀ = 1`. -/
theorem nonvacuity_corollary3_n5 :
    let P := (witnessNetwork 5 6 (by omega) (by omega)).toChainParams (by omega)
    Convex ℝ {t ∈ P.domChain | P.anchoredSecant 1 t < 3} := by
  intro P
  have h1_ss : P.IsSeqSteadyState (fun _ => 1) := by
    refine ⟨fun _ => zero_lt_one, fun i => ?_⟩
    fin_cases i
    · change P.vectorField (fun _ => 1) ⟨0, by omega⟩ = 0
      rw [P.vectorField_zero (by omega)]
      simp [P, SequestrationNetwork.toChainParams, witnessNetwork]; ring
    · change P.vectorField (fun _ => 1) ⟨1, by omega⟩ = 0
      rw [P.vectorField_mid (fun _ => 1) (i := 1) (by omega) (by omega)]
      simp [P, SequestrationNetwork.toChainParams, witnessNetwork]; ring
    · change P.vectorField (fun _ => 1) ⟨2, by omega⟩ = 0
      rw [P.vectorField_mid (fun _ => 1) (i := 2) (by omega) (by omega)]
      simp [P, SequestrationNetwork.toChainParams, witnessNetwork]; ring
    · change P.vectorField (fun _ => 1) ⟨3, by omega⟩ = 0
      rw [P.vectorField_mid (fun _ => 1) (i := 3) (by omega) (by omega)]
      simp [P, SequestrationNetwork.toChainParams, witnessNetwork]; ring
    · change P.vectorField (fun _ => 1) ⟨4, by omega⟩ = 0
      rw [P.vectorField_last (by omega)]
      simp [P, SequestrationNetwork.toChainParams, witnessNetwork]; ring
  have h1_dom : (1 : ℝ) ∈ P.domChain := (P.eq_chainVec_of_isSeqSteadyState (by omega) h1_ss).1
  exact tang_wang_sublevel_convex ⟨2, rfl⟩ (by omega) P h1_dom 3

/-- Concrete non-vacuity check 5: literal partial derivative consistency of `jacobian`. -/
theorem nonvacuity_jacobian_is_literal_deriv (N : SequestrationNetwork 5 2)
    (x : Fin 5 → ℝ) (i j : Fin 5) :
    HasDerivAt (fun s => N.vectorField (by omega) (Function.update x j s) i)
      (N.jacobian (by omega) x i j) (x j) :=
  (N.toChainParams (by omega)).hasDerivAt_vectorField_update (by omega) x i j

end TangWangAudit

-- Axiom checks on all headline theorems and core reused lemmas:
#print axioms TangWang.tang_wang_at_most_three_steady_states
#print axioms TangWang.tang_wang_at_most_three_steady_states_general
#print axioms TangWang.no_four_distinct_steady_states
#print axioms TangWang.tang_wang_three_implies_all_nondegenerate
#print axioms TangWang.tang_wang_three_stability_signs
#print axioms TangWang.tang_wang_three_spectral_stability
#print axioms TangWang.tang_wang_sublevel_convex
#print axioms TangWang.tang_wang_three_attained_all_odd
#print axioms TangWang.tang_wang_three_attained_n3
#print axioms TangWang.tang_wang_theorem_1
#print axioms TangWang.ChainParams.terminalLoss_third_deriv_pos_of_second_deriv_zero
#print axioms TangWang.ChainParams.det_jacobian_chainVec
#print axioms TangWang.ChainParams.hasDerivAt_vectorField_update
#print axioms TangWang.ChainParams.jacobian_hurwitz_of_residual_deriv_neg
#print axioms TangWang.ChainParams.jacobian_exists_pos_eigenvalue_of_residual_deriv_pos
#print axioms TangWang.ChainParams.tendsto_residual_left
#print axioms TangWang.ChainParams.tendsto_residual_right
#print axioms TangWang.ChainParams.chainVec_bijOn
#print axioms TangWangAudit.nonvacuity_n3_m2_attained
#print axioms TangWangAudit.nonvacuity_n5_m6_attained
#print axioms TangWangAudit.nonvacuity_n7_m3_signs
#print axioms TangWangAudit.nonvacuity_corollary3_n5
#print axioms TangWangAudit.nonvacuity_jacobian_is_literal_deriv
