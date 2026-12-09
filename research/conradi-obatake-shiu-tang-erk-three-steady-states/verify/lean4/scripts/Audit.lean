import ConradiErk

/-!
# Audit: Non-Vacuity Tests and `#print axioms` Verification

This audit script independently verifies:
1. Concrete non-vacuity instantiations of all headline theorems across every proof regime:
   - `m = 0` monostationarity instance with an explicit positive solution `(1, 1, 1/2)`;
   - `m = 1` exceptional-ratio fiber (`Q(E/F) = 0`) with an explicit positive solution `(1, 1, 1/3)`;
   - Theorem 1 minimally bistable ERK subnetwork attainment (`ncard = 3`) paired with its
     at-most-2 exponentially stable bound (`ncard ≤ 2`);
   - Theorem 2 full 18-positive-rate ERK network (`ncard ≤ 5`);
   - Theorem 2 `k_on = 0` 17-positive-rate ERK attainment (`ncard = 3`) paired with its
     unconditional at-most-2 exponentially stable bound (`ncard ≤ 2`);
   - Nonpositive conserved-total boundary case (`S = 0`);
   - Literal 12x12 Fréchet derivative check (`hasFDerivAt_erkVectorField`).
2. `#print axioms` on every exported theorem and key reusable primitive confirming strict
   dependence only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace ConradiErkAudit

open ConradiErk Polynomial

/-- Non-vacuity check 1: `m = 0` monostationarity (`2*0 + 1 = 1`) with an explicit positive
solution `(1, 1, 1/2)`. -/
theorem nonvacuity_m_zero :
    let D : Polynomial ℝ := 1
    let A : Polynomial ℝ := 1
    let B : Polynomial ℝ := 1
    let C_p : Polynomial ℝ := 1 + X
    let T := RatioSystem D A B C_p 3 1 1
    T.Finite ∧ T.ncard ≤ 1 ∧ ((1, 1, (1 : ℝ) / 2) ∈ T) := by
  intro D A B C_p T
  have hEq : C_p = C (1 : ℝ) + C (1 : ℝ) * X := by simp [C_p]
  have hlin := poly_linear_props (c0 := (1 : ℝ)) (c1 := 1) zero_lt_one zero_lt_one
  have hC_deg : C_p.natDegree = 1 := by rw [hEq]; exact hlin.1
  have hC_lead : 0 < C_p.leadingCoeff := by rw [hEq, hlin.2.1]; norm_num
  have hub := erk_ratio_system_upper_bound 0 D A B C_p 3 1 1
    (by norm_num) zero_lt_one zero_lt_one
    (fun r _ => by simp [D])
    (fun r _ => by simp [A])
    (fun r _ => by simp [B])
    (fun r hr => by simp [C_p]; linarith)
    (by simp [A])
    (by simp [B])
    hC_deg
    (by simp [B])
    hC_lead
  refine ⟨hub.1, hub.2, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    simp [D, A, B, C_p] <;> norm_num

/-- Non-vacuity check 2: `m = 1` exceptional-ratio fiber (`Q(E/F) = 0`) with an explicit
solution `(1, 1, 1/3)` on the fiber `r = E / F = 1`, verifying both `ncard ≤ 3` and
`T_pos.ncard ≤ 2`. -/
theorem nonvacuity_exceptional_fiber :
    let D : Polynomial ℝ := 1
    let A : Polynomial ℝ := C 1 + C 1 * X
    let B : Polynomial ℝ := C 1 + C 1 * X
    let C_p : Polynomial ℝ := C 1 + C 1 * X + C 1 * X ^ 2
    let T := RatioSystem D A B C_p (13 / 3) 1 1
    let T_pos := {p ∈ T | 0 < (ratioJacM3 D A B C_p p.1 p.2.1 p.2.2).det}
    (elimQ A B).eval (1 / 1) = 0 ∧
    ((1, 1, (1 : ℝ) / 3) ∈ T) ∧
    (T.Finite ∧ T.ncard ≤ 3) ∧
    (T_pos.Finite ∧ T_pos.ncard ≤ 2) := by
  intro D A B C_p T T_pos
  have hlin := poly_linear_props (c0 := (1 : ℝ)) (c1 := 1) zero_lt_one zero_lt_one
  have hquad := poly_quad_props (c0 := (1 : ℝ)) (c1 := 1) (c2 := 1)
    zero_lt_one zero_lt_one zero_lt_one
  have hub := erk_ratio_system_upper_bound 1 D A B C_p (13 / 3) 1 1
    (by norm_num) zero_lt_one zero_lt_one
    (fun r _ => by simp [D]) hlin.2.2 hlin.2.2 hquad.2.2
    hlin.1.le hlin.1 hquad.1 (by rw [hlin.2.1]; norm_num) (by rw [hquad.2.1]; norm_num)
  have hstab := ratioSystem_m1_at_most_two_pos_detM3 D A B C_p (13 / 3) 1 1
    (by norm_num) zero_lt_one zero_lt_one
    (fun r _ => by simp [D]) hlin.2.2 hlin.2.2 hquad.2.2
    hlin.1.le hlin.1 hquad.1 (by rw [hlin.2.1]; norm_num) (by rw [hquad.2.1]; norm_num)
  refine ⟨?_, ?_, hub, hstab⟩
  · simp [elimQ, A, B]
  · refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
      simp [D, A, B, C_p] <;> norm_num

/-- Non-vacuity check 3: Theorem 1 minimally bistable ERK witness attains 3 positive steady
states and admits at most 2 exponentially stable ones. -/
theorem nonvacuity_minimal_erk_attainment_and_stability :
    let X := erkPosSteadyStates minimalWitnessRates 46 13 13
    let X_stab := erkExpStableSteadyStates minimalWitnessRates 46 13 13
    (X.Finite ∧ X.ncard = 3) ∧ (X_stab.Finite ∧ X_stab.ncard ≤ 2) :=
  ⟨⟨conradi_erk_conj_6_2_attained.2.1, conradi_erk_conj_6_2_attained.2.2⟩,
    minimal_erk_at_most_two_stable minimalWitnessRates_isMinimal 46 13 13⟩

/-- Concrete all-unit 18-rate full ERK parameter vector. -/
def unitFullRates : ErkRates where
  k1 := 1; k2 := 1; k3 := 1; kc := 1; kon := 1; koff := 1
  l1 := 1; l2 := 1; l3 := 1; lc := 1; lon := 1; loff := 1
  m1 := 1; m2 := 1; m3 := 1; n1 := 1; n2 := 1; n3 := 1

lemma unitFullRates_isFull : unitFullRates.IsFull where
  hk1 := zero_lt_one; hk2 := zero_lt_one; hk3 := zero_lt_one; hkc := zero_lt_one
  hkon := zero_lt_one; hkoff := zero_lt_one; hl1 := zero_lt_one; hl2 := zero_lt_one
  hl3 := zero_lt_one; hlc := zero_lt_one; hlon := zero_lt_one; hloff := zero_lt_one
  hm1 := zero_lt_one; hm2 := zero_lt_one; hm3 := zero_lt_one
  hn1 := zero_lt_one; hn2 := zero_lt_one; hn3 := zero_lt_one

/-- Non-vacuity check 4: full 18-positive-rate ERK network satisfies `X.Finite ∧ X.ncard ≤ 5`. -/
theorem nonvacuity_full_erk_five :
    let X := erkPosSteadyStates unitFullRates 10 3 2
    X.Finite ∧ X.ncard ≤ 5 :=
  full_erk_at_most_five unitFullRates_isFull 10 3 2

/-- Non-vacuity check 5: Theorem 2 `k_on = 0` 17-positive-rate ERK witness attains 3 positive
steady states and admits at most 2 exponentially stable ones. -/
theorem nonvacuity_full_no_kon_attainment_and_stability :
    let X := erkPosSteadyStates fullNoKonWitnessRates 46 13 13
    let X_stab := erkExpStableSteadyStates fullNoKonWitnessRates 46 13 13
    (X.Finite ∧ X.ncard = 3) ∧ (X_stab.Finite ∧ X_stab.ncard ≤ 2) :=
  ⟨⟨full_erk_no_kon_attained.2.1, full_erk_no_kon_attained.2.2⟩,
    full_erk_no_kon_at_most_two_stable fullNoKonWitnessRates_isFullNoKon 46 13 13⟩

/-- Non-vacuity check 6: nonpositive conserved total boundary case (`S = 0`). -/
theorem nonvacuity_boundary_nonpos_total :
    (erkPosSteadyStates minimalWitnessRates 0 1 1).Finite ∧
    (erkPosSteadyStates minimalWitnessRates 0 1 1).ncard ≤ 3 ∧
    (erkPosSteadyStates unitFullRates 0 1 1).Finite ∧
    (erkPosSteadyStates unitFullRates 0 1 1).ncard ≤ 5 :=
  ⟨(conradi_erk_conj_6_2_upper_bound minimalWitnessRates_isMinimal 0 1 1).1,
   (conradi_erk_conj_6_2_upper_bound minimalWitnessRates_isMinimal 0 1 1).2,
   (full_erk_at_most_five unitFullRates_isFull 0 1 1).1,
   (full_erk_at_most_five unitFullRates_isFull 0 1 1).2⟩

/-- Non-vacuity check 7: literal 12x12 Fréchet derivative check at the unit state. -/
theorem nonvacuity_frechet_jacobian :
    HasFDerivAt (erkVectorField unitFullRates)
      (Matrix.toLin' (erkJacobian unitFullRates (fun _ => 1))).toContinuousLinearMap
      (fun _ => 1) :=
  hasFDerivAt_erkVectorField unitFullRates (fun _ => 1)

-- Headline theorems (Master theorem, Theorem 1, Theorem 2, Stability)
#print axioms ConradiErk.erk_ratio_system_upper_bound
#print axioms ConradiErk.erk_core_no_lon_at_most_three
#print axioms ConradiErk.conradi_erk_conj_6_2_upper_bound
#print axioms ConradiErk.conradi_erk_no_four_steady_states
#print axioms ConradiErk.conradi_erk_conj_6_2_attained
#print axioms ConradiErk.full_erk_at_most_five
#print axioms ConradiErk.full_erk_no_lon_at_most_three
#print axioms ConradiErk.full_erk_no_kon_at_most_three
#print axioms ConradiErk.full_erk_no_kon_attained
#print axioms ConradiErk.ratioSystem_m1_at_most_two_pos_detM3
#print axioms ConradiErk.erk_core_no_lon_at_most_two_stable
#print axioms ConradiErk.minimal_erk_at_most_two_stable
#print axioms ConradiErk.full_erk_no_lon_at_most_two_stable
#print axioms ConradiErk.full_erk_no_kon_at_most_two_stable

-- Key PolyRootCore reusable primitives
#print axioms ConradiErk.even_card_pos_roots
#print axioms ConradiErk.card_pos_roots_le_of_odd_deg
#print axioms ConradiErk.posRoots_ncard_le_of_odd_deg
#print axioms ConradiErk.odd_deg_max_pos_roots_factor
#print axioms ConradiErk.exists_inadmissible_interval_right
#print axioms ConradiErk.exists_inadmissible_interval_left
#print axioms ConradiErk.quotient_of_sq_dvd
#print axioms ConradiErk.eval_zero_pos_of_monic_roots_re_neg

-- Key RatioReduction and Stability structural theorems
#print axioms ConradiErk.erkVectorField_zero_iff_effective
#print axioms ConradiErk.erk_ratio_bijOn
#print axioms ConradiErk.hasFDerivAt_erkVectorField
#print axioms ConradiErk.det_erkReducedJacobian_neg_of_isExpStable
#print axioms ConradiErk.det_erkJacR_eq
#print axioms ConradiErk.det_erkReducedJacobian_mul_z_eq
#print axioms ConradiErk.det_ratioJacM3_regular_identity

-- Non-vacuity audit checks
#print axioms ConradiErkAudit.nonvacuity_m_zero
#print axioms ConradiErkAudit.nonvacuity_exceptional_fiber
#print axioms ConradiErkAudit.nonvacuity_minimal_erk_attainment_and_stability
#print axioms ConradiErkAudit.nonvacuity_full_erk_five
#print axioms ConradiErkAudit.nonvacuity_full_no_kon_attainment_and_stability
#print axioms ConradiErkAudit.nonvacuity_boundary_nonpos_total
#print axioms ConradiErkAudit.nonvacuity_frechet_jacobian

end ConradiErkAudit
