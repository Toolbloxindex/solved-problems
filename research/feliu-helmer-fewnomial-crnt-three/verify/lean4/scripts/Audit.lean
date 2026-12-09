import FeliuHelmer

/-!
# Audit: Non-Vacuity Tests and `#print axioms` Verification

This audit script independently verifies:
1. Concrete non-vacuity instantiations of all headline theorems across every proof regime:
   - `n = 0` empty-species boundary case;
   - `a = b` (`d = 0`) degenerate case in 2 species;
   - `w(0) = 1` zero-flux case;
   - `w(0) > 1` orientation-swapped 3-steady-state case (`3X <-> 2X`);
   - Mixed-sign 2-species case (`d_0 < 0, d_1 > 0`, outside Feliu-Helmer Proposition 4.4);
   - Attainment case (`n = 1, 2X <-> 3X`, exact set `{1, 2, 3}`, `ncard = 3`).
2. `#print axioms` on every exported theorem and key reusable primitive confirming strict
   dependence only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace FeliuHelmerAudit

open FeliuHelmer

/-- Non-vacuity check 1: `n = 0` boundary case holds unconditionally. -/
theorem nonvacuity_n_zero :
    let a : Fin 0 → ℕ := Fin.elim0
    let b : Fin 0 → ℕ := Fin.elim0
    let p : Fin 0 → ℝ := Fin.elim0
    let q : Fin 0 → ℝ := Fin.elim0
    let S := posSteadyStates a b 1 1 p q
    S.Finite ∧ S.ncard ≤ 3 :=
  feliu_helmer_conjecture_4_1_upper_bound Fin.elim0 Fin.elim0 1 1
    zero_lt_one zero_lt_one Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)

/-- Non-vacuity check 2: `d = 0` degenerate case (`n = 2`, `a = b = ![1, 2]`). -/
theorem nonvacuity_stoich_zero :
    let a : Fin 2 → ℕ := ![1, 2]
    let p : Fin 2 → ℝ := ![3, 5]
    let q : Fin 2 → ℝ := ![2, 4]
    let S := posSteadyStates a a 7 13 p q
    S.Finite ∧ S.ncard ≤ 3 ∧ (![(3 : ℝ) / 2, 5 / 4] ∈ S) := by
  have hp : ∀ i : Fin 2, 0 < (![(3 : ℝ), 5] i) := fun i => by fin_cases i <;> norm_num
  have hq : ∀ i : Fin 2, 0 < (![(2 : ℝ), 4] i) := fun i => by fin_cases i <;> norm_num
  have hub := feliu_helmer_conjecture_4_1_upper_bound ![1, 2] ![1, 2] 7 13
    (by norm_num) (by norm_num) ![3, 5] ![2, 4] hp hq
  refine ⟨hub.1, hub.2, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num

/-- Non-vacuity check 3: `w(0) = 1` case (`n = 1`, `0 <-> X`, `k_+ = 1, k_- = 1, p = 1, q = 1`). -/
theorem nonvacuity_w_zero_eq_one :
    let a : Fin 1 → ℕ := ![0]
    let b : Fin 1 → ℕ := ![1]
    let p : Fin 1 → ℝ := ![1]
    let q : Fin 1 → ℝ := ![1]
    let S := posSteadyStates a b 1 1 p q
    S.Finite ∧ S.ncard ≤ 3 ∧ (![(1 : ℝ)] ∈ S) := by
  have hp : ∀ i : Fin 1, 0 < (![(1 : ℝ)] i) := fun i => by fin_cases i; norm_num
  have hub := feliu_helmer_conjecture_4_1_upper_bound ![0] ![1] 1 1
    zero_lt_one zero_lt_one ![1] ![1] hp hp
  refine ⟨hub.1, hub.2, ?_, ?_⟩
  · intro i; fin_cases i; norm_num
  · intro i; rw [Fin.eq_zero i]; simp [monomial]

/-- Non-vacuity check 4: `w(0) > 1` orientation-swapped attainment (`3X <-> 2X`, `k_+ = 1, k_- = 6`). -/
theorem nonvacuity_swapped_attainment :
    let a : Fin 1 → ℕ := ![3]
    let b : Fin 1 → ℕ := ![2]
    let p : Fin 1 → ℝ := ![6]
    let q : Fin 1 → ℝ := ![11]
    let S := posSteadyStates a b 1 6 p q
    S.Finite ∧ S.ncard = 3 := by
  have hswap : posSteadyStates (![3] : Fin 1 → ℕ) (![2] : Fin 1 → ℕ) 1 6 ![6] ![11] =
      posSteadyStates (![2] : Fin 1 → ℕ) (![3] : Fin 1 → ℕ) 6 1 ![6] ![11] :=
    posSteadyStates_swap ![2] ![3] 6 1 ![6] ![11]
  have hatt := feliu_helmer_bound_attained ![2] ![3] ![6] ![11] rfl rfl rfl rfl
  dsimp only at hatt ⊢
  rw [hswap]
  exact ⟨hatt.2.1, hatt.2.2⟩

/-- Non-vacuity check 5: mixed-sign 2-species network (`2X_1 + X_2 <-> X_1 + 2X_2`,
so `d_0 = -1 < 0` and `d_1 = +1 > 0`). -/
theorem nonvacuity_mixed_sign_two_species :
    let a : Fin 2 → ℕ := ![2, 1]
    let b : Fin 2 → ℕ := ![1, 2]
    let p : Fin 2 → ℝ := ![2, 3]
    let q : Fin 2 → ℝ := ![1, 1]
    let S := posSteadyStates a b 4 5 p q
    S.Finite ∧ S.ncard ≤ 3 := by
  have hp : ∀ i : Fin 2, 0 < (![(2 : ℝ), 3] i) := fun i => by fin_cases i <;> norm_num
  have hq : ∀ i : Fin 2, 0 < (![(1 : ℝ), 1] i) := fun i => by fin_cases i <;> norm_num
  exact feliu_helmer_conjecture_4_1_upper_bound ![2, 1] ![1, 2] 4 5
    (by norm_num) (by norm_num) ![2, 3] ![1, 1] hp hq

/-- Non-vacuity check 6: direct instantiation of `feliu_helmer_bound_attained` with
`![2], ![3], ![6], ![11]`. -/
theorem nonvacuity_attainment_vec :
    let S := posSteadyStates (![2] : Fin 1 → ℕ) (![3] : Fin 1 → ℕ) 6 1 ![6] ![11]
    (∃ x₁ x₂ x₃ : Fin 1 → ℝ, x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    S.Finite ∧ S.ncard = 3 :=
  feliu_helmer_bound_attained ![2] ![3] ![6] ![11] rfl rfl rfl rfl

-- Headline theorems
#print axioms FeliuHelmer.feliu_helmer_conjecture_4_1_upper_bound
#print axioms FeliuHelmer.no_four_distinct_positive_steady_states
#print axioms FeliuHelmer.feliu_helmer_bound_attained
#print axioms FeliuHelmer.feliu_helmer_bound_attained_concrete

-- Key CrntCore primitives
#print axioms FeliuHelmer.finite_and_ncard_le_iff_no_strictMono
#print axioms FeliuHelmer.rolle_ncard_le
#print axioms FeliuHelmer.zeros_ncard_le_two_of_second_deriv_neg
#print axioms FeliuHelmer.zeros_ncard_le_one_of_deriv_pos_at_zeros
#print axioms FeliuHelmer.nonnegDeriv3On_finset_prod
#print axioms FeliuHelmer.posDeriv3On_affine_neg_zpow
#print axioms FeliuHelmer.nonnegDeriv3On_affine_zpow
#print axioms FeliuHelmer.logBarrier_derivs

-- Key FluxReduction theorems
#print axioms FeliuHelmer.OpenReactionData.flux_bijOn
#print axioms FeliuHelmer.OpenReactionData.strictMonoOn_w
#print axioms FeliuHelmer.OpenReactionData.fluxRoots_eq_J_roots_of_w_zero_lt_one
#print axioms FeliuHelmer.OpenReactionData.convex_J

-- Non-vacuity checks
#print axioms FeliuHelmerAudit.nonvacuity_n_zero
#print axioms FeliuHelmerAudit.nonvacuity_stoich_zero
#print axioms FeliuHelmerAudit.nonvacuity_w_zero_eq_one
#print axioms FeliuHelmerAudit.nonvacuity_swapped_attainment
#print axioms FeliuHelmerAudit.nonvacuity_mixed_sign_two_species
#print axioms FeliuHelmerAudit.nonvacuity_attainment_vec

end FeliuHelmerAudit
