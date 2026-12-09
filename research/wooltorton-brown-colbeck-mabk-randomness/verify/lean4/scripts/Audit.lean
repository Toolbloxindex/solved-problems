import WooltortonMabk

/-!
# Independent Audit Script for the Even-Party MABK Randomness & Parity-Boundary Formalization

Checks exact theorem types, concrete controls (`N = 2, 4, 6`), and kernel foundation
dependencies across both headline theorems (`Theorem 1` and `Theorem 2`) and every core
theorem from all four library modules. Every declaration must depend strictly on standard
Lean 4 kernel foundations `[propext, Classical.choice, Quot.sound]`.
-/

namespace WooltortonMabk.Audit

-- ============================================================================
-- 1. Headline Theorems & Concrete Controls (`WooltortonMabk.MainTheorem`)
-- ============================================================================

#print axioms WooltortonMabk.theorem_1_parity_boundary
#print axioms WooltortonMabk.theorem_2_conjectures_1_and_2
#print axioms WooltortonMabk.control_N2
#print axioms WooltortonMabk.control_N4
#print axioms WooltortonMabk.control_N6

-- ============================================================================
-- 2. Core Theorems Across All Library Modules
-- ============================================================================

-- Trigonometry
#print axioms WooltortonMabk.mabkP_eq_sum
#print axioms WooltortonMabk.mabkP_alphaDiag
#print axioms WooltortonMabk.unit_circle_diag_mem_gamma
#print axioms WooltortonMabk.strict_angle_reduction
#print axioms WooltortonMabk.torus_bound_eq_diag
#print axioms WooltortonMabk.directional_support_le

-- Boundary
#print axioms WooltortonMabk.hasDerivAt_mabkQ_pos
#print axioms WooltortonMabk.mabkQ_strictMonoOn
#print axioms WooltortonMabk.shifted_support_le
#print axioms WooltortonMabk.shifted_torus_bound
#print axioms WooltortonMabk.hasDerivAt_mabkF
#print axioms WooltortonMabk.mabkF_strictConcaveOn
#print axioms WooltortonMabk.parity_boundary_of_supporting_lines
#print axioms WooltortonMabk.wbcScore_eq_mabkH
#print axioms WooltortonMabk.mStar_eq_F_zero
#print axioms WooltortonMabk.one_lt_mStar
#print axioms WooltortonMabk.mStar_lt_mabkS
#print axioms WooltortonMabk.existsUnique_wbcPhi
#print axioms WooltortonMabk.parity_lb_of_score_gt_mStar
#print axioms WooltortonMabk.jointEntropy_le_N
#print axioms WooltortonMabk.jointEntropy_uniform
#print axioms WooltortonMabk.jointEntropy_le_parity_bound
#print axioms WooltortonMabk.jointEntropy_parity_uniform

-- QuantumBound
#print axioms WooltortonMabk.tensorProd_posSemidef
#print axioms WooltortonMabk.QuantumStrategy.prob_nonneg
#print axioms WooltortonMabk.QuantumStrategy.sum_prob
#print axioms WooltortonMabk.QuantumStrategy.parityExp_eq_sum_prob
#print axioms WooltortonMabk.QuantumStrategy.abs_parityExp_le_one
#print axioms WooltortonMabk.QuantumStrategy.halmosDilation_isProjective
#print axioms WooltortonMabk.QuantumStrategy.halmosDilation_prob
#print axioms WooltortonMabk.QuantumStrategy.halmosDilation_mabkScore
#print axioms WooltortonMabk.unitary_diagonalization
#print axioms WooltortonMabk.shifted_mabk_projective_bound
#print axioms WooltortonMabk.shifted_mabk_quantum_bound
#print axioms WooltortonMabk.quantum_parity_boundary_upper
#print axioms WooltortonMabk.quantum_parity_boundary_lower
#print axioms WooltortonMabk.upperBoundaryStrategy_spec
#print axioms WooltortonMabk.wbcStrategy_spec
#print axioms WooltortonMabk.exists_uniform_ghzStrategy
#print axioms WooltortonMabk.exists_strategy_of_mem_region

-- ============================================================================
-- 3. Explicit Statement & Non-Vacuity Control Checks
-- ============================================================================

/-- Exact headline type signature check for `theorem_1_parity_boundary`. -/
example (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    (∀ S : QuantumStrategy N,
      -1 ≤ S.parityExp ∧ S.parityExp ≤ 1 ∧
      -mabkF N (-S.parityExp) ≤ S.mabkScore ∧ S.mabkScore ≤ mabkF N S.parityExp) ∧
    (∀ γ : ℝ, -1 ≤ γ → γ ≤ 1 →
      ∃ S : QuantumStrategy N,
        S.IsProjective ∧ (∀ k, S.dim k = 2) ∧
        S.parityExp = γ ∧ S.mabkScore = mabkF N γ ∧
        (∀ a : Fin N → Bool, S.prob (fun _ => false) a = (1 + paritySign a * γ) / (2 : ℝ) ^ N)) ∧
    (∀ γ s : ℝ, -1 ≤ γ → γ ≤ 1 → -mabkF N (-γ) ≤ s → s ≤ mabkF N γ →
      ∃ S : QuantumStrategy N, S.parityExp = γ ∧ S.mabkScore = s) ∧
    StrictConcaveOn ℝ (Set.Icc (-1) 1) (mabkF N) ∧
    (∀ γ : ℝ, -1 < γ → γ < 1 →
      HasDerivAt (mabkF N) (mabkS N * mabkDelta N * mabkQ N (Real.arccos (mabkDelta N * γ))) γ) ∧
    mabkF N (mabkDelta N / Real.sqrt 2) = mabkS N ∧
    (∀ γ : ℝ, mabkF N γ ≤ mabkS N) ∧
    (∀ ψ : ℝ, 0 < ψ → ψ < Real.pi →
      (∀ w : Fin N → ℂ, (∀ k, ‖w k‖ = 1) →
        ‖mabkP N w - ((mabkS N * mabkDelta N * mabkQ N ψ : ℝ) : ℂ)‖ ≤
          mabkS N * (mabkH N (mabkU N ψ) - mabkQ N ψ * Real.cos ψ)) ∧
      ‖mabkP N (fun _ => Complex.exp (Complex.I * (alphaDiag N (mabkU N ψ) : ℂ))) -
          ((mabkS N * mabkDelta N * mabkQ N ψ : ℝ) : ℂ)‖ =
        mabkS N * (mabkH N (mabkU N ψ) - mabkQ N ψ * Real.cos ψ)) :=
  theorem_1_parity_boundary N hNeven hN

/-- Exact headline type signature check for `theorem_2_conjectures_1_and_2`. -/
example (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    (1 < mStar N ∧ mStar N < mabkS N ∧
      mStar N = mabkF N 0 ∧
      mStar N = mabkS N * mabkH N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) ∧
      (∀ S : QuantumStrategy N,
        (∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) →
        S.mabkScore ≤ mStar N) ∧
      (∀ S : QuantumStrategy N, S.parityExp = 0 → S.mabkScore ≤ mStar N) ∧
      ((wbcStrategy N (by omega) 0).IsProjective ∧
        (∀ k, (wbcStrategy N (by omega) 0).dim k = 2) ∧
        (wbcStrategy N (by omega) 0).mabkScore = mStar N ∧
        (wbcStrategy N (by omega) 0).parityExp = 0 ∧
        (∀ a : Fin N → Bool,
          (wbcStrategy N (by omega) 0).prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) ∧
        jointEntropy N ((wbcStrategy N (by omega) 0).prob (fun _ => false)) = (N : ℝ))) ∧
    (∀ s : ℝ, 1 < s → s ≤ mStar N →
      (∀ S : QuantumStrategy N, S.mabkScore = s →
        jointEntropy N (S.prob (fun _ => false)) ≤ (N : ℝ)) ∧
      (∃ S : QuantumStrategy N,
        S.IsProjective ∧ (∀ k, S.dim k = 2) ∧
        S.mabkScore = s ∧ S.parityExp = 0 ∧
        (∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) ∧
        jointEntropy N (S.prob (fun _ => false)) = (N : ℝ))) ∧
    (∀ s : ℝ, mStar N < s → s ≤ mabkS N →
      ∃! φ_s : ℝ, φ_s ∈ wbcSegment N ∧ wbcScore N φ_s = s ∧
        let γ_s := -Real.sin ((N : ℝ) * φ_s)
        (-1 ≤ γ_s ∧ γ_s ≤ 1) ∧
        mabkF N γ_s = s ∧
        (∀ S : QuantumStrategy N, s ≤ S.mabkScore →
          jointEntropy N (S.prob (fun _ => false)) ≤
            ((N : ℝ) - 1) + binEntropy ((1 - Real.sin ((N : ℝ) * φ_s)) / 2) ∧
          jointEntropy N (S.prob (fun _ => false)) ≤
            ((N : ℝ) - 1) + binEntropy ((1 + γ_s) / 2)) ∧
        ((wbcStrategy N (by omega) φ_s).IsProjective ∧
          (∀ k, (wbcStrategy N (by omega) φ_s).dim k = 2) ∧
          (wbcStrategy N (by omega) φ_s).mabkScore = s ∧
          (wbcStrategy N (by omega) φ_s).parityExp = γ_s ∧
          jointEntropy N ((wbcStrategy N (by omega) φ_s).prob (fun _ => false)) =
            ((N : ℝ) - 1) + binEntropy ((1 - Real.sin ((N : ℝ) * φ_s)) / 2))) :=
  theorem_2_conjectures_1_and_2 N hNeven hN

/-- Check concrete `N = 2` (CHSH) control. -/
example :
    mabkS 2 = Real.sqrt 2 ∧ mabkK 2 = 3 ∧ mabkEta 2 = 1 ∧ mabkDelta 2 = 1 ∧
    mStar 2 = 3 * Real.sqrt 3 / 4 ∧ mabkF 2 0 = 3 * Real.sqrt 3 / 4 ∧
    mabkF 2 (1 / Real.sqrt 2) = Real.sqrt 2 ∧ mabkF 2 (-1) = 1 ∧ mabkF 2 1 = 5 / 4 ∧
    (1299 : ℝ) / 1000 < mStar 2 ∧ mStar 2 < 1300 / 1000 :=
  control_N2

/-- Check concrete `N = 4` control. -/
example :
    mabkS 4 = 2 * Real.sqrt 2 ∧ mabkK 4 = 5 ∧ mabkEta 4 = -1 ∧ mabkDelta 4 = -1 ∧
    mStar 4 = 2 * Real.sqrt 2 * ((Real.cos (Real.pi / 20)) ^ 5 - (Real.sin (Real.pi / 20)) ^ 5) ∧
    mabkF 4 (-1 / Real.sqrt 2) = 2 * Real.sqrt 2 ∧
    (265 : ℝ) / 100 < mStar 4 ∧ mStar 4 < 267 / 100 :=
  control_N4

/-- Check concrete `N = 6` control. -/
example :
    mabkS 6 = 4 * Real.sqrt 2 ∧ mabkK 6 = 7 ∧ mabkEta 6 = 1 ∧ mabkDelta 6 = -1 ∧
    mStar 6 = 4 * Real.sqrt 2 * ((Real.cos (Real.pi / 28)) ^ 7 + (Real.sin (Real.pi / 28)) ^ 7) ∧
    mabkF 6 (-1 / Real.sqrt 2) = 4 * Real.sqrt 2 ∧
    (540 : ℝ) / 100 < mStar 6 ∧ mStar 6 < 542 / 100 :=
  control_N6

end WooltortonMabk.Audit
