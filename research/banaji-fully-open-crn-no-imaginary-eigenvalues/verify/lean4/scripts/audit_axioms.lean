import BanajiCRN

/-!
# Independent Audit Script: Disproof of Banaji (2018) Conjecture 5.2 for All `n ≥ 4`

Verifies exact theorem signatures, concrete non-vacuity controls, and Lean 4 kernel axioms
dependencies across every headline theorem, non-vacuity control, and core supporting lemma in
all 11 library submodules of `BanajiCRN`.
Every checked declaration must depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace BanajiCRN.Audit

open scoped BigOperators Matrix

-- ============================================================================
-- 1. Headline Theorems & Concrete Non-Vacuity Controls
-- ============================================================================

#print axioms BanajiCRN.path_network_disproves_banaji_conjecture
#print axioms BanajiCRN.path_network_smooth_orbit_everywhere_hurwitz
#print axioms BanajiCRN.exists_path_hyperbolic_orbit
#print axioms BanajiCRN.pathNetwork_jacobian_isHurwitz
#print axioms BanajiCRN.tridiag_isHurwitz
#print axioms BanajiCRN.four_species_hyperbolic_orbit
#print axioms BanajiCRN.hyperbolic_continuation_step

#print axioms BanajiCRN.control1_massAction_pathNetwork4
#print axioms BanajiCRN.control2_nonHurwitz_witnesses
#print axioms BanajiCRN.control3_nonHyperbolic_controls
#print axioms BanajiCRN.control4_oneSpecies_path_impossible
#print axioms BanajiCRN.control5_boundary_vanishing_strict

-- ============================================================================
-- 2. Core Supporting Lemmas Across All 11 Submodules
-- ============================================================================

-- Basic
#print axioms BanajiCRN.isOpen_posOrthant
#print axioms BanajiCRN.IsSmoothGeneralKinetics.toPositive
#print axioms BanajiCRN.jacobian_apply
#print axioms BanajiCRN.jacobian_mulVec
#print axioms BanajiCRN.networkODE_pathNetwork_apply

-- TridiagHurwitz
#print axioms BanajiCRN.tridiagScale_pos
#print axioms BanajiCRN.tridiagScale_skew
#print axioms BanajiCRN.jacobian_pathNetwork_apply

-- SmoothCutoff
#print axioms BanajiCRN.exists_deriv_cubicBump_bound
#print axioms BanajiCRN.isSmoothGeneralRate_const
#print axioms BanajiCRN.isSmoothGeneralRate_linear
#print axioms BanajiCRN.isSmoothGeneralRate_massAction_binary
#print axioms BanajiCRN.isSmoothGeneralRate_outflow
#print axioms BanajiCRN.isSmoothGeneralRate_mixedSink

-- HyperbolicMatrix
#print axioms BanajiCRN.eval_charpoly_eq_zero_iff_exists_eigenvector
#print axioms BanajiCRN.isHurwitz_iff_charpoly_roots
#print axioms BanajiCRN.noUnitCircleEigenvalue_iff_no_eigenvector
#print axioms BanajiCRN.charpoly_similar_eq
#print axioms BanajiCRN.charpoly_fromBlocks_one_zero
#print axioms BanajiCRN.charpoly_fromBlocks_upper_one
#print axioms BanajiCRN.noUnitCircleEigenvalue_eventually
#print axioms BanajiCRN.gershgorin_disk
#print axioms BanajiCRN.gershgorin_noUnitCircle_of_diag_perturb

-- VolterraIFT
#print axioms BanajiCRN.volterra_linear_unique
#print axioms BanajiCRN.hasStrictFDerivAt_volterraOp
#print axioms BanajiCRN.continuous_cle_symm
#print axioms BanajiCRN.volterra_implicit_flow

-- PeriodicMonodromy
#print axioms BanajiCRN.periodicExtend_periodic
#print axioms BanajiCRN.periodicExtend_hasDerivAt
#print axioms BanajiCRN.linear_ode_unique_on_Icc
#print axioms BanajiCRN.fundamental_unique_on_Icc
#print axioms BanajiCRN.monodromy_mulVec_tangent
#print axioms BanajiCRN.exists_inv_monodromy
#print axioms BanajiCRN.fundamental_extend
#print axioms BanajiCRN.charpoly_monodromy_eq
#print axioms BanajiCRN.sectionPeriodDerivCLE_apply

-- ResonantAveraging
#print axioms BanajiCRN.Umat_conj_Kmat
#print axioms BanajiCRN.uField_conj
#print axioms BanajiCRN.integral_avg_eq
#print axioms BanajiCRN.Favg_uStar
#print axioms BanajiCRN.hasStrictFDerivAt_Favg_section
#print axioms BanajiCRN.QmatInv_mul_B0Mat_mul_Qmat
#print axioms BanajiCRN.B0Mat_eq_reduced_FavgDeriv
#print axioms BanajiCRN.zStar_abs_lt_three
#print axioms BanajiCRN.zStar_nonconst_gap

-- FourSpeciesOrbit
#print axioms BanajiCRN.pathRates4_isSmoothGeneral
#print axioms BanajiCRN.networkODE_pathRates4_eq_oscField
#print axioms BanajiCRN.jacobian_pathRates4_eq_oscField
#print axioms BanajiCRN.jacobian_oscField_eq_conj

-- HyperbolicContinuation
#print axioms BanajiCRN.orbit_shift_nonzero_velocity
#print axioms BanajiCRN.isSmoothGeneralRate_pullback
#print axioms BanajiCRN.extendRates_isSmoothGeneral
#print axioms BanajiCRN.extendODE_castSucc
#print axioms BanajiCRN.extendODE_last
#print axioms BanajiCRN.jacobian_extendODE_zero

-- ============================================================================
-- 3. Explicit Verbatim Headline Signature Checks
-- ============================================================================

/-- Exact signature check: Theorem 1 (combined parts (a) and (b) for all `n ≥ 4`). -/
example (n : ℕ) (hn : 4 ≤ n) :
    (∀ v, IsPositiveGeneralKinetics (pathNetwork n) v →
      ∀ x ∈ PosOrthant n, IsHurwitz (jacobian (networkODE (pathNetwork n) v) x))
    ∧
    (∃ v, IsSmoothGeneralKinetics (pathNetwork n) v ∧
      ∃ (γ : ℝ → Vec n) (T : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ T) :=
  path_network_disproves_banaji_conjecture n hn

/-- Exact signature check: Theorem 1(a) everywhere-Hurwitz Jacobian for all `n`. -/
example (n : ℕ) (v : PathRxn n → Vec n → ℝ)
    (hv : IsPositiveGeneralKinetics (pathNetwork n) v)
    (x : Vec n) (hx : x ∈ PosOrthant n) :
    IsHurwitz (jacobian (networkODE (pathNetwork n) v) x) :=
  pathNetwork_jacobian_isHurwitz n v hv x hx

/-- Exact signature check: Lemma 1 tridiagonal diagonal-similarity Hurwitz criterion. -/
example {n : ℕ} (J : Mat n)
    (hdiag : ∀ i : Fin n, J i i < 0)
    (hsup : ∀ k : Fin (n - 1), 0 < J (pathLo k) (pathHi k))
    (hsub : ∀ k : Fin (n - 1), J (pathHi k) (pathLo k) < 0)
    (htridiag : ∀ i j : Fin n, i ≠ j → i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 → J i j = 0) :
    IsHurwitz J :=
  tridiag_isHurwitz J hdiag hsup hsub htridiag

/-- Exact signature check: Base case `n = 4` of Theorem 1(b). -/
example :
    ∃ v, IsSmoothGeneralKinetics (pathNetwork 4) v ∧
      ∃ (γ : ℝ → Vec 4) (T : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork 4) v) γ T :=
  four_species_hyperbolic_orbit

/-- Exact signature check: Inductive step `n → n + 1` of Theorem 1(b). -/
example (n : ℕ) (hn : 1 ≤ n)
    (v : PathRxn n → Vec n → ℝ) (hv : IsSmoothGeneralKinetics (pathNetwork n) v)
    (γ_in : ℝ → Vec n) (T₀ : ℝ)
    (horb_in : IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork n) v) γ_in T₀) :
    ∃ v', IsSmoothGeneralKinetics (pathNetwork (n + 1)) v' ∧
      ∃ (γ' : ℝ → Vec (n + 1)) (T' : ℝ),
        IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork (n + 1)) v') γ' T' :=
  hyperbolic_continuation_step n hn v hv γ_in T₀ horb_in

/-- Exact signature check: Equivalence of `IsHurwitz` with complex characteristic polynomial roots. -/
example {n : ℕ} (J : Mat n) :
    IsHurwitz J ↔
      ∀ μ : ℂ, ((J.map (algebraMap ℝ ℂ)).charpoly).eval μ = 0 → μ.re < 0 :=
  isHurwitz_iff_charpoly_roots J

/-- Exact signature check: Sharp `n = 1` impossibility control. -/
example (v : PathRxn 1 → Vec 1 → ℝ) (hv : IsPositiveGeneralKinetics (pathNetwork 1) v) :
    ¬ ∃ (γ : ℝ → Vec 1) (T : ℝ),
      IsPositiveHyperbolicPeriodicOrbit (networkODE (pathNetwork 1) v) γ T :=
  control4_oneSpecies_path_impossible v hv

end BanajiCRN.Audit
