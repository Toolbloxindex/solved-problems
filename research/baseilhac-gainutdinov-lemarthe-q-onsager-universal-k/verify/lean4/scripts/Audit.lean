import BaseilhacQOnsager

/-!
# Independent Audit Script for the Baseilhac-Gainutdinov-Lemarthe Universal K-Matrix Formalization

Verifies `#print axioms` and exact statement/non-vacuity type-pinning for every headline
theorem and core intermediate theorem across all four library modules (`LaurentMatrix`,
`Commutant`, `QuantumDet`, `MainTheorem`). Every declaration must depend strictly on the
standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace BaseilhacQOnsager.Audit

-- ============================================================================
-- 1. Headline Theorems and Controls (`BaseilhacQOnsager.MainTheorem`)
-- ============================================================================

#print axioms BaseilhacQOnsager.theorem_1_bgl_conjecture_3_1
#print axioms BaseilhacQOnsager.theorem_1_bgl_conjecture_3_1_complex
#print axioms BaseilhacQOnsager.corollary_2_fusion_factorization
#print axioms BaseilhacQOnsager.all_spin_fusion_induction
#print axioms BaseilhacQOnsager.evaluated_coaction_nu
#print axioms BaseilhacQOnsager.control_rat_params_F0
#print axioms BaseilhacQOnsager.control_noncomm_W0_W1_witness
#print axioms BaseilhacQOnsager.control_singlet_ratio_rat
#print axioms BaseilhacQOnsager.control_low_order_coefficients
#print axioms BaseilhacQOnsager.control_nonvacuous_universal_model

-- ============================================================================
-- 2. Core Supporting Theorems Across All Modules
-- ============================================================================

-- LaurentMatrix.lean
#print axioms BaseilhacQOnsager.powerSeries_exists_inv
#print axioms BaseilhacQOnsager.evenPowerSeries_exists_inv
#print axioms BaseilhacQOnsager.laurent_isUnit_of_leadingCoeff_isUnit
#print axioms BaseilhacQOnsager.mat_powerSeries_exists_inv
#print axioms BaseilhacQOnsager.mat_laurent_isUnit_of_leadingCoeff_isUnit
#print axioms BaseilhacQOnsager.K0_exists_powerSeries_inv

-- Commutant.lean
#print axioms BaseilhacQOnsager.mvPolynomial_idempotent
#print axioms BaseilhacQOnsager.mvPolynomial_sq_eq_C
#print axioms BaseilhacQOnsager.terwilliger_parameter_transport_equiv
#print axioms BaseilhacQOnsager.commutant_leadingCoeff_central
#print axioms BaseilhacQOnsager.common_commutant_iff
#print axioms BaseilhacQOnsager.central_scalar_factorization

-- QuantumDet.lean
#print axioms BaseilhacQOnsager.counit_eq_one
#print axioms BaseilhacQOnsager.deltaOp_singlet_trivial
#print axioms BaseilhacQOnsager.deltaOp_singlet_reversed_fails
#print axioms BaseilhacQOnsager.quantumDet_eq_opposite_singlet
#print axioms BaseilhacQOnsager.quantumDet_coeff_lt_and_neg2
#print axioms BaseilhacQOnsager.F_isEvenPowerSeries_and_coeff_zero
#print axioms BaseilhacQOnsager.norm_eq_exact_two_solutions

-- ============================================================================
-- 3. Explicit Statement & Non-Vacuity Type-Pinning Checks
-- ============================================================================

/-- Pin exact statement of Headline Theorem 1 over a general field `K` (`BGL Conjecture 3.1`). -/
example {K : Type*} [Field K] (p : QOnsagerParams K) (S : UniversalKSetup p)
    {r0 : K} (hr0_sq : r0 ^ 2 = p.F0⁻¹) :
    S.counitEval = 1 ∧
    (∃! K0inv : Matrix (Fin 2) (Fin 2) (LaurentNC S.B),
      matIsPowerSeries K0inv ∧ S.K0 * K0inv = 1 ∧ K0inv * S.K0 = 1) ∧
    ∃ ν : LaurentNC (Subalgebra.center K S.B),
      IsEvenPowerSeries ν ∧
      (∃ νinv : LaurentNC (Subalgebra.center K S.B),
        IsEvenPowerSeries νinv ∧ ν * νinv = 1 ∧ νinv * ν = 1) ∧
      S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
      (let μZ := liftScalarLaurent (B := Subalgebra.center K S.B) (muHalfQU2 p)
       let ΓZ := liftToCenterAlg K (quantumDet p S.K0) S.gamma_central
       μZ * ν * scaleArg p.q p.q_ne_zero ν * ΓZ = 1) ∧
      ν ≠ -ν ∧
      (∀ f : LaurentNC (Subalgebra.center K S.B),
        let μZ := liftScalarLaurent (B := Subalgebra.center K S.B) (muHalfQU2 p)
        let ΓZ := liftToCenterAlg K (quantumDet p S.K0) S.gamma_central
        μZ * f * scaleArg p.q p.q_ne_zero f * ΓZ = 1 ↔ f = ν ∨ f = -ν) :=
  theorem_1_bgl_conjecture_3_1 p S hr0_sq

/-- Pin exact statement of Headline Theorem 1 over `ℂ` (`BGL Conjecture 3.1`, automatic `√(F_0⁻¹)`). -/
example (p : QOnsagerParams ℂ) (S : UniversalKSetup p) :
    S.counitEval = 1 ∧
    (∃! K0inv : Matrix (Fin 2) (Fin 2) (LaurentNC S.B),
      matIsPowerSeries K0inv ∧ S.K0 * K0inv = 1 ∧ K0inv * S.K0 = 1) ∧
    ∃ ν : LaurentNC (Subalgebra.center ℂ S.B),
      IsEvenPowerSeries ν ∧
      (∃ νinv : LaurentNC (Subalgebra.center ℂ S.B),
        IsEvenPowerSeries νinv ∧ ν * νinv = 1 ∧ νinv * ν = 1) ∧
      S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
      (let μZ := liftScalarLaurent (B := Subalgebra.center ℂ S.B) (muHalfQU2 p)
       let ΓZ := liftToCenterAlg ℂ (quantumDet p S.K0) S.gamma_central
       μZ * ν * scaleArg p.q p.q_ne_zero ν * ΓZ = 1) ∧
      ν ≠ -ν ∧
      (∀ f : LaurentNC (Subalgebra.center ℂ S.B),
        let μZ := liftScalarLaurent (B := Subalgebra.center ℂ S.B) (muHalfQU2 p)
        let ΓZ := liftToCenterAlg ℂ (quantumDet p S.K0) S.gamma_central
        μZ * f * scaleArg p.q p.q_ne_zero f * ΓZ = 1 ↔ f = ν ∨ f = -ν) :=
  theorem_1_bgl_conjecture_3_1_complex p S

/-- Pin exact statement of Corollary 2 (all-spin fusion factorization & evaluated coaction). -/
example {K : Type*} [Field K] (p : QOnsagerParams K) (S : UniversalKSetup p)
    {r0 : K} (hr0_sq : r0 ^ 2 = p.F0⁻¹)
    (H : FusionHierarchy S) (C : CoactionSetup S) :
    ∃ ν : LaurentNC (Subalgebra.center K S.B),
      IsEvenPowerSeries ν ∧
      (∃ νinv, IsEvenPowerSeries νinv ∧ ν * νinv = 1 ∧ νinv * ν = 1) ∧
      S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
      (∀ n : ℕ,
        IsEvenPowerSeries (fusedNu H ν n) ∧
        (∃ inv, IsEvenPowerSeries inv ∧ fusedNu H ν n * inv = 1 ∧ inv * fusedNu H ν n = 1) ∧
        H.KboldSpin n = (fusedNu H ν n) • H.K0Spin n) ∧
      (IsUnit (C.L_minus * mapLaurentMat C.ι₁.toRingHom S.K0 * C.L_plus) ∧
        mapLaurent C.δw.toRingHom (centerAlgLaurentHom ν) =
          liftScalarLaurent (B := C.A) (coactionScaleFactor p) * C.rhsScalar) :=
  corollary_2_fusion_factorization p S hr0_sq H C

/-- Pin exact statement of the Common Commutant Theorem (Lemma 2.2). -/
example {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) {W0 W1 : B} (hT : TerwilligerAlgebra K B W0 W1)
    (o : Orientation) (C : Matrix (Fin 2) (Fin 2) (LaurentNC B)) :
    (C * D0 p W0 o = D0 p W0 o * C ∧ C * D1 p W1 o = D1 p W1 o * C) ↔
    ∃ f : LaurentNC B,
      IsCentralSeries f ∧ C = f • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC B)) :=
  common_commutant_iff p hT o C

/-- Pin exact statement of Central Scalar Factorization (Proposition 3.1). -/
example {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (p : QOnsagerParams K) {W0 W1 : B} (hT : TerwilligerAlgebra K B W0 W1)
    {K0 Kbold : Matrix (Fin 2) (Fin 2) (LaurentNC B)}
    (hK0ps : matIsPowerSeries K0)
    (hK0c : (matrixLaurentEquiv K0).coeff 0 = liftMat (B := B) (K0Const p))
    (hK0_0 : K0 * D0 p W0 .uInv = D0 p W0 .u * K0)
    (hK0_1 : K0 * D1 p W1 .uInv = D1 p W1 .u * K0)
    (hKb_0 : Kbold * D0 p W0 .uInv = D0 p W0 .u * Kbold)
    (hKb_1 : Kbold * D1 p W1 .uInv = D1 p W1 .u * Kbold) :
    (∃! K0inv : Matrix (Fin 2) (Fin 2) (LaurentNC B),
      matIsPowerSeries K0inv ∧ K0 * K0inv = 1 ∧ K0inv * K0 = 1) ∧
    (∃! f : LaurentNC (Subalgebra.center K B),
      Kbold = (centerAlgLaurentHom f) • K0) :=
  central_scalar_factorization p hT hK0ps hK0c hK0_0 hK0_1 hKb_0 hKb_1

/-- Pin exact low-order controls (`u^0, u^{-2}, u^{-4}, u^{-6}` matching Eq. (5.1) of the manuscript). -/
example :
    let F_C : LaurentNC ℂ := liftScalarLaurent (B := ℂ) canonFOverF0
    let seq := normSolSeq q2ParamsComplex F_C 1 1
    (seq 0 = 1 ∧
     seq 1 = 0 ∧
     seq 2 = 133 / 100 ∧
     seq 3 = 0 ∧
     seq 4 = 5838499 / 1445000 ∧
     seq 5 = 0 ∧
     seq 6 = 121843780233 / 12210250000) ∧
    ((muHalfQU2 ratParams4Pos).coeff 2 = 1 / 8 ∧
     (muHalfQU2 ratParams4Pos).coeff 4 = 0 ∧
     (muHalfQU2 ratParams4Pos).coeff 6 = 257 / 34816) :=
  control_low_order_coefficients

/-- Pin non-vacuity witness confirming `UniversalKSetup` is inhabited over `ℚ`. -/
example :
    ∃ S : UniversalKSetup ratParamsUnitF0,
      S.counitEval = 1 ∧
      ∃ ν : LaurentNC (Subalgebra.center ℚ S.B),
        IsEvenPowerSeries ν ∧
        S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
        ν.coeff 0 = 1 :=
  control_nonvacuous_universal_model

end BaseilhacQOnsager.Audit
