module

public import BaseilhacQOnsager

/-!
# Determinant-Normalized Spin-1/2 Evaluation of an Existing Universal K-Matrix for the Centrally Extended q-Onsager Algebra

Complete proofs of the four exported results from
[Zenodo DOI 10.5281/zenodo.25012300](https://doi.org/10.5281/zenodo.25012300),
delegating to the `BaseilhacQOnsager` library.
-/

@[expose] public section

open BaseilhacQOnsager

/-- **Theorem 1 (Spin-1/2 Universal K-Matrix Evaluation; BGL Conjecture 3.1)**:
Over any field `K` containing a square root `r_0` of `F_0⁻¹`:
1. The counit evaluation satisfies `e = 1`.
2. The fundamental current operator `K_0(u)` has a unique power-series inverse in `M_2(B[[u⁻¹]])`.
3. There exists an invertible even central power series `ν(u) ∈ Z(B)[[u⁻²]]^\times` such that
   `K(u) = ν(u) K_0(u)` and `μ_{1/2}(q u^2) ν(u) ν(u q) Γ(u) = 1`.
4. The normalization equation `μ_{1/2}(q u^2) f(u) f(u q) Γ(u) = 1` has exact two
   solutions in `Z(B)((u⁻¹))`, namely `±ν(u)`, both lying in `Z(B)[[u⁻²]]^\times`. -/
theorem theorem_1_bgl_conjecture_3_1 {K : Type*} [Field K]
    (p : QOnsagerParams K) (S : UniversalKSetup p)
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
  BaseilhacQOnsager.theorem_1_bgl_conjecture_3_1 p S hr0_sq

/-- **Theorem 1 over `ℂ` (`BGL Conjecture 3.1`)**: over the complex numbers, the square root
`r_0^2 = F_0⁻¹` exists automatically by algebraic closure. -/
theorem theorem_1_bgl_conjecture_3_1_complex
    (p : QOnsagerParams ℂ) (S : UniversalKSetup p) :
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
  BaseilhacQOnsager.theorem_1_bgl_conjecture_3_1_complex p S

/-- **Corollary 2 (All-Spin Fusion Factorization and Evaluated Coaction; LBG Conjecture 6.1)**:
Combines Theorem 1 with all-spin fusion propagation and the evaluated coaction identity. -/
theorem corollary_2_fusion_factorization {K : Type*} [Field K]
    (p : QOnsagerParams K) (S : UniversalKSetup p)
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
  BaseilhacQOnsager.corollary_2_fusion_factorization p S hr0_sq H C

/-- **Non-Vacuity Certificate**: There exist explicit rational parameters `p : QOnsagerParams ℚ`
and a concrete model `S : UniversalKSetup p` satisfying every hypothesis of Theorem 1 with
`S.counitEval = 1` and an even central power series `ν` with `ν.coeff 0 = 1`. -/
theorem exists_nonvacuous_universal_k_model :
    ∃ (p : QOnsagerParams ℚ) (S : UniversalKSetup p),
      S.counitEval = 1 ∧
      ∃ ν : LaurentNC (Subalgebra.center ℚ S.B),
        IsEvenPowerSeries ν ∧
        S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
        ν.coeff 0 = 1 :=
  ⟨BaseilhacQOnsager.ratParamsUnitF0, BaseilhacQOnsager.control_nonvacuous_universal_model⟩

#print axioms theorem_1_bgl_conjecture_3_1
#print axioms theorem_1_bgl_conjecture_3_1_complex
#print axioms corollary_2_fusion_factorization
#print axioms exists_nonvacuous_universal_k_model
