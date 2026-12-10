# Statement Fidelity Check: Baseilhac-Gainutdinov-Lemarthe Conj. 3.1

## 1. Original Conjecture Reference
- **Target**: Conjecture 3.1 of P. Baseilhac, A. M. Gainutdinov, and G. Lemarthe (`arXiv:2511.15876v3`), plus the all-spin fusion factorization and evaluated coaction consequences of Conjecture 6.1 of G. Lemarthe, P. Baseilhac, and A. M. Gainutdinov (*SIGMA* 22 (2026), 026), under the authors' explicit universal-existence hypothesis (manuscript DOI: `10.5281/zenodo.25048694`).
- **Core Claim**: Over a field `K` (char != 2) with generic `q`, `q^(1/2)`, nonzero `k_+, k_-`, and a noncommutative associative `K`-algebra `B` obeying Terwilliger's structural property (`Z(B) ≅ K[{x_i}]`, `B = <W_0, W_1, Z(B)>`), any evaluated universal K-matrix factorizes as `S.Kbold = (centerAlgLaurentHom ν) • S.K0` with `ν` an invertible even central power series uniquely determined up to sign by the quantum-determinant normalization equation.

## 2. Exact Headline Signatures (`BaseilhacQOnsager/MainTheorem.lean`)

```lean
-- General field K with hr0_sq : r0 ^ 2 = p.F0⁻¹
-- (over ℂ without hr0_sq: BaseilhacQOnsager.theorem_1_bgl_conjecture_3_1_complex):
BaseilhacQOnsager.theorem_1_bgl_conjecture_3_1
  {K : Type*} [Field K] (p : QOnsagerParams K) (S : UniversalKSetup p)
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
      μZ * f * scaleArg p.q p.q_ne_zero f * ΓZ = 1 ↔ f = ν ∨ f = -ν)
```
- **Corollary 2 (`BaseilhacQOnsager.corollary_2_fusion_factorization`)**: Given `H : FusionHierarchy S` and `C : CoactionSetup S`, proves `H.KboldSpin n = (fusedNu H ν n) • H.K0Spin n` with invertible `IsEvenPowerSeries (fusedNu H ν n)` for all `n : ℕ` (`all_spin_fusion_induction`), plus `IsUnit (C.L_minus * mapLaurentMat C.ι₁.toRingHom S.K0 * C.L_plus)` and the evaluated coaction identity (`evaluated_coaction_nu`) without assuming centrality of `δ_w(ν(u))`.

## 3. Formalization Scope, Hypotheses & Key Components
- **Noncommutative Laurent Series**: `LaurentNC R := HahnSeries ℤ R` in `BaseilhacQOnsager/LaurentMatrix.lean`; proves two-sided inversion `K0_exists_powerSeries_inv` with no commutative shortcuts.
- **Algebraic Hypotheses**: Packaged in `QOnsagerParams K` (`q` not a root of unity, `q^(1/2)`, `k_+, k_- != 0`), `TerwilligerAlgebra K B W0 W1`, and `UniversalKSetup p` (universal-existence evaluation data, twisted intertwining and opposite-coproduct relations, and central `quantumDet` via `S.gamma_central`).
- **Supporting Pillars**: `common_commutant_iff` and `central_scalar_factorization` (`BaseilhacQOnsager/Commutant.lean`); `counit_eq_one`, `deltaOp_singlet_trivial`, `quantumDet_eq_opposite_singlet`, `F_isEvenPowerSeries_and_coeff_zero`, and `norm_eq_exact_two_solutions` (`BaseilhacQOnsager/QuantumDet.lean`).

## 4. Non-Vacuity & Control Checks (`BaseilhacQOnsager/MainTheorem.lean`)
- `BaseilhacQOnsager.control_nonvacuous_universal_model` constructs a complete, concrete, non-vacuous instance of `UniversalKSetup` over `ℚ`, verifying hypothesis consistency.
- Additional proved controls: `control_rat_params_F0`, `control_noncomm_W0_W1_witness`, `control_singlet_ratio_rat`, `control_low_order_coefficients` (orders `u^0, u^(-2), u^(-4), u^(-6)`), and `deltaOp_singlet_reversed_fails` (negative control at reversed ratio `q`).

## 5. Kernel Axioms & Trust Base
- **Axioms**: Strictly `[propext, Classical.choice, Quot.sound]` across all 29 declarations checked via `#print axioms` in `scripts/Audit.lean` (Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `-DwarningAsError=true`).
- **Purity**: Zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `set_option` across all library files.

## 6. One-Command Local Verification
```bash
lake build BaseilhacQOnsager && lake env lean -DwarningAsError=true scripts/Audit.lean
```
