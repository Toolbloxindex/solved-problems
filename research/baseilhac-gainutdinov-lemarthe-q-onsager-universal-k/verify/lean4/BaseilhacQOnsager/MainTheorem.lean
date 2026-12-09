import BaseilhacQOnsager.QuantumDet
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Headline Theorems (Theorem 1 and Corollary 2) and Concrete Controls

This module combines the Laurent commutant, central scalar factorization, counit
normalization, noncommutative reflection-flip identity, and normalization recursion to
prove the headline results settling Conjecture 3.1 of Baseilhac, Gainutdinov, and Lemarthe
(arXiv:2511.15876v3) and Conjecture 6.1 of Lemarthe, Baseilhac, and Gainutdinov
(SIGMA 22 (2026), 026):

1. `theorem_1_bgl_conjecture_3_1` (general field `K` with a square root of `F_0⁻¹`) and
   `theorem_1_bgl_conjecture_3_1_complex` (over `ℂ`, where the square root exists
   automatically by algebraic closure):
   for any nonzero universal K-matrix possessing the product, counit, and formal Laurent
   spin-1/2 evaluation, `K(u) = ν(u) K_0(u)` with `ν(u) ∈ Z(B)[[u⁻²]]^\times` solving
   `μ_{1/2}(q u^2) ν(u) ν(u q) Γ(u) = 1`, and this normalization equation has exact two
   solutions in `Z(B)((u⁻¹))`, both in `Z(B)[[u⁻²]]^\times` and differing solely by sign.
2. `corollary_2_fusion_factorization`:
   (i) all-spin fusion factorization `K^{(j)}(u) = ν^{(j)}(u) K^{(j)}(u)` with explicit
       invertible even central series `ν^{(j)}(u) ∈ Z(B)[[u⁻²]]^\times` for every spin
       `j = (n + 1)/2` (`n : ℕ`), and
   (ii) the evaluated coaction identity `δ_w(ν(u)) = (u^2 q + u^{-2} q⁻¹) (ν(u) ⊗ μ(u/w) μ(u w))`
       (LBG Conjecture 6.1, Eq. (6.4)) proved by right-cancelling the invertible Lax-current
       product without assuming centrality of `δ_w(ν(u))`.
3. Five concrete verified controls:
   - `control_rat_params_F0`: exact `QOnsagerParams ℚ` at `q = 4, q^{1/2} = ±2` and `F_0` check,
   - `control_noncomm_W0_W1_witness`: noncommuting `M_2(ℚ)` one-site witness `[W_0, W_1] ≠ 0`,
   - `control_singlet_ratio_rat`: opposite-coproduct singlet invariance at `q⁻¹` vs failure at `q`,
   - `control_low_order_coefficients`: exact leading-order coefficients at `u^0, u^{-2}, u^{-4}, u^{-6}`
     matching Eq. (5.1) of the manuscript (`1, 133/100, 5838499/1445000, 121843780233/12210250000`)
     and explicit `muHalfQU2` coefficients at `q = 4`,
   - `control_nonvacuous_universal_model`: a complete, concrete, non-vacuous model of
     `UniversalKSetup` over `ℚ` satisfying every single hypothesis of Theorem 1.
-/

open Finset Matrix HahnSeries

noncomputable section

namespace BaseilhacQOnsager

/-! ## 1. Universal K-Matrix Evaluation Setup and Headline Theorem 1 -/

/-- Exact algebraic setup for Theorem 1 (`BGL Conjecture 3.1`): a noncommutative `K`-algebra
`B` with Terwilliger's structural property, the fundamental current K-operator `K_0(u)`, and
a nonzero universal K-matrix `UK` whose counit evaluation `e` and spin-1/2 Laurent evaluation
`Kbold(u)` obey the evaluated defining relations `(K1)` and `(K3)`. -/
structure UniversalKSetup {K : Type*} [Field K] (p : QOnsagerParams K) where
  B : Type
  [ringB : Ring B]
  [algB : Algebra K B]
  W0 : B
  W1 : B
  terwilliger : TerwilligerAlgebra K B W0 W1
  K0 : Matrix (Fin 2) (Fin 2) (LaurentNC B)
  K0_isPowerSeries : matIsPowerSeries K0
  K0_coeff_zero : (matrixLaurentEquiv K0).coeff 0 = liftMat (B := B) (K0Const p)
  K0_intertwine_0 : K0 * D0 p W0 .uInv = D0 p W0 .u * K0
  K0_intertwine_1 : K0 * D1 p W1 .uInv = D1 p W1 .u * K0
  K0_reflection :
    liftLaurentMat (B := B) (RmatScalar p p.q⁻¹) * leg1 K0 * liftRmatQU2 (B := B) p *
      leg2 (matScaleArg p.q p.q_ne_zero K0) =
    leg2 (matScaleArg p.q p.q_ne_zero K0) * liftRmatQU2 (B := B) p * leg1 K0 *
      liftLaurentMat (B := B) (RmatScalar p p.q⁻¹)
  gamma_central : IsCentralSeries (quantumDet p K0)
  gamma_even : IsEvenSeries (quantumDet p K0)
  Completion : Type
  [addCommGroupComp : AddCommGroup Completion]
  [moduleComp : Module B Completion]
  UK : Completion
  UK_ne_zero : UK ≠ 0
  counitEval : B
  counit_central : ∀ b : B, counitEval * b = b * counitEval
  counit_idem : counitEval ^ 2 = counitEval
  counit_fix : counitEval • UK = UK
  Kbold : Matrix (Fin 2) (Fin 2) (LaurentNC B)
  Kbold_intertwine_0 : Kbold * D0 p W0 .uInv = D0 p W0 .u * Kbold
  Kbold_intertwine_1 : Kbold * D1 p W1 .uInv = D1 p W1 .u * Kbold
  Kbold_singlet_coproduct :
    HahnSeries.C counitEval =
      liftScalarLaurent (B := B) (muHalfQU2 p) *
        singletContract (K := K)
          (leg1 (matScaleArg p.q p.q_ne_zero Kbold) * liftRmatQU2 (B := B) p * leg2 Kbold)

attribute [instance] UniversalKSetup.ringB UniversalKSetup.algB
  UniversalKSetup.addCommGroupComp UniversalKSetup.moduleComp

/-- Helper: applying `centerAlgLaurentHom` after `liftScalarLaurent` into `Z(B)` agrees with
`liftScalarLaurent` directly into `B`. -/
lemma centerAlgLaurentHom_liftScalar {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (μ : LaurentNC K) :
    centerAlgLaurentHom (K := K) (B := B)
      (liftScalarLaurent (B := Subalgebra.center K B) μ) =
    liftScalarLaurent (B := B) μ := by
  ext n
  rfl

/-- Helper: rearrange `1 = μ * (f * fq * Γ)` to `1 = (μ * Γ) * f * fq` when `Γ` is central,
keeping `Γ` opaque so Lean does not unfold 4x4 matrix traces during rewriting. -/
private lemma singlet_rearrange_central {R : Type*} [Ring R]
    {μ f fq Γ : LaurentNC R} (hΓ : IsCentralSeries Γ)
    (h : (1 : LaurentNC R) = μ * (f * fq * Γ)) :
    (1 : LaurentNC R) = (μ * Γ) * f * fq := by
  have hΓc : Γ ∈ Subring.center (LaurentNC R) :=
    mem_center_iff_isCentralSeries.mpr hΓ
  have hcomm : f * fq * Γ = Γ * f * fq := by
    calc f * fq * Γ = Γ * (f * fq) := Subring.mem_center_iff.mp hΓc (f * fq)
      _ = Γ * f * fq := (mul_assoc _ _ _).symm
  rw [hcomm] at h
  calc (1 : LaurentNC R) = μ * (Γ * f * fq) := h
    _ = μ * (Γ * (f * fq)) := by rw [mul_assoc Γ f fq]
    _ = (μ * Γ) * (f * fq) := (mul_assoc μ Γ (f * fq)).symm
    _ = (μ * Γ) * f * fq := (mul_assoc (μ * Γ) f fq).symm

/-- **Theorem 1 (Spin-1/2 Universal K-Matrix Evaluation; BGL Conjecture 3.1)**:
Under the universal-existence hypothesis over any field `K` containing a square root `r_0`
of `F_0⁻¹`:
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
        μZ * f * scaleArg p.q p.q_ne_zero f * ΓZ = 1 ↔ f = ν ∨ f = -ν) := by
  -- Step 1: Counit normalization `e = 1`.
  have he1 : S.counitEval = 1 :=
    counit_eq_one S.terwilliger S.UK_ne_zero S.counit_central S.counit_idem S.counit_fix
  -- Step 2: Central scalar factorization `Kbold = f • K0`.
  obtain ⟨hK0inv, ⟨fZ, hfZ_eq, _⟩⟩ :=
    central_scalar_factorization p S.terwilliger S.K0_isPowerSeries S.K0_coeff_zero
      S.K0_intertwine_0 S.K0_intertwine_1 S.Kbold_intertwine_0 S.Kbold_intertwine_1
  -- Step 3: Form `F = μ_{1/2}(q u^2) Γ(u)` in `Z(B)[[u⁻²]]` and compute its constant term `F_0`.
  let μZ : LaurentNC (Subalgebra.center K S.B) :=
    liftScalarLaurent (B := Subalgebra.center K S.B) (muHalfQU2 p)
  let ΓZ : LaurentNC (Subalgebra.center K S.B) :=
    liftToCenterAlg K (quantumDet p S.K0) S.gamma_central
  let FZ : LaurentNC (Subalgebra.center K S.B) := μZ * ΓZ
  have hFB : centerAlgLaurentHom FZ =
      liftScalarLaurent (B := S.B) (muHalfQU2 p) * quantumDet p S.K0 := by
    simp only [FZ, μZ, ΓZ, map_mul, centerAlgLaurentHom_liftScalar,
      centerAlgLaurentHom_liftToCenterAlg]
  obtain ⟨hFB_even, hFB_zero⟩ :=
    F_isEvenPowerSeries_and_coeff_zero p S.K0_isPowerSeries S.K0_coeff_zero S.gamma_even
      (fun _ hn => muHalfQU2_coeff_lt p hn) (muHalfQU2_coeff_two p) (muHalfQU2_isEven p)
  have hFZ_even : IsEvenPowerSeries FZ := by
    constructor
    · intro n hn
      apply Subtype.ext
      have h := hFB_even.1 n hn
      rwa [← hFB, centerAlgLaurentHom_coeff] at h
    · intro n hn
      apply Subtype.ext
      have h := hFB_even.2 n hn
      rwa [← hFB, centerAlgLaurentHom_coeff] at h
  have hFZ_zero : FZ.coeff 0 = algebraMap K (Subalgebra.center K S.B) p.F0 := by
    apply Subtype.ext
    rw [← centerAlgLaurentHom_coeff, hFB]
    exact hFB_zero
  -- Step 4: Restrict the singlet coproduct relation using `Kbold = f • K0` and the flip lemma.
  have hscale_Kbold : matScaleArg p.q p.q_ne_zero S.Kbold =
      (scaleArg p.q p.q_ne_zero (centerAlgLaurentHom fZ)) •
        matScaleArg p.q p.q_ne_zero S.K0 := by
    rw [hfZ_eq]
    apply Matrix.ext
    intro i j
    simp only [matScaleArg_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  have hsinglet_B : (1 : LaurentNC S.B) =
      (liftScalarLaurent (B := S.B) (muHalfQU2 p) * quantumDet p S.K0) *
        centerAlgLaurentHom fZ * scaleArg p.q p.q_ne_zero (centerAlgLaurentHom fZ) := by
    have hcop := S.Kbold_singlet_coproduct
    rw [he1, HahnSeries.C_one, hscale_Kbold, hfZ_eq, leg1_smul, leg2_smul] at hcop
    have hf_cent : IsCentralSeries (centerAlgLaurentHom fZ) :=
      centerAlgLaurentHom_isCentral fZ
    have hfq_cent : IsCentralSeries (scaleArg p.q p.q_ne_zero (centerAlgLaurentHom fZ)) := by
      rw [← centerAlgLaurentHom_scaleArg]
      exact centerAlgLaurentHom_isCentral _
    rw [singletContract_mul_central hf_cent hfq_cent,
      ← quantumDet_eq_opposite_singlet p S.K0_reflection] at hcop
    exact singlet_rearrange_central S.gamma_central hcop
  have hfZ_sol_FZ : FZ * fZ * scaleArg p.q p.q_ne_zero fZ = 1 := by
    apply centerAlgLaurentHom_injective (K := K) (B := S.B)
    rw [map_mul, map_mul, map_one, hFB, centerAlgLaurentHom_scaleArg]
    exact hsinglet_B.symm
  -- Step 5: Exact two-solution classification in `Z(B)((u⁻¹))` (Lemma 3.4).
  obtain ⟨ν₀, hν₀_even, hν₀_inv, hν₀_sol, hν₀_ne_neg, hν₀_all⟩ :=
    norm_eq_exact_two_solutions p S.terwilliger.centerEquiv hFZ_even hFZ_zero p.F0_ne_zero hr0_sq
  have hfZ_choice : fZ = ν₀ ∨ fZ = -ν₀ := (hν₀_all fZ).mp hfZ_sol_FZ
  have hcomm_eq : ∀ f : LaurentNC (Subalgebra.center K S.B),
      μZ * f * scaleArg p.q p.q_ne_zero f * ΓZ = FZ * f * scaleArg p.q p.q_ne_zero f := by
    intro f
    simp only [FZ]
    ring
  have hfZ_even : IsEvenPowerSeries fZ := by
    rcases hfZ_choice with rfl | rfl
    · exact hν₀_even
    · exact isEvenPowerSeries_neg hν₀_even
  have hfZ_inv : ∃ νinv : LaurentNC (Subalgebra.center K S.B),
      IsEvenPowerSeries νinv ∧ fZ * νinv = 1 ∧ νinv * fZ = 1 := by
    rcases hν₀_inv with ⟨ν₀inv, hν₀inv_even, h1, h2⟩
    rcases hfZ_choice with rfl | rfl
    · exact ⟨ν₀inv, hν₀inv_even, h1, h2⟩
    · refine ⟨-ν₀inv, isEvenPowerSeries_neg hν₀inv_even, ?_, ?_⟩
      · exact (neg_mul_neg ν₀ ν₀inv).trans h1
      · exact (neg_mul_neg ν₀inv ν₀).trans h2
  have hfZ_ne_neg : fZ ≠ -fZ := by
    rcases hfZ_choice with rfl | rfl
    · exact hν₀_ne_neg
    · intro h
      exact hν₀_ne_neg (neg_inj.mp h)
  refine ⟨he1, hK0inv, fZ, hfZ_even, hfZ_inv, hfZ_eq, ?_, hfZ_ne_neg, ?_⟩
  · dsimp only
    rw [hcomm_eq fZ]
    exact hfZ_sol_FZ
  · intro f
    dsimp only
    rw [hcomm_eq f]
    refine (hν₀_all f).trans ?_
    rcases hfZ_choice with rfl | rfl
    · exact Iff.rfl
    · constructor
      · rintro (rfl | rfl)
        · exact Or.inr (neg_neg f).symm
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (neg_neg ν₀)

/-- **Theorem 1 over `ℂ` (`BGL Conjecture 3.1`)**: over the complex numbers, the square root
`r_0^2 = F_0⁻¹` exists automatically by algebraic closure (`IsAlgClosed ℂ`). -/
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
        μZ * f * scaleArg p.q p.q_ne_zero f * ΓZ = 1 ↔ f = ν ∨ f = -ν) := by
  obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_pow_nat_eq (p.F0⁻¹) (by norm_num : 0 < 2)
  exact theorem_1_bgl_conjecture_3_1 p S hr0

/-! ## 2. All-Spin Fusion Factorization and Evaluated Coaction Identity (Corollary 2) -/

/-- Recursive all-spin fusion hierarchy (BGL Corollary 3.2; LBG Conjecture 6.1, Eqs. (6.1)-(6.3)).
Index `n : ℕ` corresponds to spin `j = (n + 1)/2` (`n = 0` is spin `1/2`, `n = 1` is spin `1`, ...).
At each step `n ↦ n + 1`, fusion combines the spin-`(n + 1)/2` operator and a spectrally shifted
spin-`1/2` operator, pulling out the central Laurent scalars and an invertible even scalar fused
R-normalization factor `fusionScalar n ∈ K[[u⁻²]]^\times`. -/
structure FusionHierarchy {K : Type*} [Field K] {p : QOnsagerParams K}
    (S : UniversalKSetup p) where
  OpSpace : ℕ → Type
  [addCommGroupOp : ∀ n, AddCommGroup (OpSpace n)]
  [moduleOp : ∀ n, Module (LaurentNC (Subalgebra.center K S.B)) (OpSpace n)]
  KboldSpin : ∀ n, OpSpace n
  K0Spin : ∀ n, OpSpace n
  fusionScalar : ℕ → LaurentNC K
  fusionScalar_even : ∀ n, IsEvenPowerSeries (fusionScalar n)
  fusionScalar_unit0 : ∀ n, (fusionScalar n).coeff 0 ≠ 0
  base_step : ∀ f : LaurentNC (Subalgebra.center K S.B),
    S.Kbold = (centerAlgLaurentHom f) • S.K0 → KboldSpin 0 = f • K0Spin 0
  fusion_step : ∀ (n : ℕ) (f_n f_half : LaurentNC (Subalgebra.center K S.B)),
    KboldSpin n = f_n • K0Spin n →
    S.Kbold = (centerAlgLaurentHom f_half) • S.K0 →
    KboldSpin (n + 1) =
      (liftScalarLaurent (B := Subalgebra.center K S.B) (fusionScalar n) *
        f_n * scaleArg (p.q ^ (n + 1)) (pow_ne_zero (n + 1) p.q_ne_zero) f_half) •
      K0Spin (n + 1)

attribute [instance] FusionHierarchy.addCommGroupOp FusionHierarchy.moduleOp

/-- Recursive central normalization series `ν^{(j)}(u)` for spin `j = (n + 1)/2`. -/
def fusedNu {K : Type*} [Field K] {p : QOnsagerParams K} {S : UniversalKSetup p}
    (H : FusionHierarchy S) (ν : LaurentNC (Subalgebra.center K S.B)) :
    ℕ → LaurentNC (Subalgebra.center K S.B)
  | 0 => ν
  | n + 1 =>
    liftScalarLaurent (B := Subalgebra.center K S.B) (H.fusionScalar n) *
      fusedNu H ν n * scaleArg (p.q ^ (n + 1)) (pow_ne_zero (n + 1) p.q_ne_zero) ν

/-- All-spin fusion propagation: given spin-1/2 factorization `Kbold = ν • K0` with
`ν ∈ Z(B)[[u⁻²]]^\times`, every spin `j = (n + 1)/2` factorizes as
`Kbold^{(j)}(u) = ν^{(j)}(u) K^{(j)}(u)` with `ν^{(j)}(u) ∈ Z(B)[[u⁻²]]^\times`. -/
theorem all_spin_fusion_induction {K : Type*} [Field K] {p : QOnsagerParams K}
    {S : UniversalKSetup p} (H : FusionHierarchy S)
    {ν : LaurentNC (Subalgebra.center K S.B)}
    (hν_even : IsEvenPowerSeries ν)
    (hν_inv : ∃ νinv, IsEvenPowerSeries νinv ∧ ν * νinv = 1 ∧ νinv * ν = 1)
    (hKbold : S.Kbold = (centerAlgLaurentHom ν) • S.K0) :
    ∀ n : ℕ,
      IsEvenPowerSeries (fusedNu H ν n) ∧
      (∃ inv, IsEvenPowerSeries inv ∧ fusedNu H ν n * inv = 1 ∧ inv * fusedNu H ν n = 1) ∧
      H.KboldSpin n = (fusedNu H ν n) • H.K0Spin n := by
  intro n
  induction n with
  | zero =>
    exact ⟨hν_even, hν_inv, H.base_step ν hKbold⟩
  | succ m ih =>
    rcases ih with ⟨hm_even, ⟨hm_inv, hm_inv_even, hm1, hm2⟩, hm_eq⟩
    rcases hν_inv with ⟨νinv, hνinv_even, hν1, hν2⟩
    let s : LaurentNC (Subalgebra.center K S.B) :=
      liftScalarLaurent (B := Subalgebra.center K S.B) (H.fusionScalar m)
    have hs_even : IsEvenPowerSeries s := by
      constructor
      · intro k hk; simp [s, (H.fusionScalar_even m).1 k hk]
      · intro k hk; simp [s, (H.fusionScalar_even m).2 k hk]
    have hs_unit0 : IsUnit (s.coeff 0) := by
      rw [show s.coeff 0 = algebraMap K (Subalgebra.center K S.B) ((H.fusionScalar m).coeff 0) from rfl]
      exact (IsUnit.mk0 _ (H.fusionScalar_unit0 m)).map _
    obtain ⟨sinv, ⟨hsinv_even, hs1, hs2⟩, _⟩ := evenPowerSeries_exists_inv hs_even hs_unit0
    let c : K := p.q ^ (m + 1)
    have hc : c ≠ 0 := pow_ne_zero (m + 1) p.q_ne_zero
    let νshift := scaleArg c hc ν
    let νshift_inv := scaleArg c hc νinv
    have hshift_even : IsEvenPowerSeries νshift :=
      ⟨isPowerSeries_scaleArg c hc hν_even.1, isEvenSeries_scaleArg c hc hν_even.2⟩
    have hshift_inv_even : IsEvenPowerSeries νshift_inv :=
      ⟨isPowerSeries_scaleArg c hc hνinv_even.1, isEvenSeries_scaleArg c hc hνinv_even.2⟩
    have hshift1 : νshift * νshift_inv = 1 := by
      rw [← map_mul, hν1, map_one]
    have hshift2 : νshift_inv * νshift = 1 := by
      rw [← map_mul, hν2, map_one]
    refine ⟨isEvenPowerSeries_mul (isEvenPowerSeries_mul hs_even hm_even) hshift_even,
      ⟨νshift_inv * hm_inv * sinv,
        isEvenPowerSeries_mul (isEvenPowerSeries_mul hshift_inv_even hm_inv_even) hsinv_even,
        ?_, ?_⟩,
      H.fusion_step m (fusedNu H ν m) ν hm_eq hKbold⟩
    · change s * fusedNu H ν m * νshift * (νshift_inv * hm_inv * sinv) = 1
      calc s * fusedNu H ν m * νshift * (νshift_inv * hm_inv * sinv)
          = s * (fusedNu H ν m * ((νshift * νshift_inv) * hm_inv)) * sinv := by ring
        _ = s * (fusedNu H ν m * hm_inv) * sinv := by rw [hshift1, one_mul]
        _ = s * sinv := by rw [hm1, mul_one]
        _ = 1 := hs1
    · change νshift_inv * hm_inv * sinv * (s * fusedNu H ν m * νshift) = 1
      calc νshift_inv * hm_inv * sinv * (s * fusedNu H ν m * νshift)
          = νshift_inv * (hm_inv * ((sinv * s) * fusedNu H ν m)) * νshift := by ring
        _ = νshift_inv * (hm_inv * fusedNu H ν m) * νshift := by rw [hs2, one_mul]
        _ = νshift_inv * νshift := by rw [hm2, mul_one]
        _ = 1 := hshift2

/-- Mapping a Laurent series over `B` through a ring homomorphism `φ : B →+* A`. -/
def mapLaurent {B A : Type*} [Ring B] [Ring A] (φ : B →+* A) :
    LaurentNC B →+* LaurentNC A where
  toFun f := f.map φ.toZeroHom
  map_zero' := by ext; simp
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_add' x y := by ext n; simp
  map_mul' x y := HahnSeries.map_mul φ.toNonUnitalRingHom

/-- Mapping a 2x2 Laurent matrix over `B` through `φ : B →+* A`. -/
def mapLaurentMat {B A : Type*} [Ring B] [Ring A] (φ : B →+* A) :
    Matrix (Fin 2) (Fin 2) (LaurentNC B) →+* Matrix (Fin 2) (Fin 2) (LaurentNC A) :=
  (mapLaurent φ).mapMatrix

/-- Scalar Laurent factor `u^2 q + u^{-2} q⁻¹` appearing in LBG Lemma 5.12 and Eq. (6.4). -/
def coactionScaleFactor {K : Type*} [Field K] (p : QOnsagerParams K) : LaurentNC K :=
  HahnSeries.single (-2 : ℤ) p.q + HahnSeries.single (2 : ℤ) p.q⁻¹

lemma coactionScaleFactor_isUnit {K : Type*} [Field K] (p : QOnsagerParams K) :
    IsUnit (coactionScaleFactor p) := by
  have hord : (coactionScaleFactor p).order = -2 := by
    apply le_antisymm
    · apply HahnSeries.order_le_of_coeff_ne_zero
      have hne : (-2 : ℤ) ≠ 2 := by omega
      simp [coactionScaleFactor, HahnSeries.coeff_single_of_ne hne, p.q_ne_zero]
    · have hne0 : coactionScaleFactor p ≠ 0 := by
        intro h0
        have hc := congrArg (fun s : LaurentNC K => s.coeff (-2)) h0
        have hne : (-2 : ℤ) ≠ 2 := by omega
        simp [coactionScaleFactor, HahnSeries.coeff_single_of_ne hne] at hc
        exact p.q_ne_zero hc
      rw [HahnSeries.le_order_iff_forall hne0]
      intro n hn
      have h1 : n ≠ -2 := by omega
      have h2 : n ≠ 2 := by omega
      simp [coactionScaleFactor, HahnSeries.coeff_single_of_ne h1,
        HahnSeries.coeff_single_of_ne h2]
  have hlead : (coactionScaleFactor p).leadingCoeff = p.q := by
    rw [HahnSeries.leadingCoeff_eq, hord]
    have hne : (-2 : ℤ) ≠ 2 := by omega
    simp [coactionScaleFactor, HahnSeries.coeff_single_of_ne hne]
  apply laurent_isUnit_of_leadingCoeff_isUnit
  rw [hlead]
  exact IsUnit.mk0 p.q p.q_ne_zero

/-- Evaluated coaction setup for Corollary 2(ii) (LBG Conjecture 6.1, Eq. (6.4)):
a target noncommutative `K`-algebra `A` (modeling `B ⊗ U_q(sl_2)`), left-leg inclusion `ι₁`,
evaluated coaction `δ_w : B →ₐ[K] A`, Lax matrices `L_0(u/w)` and `L_0(u w)` with invertible
leading matrix coefficients (diagonal half-Cartan factors), and the evaluated `(K2)` and
LBG Lemma 5.12 identities. No centrality assumption on `δ_w(ν(u))` is made. -/
structure CoactionSetup {K : Type*} [Field K] {p : QOnsagerParams K}
    (S : UniversalKSetup p) where
  A : Type
  [ringA : Ring A]
  [algA : Algebra K A]
  ι₁ : S.B →ₐ[K] A
  δw : S.B →ₐ[K] A
  L_minus : Matrix (Fin 2) (Fin 2) (LaurentNC A)
  L_plus : Matrix (Fin 2) (Fin 2) (LaurentNC A)
  L_minus_lead_unit : IsUnit (matrixLaurentEquiv L_minus).leadingCoeff
  L_plus_lead_unit : IsUnit (matrixLaurentEquiv L_plus).leadingCoeff
  rhsScalar : LaurentNC A
  K2_eval :
    mapLaurentMat δw.toRingHom S.Kbold =
      rhsScalar • (L_minus * mapLaurentMat ι₁.toRingHom S.K0 * L_plus)
  lbg_lemma_5_12 :
    liftScalarLaurent (B := A) (coactionScaleFactor p) • mapLaurentMat δw.toRingHom S.K0 =
      L_minus * mapLaurentMat ι₁.toRingHom S.K0 * L_plus

attribute [instance] CoactionSetup.ringA CoactionSetup.algA

/-- **Corollary 2(ii) (Evaluated Coaction Identity; LBG Conjecture 6.1, Eq. (6.4))**:
Comparing evaluated `(K2)` with LBG Lemma 5.12 and right-cancelling the invertible Laurent
matrix product `L_0(u/w) K_0(u) L_0(u w)` (without assuming centrality of `δ_w(ν(u))`) yields
`δ_w(ν(u)) = (u^2 q + u^{-2} q⁻¹) · rhsScalar`. -/
theorem evaluated_coaction_nu {K : Type*} [Field K] {p : QOnsagerParams K}
    {S : UniversalKSetup p} (C : CoactionSetup S)
    {ν : LaurentNC (Subalgebra.center K S.B)}
    (hKbold : S.Kbold = (centerAlgLaurentHom ν) • S.K0) :
    IsUnit (C.L_minus * mapLaurentMat C.ι₁.toRingHom S.K0 * C.L_plus) ∧
    mapLaurent C.δw.toRingHom (centerAlgLaurentHom ν) =
      liftScalarLaurent (B := C.A) (coactionScaleFactor p) * C.rhsScalar := by
  -- Invertibility of `L_minus`, `K_0`, and `L_plus` in `M_2(A((u⁻¹)))`.
  have hLminus_unit : IsUnit C.L_minus :=
    mat_laurent_isUnit_of_leadingCoeff_isUnit C.L_minus_lead_unit
  have hLplus_unit : IsUnit C.L_plus :=
    mat_laurent_isUnit_of_leadingCoeff_isUnit C.L_plus_lead_unit
  obtain ⟨K0inv, ⟨_, hK0_r, hK0_l⟩, _⟩ :=
    K0_exists_powerSeries_inv p S.K0_isPowerSeries S.K0_coeff_zero
  have hK0_unit : IsUnit (mapLaurentMat C.ι₁.toRingHom S.K0) := by
    refine ⟨⟨mapLaurentMat C.ι₁.toRingHom S.K0, mapLaurentMat C.ι₁.toRingHom K0inv, ?_, ?_⟩, rfl⟩
    · rw [← map_mul, hK0_r, map_one]
    · rw [← map_mul, hK0_l, map_one]
  let M : Matrix (Fin 2) (Fin 2) (LaurentNC C.A) :=
    C.L_minus * mapLaurentMat C.ι₁.toRingHom S.K0 * C.L_plus
  have hM_unit : IsUnit M := (hLminus_unit.mul hK0_unit).mul hLplus_unit
  refine ⟨hM_unit, ?_⟩
  let δν : LaurentNC C.A := mapLaurent C.δw.toRingHom (centerAlgLaurentHom ν)
  let cA : LaurentNC C.A := liftScalarLaurent (B := C.A) (coactionScaleFactor p)
  have hcA_cent : ∀ x : LaurentNC C.A, cA * x = x * cA := by
    intro x
    have hc_mem : cA ∈ Subring.center (LaurentNC C.A) := by
      rw [mem_center_iff_isCentralSeries]
      intro n
      rw [Subring.mem_center_iff]
      intro a
      exact (Algebra.commutes _ a).symm
    exact (Subring.mem_center_iff.mp hc_mem x).symm
  -- Apply `mapLaurentMat δw` to `Kbold = ν • K0`, keeping `δ_w(ν)` strictly on the LEFT.
  have hLHS : mapLaurentMat C.δw.toRingHom S.Kbold =
      δν • mapLaurentMat C.δw.toRingHom S.K0 := by
    rw [hKbold]
    apply Matrix.ext
    intro i j
    change mapLaurent C.δw.toRingHom (centerAlgLaurentHom ν * S.K0 i j) =
      δν * mapLaurent C.δw.toRingHom (S.K0 i j)
    rw [map_mul]
  -- Multiply both forms of `mapLaurentMat δw Kbold` by the central scalar `cA`.
  have hmat_eq : (δν • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC C.A))) * M =
      ((cA * C.rhsScalar) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC C.A))) * M := by
    have hsmul_one : ∀ (s : LaurentNC C.A) (X : Matrix (Fin 2) (Fin 2) (LaurentNC C.A)),
        (s • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC C.A))) * X = s • X := by
      intro s X
      apply Matrix.ext
      intro i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    rw [hsmul_one, hsmul_one]
    calc δν • M
        = δν • (cA • mapLaurentMat C.δw.toRingHom S.K0) := by
            rw [show M = cA • mapLaurentMat C.δw.toRingHom S.K0 from C.lbg_lemma_5_12.symm]
      _ = (δν * cA) • mapLaurentMat C.δw.toRingHom S.K0 := by
          apply Matrix.ext; intro i j; simp [mul_assoc]
      _ = (cA * δν) • mapLaurentMat C.δw.toRingHom S.K0 := by rw [← hcA_cent δν]
      _ = cA • (δν • mapLaurentMat C.δw.toRingHom S.K0) := by
          apply Matrix.ext; intro i j; simp [mul_assoc]
      _ = cA • mapLaurentMat C.δw.toRingHom S.Kbold := by rw [← hLHS]
      _ = cA • (C.rhsScalar • M) := by rw [C.K2_eval]
      _ = (cA * C.rhsScalar) • M := by
          apply Matrix.ext; intro i j; simp [mul_assoc]
  -- Right-cancel the invertible matrix `M`.
  rcases hM_unit with ⟨uM, huM⟩
  have hcancel : δν • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC C.A)) =
      (cA * C.rhsScalar) • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC C.A)) := by
    have h := congrArg (· * (↑uM⁻¹ : Matrix (Fin 2) (Fin 2) (LaurentNC C.A))) hmat_eq
    simpa only [mul_assoc, ← huM, Units.mul_inv, mul_one] using h
  have h00 := congrFun (congrFun hcancel 0) 0
  simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h00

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
          liftScalarLaurent (B := C.A) (coactionScaleFactor p) * C.rhsScalar) := by
  obtain ⟨_, _, ν, hν_even, hν_inv, hKbold, _, _, _⟩ :=
    theorem_1_bgl_conjecture_3_1 p S hr0_sq
  exact ⟨ν, hν_even, hν_inv, hKbold,
    all_spin_fusion_induction H hν_even hν_inv hKbold,
    evaluated_coaction_nu C hKbold⟩

/-! ## 3. Concrete Verified Controls and Non-Vacuity Witnesses -/

/-- Any rational number `r > 1` is not a root of unity (`r^m ≠ 1` for all `m ≠ 0`). -/
lemma rat_gt_one_not_root_of_unity {r : ℚ} (hr : 1 < r) :
    ∀ m : ℤ, m ≠ 0 → r ^ m ≠ 1 := by
  intro m hm hpow
  cases m with
  | ofNat n =>
    have hn : 0 < n := Nat.pos_of_ne_zero (Int.ofNat_ne_zero.mp hm)
    have hgt : (1 : ℚ) < r ^ n := one_lt_pow₀ hr (Nat.ne_of_gt hn)
    change r ^ (n : ℤ) = 1 at hpow
    rw [zpow_natCast] at hpow
    linarith
  | negSucc n =>
    have hgt : (1 : ℚ) < r ^ (n + 1) := one_lt_pow₀ hr (Nat.succ_ne_zero n)
    rw [zpow_negSucc] at hpow
    have hpos : (0 : ℚ) < r ^ (n + 1) := by linarith
    have hlt : (r ^ (n + 1))⁻¹ < 1 := (inv_lt_one₀ hpos).mpr hgt
    linarith

/-- Concrete rational parameters at `(q, q^{1/2}, k_+, k_-) = (4, 2, -1/7, 3/5)` from Table 2. -/
def ratParams4Pos : QOnsagerParams ℚ where
  q := 4
  qhalf := 2
  kp := -1 / 7
  km := 3 / 5
  two_ne_zero := by norm_num
  q_ne_zero := by norm_num
  qhalf_sq := by norm_num
  q_not_root_of_unity := rat_gt_one_not_root_of_unity (by norm_num)
  kp_ne_zero := by norm_num
  km_ne_zero := by norm_num

/-- Concrete rational parameters at `(q, q^{1/2}, k_+, k_-) = (4, -2, -1/7, 3/5)` (negative root). -/
def ratParams4Neg : QOnsagerParams ℚ where
  q := 4
  qhalf := -2
  kp := -1 / 7
  km := 3 / 5
  two_ne_zero := by norm_num
  q_ne_zero := by norm_num
  qhalf_sq := by norm_num
  q_not_root_of_unity := rat_gt_one_not_root_of_unity (by norm_num)
  kp_ne_zero := by norm_num
  km_ne_zero := by norm_num

/-- **Control 1**: Exact rational values of `ρ`, `F_0` for both signs of `q^{1/2}` at `q = 4`,
and verification that omitting `(q + q⁻¹)` in `K_{0,const}` scales `F_0` by `(q + q⁻¹)^2 = 289/16`. -/
theorem control_rat_params_F0 :
    ratParams4Pos.rho = -867 / 560 ∧
    ratParams4Pos.F0 = 578 / 2625 ∧
    ratParams4Neg.F0 = -578 / 2625 ∧
    (ratParams4Pos.q + ratParams4Pos.q⁻¹) ^ 2 = 289 / 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [ratParams4Pos, ratParams4Neg, QOnsagerParams.rho, QOnsagerParams.F0] <;>
    norm_num

/-- **Control 2**: Concrete noncommuting one-site image `W_0, W_1 ∈ M_2(ℚ)` at `q = 4, w = 5/3`
from Section 5.2 of the manuscript (`[W_0, W_1] ≠ 0`), confirming genuine noncommutativity
of the coefficient ring `B` and the trace-vanishing identity `tr([X, E]) = 0`. -/
theorem control_noncomm_W0_W1_witness :
    let W0 : Matrix (Fin 2) (Fin 2) ℚ := !![4, -3 / 35; 1, 1 / 4]
    let W1 : Matrix (Fin 2) (Fin 2) ℚ := !![-1 / 6, -5 / 21; 9 / 25, -8 / 3]
    let X : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ) := !![W0, W1; W1, W0]
    W0 * W1 ≠ W1 * W0 ∧
    Matrix.trace (X * liftMat (B := Matrix (Fin 2) (Fin 2) ℚ) (matE ℚ) -
      liftMat (B := Matrix (Fin 2) (Fin 2) ℚ) (matE ℚ) * X) = 0 := by
  intro W0 W1 X
  refine ⟨?_, trace_comm_liftMat_eq_zero X (matE ℚ)⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [W0, W1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
  norm_num at h00

/-- **Control 3**: Opposite-coproduct singlet invariance at ratio `w_1 / w_2 = q⁻¹` (both signs
of `q^{1/2}` at `q = 4`) and failure at the reversed ratio `w_1 / w_2 = q`. -/
theorem control_singlet_ratio_rat :
    let w2 : ℚ := 7 / 5
    (deltaOpCartan0 ratParams4Pos *ᵥ singletVec ℚ = singletVec ℚ ∧
     deltaOpE0 ratParams4Pos (ratParams4Pos.q⁻¹ * w2) w2 *ᵥ singletVec ℚ = 0 ∧
     deltaOpF0 ratParams4Pos (ratParams4Pos.q⁻¹ * w2) w2 *ᵥ singletVec ℚ = 0 ∧
     deltaOpE1 ratParams4Pos (ratParams4Pos.q⁻¹ * w2) w2 *ᵥ singletVec ℚ = 0 ∧
     deltaOpF1 ratParams4Pos (ratParams4Pos.q⁻¹ * w2) w2 *ᵥ singletVec ℚ = 0) ∧
    (deltaOpE0 ratParams4Neg (ratParams4Neg.q⁻¹ * w2) w2 *ᵥ singletVec ℚ = 0) ∧
    (deltaOpE0 ratParams4Pos (ratParams4Pos.q * w2) w2 *ᵥ singletVec ℚ ≠ 0) := by
  have hw2 : (7 / 5 : ℚ) ≠ 0 := by norm_num
  have hpos := deltaOp_singlet_trivial ratParams4Pos hw2
  have hneg := deltaOp_singlet_trivial ratParams4Neg hw2
  have hrev := deltaOp_singlet_reversed_fails ratParams4Pos hw2
  exact ⟨⟨hpos.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2.1, hpos.2.2.2.2.2⟩, hneg.2.2.1, hrev⟩

/-- Rational coefficient sequence of `F(u) / F_0` through `u^{-6}` at the canonical-character
point `q = 2`, `(ε_+, ε_-, k_+, k_-) = (1, 1/3, 1/2, 1/5)` from Section 5.1 of the manuscript. -/
def canonFSeq : ℕ → ℚ
  | 0 => 1
  | 2 => -133 / 80
  | 4 => -214481 / 108800
  | 6 => -75176017 / 113152000
  | _ => 0

/-- Canonical-character normalized series `F(u) / F_0` through `u^{-6}` at `q = 2`,
`(ε_+, ε_-, k_+, k_-) = (1, 1/3, 1/2, 1/5)` from Section 5.1 of the manuscript:
`1 - (133/80) u^{-2} - (214481/108800) u^{-4} - (75176017/113152000) u^{-6}`. -/
def canonFOverF0 : LaurentNC ℚ :=
  ofNatSeq canonFSeq

/-- Complex parameters at the manuscript's canonical-character point `q = 2`,
`(k_+, k_-) = (1/2, 1/5)` with `q^{1/2} = √2 ∈ ℂ`. -/
def q2ParamsComplex : QOnsagerParams ℂ where
  q := 2
  qhalf := Real.sqrt 2
  kp := 1 / 2
  km := 1 / 5
  two_ne_zero := by norm_num
  q_ne_zero := by norm_num
  qhalf_sq := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  q_not_root_of_unity := by
    intro m hm hpow
    have hrat : ((2 : ℚ) ^ m : ℂ) = 1 := by simpa using hpow
    have hq1 : (2 : ℚ) ^ m = 1 := by exact_mod_cast hrat
    exact rat_gt_one_not_root_of_unity (by norm_num : (1 : ℚ) < 2) m hm hq1
  kp_ne_zero := by norm_num
  km_ne_zero := by norm_num

/-- **Control 4 (Exact Low-Order Coefficients at `u^0, u^{-2}, u^{-4}, u^{-6}`)**:
1. Over `ℂ` at the manuscript's canonical-character point `q = 2`, `(ε_+, ε_-, k_+, k_-) = (1, 1/3, 1/2, 1/5)`,
   our general recursive solver `normSolSeq` produces the EXACT rational coefficients of Eq. (5.1)
   at orders `u^0, u^{-1}, u^{-2}, u^{-3}, u^{-4}, u^{-5}, u^{-6}`:
   `1, 0, 133/100, 0, 5838499/1445000, 0, 121843780233/12210250000`.
2. Explicit coefficients of `muHalfQU2` (Eq. (1.4)) at `q = 4, q^{1/2} = 2` at orders
   `u^{-2}, u^{-4}, u^{-6}`: `1/8, 0, 257/34816`. -/
theorem control_low_order_coefficients :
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
     (muHalfQU2 ratParams4Pos).coeff 6 = 257 / 34816) := by
  intro F_C seq
  have hFk : ∀ k : ℕ, F_C.coeff (k : ℤ) = (canonFSeq k : ℂ) := fun k => by
    rw [liftScalarLaurent_coeff, canonFOverF0, coeff_ofNatSeq_ofNat]
    rfl
  have hs0 : normSolSeq q2ParamsComplex F_C 1 1 0 = 1 := by simp [normSolSeq_zero]
  have hs1 : normSolSeq q2ParamsComplex F_C 1 1 1 = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, normSolSeq_succ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hFk,
      Nat.sub_self, zero_add, smul_eq_mul, canonFSeq, hs0]
    simp only [q2ParamsComplex]
    norm_num
  have hs2 : normSolSeq q2ParamsComplex F_C 1 1 2 = 133 / 100 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, normSolSeq_succ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hFk,
      Nat.reduceAdd, Nat.sub_self, Nat.sub_zero, zero_add,
      smul_eq_mul, canonFSeq, hs0, hs1]
    simp only [q2ParamsComplex]
    norm_num
  have hs3 : normSolSeq q2ParamsComplex F_C 1 1 3 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, normSolSeq_succ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hFk,
      Nat.reduceAdd, Nat.reduceSub, Nat.sub_self, Nat.sub_zero, zero_add,
      smul_eq_mul, canonFSeq, hs0, hs1, hs2]
    simp only [q2ParamsComplex]
    norm_num
  have hs4 : normSolSeq q2ParamsComplex F_C 1 1 4 = 5838499 / 1445000 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, normSolSeq_succ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hFk,
      Nat.reduceAdd, Nat.reduceSub, Nat.sub_self, Nat.sub_zero, zero_add,
      smul_eq_mul, canonFSeq, hs0, hs1, hs2, hs3]
    simp only [q2ParamsComplex]
    norm_num
  have hs5 : normSolSeq q2ParamsComplex F_C 1 1 5 = 0 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, normSolSeq_succ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hFk,
      Nat.reduceAdd, Nat.reduceSub, Nat.sub_self, Nat.sub_zero, zero_add,
      smul_eq_mul, canonFSeq, hs0, hs1, hs2, hs3, hs4]
    simp only [q2ParamsComplex]
    norm_num
  have hs6 : normSolSeq q2ParamsComplex F_C 1 1 6 = 121843780233 / 12210250000 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, normSolSeq_succ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hFk,
      Nat.reduceAdd, Nat.reduceSub, Nat.sub_self, Nat.sub_zero, zero_add,
      smul_eq_mul, canonFSeq, hs0, hs1, hs2, hs3, hs4, hs5]
    simp only [q2ParamsComplex]
    norm_num
  refine ⟨⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6⟩, ?_, ?_, ?_⟩
  · rw [muHalfQU2_coeff_two]
    simp [ratParams4Pos]
    norm_num
  · have heq : (4 : ℤ) = (2 : ℤ) + 2 := by omega
    rw [heq, muHalfQU2, HahnSeries.coeff_single_mul_add]
    have hc : (ofNatSeq (fun n => if n % 4 = 0 then expSeriesSeq (muHalfLogSeq ratParams4Pos) (n / 4) else 0)).coeff
        ((2 : ℕ) : ℤ) = 0 := by
      rw [coeff_ofNatSeq_ofNat]; norm_num
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, hc, mul_zero]
  · have heq : (6 : ℤ) = (4 : ℤ) + 2 := by omega
    rw [heq, muHalfQU2, HahnSeries.coeff_single_mul_add]
    have hc : (ofNatSeq (fun n => if n % 4 = 0 then expSeriesSeq (muHalfLogSeq ratParams4Pos) (n / 4) else 0)).coeff
        ((4 : ℕ) : ℤ) = expSeriesSeq (muHalfLogSeq ratParams4Pos) 1 := by
      rw [coeff_ofNatSeq_ofNat]; norm_num
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, hc, expSeriesSeq_succ, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero, expSeriesSeq_zero]
    simp [muHalfLogSeq, ratParams4Pos]
    norm_num

/-- Rational parameters `(q, q^{1/2}, k_+, k_-) = (4, 2, -15/17, 15/34)` calibrated so that
`F_0 = 1` over `ℚ` (providing a square root `r_0 = 1 ∈ ℚ` for our concrete non-vacuous model). -/
def ratParamsUnitF0 : QOnsagerParams ℚ where
  q := 4
  qhalf := 2
  kp := -15 / 17
  km := 15 / 34
  two_ne_zero := by norm_num
  q_ne_zero := by norm_num
  qhalf_sq := by norm_num
  q_not_root_of_unity := rat_gt_one_not_root_of_unity (by norm_num)
  kp_ne_zero := by norm_num
  km_ne_zero := by norm_num

lemma ratParamsUnitF0_F0 : ratParamsUnitF0.F0 = 1 := by
  simp [ratParamsUnitF0, QOnsagerParams.F0, QOnsagerParams.rho]
  norm_num

/-- Explicit scalar boundary current operator `K_0^{scalar}(u) ∈ M_2(ℚ[[u⁻¹]])`
corresponding to `(q + q⁻¹) u^{-2} K_{boundary}(u)` with `W_0 = ε_+, W_1 = ε_-`:
its constant term is `K_{0,const}` and it satisfies exact twisted intertwining, exact
reflection equation at `(u, u q)`, and exact even quantum determinant. -/
def scalarCurrentK0 (p : QOnsagerParams ℚ) (ep em : ℚ) :
    Matrix (Fin 2) (Fin 2) (LaurentNC ℚ) :=
  !![HahnSeries.single (1 : ℤ) ((p.q + p.q⁻¹) * ep) +
      HahnSeries.single (3 : ℤ) ((p.q + p.q⁻¹) * em),
     HahnSeries.single (0 : ℤ) (p.alpha * p.kp) -
      HahnSeries.single (4 : ℤ) (p.alpha * p.kp);
     HahnSeries.single (0 : ℤ) (p.alpha * p.km) -
      HahnSeries.single (4 : ℤ) (p.alpha * p.km),
     HahnSeries.single (1 : ℤ) ((p.q + p.q⁻¹) * em) +
      HahnSeries.single (3 : ℤ) ((p.q + p.q⁻¹) * ep)]

/-- Polynomial-evaluation helpers turning finite Laurent matrix identities over `ℚ` into
instantaneous `Polynomial ℚ` identities. -/
private lemma aeval_uInv_C_mul_X_pow (a : ℚ) (n : ℕ) :
    Polynomial.aeval (uInv : LaurentNC ℚ) (Polynomial.C a * Polynomial.X ^ n) =
      HahnSeries.single (n : ℤ) a := by
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have hC : algebraMap ℚ (LaurentNC ℚ) a = HahnSeries.single (0 : ℤ) a := by
    rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]
    rfl
  rw [hC]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, uInv, HahnSeries.single_mul_single, mul_one]
    congr 1

private lemma aeval_uInv_C (a : ℚ) :
    Polynomial.aeval (uInv : LaurentNC ℚ) (Polynomial.C a) = HahnSeries.single (0 : ℤ) a := by
  simpa using aeval_uInv_C_mul_X_pow a 0

private lemma uInv_pow_mul_single (m : ℕ) (k : ℤ) (a : ℚ) :
    (uInv : LaurentNC ℚ) ^ m * HahnSeries.single k a = HahnSeries.single (k + m) a := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_comm ((uInv : LaurentNC ℚ) ^ r), mul_assoc, ih, uInv,
      HahnSeries.single_mul_single, one_mul]
    rw [show (1 : ℤ) + (k + (r : ℤ)) = k + ((r + 1 : ℕ) : ℤ) by omega]

private lemma coeff_uInv_pow_mul (m : ℕ) (f : LaurentNC ℚ) (n : ℤ) :
    ((uInv : LaurentNC ℚ) ^ m * f).coeff n = f.coeff (n - m) := by
  have hu : (uInv : LaurentNC ℚ) ^ m = HahnSeries.single (m : ℤ) 1 := by
    have h := uInv_pow_mul_single m 0 1
    simpa [HahnSeries.C_apply] using h
  calc ((uInv : LaurentNC ℚ) ^ m * f).coeff n
      = (HahnSeries.single (m : ℤ) 1 * f).coeff ((n - m) + m) := by
        rw [hu]; congr 1; omega
    _ = f.coeff (n - m) := by rw [HahnSeries.coeff_single_mul_add, one_mul]

private lemma eq_of_uInv_pow_mul_eq (k : ℕ) {x y : LaurentNC ℚ}
    (h : (uInv : LaurentNC ℚ) ^ k * x = (uInv : LaurentNC ℚ) ^ k * y) : x = y := by
  have huv : (uVar : LaurentNC ℚ) ^ k * (uInv : LaurentNC ℚ) ^ k = 1 := by
    rw [← mul_pow, uVar_mul_uInv, one_pow]
  have h1 := congrArg ((uVar : LaurentNC ℚ) ^ k * ·) h
  simpa only [← mul_assoc, huv, one_mul] using h1

private lemma mat_eq_of_uInv_pow_smul_eq {ι : Type*} (k : ℕ)
    {A B : Matrix ι ι (LaurentNC ℚ)}
    (h : ((uInv : LaurentNC ℚ) ^ k) • A = ((uInv : LaurentNC ℚ) ^ k) • B) : A = B := by
  apply Matrix.ext
  intro i j
  exact eq_of_uInv_pow_mul_eq k (congrFun (congrFun h i) j)

private lemma scaleArg_neg_one_aeval_uInv (P : Polynomial ℚ) :
    scaleArg (-1 : ℚ) (by norm_num) (Polynomial.aeval (uInv : LaurentNC ℚ) P) =
      Polynomial.aeval (uInv : LaurentNC ℚ)
        (Polynomial.aeval (-Polynomial.X : Polynomial ℚ) P) := by
  have hX : scaleArg (-1 : ℚ) (by norm_num) (uInv : LaurentNC ℚ) = -(uInv : LaurentNC ℚ) := by
    ext n
    rw [scaleArg_coeff, HahnSeries.coeff_neg]
    by_cases h : n = 1
    · subst h; simp [uInv]
    · simp [uInv, HahnSeries.coeff_single_of_ne h]
  have hcomp :
      (scaleArg (-1 : ℚ) (by norm_num)).comp (Polynomial.aeval (uInv : LaurentNC ℚ)) =
      (Polynomial.aeval (uInv : LaurentNC ℚ)).comp
        (Polynomial.aeval (-Polynomial.X : Polynomial ℚ)) := by
    apply Polynomial.algHom_ext
    simp [hX]
  exact AlgHom.congr_fun hcomp P

private lemma eval_aeval_neg_X (P : Polynomial ℚ) (x : ℚ) :
    (Polynomial.aeval (-Polynomial.X : Polynomial ℚ) P).eval x = P.eval (-x) := by
  have hcomp :
      (Polynomial.aeval x).comp (Polynomial.aeval (-Polynomial.X : Polynomial ℚ)) =
      Polynomial.aeval (-x) := by
    apply Polynomial.algHom_ext
    simp
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using AlgHom.congr_fun hcomp P

/-- Concrete polynomial models for `control_nonvacuous_universal_model` at `ratParamsUnitF0`,
`ε_+ = 1`, `ε_- = 1/3`. -/
private def modelK0P : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
  !![Polynomial.C (17 / 4) * Polynomial.X + Polynomial.C (17 / 12) * Polynomial.X ^ 3,
     Polynomial.C (-1) - Polynomial.C (-1) * Polynomial.X ^ 4;
     Polynomial.C (1 / 2) - Polynomial.C (1 / 2) * Polynomial.X ^ 4,
     Polynomial.C (17 / 12) * Polynomial.X + Polynomial.C (17 / 4) * Polynomial.X ^ 3]

private def modelK0qP : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
  !![Polynomial.C (17 / 16) * Polynomial.X + Polynomial.C (17 / 768) * Polynomial.X ^ 3,
     Polynomial.C (-1) - Polynomial.C (-1 / 256) * Polynomial.X ^ 4;
     Polynomial.C (1 / 2) - Polynomial.C (1 / 512) * Polynomial.X ^ 4,
     Polynomial.C (17 / 48) * Polynomial.X + Polynomial.C (17 / 256) * Polynomial.X ^ 3]

private def modelRqu2P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Polynomial ℚ) :=
  Matrix.of fun a b =>
    if a = (0, 0) ∧ b = (0, 0) then Polynomial.C 16 - Polynomial.C (1 / 16) * Polynomial.X ^ 4
    else if a = (1, 1) ∧ b = (1, 1) then Polynomial.C 16 - Polynomial.C (1 / 16) * Polynomial.X ^ 4
    else if a = (0, 1) ∧ b = (0, 1) then Polynomial.C 4 - Polynomial.C (1 / 4) * Polynomial.X ^ 4
    else if a = (1, 0) ∧ b = (1, 0) then Polynomial.C 4 - Polynomial.C (1 / 4) * Polynomial.X ^ 4
    else if a = (0, 1) ∧ b = (1, 0) then Polynomial.C (15 / 4) * Polynomial.X ^ 2
    else if a = (1, 0) ∧ b = (0, 1) then Polynomial.C (15 / 4) * Polynomial.X ^ 2
    else 0

private def modelRqinvP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Polynomial ℚ) :=
  (RmatScalar ratParamsUnitF0 ratParamsUnitF0.q⁻¹).map Polynomial.C

private def modelPminusP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Polynomial ℚ) :=
  (projMinus ℚ).map Polynomial.C

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma model_eval_reflection (x : ℚ) :
    let evx := (Polynomial.evalRingHom x).mapMatrix
    evx (modelRqinvP * leg1 modelK0P * modelRqu2P * leg2 modelK0qP) =
      evx (leg2 modelK0qP * modelRqu2P * leg1 modelK0P * modelRqinvP) := by
  intro evx
  have hL : evx (modelRqinvP * leg1 modelK0P * modelRqu2P * leg2 modelK0qP) =
      (evx modelRqinvP * evx (leg1 modelK0P)) * (evx modelRqu2P * evx (leg2 modelK0qP)) := by
    simp only [map_mul, Matrix.mul_assoc]
  have hR : evx (leg2 modelK0qP * modelRqu2P * leg1 modelK0P * modelRqinvP) =
      (evx (leg2 modelK0qP) * evx modelRqu2P) * (evx (leg1 modelK0P) * evx modelRqinvP) := by
    simp only [map_mul, Matrix.mul_assoc]
  rw [hL, hR]
  let r0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := evx modelRqinvP
  have hr0_eq : r0 = (-15 / 2 : ℚ) • projMinus ℚ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [r0, evx, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
      modelRqinvP, Polynomial.eval_C]
    rw [RmatScalar_q_inv]
    simp only [Matrix.smul_apply, smul_eq_mul, ratParamsUnitF0]
    norm_num
  let k1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := evx (leg1 modelK0P)
  let rq : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := evx modelRqu2P
  let k2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := evx (leg2 modelK0qP)
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := r0 * k1
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := rq * k2
  let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := k2 * rq
  let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := k1 * r0
  change A * B = C * D
  apply Matrix.ext
  intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hA : ∀ a b, A a b = ∑ m : Fin 2 × Fin 2, r0 a m * k1 m b := fun a b => rfl
  have hB : ∀ a b, B a b = ∑ m : Fin 2 × Fin 2, rq a m * k2 m b := fun a b => rfl
  have hC : ∀ a b, C a b = ∑ m : Fin 2 × Fin 2, k2 a m * rq m b := fun a b => rfl
  have hD : ∀ a b, D a b = ∑ m : Fin 2 × Fin 2, k1 a m * r0 m b := fun a b => rfl
  rw [Matrix.mul_apply, Matrix.mul_apply]
  cases i₁ using fin2_cases <;> cases i₂ using fin2_cases <;>
    cases j₁ using fin2_cases <;> cases j₂ using fin2_cases <;>
    (simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hA, hB, hC, hD, hr0_eq, k1, rq, k2, evx,
      RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
      projMinus, flipP, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      modelK0P, modelK0qP, modelRqu2P, leg1, leg2, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
      Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_mul, add_zero,
      zero_add]
     ring)

private lemma model_reflection_poly :
    modelRqinvP * leg1 modelK0P * modelRqu2P * leg2 modelK0qP =
      leg2 modelK0qP * modelRqu2P * leg1 modelK0P * modelRqinvP := by
  apply Matrix.ext; intro a b
  apply Polynomial.funext; intro x
  exact congrFun (congrFun (model_eval_reflection x) a) b

private lemma model_qdet_even_poly :
    let Q_P : Polynomial ℚ :=
      Matrix.trace (modelPminusP * leg1 modelK0P * modelRqu2P * leg2 modelK0qP)
    Polynomial.aeval (-Polynomial.X : Polynomial ℚ) Q_P = Q_P := by
  intro Q_P
  apply Polynomial.funext; intro x
  rw [eval_aeval_neg_X]
  let evx (y : ℚ) :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Polynomial ℚ) →+*
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
    (Polynomial.evalRingHom y).mapMatrix
  have htr : ∀ y : ℚ, Q_P.eval y =
      Matrix.trace ((evx y modelPminusP * evx y (leg1 modelK0P)) *
        (evx y modelRqu2P * evx y (leg2 modelK0qP))) := by
    intro y
    have hm : evx y (modelPminusP * leg1 modelK0P * modelRqu2P * leg2 modelK0qP) =
        (evx y modelPminusP * evx y (leg1 modelK0P)) *
        (evx y modelRqu2P * evx y (leg2 modelK0qP)) := by
      simp only [map_mul, Matrix.mul_assoc]
    rw [← hm]
    simp only [Q_P, evx, Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply, Matrix.map_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_finsetSum]
  rw [htr (-x), htr x]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    evx, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
    modelPminusP, projMinus, flipP, leg1, leg2, modelK0P, modelK0qP, modelRqu2P,
    Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue,
    Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_mul, add_zero,
    zero_add]
  ring

private def modelEv : Polynomial ℚ →+* LaurentNC ℚ :=
  (Polynomial.aeval (uInv : LaurentNC ℚ)).toRingHom

private lemma modelEv_C (a : ℚ) : modelEv (Polynomial.C a) = HahnSeries.single (0 : ℤ) a :=
  aeval_uInv_C a

private lemma modelEv_X : modelEv Polynomial.X = (uInv : LaurentNC ℚ) :=
  Polynomial.aeval_X _

private lemma single_zero_mul_uInv_pow (a : ℚ) (n : ℕ) :
    HahnSeries.single (0 : ℤ) a * (uInv : LaurentNC ℚ) ^ n = HahnSeries.single (n : ℤ) a := by
  rw [mul_comm, uInv_pow_mul_single, zero_add]

private lemma uInv_pow_eq_single (n : ℕ) :
    (uInv : LaurentNC ℚ) ^ n = HahnSeries.single (n : ℤ) 1 := by
  have h := uInv_pow_mul_single n 0 1
  simpa [HahnSeries.C_apply] using h

private lemma modelEv_map_leg1 (M : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) :
    modelEv.mapMatrix (leg1 M) = leg1 (modelEv.mapMatrix M) := by
  apply Matrix.ext; intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h : i₂ = j₂ <;> simp [leg1, h]

private lemma modelEv_map_leg2 (M : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) :
    modelEv.mapMatrix (leg2 M) = leg2 (modelEv.mapMatrix M) := by
  apply Matrix.ext; intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h : i₁ = j₁ <;> simp [leg2, h]

private lemma model_K0_eq :
    scalarCurrentK0 ratParamsUnitF0 1 (1 / 3) = modelEv.mapMatrix modelK0P := by
  apply Matrix.ext; intro i j; ext n
  cases i using fin2_cases <;> cases j using fin2_cases <;>
    (simp [scalarCurrentK0, modelK0P, modelEv_C, modelEv_X, uInv,
      HahnSeries.coeff_single, QOnsagerParams.alpha, ratParamsUnitF0]
     split_ifs <;> first | omega | norm_num)

private lemma model_K0q_eq :
    matScaleArg ratParamsUnitF0.q ratParamsUnitF0.q_ne_zero
        (scalarCurrentK0 ratParamsUnitF0 1 (1 / 3)) =
      modelEv.mapMatrix modelK0qP := by
  apply Matrix.ext; intro i j; ext n
  cases i using fin2_cases <;> cases j using fin2_cases <;>
    (simp [scalarCurrentK0, modelK0qP, matScaleArg_apply, scaleArg_coeff,
      modelEv_C, modelEv_X, uInv, HahnSeries.coeff_single,
      QOnsagerParams.alpha, ratParamsUnitF0]
     split_ifs <;> subst_vars <;> first | omega | norm_num)

private lemma model_K0_int0 :
    scalarCurrentK0 ratParamsUnitF0 1 (1 / 3) * D0 ratParamsUnitF0 1 .uInv =
      D0 ratParamsUnitF0 1 .u * scalarCurrentK0 ratParamsUnitF0 1 (1 / 3) := by
  let D0u_P : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
    !![Polynomial.C 4 * Polynomial.X, Polynomial.C (-15 / 17) * Polynomial.X ^ 2;
       Polynomial.C (15 / 34), Polynomial.C (1 / 4) * Polynomial.X]
  let D0uInv_P : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
    !![Polynomial.C 4 * Polynomial.X, Polynomial.C (-15 / 17);
       Polynomial.C (15 / 34) * Polynomial.X ^ 2, Polynomial.C (1 / 4) * Polynomial.X]
  have hD0u : ((uInv : LaurentNC ℚ) ^ 1) • D0 ratParamsUnitF0 1 .u = modelEv.mapMatrix D0u_P := by
    apply Matrix.ext; intro i j; ext n
    rw [Matrix.smul_apply, smul_eq_mul, coeff_uInv_pow_mul, Nat.cast_one, D0,
      matrixLaurentEquiv_symm_coeff, RingHom.mapMatrix_apply, Matrix.map_apply]
    cases i using fin2_cases <;> cases j using fin2_cases <;>
      (simp [D0u_P, leadMat0, trailMat0, matE, matF, matT, modelEv_C, modelEv_X,
        uInv, ratParamsUnitF0, HahnSeries.coeff_single]
       split_ifs <;> (try simp [liftMat_apply]) <;> omega)
  have hD0uInv : ((uInv : LaurentNC ℚ) ^ 1) • D0 ratParamsUnitF0 1 .uInv =
      modelEv.mapMatrix D0uInv_P := by
    apply Matrix.ext; intro i j; ext n
    rw [Matrix.smul_apply, smul_eq_mul, coeff_uInv_pow_mul, Nat.cast_one, D0,
      matrixLaurentEquiv_symm_coeff, RingHom.mapMatrix_apply, Matrix.map_apply]
    cases i using fin2_cases <;> cases j using fin2_cases <;>
      (simp [D0uInv_P, leadMat0, trailMat0, matE, matF, matT, modelEv_C, modelEv_X,
        uInv, ratParamsUnitF0, HahnSeries.coeff_single]
       split_ifs <;> (try simp [liftMat_apply]) <;> omega)
  apply mat_eq_of_uInv_pow_smul_eq 1
  rw [← Matrix.mul_smul, ← Matrix.smul_mul, model_K0_eq, hD0uInv, hD0u,
    ← RingHom.map_mul modelEv.mapMatrix, ← RingHom.map_mul modelEv.mapMatrix]
  congr 1
  apply Matrix.ext; intro i j
  apply Polynomial.funext; intro x
  cases i using fin2_cases <;> cases j using fin2_cases <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, modelK0P, D0uInv_P, D0u_P, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
     ring)

private lemma model_K0_int1 :
    scalarCurrentK0 ratParamsUnitF0 1 (1 / 3) * D1 ratParamsUnitF0 (1 / 3) .uInv =
      D1 ratParamsUnitF0 (1 / 3) .u * scalarCurrentK0 ratParamsUnitF0 1 (1 / 3) := by
  let D1u_P : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
    !![Polynomial.C (1 / 12) * Polynomial.X, Polynomial.C (-15 / 17);
       Polynomial.C (15 / 34) * Polynomial.X ^ 2, Polynomial.C (4 / 3) * Polynomial.X]
  let D1uInv_P : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
    !![Polynomial.C (1 / 12) * Polynomial.X, Polynomial.C (-15 / 17) * Polynomial.X ^ 2;
       Polynomial.C (15 / 34), Polynomial.C (4 / 3) * Polynomial.X]
  have hD1u : ((uInv : LaurentNC ℚ) ^ 1) • D1 ratParamsUnitF0 (1 / 3) .u =
      modelEv.mapMatrix D1u_P := by
    apply Matrix.ext; intro i j; ext n
    rw [Matrix.smul_apply, smul_eq_mul, coeff_uInv_pow_mul, Nat.cast_one, D1,
      matrixLaurentEquiv_symm_coeff, RingHom.mapMatrix_apply, Matrix.map_apply]
    cases i using fin2_cases <;> cases j using fin2_cases <;>
      (simp [D1u_P, leadMat1, trailMat1, matE, matF, matTInv, modelEv_C, modelEv_X,
        uInv, ratParamsUnitF0, HahnSeries.coeff_single]
       split_ifs <;> (try simp [liftMat_apply]) <;> first | omega | norm_num)
  have hD1uInv : ((uInv : LaurentNC ℚ) ^ 1) • D1 ratParamsUnitF0 (1 / 3) .uInv =
      modelEv.mapMatrix D1uInv_P := by
    apply Matrix.ext; intro i j; ext n
    rw [Matrix.smul_apply, smul_eq_mul, coeff_uInv_pow_mul, Nat.cast_one, D1,
      matrixLaurentEquiv_symm_coeff, RingHom.mapMatrix_apply, Matrix.map_apply]
    cases i using fin2_cases <;> cases j using fin2_cases <;>
      (simp [D1uInv_P, leadMat1, trailMat1, matE, matF, matTInv, modelEv_C, modelEv_X,
        uInv, ratParamsUnitF0, HahnSeries.coeff_single]
       split_ifs <;> (try simp [liftMat_apply]) <;> first | omega | norm_num)
  apply mat_eq_of_uInv_pow_smul_eq 1
  rw [← Matrix.mul_smul, ← Matrix.smul_mul, model_K0_eq, hD1uInv, hD1u,
    ← RingHom.map_mul modelEv.mapMatrix, ← RingHom.map_mul modelEv.mapMatrix]
  congr 1
  apply Matrix.ext; intro i j
  apply Polynomial.funext; intro x
  cases i using fin2_cases <;> cases j using fin2_cases <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, modelK0P, D1uInv_P, D1u_P, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
     ring)

private lemma model_Rqu2_eq :
    ((uInv : LaurentNC ℚ) ^ 2) • liftRmatQU2 (B := ℚ) ratParamsUnitF0 =
      modelEv.mapMatrix modelRqu2P := by
  apply Matrix.ext; intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; ext n
  rw [Matrix.smul_apply, smul_eq_mul, coeff_uInv_pow_mul, Nat.cast_ofNat,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  cases i₁ using fin2_cases <;> cases i₂ using fin2_cases <;>
    cases j₁ using fin2_cases <;> cases j₂ using fin2_cases <;>
    (simp only [liftRmatQU2, RmatQU2, modelRqu2P, Matrix.map_apply, Matrix.of_apply,
      liftScalarLaurent_coeff, Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.C_apply,
      ratParamsUnitF0, Fin.isValue, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self,
      and_false, false_and, ↓reduceIte, map_zero, map_sub, map_mul, map_pow, modelEv_C, modelEv_X,
      single_zero_mul_uInv_pow, HahnSeries.coeff_sub, HahnSeries.coeff_single,
      HahnSeries.coeff_zero]
     try (split_ifs <;> first | omega | norm_num))

private lemma model_K0_refl :
    let K0 := scalarCurrentK0 ratParamsUnitF0 1 (1 / 3)
    liftLaurentMat (B := ℚ) (RmatScalar ratParamsUnitF0 ratParamsUnitF0.q⁻¹) * leg1 K0 *
        liftRmatQU2 (B := ℚ) ratParamsUnitF0 *
        leg2 (matScaleArg ratParamsUnitF0.q ratParamsUnitF0.q_ne_zero K0) =
      leg2 (matScaleArg ratParamsUnitF0.q ratParamsUnitF0.q_ne_zero K0) *
        liftRmatQU2 (B := ℚ) ratParamsUnitF0 * leg1 K0 *
        liftLaurentMat (B := ℚ) (RmatScalar ratParamsUnitF0 ratParamsUnitF0.q⁻¹) := by
  intro K0
  have hRqinv : liftLaurentMat (B := ℚ) (RmatScalar ratParamsUnitF0 ratParamsUnitF0.q⁻¹) =
      modelEv.mapMatrix modelRqinvP := by
    apply Matrix.ext; intro a b
    simp [liftLaurentMat_apply, modelRqinvP, modelEv_C, HahnSeries.C_apply]
  apply mat_eq_of_uInv_pow_smul_eq 2
  have hL : ((uInv : LaurentNC ℚ) ^ 2) •
      (liftLaurentMat (B := ℚ) (RmatScalar ratParamsUnitF0 ratParamsUnitF0.q⁻¹) * leg1 K0 *
        liftRmatQU2 (B := ℚ) ratParamsUnitF0 *
        leg2 (matScaleArg ratParamsUnitF0.q ratParamsUnitF0.q_ne_zero K0)) =
      modelEv.mapMatrix (modelRqinvP * leg1 modelK0P * modelRqu2P * leg2 modelK0qP) := by
    rw [map_mul, map_mul, map_mul, modelEv_map_leg1, modelEv_map_leg2, ← hRqinv, ← model_K0_eq,
      ← model_Rqu2_eq, ← model_K0q_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rfl
  have hR : ((uInv : LaurentNC ℚ) ^ 2) •
      (leg2 (matScaleArg ratParamsUnitF0.q ratParamsUnitF0.q_ne_zero K0) *
        liftRmatQU2 (B := ℚ) ratParamsUnitF0 * leg1 K0 *
        liftLaurentMat (B := ℚ) (RmatScalar ratParamsUnitF0 ratParamsUnitF0.q⁻¹)) =
      modelEv.mapMatrix (leg2 modelK0qP * modelRqu2P * leg1 modelK0P * modelRqinvP) := by
    rw [map_mul, map_mul, map_mul, modelEv_map_leg1, modelEv_map_leg2, ← hRqinv, ← model_K0_eq,
      ← model_Rqu2_eq, ← model_K0q_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rfl
  rw [hL, hR, model_reflection_poly]

private lemma model_qdet_even :
    IsEvenSeries (quantumDet ratParamsUnitF0 (scalarCurrentK0 ratParamsUnitF0 1 (1 / 3))) := by
  let K0 := scalarCurrentK0 ratParamsUnitF0 1 (1 / 3)
  let Q_P : Polynomial ℚ :=
    Matrix.trace (modelPminusP * leg1 modelK0P * modelRqu2P * leg2 modelK0qP)
  have hPminus : liftLaurentMat (B := ℚ) (projMinus ℚ) = modelEv.mapMatrix modelPminusP := by
    apply Matrix.ext; intro a b
    simp [liftLaurentMat_apply, modelPminusP, modelEv_C, HahnSeries.C_apply]
  have hQ_eval : (uInv : LaurentNC ℚ) ^ 2 * quantumDet ratParamsUnitF0 K0 = modelEv Q_P := by
    have hmat : ((uInv : LaurentNC ℚ) ^ 2) •
        (liftLaurentMat (B := ℚ) (projMinus ℚ) * leg1 K0 *
          liftRmatQU2 (B := ℚ) ratParamsUnitF0 *
          leg2 (matScaleArg ratParamsUnitF0.q ratParamsUnitF0.q_ne_zero K0)) =
        modelEv.mapMatrix (modelPminusP * leg1 modelK0P * modelRqu2P * leg2 modelK0qP) := by
      rw [map_mul, map_mul, map_mul, modelEv_map_leg1, modelEv_map_leg2, ← hPminus, ← model_K0_eq,
        ← model_Rqu2_eq, ← model_K0q_eq]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
      rfl
    have htr := congrArg Matrix.trace hmat
    rw [Matrix.trace_smul, smul_eq_mul] at htr
    have hmap_tr :
        Matrix.trace (modelEv.mapMatrix (modelPminusP * leg1 modelK0P * modelRqu2P * leg2 modelK0qP)) =
        modelEv Q_P := by
      simp [Q_P, Matrix.trace, Matrix.diag, map_sum]
    rw [hmap_tr] at htr
    exact htr
  rw [← scaleArg_neg_one_eq_self_iff ratParamsUnitF0.two_ne_zero]
  apply eq_of_uInv_pow_mul_eq 2
  have hu2 : scaleArg (-1 : ℚ) (by norm_num) ((uInv : LaurentNC ℚ) ^ 2) =
      (uInv : LaurentNC ℚ) ^ 2 := by
    ext n
    rw [scaleArg_coeff, uInv_pow_eq_single]
    by_cases h : n = 2
    · subst h; simp
    · simp [HahnSeries.coeff_single_of_ne h]
  calc (uInv : LaurentNC ℚ) ^ 2 * scaleArg (-1 : ℚ) (by norm_num) (quantumDet ratParamsUnitF0 K0)
      = scaleArg (-1 : ℚ) (by norm_num)
          ((uInv : LaurentNC ℚ) ^ 2 * quantumDet ratParamsUnitF0 K0) := by
        rw [map_mul, hu2]
    _ = scaleArg (-1 : ℚ) (by norm_num) (modelEv Q_P) := by rw [hQ_eval]
    _ = modelEv (Polynomial.aeval (-Polynomial.X : Polynomial ℚ) Q_P) :=
        scaleArg_neg_one_aeval_uInv Q_P
    _ = modelEv Q_P := by rw [model_qdet_even_poly]
    _ = (uInv : LaurentNC ℚ) ^ 2 * quantumDet ratParamsUnitF0 K0 := hQ_eval.symm

/-- **Control 5 (Complete Non-Vacuous Model of `UniversalKSetup` over `ℚ`)**:
Constructs a concrete instance `S : UniversalKSetup ratParamsUnitF0` with `B = ℚ`,
`W_0 = 1`, `W_1 = 1/3`, `K_0 = scalarCurrentK0 ratParamsUnitF0 1 (1/3)`, and `UK = 1 ≠ 0`,
verifying ALL hypotheses of `theorem_1_bgl_conjecture_3_1` without vacuity! -/
theorem control_nonvacuous_universal_model :
    ∃ S : UniversalKSetup ratParamsUnitF0,
      S.counitEval = 1 ∧
      ∃ ν : LaurentNC (Subalgebra.center ℚ S.B),
        IsEvenPowerSeries ν ∧
        S.Kbold = (centerAlgLaurentHom ν) • S.K0 ∧
        ν.coeff 0 = 1 := by
  let p := ratParamsUnitF0
  let ep : ℚ := 1
  let em : ℚ := 1 / 3
  let K0 := scalarCurrentK0 p ep em
  have hT : TerwilligerAlgebra ℚ ℚ ep em :=
    { centerVars := Empty
      centerEquiv :=
        { toFun := fun x => MvPolynomial.C x.1
          invFun := fun f => ⟨MvPolynomial.coeff 0 f, Subalgebra.mem_center_iff.mpr fun _ => mul_comm _ _⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun f => by
            ext d
            have hd : d = 0 := by ext x; exact Empty.elim x
            subst hd
            simp
          map_mul' := fun x y => by simp
          map_add' := fun x y => by simp
          commutes' := fun r => by simp }
      generated := by
        apply eq_top_iff.mpr
        intro x _
        exact Algebra.subset_adjoin (Or.inr (Subalgebra.mem_center_iff.mpr fun _ => mul_comm _ _)) }
  have hK0ps : matIsPowerSeries K0 := by
    intro i j n hn
    fin_cases i <;> fin_cases j <;>
      simp [K0, scalarCurrentK0, HahnSeries.coeff_single_of_ne (by omega : n ≠ 0),
        HahnSeries.coeff_single_of_ne (by omega : n ≠ 1),
        HahnSeries.coeff_single_of_ne (by omega : n ≠ 3),
        HahnSeries.coeff_single_of_ne (by omega : n ≠ 4)]
  have hK0c : (matrixLaurentEquiv K0).coeff 0 = liftMat (B := ℚ) (K0Const p) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K0, scalarCurrentK0, K0Const, liftMat_apply,
        HahnSeries.coeff_single_of_ne (by omega : (0 : ℤ) ≠ 1),
        HahnSeries.coeff_single_of_ne (by omega : (0 : ℤ) ≠ 3),
        HahnSeries.coeff_single_of_ne (by omega : (0 : ℤ) ≠ 4)]
  have hK0_int0 : K0 * D0 p ep .uInv = D0 p ep .u * K0 := model_K0_int0
  have hK0_int1 : K0 * D1 p em .uInv = D1 p em .u * K0 := model_K0_int1
  have hK0_refl :
      liftLaurentMat (B := ℚ) (RmatScalar p p.q⁻¹) * leg1 K0 * liftRmatQU2 (B := ℚ) p *
        leg2 (matScaleArg p.q p.q_ne_zero K0) =
      leg2 (matScaleArg p.q p.q_ne_zero K0) * liftRmatQU2 (B := ℚ) p * leg1 K0 *
        liftLaurentMat (B := ℚ) (RmatScalar p p.q⁻¹) := model_K0_refl
  have hΓ_cent : IsCentralSeries (quantumDet p K0) :=
    fun _ => Subring.mem_center_iff.mpr fun _ => mul_comm _ _
  have hΓ_even : IsEvenSeries (quantumDet p K0) := model_qdet_even
  -- Build the normalized solution `ν_model` via `normSolSeq` with `r_0 = 1`.
  let F_model : LaurentNC ℚ := liftScalarLaurent (B := ℚ) (muHalfQU2 p) * quantumDet p K0
  obtain ⟨hF_even, hF_zero⟩ :=
    F_isEvenPowerSeries_and_coeff_zero p hK0ps hK0c hΓ_even
      (fun _ hn => muHalfQU2_coeff_lt p hn) (muHalfQU2_coeff_two p) (muHalfQU2_isEven p)
  have hF0_one : F_model.coeff 0 = algebraMap ℚ ℚ 1 := by
    change F_model.coeff 0 = 1
    rw [hF_zero]
    exact ratParamsUnitF0_F0
  let ν_model : LaurentNC ℚ := ofNatSeq (normSolSeq p F_model 1 1)
  have hν_sol := normSolSeq_solves p hF_even.1 hF0_one one_ne_zero (c0 := (1 : ℚ)) (by norm_num)
  let Kbold_model : Matrix (Fin 2) (Fin 2) (LaurentNC ℚ) := ν_model • K0
  have hν_cent : IsCentralSeries ν_model :=
    fun _ => Subring.mem_center_iff.mpr fun _ => mul_comm _ _
  have hKbold_int0 : Kbold_model * D0 p ep .uInv = D0 p ep .u * Kbold_model := by
    have h1 : Kbold_model = (ν_model • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC ℚ))) * K0 := by
      rw [Matrix.smul_mul, one_mul]
    rw [h1, mul_assoc, hK0_int0, ← mul_assoc, central_scalar_mat_comm hν_cent, mul_assoc]
  have hKbold_int1 : Kbold_model * D1 p em .uInv = D1 p em .u * Kbold_model := by
    have h1 : Kbold_model = (ν_model • (1 : Matrix (Fin 2) (Fin 2) (LaurentNC ℚ))) * K0 := by
      rw [Matrix.smul_mul, one_mul]
    rw [h1, mul_assoc, hK0_int1, ← mul_assoc, central_scalar_mat_comm hν_cent, mul_assoc]
  have hKbold_cop : HahnSeries.C (1 : ℚ) =
      liftScalarLaurent (B := ℚ) (muHalfQU2 p) *
        singletContract (K := ℚ)
          (leg1 (matScaleArg p.q p.q_ne_zero Kbold_model) * liftRmatQU2 (B := ℚ) p *
            leg2 Kbold_model) := by
    have hscale_Kb : matScaleArg p.q p.q_ne_zero Kbold_model =
        (scaleArg p.q p.q_ne_zero ν_model) • matScaleArg p.q p.q_ne_zero K0 := by
      apply Matrix.ext; intro i j
      simp [Kbold_model, matScaleArg_apply, map_mul]
    rw [hscale_Kb, show Kbold_model = ν_model • K0 from rfl, leg1_smul, leg2_smul]
    have hνq_cent : IsCentralSeries (scaleArg p.q p.q_ne_zero ν_model) :=
      fun _ => Subring.mem_center_iff.mpr fun _ => mul_comm _ _
    rw [singletContract_mul_central hν_cent hνq_cent,
      ← quantumDet_eq_opposite_singlet p hK0_refl, HahnSeries.C_one]
    have hmul := hν_sol.2.2
    calc (1 : LaurentNC ℚ)
        = F_model * ν_model * scaleArg p.q p.q_ne_zero ν_model := hmul.symm
      _ = liftScalarLaurent (B := ℚ) (muHalfQU2 p) *
            (ν_model * scaleArg p.q p.q_ne_zero ν_model * quantumDet p K0) := by
          simp only [F_model]; ring
  let S : UniversalKSetup ratParamsUnitF0 :=
    { B := ℚ
      W0 := ep
      W1 := em
      terwilliger := hT
      K0 := K0
      K0_isPowerSeries := hK0ps
      K0_coeff_zero := hK0c
      K0_intertwine_0 := hK0_int0
      K0_intertwine_1 := hK0_int1
      K0_reflection := hK0_refl
      gamma_central := hΓ_cent
      gamma_even := hΓ_even
      Completion := ℚ
      UK := 1
      UK_ne_zero := one_ne_zero
      counitEval := 1
      counit_central := fun _ => mul_comm _ _
      counit_idem := by norm_num
      counit_fix := by simp
      Kbold := Kbold_model
      Kbold_intertwine_0 := hKbold_int0
      Kbold_intertwine_1 := hKbold_int1
      Kbold_singlet_coproduct := hKbold_cop }
  have hr0_sq : (1 : ℚ) ^ 2 = ratParamsUnitF0.F0⁻¹ := by
    rw [ratParamsUnitF0_F0]; norm_num
  obtain ⟨he1, _, ν, hν_even, _, hKbold_eq, _, _, _⟩ :=
    theorem_1_bgl_conjecture_3_1 ratParamsUnitF0 S hr0_sq
  have hν_eq : centerAlgLaurentHom ν = ν_model := by
    obtain ⟨_, ⟨fZ, _, hfuniq⟩⟩ :=
      central_scalar_factorization ratParamsUnitF0 S.terwilliger S.K0_isPowerSeries S.K0_coeff_zero
        S.K0_intertwine_0 S.K0_intertwine_1 S.Kbold_intertwine_0 S.Kbold_intertwine_1
    have h1 : ν = fZ := hfuniq ν hKbold_eq
    have h2 : liftToCenterAlg ℚ ν_model hν_cent = fZ :=
      hfuniq (liftToCenterAlg ℚ ν_model hν_cent) (by simp [S, Kbold_model])
    rw [h1, ← h2, centerAlgLaurentHom_liftToCenterAlg]
  refine ⟨S, he1, ν, hν_even, hKbold_eq, ?_⟩
  apply Subtype.ext
  rw [← centerAlgLaurentHom_coeff, hν_eq]
  exact hν_sol.2.1

end BaseilhacQOnsager
