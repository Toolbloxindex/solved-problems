import RealIPT2.BaseMap
import RealIPT2.CompactSep
import RealIPT2.QuotientGalois
import RealIPT2.LDLTCertData
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Two-Dimensional Zero-Overlap Gluing, Trace-Preserving Channel, and Theorem 1.1

This file formalizes Section 5 and Theorem 1.1 of the manuscript:
1. Pure-kernel verification of the exact rational `LDL^T` certificate proving `F^*(I_6) > 0`,
   construction of the symmetric positive definite inverse square root `T = F^*(I_6)^{-1/2}`
   via Mathlib's `Matrix.IsHermitian.spectral_theorem`, and pure-kernel verification of the
   exact positive quadratic-form witnesses `45 > 0` (non-TP) and `374 > 0` (TP).
2. Unified two-dimensional zero-overlap gluing (`10 + 6 - 2 = 14`), Lemma 5.1 (exact
   zero-overlap cancellation), and Proposition 5.2 (range-kernel obstruction `9 + 6 = 15 < 16`
   certifying `ℂ`-entanglement of `M_T`).
3. Part (1): Exact-rational non-TP real IPT map `Φ_ε : M_14(ℝ) → M_14(ℝ)` whose square is
   neither `ℂ`-EB nor `ℝ`-EB for all `ε ≥ ε_1`.
4. Part (2): Trace-preserving real IPT quantum channel `Θ_ε : M_14(ℝ) → M_14(ℝ)` with
   zero-extra-dimension absorbing sink in `B ⊂ ℝ^6`, exact compression identity
   `c_ε^{-2} J(P_1 Θ_ε^2(P_1ᵀ · P_1) P_1ᵀ) = M_TP + ε^{-2} N_err`, and threshold `ε_2 > 0`.
5. Direct-sum extension `Θ_ext n hn ε : M_n(ℝ) → M_n(ℝ)` to EVERY dimension `n ≥ 14`, and
   headline Theorem 1.1 (`main_dim14_ipt2_counterexample`).
-/

namespace RealIPT2

open scoped Matrix BigOperators ComplexOrder
open RealIPT2.Cert

/-!
## Part 1: Exact `LDL^T` Positivity of `F^*(I_6)`, Inverse Square Root `T_TP`, and Exact Witnesses
-/

/-- The real `10 × 10` matrix `F^*(I_6) = ∑_{r < s} K_{r,s}ᵀ K_{r,s}`. -/
def Fstar_I6_real : Matrix (Fin 10) (Fin 10) ℝ :=
  F_map.adjoint.apply 1

/-- Exact `O(1)` closed-form integer evaluator for `K_F_int idx α β` (via `Vtilde_kron_Utilde_int_apply`). -/
def K_F_fast (idx : Fin 15) (α : Fin 6) (β : Fin 10) : ℤ :=
  let r := (krausPairs idx).1
  let s := (krausPairs idx).2
  let p := (asymPairs α).1
  let q := (asymPairs α).2
  let i := (symPairs β).1
  let j := (symPairs β).2
  if i = j then Q_int r p i * Q_int s q i - Q_int r q i * Q_int s p i
  else Q_int r p i * Q_int s q j - Q_int r q i * Q_int s p j +
       Q_int r p j * Q_int s q i - Q_int r q j * Q_int s p i

lemma K_F_int_eq_fast (idx : Fin 15) (α : Fin 6) (β : Fin 10) :
    K_F_int idx α β = K_F_fast idx α β :=
  Vtilde_kron_Utilde_int_apply (Q_int (krausPairs idx).1) (Q_int (krausPairs idx).2) α β

private lemma cert_Fstar_I6_eq :
    ∀ i j : Fin 10,
      sumBelow 15 (fun r => sumBelow 6 (fun k => K_F_int r k i * K_F_int r k j)) =
        Fstar_I6_int i j := by
  have h : allFin 10 (fun i => allFin 10 (fun j =>
      sumBelow 15 (fun r => sumBelow 6 (fun k => mulSkip0 (K_F_fast r k i) (K_F_fast r k j))) ==
        Fstar_I6_int i j)) = true := by decide
  intro i j
  have hij := beq_iff_eq.mp (allFin_true (allFin_true h i) j)
  simpa only [mulSkip0_eq, ← K_F_int_eq_fast] using hij

private lemma cert_Fstar_I6_symm : ∀ i j : Fin 10, Fstar_I6_int j i = Fstar_I6_int i j := by
  decide

lemma Fstar_I6_eq_int : Fstar_I6_real = Matrix.of (fun i j => (Fstar_I6_int i j : ℝ)) := by
  ext i j
  have hcert := congrArg (Int.cast : ℤ → ℝ) (cert_Fstar_I6_eq i j)
  simp only [sumBelow_eq_finset_sum, Int.cast_sum, Int.cast_mul] at hcert
  unfold Fstar_I6_real RealCPMap.adjoint RealCPMap.apply F_map
  simpa only [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_one, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply] using hcert

private lemma cert_ldlt_eq :
    ∀ i j : Fin 10,
      sumBelow 10 (fun k => ldlt_L_num i k * ldlt_D_num k * ldlt_L_num j k * ldlt_scale k) =
        ldlt_S_lcm * Fstar_I6_int i j := by
  have h : allFin 10 (fun i => allFin 10 (fun j =>
      sumBelow 10 (fun k => ldlt_L_num i k * ldlt_D_num k * ldlt_L_num j k * ldlt_scale k) ==
        ldlt_S_lcm * Fstar_I6_int i j)) = true := by decide
  intro i j
  exact beq_iff_eq.mp (allFin_true (allFin_true h i) j)

private lemma cert_ldlt_props :
    (∀ k : Fin 10, 0 < ldlt_L_den k ∧ 0 < ldlt_D_num k ∧ 0 < ldlt_D_den k ∧
      ldlt_L_num k k = ldlt_L_den k ∧
      ldlt_L_den k * ldlt_L_den k * ldlt_D_den k * ldlt_scale k = ldlt_S_lcm) ∧
    (∀ i j : Fin 10, i < j → ldlt_L_num i j = 0) ∧
    0 < ldlt_S_lcm := by
  decide

/-- Unit lower-triangular real factor `L` in `F^*(I_6) = L D Lᵀ`. -/
noncomputable def L_ldlt : Matrix (Fin 10) (Fin 10) ℝ :=
  fun i k => (ldlt_L_num i k : ℝ) / (ldlt_L_den k : ℝ)

/-- Strictly positive diagonal pivot vector `D` in `F^*(I_6) = L D Lᵀ`. -/
noncomputable def D_ldlt : Fin 10 → ℝ :=
  fun k => (ldlt_D_num k : ℝ) / (ldlt_D_den k : ℝ)

lemma Fstar_I6_eq_ldlt : Fstar_I6_real = L_ldlt * Matrix.diagonal D_ldlt * L_ldltᵀ := by
  rw [Fstar_I6_eq_int]
  ext i j
  have hS : (ldlt_S_lcm : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt cert_ldlt_props.2.2)
  have hcert := congrArg (Int.cast : ℤ → ℝ) (cert_ldlt_eq i j)
  rw [sumBelow_eq_finset_sum] at hcert
  simp only [Int.cast_sum, Int.cast_mul] at hcert
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, L_ldlt, D_ldlt]
  have hsum :
      ∑ k : Fin 10, (ldlt_L_num i k : ℝ) / (ldlt_L_den k : ℝ) *
          ((ldlt_D_num k : ℝ) / (ldlt_D_den k : ℝ)) *
          ((ldlt_L_num j k : ℝ) / (ldlt_L_den k : ℝ)) =
      (∑ k : Fin 10, (ldlt_L_num i k : ℝ) * (ldlt_D_num k : ℝ) *
          (ldlt_L_num j k : ℝ) * (ldlt_scale k : ℝ)) / (ldlt_S_lcm : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := cert_ldlt_props.1 k
    have hLd : (ldlt_L_den k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk.1)
    have hDd : (ldlt_D_den k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk.2.2.1)
    have hmul : (ldlt_L_den k : ℝ) * (ldlt_L_den k : ℝ) * (ldlt_D_den k : ℝ) * (ldlt_scale k : ℝ) =
        (ldlt_S_lcm : ℝ) := by exact_mod_cast hk.2.2.2.2
    have hsc : (ldlt_scale k : ℝ) ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hS)
    rw [← hmul]
    field_simp [hLd, hDd, hsc]
  rw [hsum, hcert]
  field_simp [hS]

lemma L_ldlt_det_one : L_ldlt.det = 1 := by
  have htri : L_ldlt.IsLowerTriangular := by
    intro i j hij
    simp only [L_ldlt, cert_ldlt_props.2.1 i j hij, Int.cast_zero, zero_div]
  rw [Matrix.det_of_isLowerTriangular L_ldlt htri]
  refine Finset.prod_eq_one fun k _ => ?_
  have hk := cert_ldlt_props.1 k
  have hLd : (ldlt_L_den k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk.1)
  simp only [L_ldlt, hk.2.2.2.1, div_self hLd]

/-- Exact rational `LDL^T` certificate implies `F^*(I_6)` is strictly positive definite. -/
theorem Fstar_I6_posDef : Fstar_I6_real.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Fstar_I6_eq_int]
    simp [Matrix.conjTranspose_apply, cert_Fstar_I6_symm]
  · intro x hx
    set y : Fin 10 → ℝ := L_ldltᵀ *ᵥ x
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hinj : Function.Injective L_ldltᵀ.mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det L_ldltᵀ).mpr
            (by rw [Matrix.det_transpose, L_ldlt_det_one]; exact isUnit_one))
      exact hx (hinj (by change L_ldltᵀ *ᵥ x = L_ldltᵀ *ᵥ 0; rw [Matrix.mulVec_zero]; exact hy0))
    have hquad : star x ⬝ᵥ (Fstar_I6_real *ᵥ x) = ∑ k : Fin 10, D_ldlt k * (y k) ^ 2 := by
      rw [Fstar_I6_eq_ldlt, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change x ⬝ᵥ (L_ldlt *ᵥ (Matrix.diagonal D_ldlt *ᵥ y)) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      change y ⬝ᵥ (Matrix.diagonal D_ldlt *ᵥ y) = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hquad]
    have hex : ∃ k : Fin 10, y k ≠ 0 := by
      by_contra hall; push Not at hall; exact hy_ne (funext hall)
    obtain ⟨k0, hk0⟩ := hex
    have hD_pos : ∀ k : Fin 10, 0 < D_ldlt k := fun k => by
      have hk := cert_ldlt_props.1 k
      have h1 : (0 : ℝ) < (ldlt_D_num k : ℝ) := by exact_mod_cast hk.2.1
      have h2 : (0 : ℝ) < (ldlt_D_den k : ℝ) := by exact_mod_cast hk.2.2.1
      exact div_pos h1 h2
    exact Finset.sum_pos' (fun k _ => mul_nonneg (le_of_lt (hD_pos k)) (sq_nonneg _))
      ⟨k0, Finset.mem_univ k0, mul_pos (hD_pos k0) (sq_pos_of_ne_zero hk0)⟩

/-- Helper unpacking `Matrix.IsHermitian.spectral_theorem` over `ℝ` into `U * diagonal ev * Uᵀ`. -/
private lemma real_spectral_decomp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary.1
  have hmem := hA.eigenvectorUnitary.2
  have hU_mul : U * Uᵀ = 1 := by
    have := hmem.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hUT_mul : Uᵀ * U = 1 := by
    have := hmem.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hspec := hA.spectral_theorem
  have hA_eq : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
  exact ⟨U, hU_mul, hUT_mul, hA_eq⟩

/-- Symmetric positive definite inverse square root `T_TP = F^*(I_6)^{-1/2}` and its inverse
`T_TP_inv = F^*(I_6)^{1/2}` constructed via the real spectral theorem. -/
noncomputable def T_TP_pack :
    { p : Matrix (Fin 10) (Fin 10) ℝ × Matrix (Fin 10) (Fin 10) ℝ //
      p.1ᵀ = p.1 ∧ p.2ᵀ = p.2 ∧ p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 ∧
      p.2 * p.2 = Fstar_I6_real ∧ p.1 * Fstar_I6_real * p.1 = 1 } := by
  classical
  let hSpec := real_spectral_decomp Fstar_I6_posDef.isHermitian
  let U : Matrix (Fin 10) (Fin 10) ℝ := Classical.choose hSpec
  have hU := Classical.choose_spec hSpec
  let ev : Fin 10 → ℝ := Fstar_I6_posDef.isHermitian.eigenvalues
  have hev_pos : ∀ i : Fin 10, 0 < ev i := fun i => Fstar_I6_posDef.eigenvalues_pos i
  let T : Matrix (Fin 10) (Fin 10) ℝ := U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ
  let Tinv : Matrix (Fin 10) (Fin 10) ℝ := U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * Uᵀ
  refine ⟨(T, Tinv), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [T, Matrix.transpose_mul, Matrix.mul_assoc]
  · simp [Tinv, Matrix.transpose_mul, Matrix.mul_assoc]
  · calc
      T * Tinv = U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * (Uᵀ * U) *
          Matrix.diagonal (fun i => Real.sqrt (ev i)) * Uᵀ := by simp only [T, Tinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) *
          Matrix.diagonal (fun i => Real.sqrt (ev i))) * Uᵀ := by
          rw [hU.2.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          have : (fun i => (Real.sqrt (ev i))⁻¹ * Real.sqrt (ev i)) = fun _ => (1 : ℝ) :=
            funext fun i => inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hev_pos i)))
          rw [this, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hU.1]
  · calc
      Tinv * T = U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ := by simp only [T, Tinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (ev i)) *
          Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)) * Uᵀ := by
          rw [hU.2.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          have : (fun i => Real.sqrt (ev i) * (Real.sqrt (ev i))⁻¹) = fun _ => (1 : ℝ) :=
            funext fun i => mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hev_pos i)))
          rw [this, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hU.1]
  · calc
      Tinv * Tinv = U * Matrix.diagonal (fun i => Real.sqrt (ev i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i => Real.sqrt (ev i)) * Uᵀ := by simp only [Tinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (ev i)) *
          Matrix.diagonal (fun i => Real.sqrt (ev i))) * Uᵀ := by
          rw [hU.2.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ev * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          have : (fun i => Real.sqrt (ev i) * Real.sqrt (ev i)) = ev :=
            funext fun i => Real.mul_self_sqrt (le_of_lt (hev_pos i))
          rw [this]
      _ = Fstar_I6_real := hU.2.2.symm
  · calc
      T * Fstar_I6_real * T
        = T * (U * Matrix.diagonal ev * Uᵀ) * T := by rw [← hU.2.2]
      _ = U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * (Uᵀ * U) * Matrix.diagonal ev *
          (Uᵀ * U) * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Uᵀ := by
          simp only [T, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * Matrix.diagonal ev *
          Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)) * Uᵀ := by
          rw [hU.2.1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          have : (fun i => (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹) = fun _ => (1 : ℝ) := by
            funext i
            have hs : Real.sqrt (ev i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hev_pos i))
            have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i :=
              Real.mul_self_sqrt (le_of_lt (hev_pos i))
            calc (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹
                = (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i) * Real.sqrt (ev i)) * (Real.sqrt (ev i))⁻¹ := by
                    rw [hsq]
              _ = 1 := by field_simp [hs]
          rw [this, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hU.1]

noncomputable def T_TP : Matrix (Fin 10) (Fin 10) ℝ := T_TP_pack.1.1
noncomputable def T_TP_inv : Matrix (Fin 10) (Fin 10) ℝ := T_TP_pack.1.2

lemma T_TP_symm : T_TPᵀ = T_TP := T_TP_pack.2.1
lemma T_TP_inv_symm : T_TP_invᵀ = T_TP_inv := T_TP_pack.2.2.1
lemma T_TP_mul_inv : T_TP * T_TP_inv = 1 := T_TP_pack.2.2.2.1
lemma T_TP_inv_mul : T_TP_inv * T_TP = 1 := T_TP_pack.2.2.2.2.1
lemma T_TP_inv_sq : T_TP_inv * T_TP_inv = Fstar_I6_real := T_TP_pack.2.2.2.2.2.1
lemma T_TP_Fstar_T_TP : T_TP * Fstar_I6_real * T_TP = 1 := T_TP_pack.2.2.2.2.2.2

/-!
### Exact Kernel-Verified Integer Quadratic-Form Witnesses (`45 > 0` and `374 > 0`)
-/

/-- Exact integer evaluator for `⟨u ⊗ v, Z (u ⊗ v)⟩ = ∑_{r,s} (⟨K_hodge K_F s v, K_F r u⟩)^2`
using the `O(1)` closed-form `K_F_fast` and zero-skipping products for fast kernel verification. -/
def Z_quad_int (u v : Fin 10 → ℤ) : ℤ :=
  sumBelow 15 fun r =>
    sumBelow 15 fun s =>
      let d := sumBelow 6 fun a =>
        mulSkip0
          (sumBelow 6 fun b => mulSkip0 (K_hodge_int a b) (sumBelow 10 fun j => mulSkip0 (K_F_fast s b j) (v j)))
          (sumBelow 10 fun i => mulSkip0 (K_F_fast r a i) (u i))
      mulSkip0 d d

lemma Z_quad_prod_int (u v : Fin 10 → ℤ) :
    star (fun a : Fin 10 × Fin 10 => (u a.1 : ℂ) * (v a.2 : ℂ)) ⬝ᵥ
      (Z_matC *ᵥ (fun a : Fin 10 × Fin 10 => (u a.1 : ℂ) * (v a.2 : ℂ))) =
    (Z_quad_int u v : ℂ) := by
  let uC : Fin 10 → ℂ := fun i => (u i : ℂ)
  let vC : Fin 10 → ℂ := fun i => (v i : ℂ)
  rw [Z_quad_prod uC vC]
  have hF : F_map.applyC (Matrix.vecMulVec uC (star uC)) =
      ∑ r : Fin 15, Matrix.vecMulVec (F_map.krausC r *ᵥ uC) (star (F_map.krausC r *ᵥ uC)) := by
    simp only [RealCPMap.applyC]
    refine Finset.sum_congr rfl fun r _ => ?_
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
      dotProduct, Pi.star_apply, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR : R_map.applyC (Matrix.vecMulVec vC (star vC)) =
      ∑ s : Fin 15, Matrix.vecMulVec (R_map.krausC s *ᵥ vC) (star (R_map.krausC s *ᵥ vC)) := by
    simp only [RealCPMap.applyC]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
      dotProduct, Pi.star_apply, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hR, hF, Matrix.sum_mul, Matrix.trace_sum]
  simp_rw [Matrix.mul_sum, Matrix.trace_sum]
  rw [Finset.sum_comm]
  unfold Z_quad_int
  simp only [mulSkip0_eq, ← K_F_int_eq_fast, sumBelow_eq_finset_sum, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have htr : ∀ (x y : Fin 6 → ℂ), (∀ a, star (x a) = x a) → (∀ a, star (y a) = y a) →
      (Matrix.vecMulVec x (star x) * Matrix.vecMulVec y (star y)).trace = (∑ a : Fin 6, x a * y a) * (∑ a : Fin 6, x a * y a) := by
    intro x y hx hy
    change ∑ a : Fin 6, (Matrix.vecMulVec x (star x) * Matrix.vecMulVec y (star y)) a a = _
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, hx, hy]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hFu : ∀ a : Fin 6, (F_map.krausC r *ᵥ uC) a = ∑ i : Fin 10, (K_F_int r a i : ℂ) * (u i : ℂ) := by
    intro a; simp [F_map, RealCPMap.krausC, uC, Matrix.mulVec, dotProduct]
  have hRv : ∀ a : Fin 6, (R_map.krausC s *ᵥ vC) a =
      ∑ b : Fin 6, (K_hodge_int a b : ℂ) * ∑ j : Fin 10, (K_F_int s b j : ℂ) * (v j : ℂ) := by
    intro a
    simp only [R_map, F_map, RealCPMap.compress, RealCPMap.krausC, vC, Matrix.mul_one, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Matrix.mul_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
  have hx_real : ∀ a, star ((R_map.krausC s *ᵥ vC) a) = (R_map.krausC s *ᵥ vC) a := by
    intro a; rw [hRv a]; simp [star_sum, star_mul']
  have hy_real : ∀ a, star ((F_map.krausC r *ᵥ uC) a) = (F_map.krausC r *ᵥ uC) a := by
    intro a; rw [hFu a]; simp [star_sum, star_mul']
  rw [htr _ _ hx_real hy_real]
  simp only [hRv, hFu]

def u3_nonTP_int : Fin 10 → ℤ := fun i => if i = 4 then 1 else 0
def u3_TP_int : Fin 10 → ℤ := fun i => if i = 0 then 1 else if i = 4 then 3 else 0
def e9_int : Fin 10 → ℤ := fun i => if i = 9 then 1 else 0

/-- Exact integer non-TP witness: `⟨e_{11} ⊗ e_{33}, Z (e_{11} ⊗ e_{33})⟩ = 45 > 0`. -/
theorem cert_witness_nonTP : Z_quad_int u3_nonTP_int e9_int = 45 := by decide

/-- Exact integer TP witness: `⟨(e_{00} + 3 e_{11}) ⊗ e_{33}, Z ((e_{00} + 3 e_{11}) ⊗ e_{33})⟩ = 374 > 0`. -/
theorem cert_witness_TP : Z_quad_int u3_TP_int e9_int = 374 := by decide

/-- Exact orthogonality `u_3 ⊥ F^*(I_6) S` for `u_3 = e_{00} + 3 e_{11}`. -/
theorem cert_u3_TP_orth :
    ∀ s : Fin 10, s ∈ S_in_idx → sumBelow 10 (fun k => Fstar_I6_int s k * u3_TP_int k) = 0 := by
  decide

/-!
## Part 2: Unified Two-Dimensional Zero-Overlap Gluing (Lemma 5.1 & Proposition 5.2)
-/

/-- Abstract gluing package for any symmetric positive definite filter `T ∈ Sym_10(ℝ)` with
orthonormal bases `Q_A` of `T⁻¹(S)^⊥` and `Q_S` of `T⁻¹(S)`. -/
structure GluingData where
  T : Matrix (Fin 10) (Fin 10) ℝ
  T_inv : Matrix (Fin 10) (Fin 10) ℝ
  T_symm : Tᵀ = T
  T_inv_symm : T_invᵀ = T_inv
  T_mul_inv : T * T_inv = 1
  T_inv_mul : T_inv * T = 1
  Q_A : Matrix (Fin 10) (Fin 8) ℝ
  Q_S : Matrix (Fin 10) (Fin 2) ℝ
  Q_A_orth : Q_Aᵀ * Q_A = 1
  Q_S_orth : Q_Sᵀ * Q_S = 1
  Q_AS_orth : Q_Aᵀ * Q_S = 0
  T_QS_in_S : ∀ (i : Fin 10) (k : Fin 2), i ∉ S_in_idx → (T * Q_S) i k = 0

lemma GluingData.Q_SA_orth (g : GluingData) : g.Q_Sᵀ * g.Q_A = 0 := by
  have h := congrArg Matrix.transpose g.Q_AS_orth
  simpa [Matrix.transpose_mul] using h

/-- Completeness `Q_A Q_Aᵀ + Q_S Q_Sᵀ = I_10` of the orthogonal decomposition `ℝ^{10} = Ã ⊕ S̃`. -/
lemma GluingData.Q_complete (g : GluingData) : g.Q_A * g.Q_Aᵀ + g.Q_S * g.Q_Sᵀ = 1 := by
  let M : Matrix (Fin 10) (Fin 10) ℝ := fun i j =>
    if h : j.val < 8 then g.Q_A i ⟨j.val, h⟩ else g.Q_S i ⟨j.val - 8, by omega⟩
  have hMTM : Mᵀ * M = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    by_cases ha : a.val < 8 <;> by_cases hb : b.val < 8
    · have h := congrArg (fun X => X ⟨a.val, ha⟩ ⟨b.val, hb⟩) g.Q_A_orth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      have heq : (⟨a.val, ha⟩ : Fin 8) = ⟨b.val, hb⟩ ↔ a = b := by
        constructor <;> intro he <;> exact Fin.ext (by simpa using congrArg Fin.val he)
      simp only [M, ha, hb, ↓reduceDIte, ← heq]
      exact h
    · have h := congrArg (fun X => X ⟨a.val, ha⟩ ⟨b.val - 8, by omega⟩) g.Q_AS_orth
      have hne : a ≠ b := fun he => hb (he ▸ ha)
      simp only [M, ha, hb, ↓reduceDIte, hne, ↓reduceIte]
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
    · have h := congrArg (fun X => X ⟨a.val - 8, by omega⟩ ⟨b.val, hb⟩) g.Q_SA_orth
      have hne : a ≠ b := fun he => ha (he ▸ hb)
      simp only [M, ha, hb, ↓reduceDIte, hne, ↓reduceIte]
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
    · have h := congrArg (fun X => X ⟨a.val - 8, by omega⟩ ⟨b.val - 8, by omega⟩) g.Q_S_orth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      have heq : (⟨a.val - 8, by omega⟩ : Fin 2) = ⟨b.val - 8, by omega⟩ ↔ a = b := by
        constructor
        · intro he; exact Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)
        · intro he; exact Fin.ext (by subst he; rfl)
      simp only [M, ha, hb, ↓reduceDIte, ← heq]
      exact h
  have hMMT : M * Mᵀ = 1 := by
    have hdet : IsUnit M.det := by
      have h1 := congrArg Matrix.det hMTM
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
    have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
    have hMT : Mᵀ = M⁻¹ := by
      calc Mᵀ = Mᵀ * (M * M⁻¹) := by rw [hinv, Matrix.mul_one]
        _ = (Mᵀ * M) * M⁻¹ := by rw [Matrix.mul_assoc]
        _ = M⁻¹ := by rw [hMTM, Matrix.one_mul]
    rw [hMT, hinv]
  ext i j
  have hij := congrArg (fun X => X i j) hMMT
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply] at hij ⊢
  rw [← hij]
  rw [Fin.sum_univ_add (a := 8) (b := 2)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [M, k.isLt]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ¬ (8 + k.val < 8) := by omega
    simp [M, h1]

/-- Fixed `0/1` partial isometry `P_2 = [0_{6×8} | Q_{S_mid} | Q_B] : ℝ^{14} → ℝ^6`:
cols `8, 9` select `S_mid = span{e_2, e_4}`, cols `10..13` select `B = span{e_0, e_1, e_3, e_5}`. -/
def P_2_int : Matrix (Fin 6) (Fin 14) ℤ :=
  fun i j =>
    if (i = 2 ∧ j = 8) ∨ (i = 4 ∧ j = 9) ∨
       (i = 0 ∧ j = 10) ∨ (i = 1 ∧ j = 11) ∨ (i = 3 ∧ j = 12) ∨ (i = 5 ∧ j = 13) then 1 else 0

def P_2 : Matrix (Fin 6) (Fin 14) ℝ := P_2_int.map Int.cast

def Q_Smid : Matrix (Fin 6) (Fin 2) ℝ :=
  fun i k => if (i = 2 ∧ k = 0) ∨ (i = 4 ∧ k = 1) then 1 else 0

lemma P_2_mul_transpose : P_2 * P_2ᵀ = 1 := by
  have hint : P_2_int * P_2_intᵀ = 1 := by decide
  ext i j
  have h := congrArg (fun A => (A i j : ℝ)) hint
  simpa [P_2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

/-- Partial isometry `P_1 g = [Q_A | Q_S | 0_{10×4}] : ℝ^{14} → ℝ^{10}`. -/
def P_1 (g : GluingData) : Matrix (Fin 10) (Fin 14) ℝ :=
  fun i j =>
    if h8 : j.val < 8 then g.Q_A i ⟨j.val, h8⟩
    else if h10 : j.val < 10 then g.Q_S i ⟨j.val - 8, by omega⟩
    else 0

lemma P_1_mul_transpose (g : GluingData) : P_1 g * (P_1 g)ᵀ = 1 := by
  rw [← g.Q_complete]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
  have h14 : ∀ f : Fin 14 → ℝ, ∑ k : Fin 14, f k =
      (∑ k : Fin 8, f ⟨k.val, by omega⟩) +
      (∑ k : Fin 2, f ⟨8 + k.val, by omega⟩) +
      (∑ k : Fin 4, f ⟨10 + k.val, by omega⟩) := by
    intro f
    have h10 : ∀ g' : Fin 10 → ℝ, ∑ k : Fin 10, g' k =
        (∑ k : Fin 8, g' ⟨k.val, by omega⟩) + (∑ k : Fin 2, g' ⟨8 + k.val, by omega⟩) := by
      intro g'; rw [Fin.sum_univ_add (a := 8) (b := 2) (f := g')]; rfl
    rw [Fin.sum_univ_add (a := 10) (b := 4) (f := f), h10 (fun k => f (Fin.castAdd 4 k))]
    rfl
  rw [h14]
  have hz : ∑ k : Fin 4, P_1 g i ⟨10 + k.val, by omega⟩ * P_1 g j ⟨10 + k.val, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 : ¬ (10 + k.val < 8) := by omega
    have h2 : ¬ (10 + k.val < 10) := by omega
    simp [P_1, h1, h2]
  rw [hz, add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => by simp [P_1, k.isLt]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ¬ (8 + k.val < 8) := by omega
    have h2 : 8 + k.val < 10 := by omega
    simp [P_1, h1, h2]

/-- Two-dimensional overlap bridge `Π = P_2 (P_1 g)ᵀ = Q_{S_mid} Q_Sᵀ : ℝ^{10} → ℝ^6`. -/
def Pi_bridge (g : GluingData) : Matrix (Fin 6) (Fin 10) ℝ :=
  P_2 * (P_1 g)ᵀ

lemma Pi_bridge_eq (g : GluingData) : Pi_bridge g = Q_Smid * g.Q_Sᵀ := by
  ext i j
  simp only [Pi_bridge, Matrix.mul_apply, Matrix.transpose_apply, P_2, P_2_int, P_1, Q_Smid,
    Matrix.map_apply]
  rw [Fin.sum_univ_two]
  have h14 : ∑ x : Fin 14,
      (if (i = 2 ∧ x = 8) ∨ (i = 4 ∧ x = 9) ∨ (i = 0 ∧ x = 10) ∨
          (i = 1 ∧ x = 11) ∨ (i = 3 ∧ x = 12) ∨ (i = 5 ∧ x = 13) then (1 : ℝ) else 0) *
        (if h8 : x.val < 8 then g.Q_A j ⟨x.val, h8⟩
         else if h10 : x.val < 10 then g.Q_S j ⟨x.val - 8, by omega⟩ else 0) =
      (if i = 2 then (1 : ℝ) else 0) * g.Q_S j 0 + (if i = 4 then (1 : ℝ) else 0) * g.Q_S j 1 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
    fin_cases i <;> (simp; try ring)
  fin_cases i <;> simpa using h14

/-- Filtered real IPT maps `F̃(X) = F(T X T)` and `G̃(Y) = T G(Y) T`. -/
def F_tilde (g : GluingData) : RealCPMap 10 6 := F_map.compress 1 g.T
def G_tilde (g : GluingData) : RealCPMap 6 10 := G_map.compress g.T 1

lemma F_tilde_isRealIPT (g : GluingData) : (F_tilde g).IsRealIPT :=
  F_map_isRealIPT.compress 1 g.T

lemma G_tilde_isRealIPT (g : GluingData) : (G_tilde g).IsRealIPT :=
  G_map_isRealIPT.compress g.T 1

/-- Glued 14-dimensional real IPT map
`Φ_{g, ε}(X) = ε P_2ᵀ F̃(P_1 X P_1ᵀ) P_2 + ε⁻¹ P_1ᵀ G̃(P_2 X P_2ᵀ) P_1`. -/
noncomputable def Phi_glued (g : GluingData) (ε : ℝ) : RealCPMap 14 14 :=
  (((F_tilde g).compress P_2ᵀ (P_1 g)).smul ε).add
    (((G_tilde g).compress (P_1 g)ᵀ P_2).smul ε⁻¹)

theorem Phi_glued_isRealIPT (g : GluingData) {ε : ℝ} (hε : 0 ≤ ε) : (Phi_glued g ε).IsRealIPT :=
  (((F_tilde_isRealIPT g).compress _ _).smul hε).add
    (((G_tilde_isRealIPT g).compress _ _).smul (inv_nonneg.mpr hε))

/-- Limiting map `M_T_map g = (G̃ ∘ F̃) + (X ↦ Πᵀ (F̃ ∘ G̃)(Π X Πᵀ) Π)`. -/
def GF_tilde (g : GluingData) : RealCPMap 10 10 := (G_tilde g).comp (F_tilde g)
def Delta_S_map (g : GluingData) : RealCPMap 10 10 :=
  ((F_tilde g).comp (G_tilde g)).compress (Pi_bridge g)ᵀ (Pi_bridge g)
def M_T_map (g : GluingData) : RealCPMap 10 10 := (GF_tilde g).add (Delta_S_map g)
def N_0_map (g : GluingData) : RealCPMap 10 10 :=
  ((G_tilde g).compress 1 (Pi_bridge g)).comp ((G_tilde g).compress 1 (Pi_bridge g))

/-- Lemma 5.1(a): Exact zero-overlap Kraus cancellation `Πᵀ K̃_{r,s} Πᵀ = 0`. -/
theorem zero_overlap_kraus_cancel (g : GluingData) (idx : Fin 15) :
    (Pi_bridge g)ᵀ * (F_tilde g).kraus idx * (Pi_bridge g)ᵀ = 0 := by
  have hK : (F_tilde g).kraus idx = (K_F_int idx).map Int.cast * g.T := by
    simp [F_tilde, F_map, RealCPMap.compress]
  have hPiT : (Pi_bridge g)ᵀ = g.Q_S * Q_Smidᵀ := by
    rw [Pi_bridge_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hPiT, hK]
  have hmid : Q_Smidᵀ * ((K_F_int idx).map (Int.cast : ℤ → ℝ) * g.T * g.Q_S) = 0 := by
    rw [Matrix.mul_assoc ((K_F_int idx).map (Int.cast : ℤ → ℝ)) g.T g.Q_S]
    ext a b
    change ∑ i : Fin 6, Q_Smid i a * ((K_F_int idx).map (Int.cast : ℤ → ℝ) * (g.T * g.Q_S)) i b = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ C_mid_idx
    · have hinner : ((K_F_int idx).map (Int.cast : ℤ → ℝ) * (g.T * g.Q_S)) i b = 0 := by
        change ∑ j : Fin 10, ((K_F_int idx).map (Int.cast : ℤ → ℝ)) i j * (g.T * g.Q_S) j b = 0
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j ∈ S_in_idx
        · have hjC : j ∈ C_in_idx := by
            fin_cases j <;> simp [S_in_idx, C_in_idx] at hj ⊢
          simp [zero_overlap_block idx i hi j hjC]
        · rw [g.T_QS_in_S j b hj, mul_zero]
      rw [hinner, mul_zero]
    · have hQ0 : Q_Smid i a = 0 := by
        fin_cases i <;> fin_cases a <;> simp [C_mid_idx, Q_Smid] at hi ⊢
      rw [hQ0, zero_mul]
  calc
    g.Q_S * Q_Smidᵀ * ((K_F_int idx).map Int.cast * g.T) * (g.Q_S * Q_Smidᵀ)
      = g.Q_S * (Q_Smidᵀ * ((K_F_int idx).map Int.cast * g.T * g.Q_S)) * Q_Smidᵀ := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hmid, Matrix.mul_zero, Matrix.zero_mul]

/-- Lemma 5.1(b): Exact square-compression identity (Equation (5.2)) for `Φ_{g, ε}`. -/
theorem zero_overlap_cancellation (g : GluingData) {ε : ℝ} (hε : 0 < ε)
    (X : Matrix (Fin 10) (Fin 10) ℝ) :
    (((Phi_glued g ε).comp (Phi_glued g ε)).compress (P_1 g) (P_1 g)ᵀ).apply X =
      (M_T_map g).apply X + (ε⁻¹ ^ 2) • (N_0_map g).apply X := by
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hεinv0 : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε0
  have hP1 : P_1 g * (P_1 g)ᵀ = 1 := P_1_mul_transpose g
  have hP2 : P_2 * P_2ᵀ = 1 := P_2_mul_transpose
  have hPiT : P_1 g * P_2ᵀ = (Pi_bridge g)ᵀ := by
    rw [Pi_bridge, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPhi_apply : ∀ Y : Matrix (Fin 14) (Fin 14) ℝ,
      (Phi_glued g ε).apply Y =
        ε • (P_2ᵀ * (F_tilde g).apply (P_1 g * Y * (P_1 g)ᵀ) * P_2) +
        ε⁻¹ • ((P_1 g)ᵀ * (G_tilde g).apply (P_2 * Y * P_2ᵀ) * P_1 g) := by
    intro Y
    simp only [Phi_glued, RealCPMap.add_apply, RealCPMap.smul_apply hε0,
      RealCPMap.smul_apply hεinv0, RealCPMap.compress_apply, Matrix.transpose_transpose]
  have hstep1 : (Phi_glued g ε).apply ((P_1 g)ᵀ * X * P_1 g) =
      ε • (P_2ᵀ * (F_tilde g).apply X * P_2) +
      ε⁻¹ • ((P_1 g)ᵀ * (G_tilde g).apply (Pi_bridge g * X * (Pi_bridge g)ᵀ) * P_1 g) := by
    rw [hPhi_apply]
    have h1 : P_1 g * ((P_1 g)ᵀ * X * P_1 g) * (P_1 g)ᵀ = X := by
      calc P_1 g * ((P_1 g)ᵀ * X * P_1 g) * (P_1 g)ᵀ
          = (P_1 g * (P_1 g)ᵀ) * X * (P_1 g * (P_1 g)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hP1, Matrix.one_mul, Matrix.mul_one]
    have h2 : P_2 * ((P_1 g)ᵀ * X * P_1 g) * P_2ᵀ = Pi_bridge g * X * (Pi_bridge g)ᵀ := by
      simp only [Pi_bridge, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1, h2]
  have hcancel : (Pi_bridge g)ᵀ * (F_tilde g).apply ((Pi_bridge g)ᵀ * (F_tilde g).apply X * Pi_bridge g) *
      Pi_bridge g = 0 := by
    change (Pi_bridge g)ᵀ * (∑ r : Fin 15, (F_tilde g).kraus r *
        ((Pi_bridge g)ᵀ * (F_tilde g).apply X * Pi_bridge g) * ((F_tilde g).kraus r)ᵀ) *
      Pi_bridge g = 0
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun r _ => ?_
    calc
      (Pi_bridge g)ᵀ * ((F_tilde g).kraus r * ((Pi_bridge g)ᵀ * (F_tilde g).apply X * Pi_bridge g) *
          ((F_tilde g).kraus r)ᵀ) * Pi_bridge g
        = ((Pi_bridge g)ᵀ * (F_tilde g).kraus r * (Pi_bridge g)ᵀ) *
          (F_tilde g).apply X *
          ((Pi_bridge g)ᵀ * (F_tilde g).kraus r * (Pi_bridge g)ᵀ)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 0 := by rw [zero_overlap_kraus_cancel g r, Matrix.zero_mul, Matrix.zero_mul]
  rw [RealCPMap.compress_apply, RealCPMap.comp_apply, Matrix.transpose_transpose, hstep1,
    hPhi_apply]
  -- Simplify the four block contractions under `P_1` and `P_2`
  have hA1 : P_1 g * (ε • (P_2ᵀ * (F_tilde g).apply X * P_2) +
      ε⁻¹ • ((P_1 g)ᵀ * (G_tilde g).apply (Pi_bridge g * X * (Pi_bridge g)ᵀ) * P_1 g)) * (P_1 g)ᵀ =
      ε • ((Pi_bridge g)ᵀ * (F_tilde g).apply X * Pi_bridge g) +
      ε⁻¹ • (G_tilde g).apply (Pi_bridge g * X * (Pi_bridge g)ᵀ) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · congr 1
      calc P_1 g * (P_2ᵀ * (F_tilde g).apply X * P_2) * (P_1 g)ᵀ
          = (P_1 g * P_2ᵀ) * (F_tilde g).apply X * (P_2 * (P_1 g)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (Pi_bridge g)ᵀ * (F_tilde g).apply X * Pi_bridge g := by rw [hPiT, Pi_bridge]
    · congr 1
      calc P_1 g * ((P_1 g)ᵀ * (G_tilde g).apply (Pi_bridge g * X * (Pi_bridge g)ᵀ) * P_1 g) * (P_1 g)ᵀ
          = (P_1 g * (P_1 g)ᵀ) * (G_tilde g).apply (Pi_bridge g * X * (Pi_bridge g)ᵀ) *
              (P_1 g * (P_1 g)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (G_tilde g).apply (Pi_bridge g * X * (Pi_bridge g)ᵀ) := by rw [hP1, Matrix.one_mul, Matrix.mul_one]
  have hA2 : P_2 * (ε • (P_2ᵀ * (F_tilde g).apply X * P_2) +
      ε⁻¹ • ((P_1 g)ᵀ * (G_tilde g).apply (Pi_bridge g * X * (Pi_bridge g)ᵀ) * P_1 g)) * P_2ᵀ =
      ε • (F_tilde g).apply X +
      ε⁻¹ • (Pi_bridge g * (G_tilde g).apply (Pi_bridge g * X * (Pi_bridge g)ᵀ) * (Pi_bridge g)ᵀ) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · congr 1
      calc P_2 * (P_2ᵀ * (F_tilde g).apply X * P_2) * P_2ᵀ
          = (P_2 * P_2ᵀ) * (F_tilde g).apply X * (P_2 * P_2ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (F_tilde g).apply X := by rw [hP2, Matrix.one_mul, Matrix.mul_one]
    · congr 1
      simp only [Pi_bridge, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hA1, hA2, RealCPMap.apply_add, RealCPMap.apply_add, RealCPMap.apply_smul, RealCPMap.apply_smul,
    RealCPMap.apply_smul, RealCPMap.apply_smul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hP1P2 : ∀ Z : Matrix (Fin 6) (Fin 6) ℝ,
      P_1 g * (P_2ᵀ * Z * P_2) * (P_1 g)ᵀ = (Pi_bridge g)ᵀ * Z * Pi_bridge g := fun Z => by
    calc P_1 g * (P_2ᵀ * Z * P_2) * (P_1 g)ᵀ
        = (P_1 g * P_2ᵀ) * Z * (P_2 * (P_1 g)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (Pi_bridge g)ᵀ * Z * Pi_bridge g := by rw [hPiT, Pi_bridge]
  have hP1P1 : ∀ Z : Matrix (Fin 10) (Fin 10) ℝ,
      P_1 g * ((P_1 g)ᵀ * Z * P_1 g) * (P_1 g)ᵀ = Z := fun Z => by
    calc P_1 g * ((P_1 g)ᵀ * Z * P_1 g) * (P_1 g)ᵀ
        = (P_1 g * (P_1 g)ᵀ) * Z * (P_1 g * (P_1 g)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [hP1, Matrix.one_mul, Matrix.mul_one]
  rw [hP1P2, hP1P2, hP1P1, hP1P1, hcancel, smul_zero, zero_add]
  simp only [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hε), inv_mul_cancel₀ (ne_of_gt hε),
    one_smul, M_T_map, GF_tilde, Delta_S_map, N_0_map, RealCPMap.add_apply, RealCPMap.comp_apply,
    RealCPMap.compress_apply, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
    Matrix.transpose_transpose, sq]
  abel

lemma zero_overlap_choiC (g : GluingData) {ε : ℝ} (hε : 0 < ε) :
    (((Phi_glued g ε).comp (Phi_glued g ε)).compress (P_1 g) (P_1 g)ᵀ).choiC =
      (M_T_map g).choiC + ((ε⁻¹ ^ 2 : ℝ) : ℂ) • (N_0_map g).choiC := by
  ext ⟨i, p⟩ ⟨j, q⟩
  have h := congrArg (fun M => (M p q : ℂ)) (zero_overlap_cancellation g hε (Matrix.single i j 1))
  simpa [RealCPMap.choiC, RealCPMap.choi] using h

private lemma matrix_map_ofReal_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

/-- **Proposition 5.2 (Range-Kernel Entanglement Certificate)**:
If `u_3 ∈ C_in \ {0}` satisfies `u_3 ⊥ T^{-2} S` and `⟨u_3 ⊗ e_9, Z (u_3 ⊗ e_9)⟩ > 0`,
then the limiting Choi matrix `(M_T_map g).choiC` is NOT `ℂ`-separable (and has strictly positive trace). -/
theorem MT_not_complex_separable (g : GluingData) (u3 : Fin 10 → ℝ)
    (hu3_Cin : ∀ i : Fin 10, i ∉ C_in_idx → u3 i = 0)
    (hu3_orth : ∀ s : Fin 10, s ∈ S_in_idx → ((g.T_inv * g.T_inv) *ᵥ u3) s = 0)
    (hwit : 0 < (star (fun a : Fin 10 × Fin 10 => (u3 a.1 : ℂ) * (e9_int a.2 : ℂ)) ⬝ᵥ
        (Z_matC *ᵥ (fun a : Fin 10 × Fin 10 => (u3 a.1 : ℂ) * (e9_int a.2 : ℂ)))).re) :
    ¬ IsComplexSeparable (M_T_map g).choiC ∧ 0 < (M_T_map g).choiC.trace.re := by
  set TC : Matrix (Fin 10) (Fin 10) ℂ := g.T.map Complex.ofReal
  set TinvC : Matrix (Fin 10) (Fin 10) ℂ := g.T_inv.map Complex.ofReal
  have hTTinvC : TC * TinvC = 1 := by
    rw [matrix_map_ofReal_mul, g.T_mul_inv]
    ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have hTinvTC : TinvC * TC = 1 := by
    rw [matrix_map_ofReal_mul, g.T_inv_mul]
    ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have hTC_H : TCᴴ = TC := by
    ext a b; simpa [TC, Matrix.conjTranspose_apply] using congrArg (fun X => (X a b : ℂ)) g.T_symm
  have hTinvC_H : TinvCᴴ = TinvC := by
    ext a b; simpa [TinvC, Matrix.conjTranspose_apply] using congrArg (fun X => (X a b : ℂ)) g.T_inv_symm
  -- Product-vector action of `(GF_tilde g).choiC`:
  -- `⟨u ⊗ v, (GF_tilde g).choiC (u ⊗ v)⟩ = ⟨(T u) ⊗ (T v), Z_matC ((T u) ⊗ (T v))⟩`.
  have hGF_quad : ∀ x y : Fin 10 → ℂ,
      star (fun a : Fin 10 × Fin 10 => x a.1 * y a.2) ⬝ᵥ
          ((GF_tilde g).choiC *ᵥ (fun a : Fin 10 × Fin 10 => x a.1 * y a.2)) =
        star (fun a : Fin 10 × Fin 10 => (TC *ᵥ x) a.1 * (TC *ᵥ y) a.2) ⬝ᵥ
          (Z_matC *ᵥ (fun a : Fin 10 × Fin 10 => (TC *ᵥ x) a.1 * (TC *ᵥ y) a.2)) := by
    intro x y
    rw [GF_tilde, RealCPMap.choiC_quad_prod_of_ipt ((G_tilde_isRealIPT g).comp (F_tilde_isRealIPT g)),
      Z_matC, RealCPMap.choiC_quad_prod_of_ipt GF_map_isRealIPT]
    have hvec : ∀ z : Fin 10 → ℂ,
        TC * Matrix.vecMulVec z (star z) * TCᴴ = Matrix.vecMulVec (TC *ᵥ z) (star (TC *ᵥ z)) := by
      intro z; ext a b
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
        Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hGF_applyC : ((G_tilde g).comp (F_tilde g)).applyC (Matrix.vecMulVec x (star x)) =
        TC * GF_map.applyC (Matrix.vecMulVec (TC *ᵥ x) (star (TC *ᵥ x))) * TCᴴ := by
      simp only [F_tilde, G_tilde, GF_map, RealCPMap.comp_applyC, RealCPMap.compress_applyC]
      have h16 : ((1 : Matrix (Fin 6) (Fin 6) ℝ).map Complex.ofReal) = 1 := by
        ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
      simp only [h16, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      change TC * G_map.applyC (F_map.applyC (TC * Matrix.vecMulVec x (star x) * TCᴴ)) * TCᴴ = _
      rw [hvec x]
    rw [hGF_applyC, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    conv_lhs => arg 1; rw [← hTC_H]
    rw [← Matrix.star_mulVec, hTC_H]
  -- Kernel membership for `(GF_tilde g).choiC` on any `(T⁻¹ u) ⊗ (T⁻¹ v)` with `u ⊗ v ∈ ker(Z)`
  have hGF_ker : ∀ u v : Fin 10 → ℂ,
      Z_matC *ᵥ (fun a : Fin 10 × Fin 10 => u a.1 * v a.2) = 0 →
      (GF_tilde g).choiC *ᵥ (fun a : Fin 10 × Fin 10 => (TinvC *ᵥ u) a.1 * (TinvC *ᵥ v) a.2) = 0 := by
    intro u v hz
    apply posSemidef_mulVec_eq_zero_of_quad_eq_zero (GF_tilde g).choiC_posSemidef
    rw [hGF_quad, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hTTinvC, Matrix.one_mulVec,
      Matrix.one_mulVec, hz, dotProduct_zero]
  -- Kernel membership for `(Delta_S_map g).choiC` on any `v` satisfying `(Q_S Q_Sᵀ ⊗ Q_S Q_Sᵀ) v = 0`
  set PS : Matrix (Fin 10) (Fin 10) ℝ := g.Q_S * g.Q_Sᵀ
  set PSC : Matrix (Fin 10) (Fin 10) ℂ := PS.map Complex.ofReal
  have hDelta_ker : ∀ v : Fin 10 × Fin 10 → ℂ,
      (∀ a b : Fin 2, ∑ i : Fin 10, ∑ j : Fin 10,
          (g.Q_S i a : ℂ) * (g.Q_S j b : ℂ) * v (i, j) = 0) →
      (Delta_S_map g).choiC *ᵥ v = 0 := by
    intro v hv
    apply posSemidef_mulVec_eq_zero_of_quad_eq_zero (Delta_S_map g).choiC_posSemidef
    rw [RealCPMap.choiC_eq_sum_vecMulVec, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    -- Show `star (krausVec ((Delta_S_map g).kraus r)) ⬝ᵥ v = 0`
    have hinner : star (fun a : Fin 10 × Fin 10 => (RealCPMap.krausVec ((Delta_S_map g).kraus r) a : ℂ)) ⬝ᵥ v = 0 := by
      -- Every Kraus operator of `Delta_S_map g` has the form `Q_S * C * Q_Sᵀ`
      let K0 : Matrix (Fin 6) (Fin 6) ℝ := ((F_tilde g).comp (G_tilde g)).kraus r
      let Cmat : Matrix (Fin 2) (Fin 2) ℝ := Q_Smidᵀ * K0 * Q_Smid
      have hKr : (Delta_S_map g).kraus r = g.Q_S * Cmat * g.Q_Sᵀ := by
        change (Pi_bridge g)ᵀ * K0 * Pi_bridge g = g.Q_S * (Q_Smidᵀ * K0 * Q_Smid) * g.Q_Sᵀ
        rw [Pi_bridge_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      have hdot :
          star (fun a : Fin 10 × Fin 10 => (RealCPMap.krausVec ((Delta_S_map g).kraus r) a : ℂ)) ⬝ᵥ v =
          ∑ b : Fin 2, ∑ a : Fin 2, (Cmat b a : ℂ) *
            ∑ i : Fin 10, ∑ j : Fin 10, (g.Q_S i a : ℂ) * (g.Q_S j b : ℂ) * v (i, j) := by
        calc
          star (fun p : Fin 10 × Fin 10 => (RealCPMap.krausVec ((Delta_S_map g).kraus r) p : ℂ)) ⬝ᵥ v
            = ∑ p : Fin 10 × Fin 10, ∑ q : Fin 2 × Fin 2,
                (Cmat q.1 q.2 : ℂ) * ((g.Q_S p.1 q.2 : ℂ) * (g.Q_S p.2 q.1 : ℂ) * v p) := by
              simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
              refine Finset.sum_congr rfl fun p _ => ?_
              simp only [RealCPMap.krausVec, hKr, Matrix.mul_apply, Matrix.transpose_apply,
                Complex.ofReal_sum, Complex.ofReal_mul, Fintype.sum_prod_type]
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ q : Fin 2 × Fin 2, ∑ p : Fin 10 × Fin 10,
                (Cmat q.1 q.2 : ℂ) * ((g.Q_S p.1 q.2 : ℂ) * (g.Q_S p.2 q.1 : ℂ) * v p) :=
              Finset.sum_comm
          _ = ∑ b : Fin 2, ∑ a : Fin 2, (Cmat b a : ℂ) *
                ∑ i : Fin 10, ∑ j : Fin 10, (g.Q_S i a : ℂ) * (g.Q_S j b : ℂ) * v (i, j) := by
              simp only [Fintype.sum_prod_type, Finset.mul_sum]
      rw [hdot]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => by rw [hv a b, mul_zero]
    have hmul : Matrix.vecMulVec
        (fun a => (RealCPMap.krausVec ((Delta_S_map g).kraus r) a : ℂ))
        (star (fun a => (RealCPMap.krausVec ((Delta_S_map g).kraus r) a : ℂ))) *ᵥ v = 0 := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.zero_apply]
      have : ∑ y, (RealCPMap.krausVec ((Delta_S_map g).kraus r) x : ℂ) *
            star (RealCPMap.krausVec ((Delta_S_map g).kraus r) y : ℂ) * v y =
          (RealCPMap.krausVec ((Delta_S_map g).kraus r) x : ℂ) *
            (star (fun a => (RealCPMap.krausVec ((Delta_S_map g).kraus r) a : ℂ)) ⬝ᵥ v) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]
      rw [this, hinner, mul_zero]
    rw [hmul, dotProduct_zero]
  -- Witness vector `u3_tilde ⊗ (T⁻¹ e_9)` has strictly positive quadratic form under `M_T_map g`!
  let u3C : Fin 10 → ℂ := fun i => (u3 i : ℂ)
  let e9C : Fin 10 → ℂ := fun i => (e9_int i : ℂ)
  let u3_tilde : Fin 10 → ℂ := TinvC *ᵥ u3C
  let e9_tilde : Fin 10 → ℂ := TinvC *ᵥ e9C
  let witVec : Fin 10 × Fin 10 → ℂ := fun a => u3_tilde a.1 * e9_tilde a.2
  have hwit_MT : 0 < (star witVec ⬝ᵥ ((M_T_map g).choiC *ᵥ witVec)).re := by
    rw [M_T_map, RealCPMap.add_choiC, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have h1 : (star witVec ⬝ᵥ ((GF_tilde g).choiC *ᵥ witVec)).re =
        (star (fun a : Fin 10 × Fin 10 => u3C a.1 * e9C a.2) ⬝ᵥ
          (Z_matC *ᵥ (fun a : Fin 10 × Fin 10 => u3C a.1 * e9C a.2))).re := by
      rw [hGF_quad, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hTTinvC, Matrix.one_mulVec,
        Matrix.one_mulVec]
    have h2 : 0 ≤ (star witVec ⬝ᵥ ((Delta_S_map g).choiC *ᵥ witVec)).re := by
      simpa [RCLike.re_to_complex] using (Delta_S_map g).choiC_posSemidef.re_dotProduct_nonneg witVec
    linarith
  -- Deduce `Tr((M_T_map g).choiC).re > 0` right away from `hwit_MT` and PSD!
  have hMT_tr_pos : 0 < (M_T_map g).choiC.trace.re := by
    have hpsd := (M_T_map g).choiC_posSemidef
    by_contra hle
    have htr0 : (M_T_map g).choiC.trace.re ≤ 0 := not_lt.mp hle
    have hdiag0 : ∀ a : Fin 10 × Fin 10, ((M_T_map g).choiC a a).re = 0 := by
      have hge : ∀ a, 0 ≤ ((M_T_map g).choiC a a).re := fun a =>
        (Complex.le_def.mp hpsd.diag_nonneg).1
      have hsum : ∑ a : Fin 10 × Fin 10, ((M_T_map g).choiC a a).re = 0 := by
        have hre : (M_T_map g).choiC.trace.re = ∑ a, ((M_T_map g).choiC a a).re := by
          change (∑ a, (M_T_map g).choiC a a).re = _; rw [Complex.re_sum]
        have hnonneg : 0 ≤ ∑ a, ((M_T_map g).choiC a a).re := Finset.sum_nonneg fun a _ => hge a
        linarith
      intro a
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hge b)).mp hsum a (Finset.mem_univ a)
    have hM0 : (M_T_map g).choiC = 0 := by
      ext a b
      have hcol0 : (M_T_map g).choiC *ᵥ Pi.single b 1 = 0 := by
        apply posSemidef_mulVec_eq_zero_of_quad_eq_zero hpsd
        have hre : ((M_T_map g).choiC b b).re = 0 := hdiag0 b
        have him : ((M_T_map g).choiC b b).im = 0 := (Complex.le_def.mp hpsd.diag_nonneg).2.symm
        have hbb : (M_T_map g).choiC b b = 0 := Complex.ext hre him
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hbb
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hcol0 a
    rw [hM0, Matrix.zero_mulVec, dotProduct_zero] at hwit_MT
    simp at hwit_MT
  refine ⟨?_, hMT_tr_pos⟩
  -- Now prove `¬ IsComplexSeparable (M_T_map g).choiC` by the range-kernel obstruction!
  rintro ⟨k, a, b, hsep⟩
  -- Key orthogonality property: `u3_tilde` is orthogonal to `g.Q_S` (every column of `g.Q_S`)
  have hu3_tilde_orth_QS : ∀ c : Fin 2, ∑ i : Fin 10, (g.Q_S i c : ℂ) * u3_tilde i = 0 := by
    intro c
    have hreal : ∑ i : Fin 10, g.Q_S i c * (g.T_inv *ᵥ u3) i = 0 := by
      set w : Fin 10 → ℝ := (g.T_inv * g.T_inv) *ᵥ u3
      have h1 : ∑ i : Fin 10, g.Q_S i c * (g.T_inv *ᵥ u3) i =
          ∑ s : Fin 10, (g.T * g.Q_S) s c * w s := by
        have hw : g.T_inv *ᵥ u3 = g.T *ᵥ w := by
          simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, g.T_mul_inv, Matrix.one_mul]
        rw [hw]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
        have hTs : g.T i s = g.T s i := congrArg (fun X => X s i) g.T_symm
        rw [hTs]; ring
      rw [h1]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hs : s ∈ S_in_idx
      · rw [show w s = 0 from hu3_orth s hs, mul_zero]
      · rw [g.T_QS_in_S s c hs, zero_mul]
    have hC := congrArg Complex.ofReal hreal
    simpa [u3_tilde, TinvC, u3C, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
      Complex.ofReal_mul] using hC
  -- Every kernel vector `v` of `(M_T_map g).choiC` is orthogonal to EVERY product vector `a ℓ ⊗ b ℓ`!
  have hker_orth : ∀ v : Fin 10 × Fin 10 → ℂ, (M_T_map g).choiC *ᵥ v = 0 →
      ∀ ℓ : Fin k, star (fun p : Fin 10 × Fin 10 => a ℓ p.1 * b ℓ p.2) ⬝ᵥ v = 0 := by
    intro v hv ℓ
    have hsum0 : ∑ r : Fin k, Complex.normSq (star (fun p => a r p.1 * b r p.2) ⬝ᵥ v) = 0 := by
      have h0 : (star v ⬝ᵥ ((M_T_map g).choiC *ᵥ v)).re = 0 := by rw [hv, dotProduct_zero]; simp
      rw [hsep, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at h0
      have hterm : ∀ r : Fin k,
          (star v ⬝ᵥ (prodProjC (a r) (b r) *ᵥ v)).re =
            Complex.normSq (star (fun p => a r p.1 * b r p.2) ⬝ᵥ v) := by
        intro r
        set z := star (fun p : Fin 10 × Fin 10 => a r p.1 * b r p.2) ⬝ᵥ v
        have hq : star v ⬝ᵥ (prodProjC (a r) (b r) *ᵥ v) = star z * z := by
          simp only [z, prodProjC, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
            Pi.star_apply, star_sum, star_mul', star_star]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [hq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      simpa [hterm] using h0
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Complex.normSq_nonneg _)).mp hsum0 ℓ (Finset.mem_univ ℓ))
  -- Helper: any vector in `ker(GF_tilde)` and orthogonal to `S̃ ⊗ S̃` lies in `ker(M_T_map g)`!
  have hker_MT : ∀ v : Fin 10 × Fin 10 → ℂ,
      (GF_tilde g).choiC *ᵥ v = 0 →
      (∀ c1 c2 : Fin 2, ∑ i : Fin 10, ∑ j : Fin 10, (g.Q_S i c1 : ℂ) * (g.Q_S j c2 : ℂ) * v (i, j) = 0) →
      (M_T_map g).choiC *ᵥ v = 0 := by
    intro v h1 h2
    rw [M_T_map, RealCPMap.add_choiC, Matrix.add_mulVec, h1, hDelta_ker v h2, add_zero]
  -- Prove `∀ ℓ, star (a ℓ ⊗ b ℓ) ⬝ᵥ witVec = 0`!
  have hall_orth : ∀ ℓ : Fin k, star (fun p : Fin 10 × Fin 10 => a ℓ p.1 * b ℓ p.2) ⬝ᵥ witVec = 0 := by
    intro ℓ
    have hfactor : star (fun p : Fin 10 × Fin 10 => a ℓ p.1 * b ℓ p.2) ⬝ᵥ witVec =
        (star (a ℓ) ⬝ᵥ u3_tilde) * (star (b ℓ) ⬝ᵥ e9_tilde) := by
      simp only [witVec, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hfactor]
    by_cases ha_orth : star (a ℓ) ⬝ᵥ u3_tilde = 0
    · rw [ha_orth, zero_mul]
    · by_cases hb0 : b ℓ = 0
      · simp [hb0]
      · exfalso
        have ha0 : a ℓ ≠ 0 := fun h => ha_orth (by simp [h])
        -- Step A (Linear family): For every `w ∈ C_in`, `u3_tilde ⊗ (T⁻¹ w) ∈ ker(M_T)`, so `b ℓ ⊥ T⁻¹ C_in`!
        have hb_perp_Cin : ∀ idx : Fin 10, idx ∈ C_in_idx →
            star (b ℓ) ⬝ᵥ (TinvC *ᵥ Pi.single idx 1) = 0 := by
          intro idx hidx
          let wC : Fin 10 → ℂ := Pi.single idx 1
          have hw_Cin : ∀ j, j ∉ C_in_idx → wC j = 0 := fun j hj =>
            Pi.single_eq_of_ne (fun h : j = idx => hj (h ▸ hidx)) _
          have hu3_CinC : ∀ j, j ∉ C_in_idx → u3C j = 0 := fun j hj => by
            simp [u3C, hu3_Cin j hj]
          let v : Fin 10 × Fin 10 → ℂ := fun p => u3_tilde p.1 * (TinvC *ᵥ wC) p.2
          have hv_ker : (M_T_map g).choiC *ᵥ v = 0 := by
            refine hker_MT v (hGF_ker u3C wC (kerZ_contains_Cin_tensor u3C wC hu3_CinC hw_Cin)) ?_
            intro c1 c2
            have hsep_sum : ∑ i : Fin 10, ∑ j : Fin 10,
                (g.Q_S i c1 : ℂ) * (g.Q_S j c2 : ℂ) * (u3_tilde i * (TinvC *ᵥ wC) j) =
                (∑ i : Fin 10, (g.Q_S i c1 : ℂ) * u3_tilde i) *
                (∑ j : Fin 10, (g.Q_S j c2 : ℂ) * (TinvC *ᵥ wC) j) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            change ∑ i : Fin 10, ∑ j : Fin 10,
              (g.Q_S i c1 : ℂ) * (g.Q_S j c2 : ℂ) * (u3_tilde i * (TinvC *ᵥ wC) j) = 0
            rw [hsep_sum, hu3_tilde_orth_QS c1, zero_mul]
          have horth := hker_orth v hv_ker ℓ
          have hfac : star (fun p : Fin 10 × Fin 10 => a ℓ p.1 * b ℓ p.2) ⬝ᵥ v =
              (star (a ℓ) ⬝ᵥ u3_tilde) * (star (b ℓ) ⬝ᵥ (TinvC *ᵥ wC)) := by
            simp only [v, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hfac] at horth
          exact (mul_eq_zero.mp horth).resolve_left ha_orth
        -- Define `α := T⁻¹ a ℓ ≠ 0` and `β := T⁻¹ b ℓ ∈ C_in^⊥ \ {0}`
        let α : Fin 10 → ℂ := TinvC *ᵥ a ℓ
        let β : Fin 10 → ℂ := TinvC *ᵥ b ℓ
        have hα_ne : α ≠ 0 := fun h => ha0 (by
          have := congrArg (TC *ᵥ ·) h
          rwa [Matrix.mulVec_mulVec, hTTinvC, Matrix.one_mulVec, Matrix.mulVec_zero] at this)
        have hβ_ne : β ≠ 0 := fun h => hb0 (by
          have := congrArg (TC *ᵥ ·) h
          rwa [Matrix.mulVec_mulVec, hTTinvC, Matrix.one_mulVec, Matrix.mulVec_zero] at this)
        have hβ_perp : ∀ idx : Fin 10, idx ∈ C_in_idx → β idx = 0 := by
          intro idx hidx
          have h1 := hb_perp_Cin idx hidx
          have h2 : star (b ℓ) ⬝ᵥ (TinvC *ᵥ Pi.single idx 1) = star (β idx) := by
            have hT : star (b ℓ) ⬝ᵥ (TinvC *ᵥ Pi.single idx 1) = (star (TinvC *ᵥ b ℓ)) ⬝ᵥ Pi.single idx 1 := by
              rw [Matrix.dotProduct_mulVec]
              conv_lhs => arg 1; rw [← hTinvC_H]
              rw [← Matrix.star_mulVec]
            rw [hT]; simp [β, dotProduct, Pi.single_apply]
          rw [h2] at h1
          simpa using congrArg star h1
        -- `b ℓ` is also orthogonal to `S̃ = range(Q_S)`!
        have hb_orth_QS : ∀ c : Fin 2, star (b ℓ) ⬝ᵥ (fun j => (g.Q_S j c : ℂ)) = 0 := by
          intro c
          have hEq : star (b ℓ) ⬝ᵥ (fun j => (g.Q_S j c : ℂ)) =
              star β ⬝ᵥ (fun i => ((g.T * g.Q_S) i c : ℂ)) := by
            have hQS : (fun j => (g.Q_S j c : ℂ)) = TinvC *ᵥ (fun i => ((g.T * g.Q_S) i c : ℂ)) := by
              have h1 : g.Q_S = g.T_inv * (g.T * g.Q_S) := by
                rw [← Matrix.mul_assoc, g.T_inv_mul, Matrix.one_mul]
              ext j
              have hj := congrArg (fun M => (M j c : ℂ)) h1
              simpa [TinvC, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hj
            rw [hQS, Matrix.dotProduct_mulVec]
            conv_lhs => arg 1; rw [← hTinvC_H]
            rw [← Matrix.star_mulVec]
          rw [hEq]
          simp only [dotProduct, Pi.star_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i ∈ S_in_idx
          · have hiC : i ∈ C_in_idx := by fin_cases i <;> simp [S_in_idx, C_in_idx] at hi ⊢
            rw [hβ_perp i hiC, star_zero, zero_mul]
          · rw [g.T_QS_in_S i c hi, Complex.ofReal_zero, mul_zero]
        -- Step B (Residual singular family): for all 16 points `j : Fin 16`,
        -- `(star α ⬝ᵥ veronese (x_pt j)) * (star β ⬝ᵥ veronese (x_pt j)) = 0`!
        have h16_zero : ∀ j : Fin 16,
            star α ⬝ᵥ veronese (x_pt j) = 0 ∨ star β ⬝ᵥ veronese (x_pt j) = 0 := by
          intro j
          let xj : Fin 10 → ℂ := veronese (x_pt j)
          let yj_vec : Fin 10 → ℂ := TinvC *ᵥ xj
          let pj_vec : Fin 10 → ℂ := PSC *ᵥ yj_vec
          let yj : Fin 10 × Fin 10 → ℂ := fun p => yj_vec p.1 * yj_vec p.2
          let pj : Fin 10 × Fin 10 → ℂ := fun p => pj_vec p.1 * pj_vec p.2
          let wj : Fin 10 × Fin 10 → ℂ := yj - pj
          -- `pj_vec = T⁻¹ u_S` with `u_S ∈ C_in` (since `T * Q_S` is supported in `S ⊆ C_in`)
          have hpj_ker : (GF_tilde g).choiC *ᵥ pj = 0 := by
            let uS : Fin 10 → ℂ := TC *ᵥ pj_vec
            have huS_Cin : ∀ i, i ∉ C_in_idx → uS i = 0 := by
              intro i hi
              have hiS : i ∉ S_in_idx := fun h => hi (by fin_cases i <;> simp [S_in_idx, C_in_idx] at h ⊢)
              have hTP : TC * PSC = ((g.T * g.Q_S) * g.Q_Sᵀ).map Complex.ofReal := by
                rw [matrix_map_ofReal_mul]; simp only [PS, Matrix.mul_assoc]
              have hval : uS i = ((((g.T * g.Q_S) * g.Q_Sᵀ).map Complex.ofReal) *ᵥ yj_vec) i := by
                simp only [uS, pj_vec, Matrix.mulVec_mulVec, hTP]
              rw [hval]
              change ∑ t : Fin 10, (((g.T * g.Q_S) * g.Q_Sᵀ) i t : ℂ) * yj_vec t = 0
              refine Finset.sum_eq_zero fun t _ => ?_
              have h0 : ((g.T * g.Q_S) * g.Q_Sᵀ) i t = 0 := by
                change ∑ c : Fin 2, (g.T * g.Q_S) i c * g.Q_S t c = 0
                exact Finset.sum_eq_zero fun c _ => by rw [g.T_QS_in_S i c hiS, zero_mul]
              rw [h0, Complex.ofReal_zero, zero_mul]
            have hpj_eq : pj = fun p => (TinvC *ᵥ uS) p.1 * (TinvC *ᵥ uS) p.2 := by
              have h1 : TinvC *ᵥ uS = pj_vec := by
                simp only [uS, Matrix.mulVec_mulVec, hTinvTC, Matrix.one_mulVec]
              simp only [pj, h1]
            rw [hpj_eq]
            exact hGF_ker uS uS (kerZ_contains_Cin_tensor uS uS huS_Cin huS_Cin)
          have hyj_ker : (GF_tilde g).choiC *ᵥ yj = 0 := hGF_ker xj xj (x_pt_in_kerZ j)
          have hwj_GF : (GF_tilde g).choiC *ᵥ wj = 0 := by
            simp only [wj, Matrix.mulVec_sub, hyj_ker, hpj_ker, sub_self]
          have hwj_S : ∀ c1 c2 : Fin 2,
              ∑ i : Fin 10, ∑ t : Fin 10, (g.Q_S i c1 : ℂ) * (g.Q_S t c2 : ℂ) * wj (i, t) = 0 := by
            intro c1 c2
            have hQ_pj : ∀ c : Fin 2,
                ∑ i : Fin 10, (g.Q_S i c : ℂ) * pj_vec i =
                ∑ i : Fin 10, (g.Q_S i c : ℂ) * yj_vec i := by
              intro c
              have hQT : g.Q_Sᵀ * PS = g.Q_Sᵀ := by
                simp only [PS, ← Matrix.mul_assoc, g.Q_S_orth, Matrix.one_mul]
              have hQTC : (g.Q_Sᵀ.map Complex.ofReal) * PSC = g.Q_Sᵀ.map Complex.ofReal := by
                rw [matrix_map_ofReal_mul, hQT]
              have hrow := congrFun (congrArg (· *ᵥ yj_vec) hQTC) c
              rw [← Matrix.mulVec_mulVec] at hrow
              simpa [pj_vec, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hrow
            have h1 : ∑ i : Fin 10, ∑ t : Fin 10, (g.Q_S i c1 : ℂ) * (g.Q_S t c2 : ℂ) * yj (i, t) =
                (∑ i : Fin 10, (g.Q_S i c1 : ℂ) * yj_vec i) * (∑ t : Fin 10, (g.Q_S t c2 : ℂ) * yj_vec t) := by
              simp only [yj]; simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
            have h2 : ∑ i : Fin 10, ∑ t : Fin 10, (g.Q_S i c1 : ℂ) * (g.Q_S t c2 : ℂ) * pj (i, t) =
                (∑ i : Fin 10, (g.Q_S i c1 : ℂ) * pj_vec i) * (∑ t : Fin 10, (g.Q_S t c2 : ℂ) * pj_vec t) := by
              simp only [pj]; simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
            have hsub : ∑ i : Fin 10, ∑ t : Fin 10, (g.Q_S i c1 : ℂ) * (g.Q_S t c2 : ℂ) * wj (i, t) =
                (∑ i : Fin 10, ∑ t : Fin 10, (g.Q_S i c1 : ℂ) * (g.Q_S t c2 : ℂ) * yj (i, t)) -
                (∑ i : Fin 10, ∑ t : Fin 10, (g.Q_S i c1 : ℂ) * (g.Q_S t c2 : ℂ) * pj (i, t)) := by
              simp only [wj, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
            rw [hsub, h1, h2, hQ_pj c1, hQ_pj c2, sub_self]
          have horth := hker_orth wj (hker_MT wj hwj_GF hwj_S) ℓ
          -- Since `b ℓ ⊥ range(Q_S)`, `star (b ℓ) ⬝ᵥ pj_vec = 0`, so `star (a ℓ ⊗ b ℓ) ⬝ᵥ pj = 0`!
          have hpj_orth : star (b ℓ) ⬝ᵥ pj_vec = 0 := by
            have h1 : star (b ℓ) ⬝ᵥ pj_vec =
                ∑ c : Fin 2, (star (b ℓ) ⬝ᵥ (fun j => (g.Q_S j c : ℂ))) *
                  (∑ t : Fin 10, (g.Q_S t c : ℂ) * yj_vec t) := by
              simp only [pj_vec, PSC, PS, dotProduct, Matrix.mulVec, Matrix.map_apply,
                Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun t _ => by ring
            rw [h1]
            exact Finset.sum_eq_zero fun c _ => by rw [hb_orth_QS c, zero_mul]
          have horth_sub :
              star (fun p : Fin 10 × Fin 10 => a ℓ p.1 * b ℓ p.2) ⬝ᵥ wj =
              (star (a ℓ) ⬝ᵥ yj_vec) * (star (b ℓ) ⬝ᵥ yj_vec) -
              (star (a ℓ) ⬝ᵥ pj_vec) * (star (b ℓ) ⬝ᵥ pj_vec) := by
            simp only [wj, dotProduct_sub]
            congr 1
            · simp only [yj, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
            · simp only [pj, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
          rw [horth_sub, hpj_orth, mul_zero, sub_zero] at horth
          have hα_dot : star (a ℓ) ⬝ᵥ yj_vec = star α ⬝ᵥ xj := by
            simp only [yj_vec, α]
            rw [Matrix.dotProduct_mulVec]
            conv_lhs => arg 1; rw [← hTinvC_H]
            rw [← Matrix.star_mulVec]
          have hβ_dot : star (b ℓ) ⬝ᵥ yj_vec = star β ⬝ᵥ xj := by
            simp only [yj_vec, β]
            rw [Matrix.dotProduct_mulVec]
            conv_lhs => arg 1; rw [← hTinvC_H]
            rw [← Matrix.star_mulVec]
          rw [hα_dot, hβ_dot] at horth
          exact mul_eq_zero.mp horth
        -- Count zeros: `16 ≤ 9 + 6 = 15` by Lemma 4.2 (`simultaneous_general_position_10`, `_7`)!
        classical
        set Sα := Finset.univ.filter (fun j : Fin 16 => star α ⬝ᵥ veronese (x_pt j) = 0)
        set Sβ := Finset.univ.filter (fun j : Fin 16 => star β ⬝ᵥ veronese (x_pt j) = 0)
        have hunion : (Finset.univ : Finset (Fin 16)) ⊆ Sα ∪ Sβ := by
          intro j _
          rw [Finset.mem_union]
          rcases h16_zero j with h1 | h2
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have h16_le : 16 ≤ Sα.card + Sβ.card := by
          calc 16 = (Finset.univ : Finset (Fin 16)).card := by simp
            _ ≤ (Sα ∪ Sβ).card := Finset.card_le_card hunion
            _ ≤ Sα.card + Sβ.card := Finset.card_union_le Sα Sβ
        have h9 : Sα.card ≤ 9 := simultaneous_general_position_10 α hα_ne
        have h6 : Sβ.card ≤ 6 := simultaneous_general_position_7 β hβ_ne hβ_perp
        omega
  -- Contradiction: `⟨witVec, M_T witVec⟩ = 0` vs `hwit_MT > 0`!
  have hzero : star witVec ⬝ᵥ ((M_T_map g).choiC *ᵥ witVec) = 0 := by
    rw [hsep, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    set z := star (fun p : Fin 10 × Fin 10 => a ℓ p.1 * b ℓ p.2) ⬝ᵥ witVec
    have hq : star witVec ⬝ᵥ (prodProjC (a ℓ) (b ℓ) *ᵥ witVec) = star z * z := by
      simp only [z, prodProjC, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Pi.star_apply, star_sum, star_mul', star_star]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hz0 : z = 0 := hall_orth ℓ
    rw [hq, hz0, mul_zero]
  rw [hzero] at hwit_MT
  simp at hwit_MT

/-!
## Part 3: Exact-Rational Non-TP Map `Φ_ε` (Theorem 1.1(1))
-/

private def Q_A_id_int : Matrix (Fin 10) (Fin 8) ℤ :=
  fun i k => if i.val = k.val + 2 then 1 else 0

private def Q_S_id_int : Matrix (Fin 10) (Fin 2) ℤ :=
  fun i k => if i.val = k.val then 1 else 0

/-- Exact-rational gluing data for `T = I_10` (Part (1)). -/
def gluing_nonTP : GluingData where
  T := 1
  T_inv := 1
  T_symm := Matrix.transpose_one
  T_inv_symm := Matrix.transpose_one
  T_mul_inv := Matrix.mul_one 1
  T_inv_mul := Matrix.mul_one 1
  Q_A := Q_A_id_int.map Int.cast
  Q_S := Q_S_id_int.map Int.cast
  Q_A_orth := by
    have h : Q_A_id_intᵀ * Q_A_id_int = 1 := by decide
    ext i j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun M => (M i j : ℝ)) h
  Q_S_orth := by
    have h : Q_S_id_intᵀ * Q_S_id_int = 1 := by decide
    ext i j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun M => (M i j : ℝ)) h
  Q_AS_orth := by
    have h : Q_A_id_intᵀ * Q_S_id_int = 0 := by decide
    ext i j
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrArg (fun M => (M i j : ℝ)) h
  T_QS_in_S := by
    intro i k hi
    rw [Matrix.one_mul]
    have h0 : Q_S_id_int i k = 0 := by
      fin_cases i <;> fin_cases k <;> simp [S_in_idx, Q_S_id_int] at hi ⊢
    simp [h0]

/-- The explicit exact-rational 14-dimensional real IPT map `Φ_ε : M_14(ℝ) → M_14(ℝ)`. -/
noncomputable def Phi_nonTP (ε : ℝ) : RealCPMap 14 14 := Phi_glued gluing_nonTP ε

theorem Phi_nonTP_isRealIPT {ε : ℝ} (hε : 0 ≤ ε) : (Phi_nonTP ε).IsRealIPT :=
  Phi_glued_isRealIPT gluing_nonTP hε

theorem exists_threshold_nonTP :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, ε₁ ≤ ε →
      (Phi_nonTP ε).IsRealIPT ∧ (Phi_nonTP ε).IsComplexPPT ∧
      ¬ ((Phi_nonTP ε).comp (Phi_nonTP ε)).IsComplexEB ∧
      ¬ ((Phi_nonTP ε).comp (Phi_nonTP ε)).IsRealEB := by
  have hMT := MT_not_complex_separable gluing_nonTP (fun i => (u3_nonTP_int i : ℝ))
    (fun i hi => by fin_cases i <;> simp [C_in_idx, u3_nonTP_int] at hi ⊢)
    (fun s hs => by
      simp only [gluing_nonTP, Matrix.mul_one, Matrix.one_mulVec]
      fin_cases s <;> simp [S_in_idx, u3_nonTP_int] at hs ⊢)
    (by
      have hz := Z_quad_prod_int u3_nonTP_int e9_int
      rw [cert_witness_nonTP] at hz
      have hre : (star (fun a : Fin 10 × Fin 10 => ((u3_nonTP_int a.1 : ℝ) : ℂ) * (e9_int a.2 : ℂ)) ⬝ᵥ
          (Z_matC *ᵥ (fun a : Fin 10 × Fin 10 => ((u3_nonTP_int a.1 : ℝ) : ℂ) * (e9_int a.2 : ℂ)))).re = 45 := by
        simpa using congrArg Complex.re hz
      linarith)
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_threshold_not_complexSeparable
    (M_T_map gluing_nonTP).choiC_posSemidef
    (N_0_map gluing_nonTP).choiC_posSemidef
    hMT.2 hMT.1
  refine ⟨ε₁, hε₁_pos, fun ε hε => ?_⟩
  have hε_pos : 0 < ε := lt_of_lt_of_le hε₁_pos hε
  have hIPT : (Phi_nonTP ε).IsRealIPT := Phi_nonTP_isRealIPT (le_of_lt hε_pos)
  have hsq_IPT : ((Phi_nonTP ε).comp (Phi_nonTP ε)).IsRealIPT := hIPT.comp hIPT
  have hnotC : ¬ ((Phi_nonTP ε).comp (Phi_nonTP ε)).IsComplexEB := by
    intro hEB
    have hcomp := hEB.compress (P_1 gluing_nonTP) (P_1 gluing_nonTP)ᵀ
    rw [RealCPMap.IsComplexEB, Phi_nonTP, zero_overlap_choiC gluing_nonTP hε_pos] at hcomp
    exact hε₁ ε hε hcomp
  exact ⟨hIPT, hIPT.isComplexPPT, hnotC,
    fun hR => hnotC ((RealCPMap.isRealEB_iff_isComplexEB_of_ipt hsq_IPT).mp hR)⟩

/-!
## Part 4: Trace-Preserving Real IPT Quantum Channel `Θ_ε` (Theorem 1.1(2))
-/

/-- Real CP map realization of the rank-1 absorbing sink `Y ↦ Tr(R Y) w wᵀ` for any real
symmetric PSD matrix `R : Matrix (Fin n) (Fin n) ℝ` and any vector `w : Fin n → ℝ`. -/
noncomputable def sinkCPMap {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hR : R.PosSemidef)
    (w : Fin n → ℝ) : RealCPMap n n :=
  let hSpec := real_spectral_decomp hR.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := Classical.choose hSpec
  let ev : Fin n → ℝ := hR.isHermitian.eigenvalues
  { numKraus := n
    kraus := fun k => Matrix.vecMulVec (Real.sqrt (ev k) • w) (fun j => U j k) }

lemma sinkCPMap_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hR : R.PosSemidef)
    (w : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    (sinkCPMap R hR w).apply Y = (R * Y).trace • Matrix.vecMulVec w w := by
  let hSpec := real_spectral_decomp hR.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := Classical.choose hSpec
  have hU := Classical.choose_spec hSpec
  let ev : Fin n → ℝ := hR.isHermitian.eigenvalues
  have hev0 : ∀ k : Fin n, 0 ≤ ev k := fun k => hR.eigenvalues_nonneg k
  ext a b
  have hR_entry : ∀ i j : Fin n, R i j = ∑ k : Fin n, ev k * U i k * U j k := by
    intro i j
    have hij := congrArg (fun M => M i j) hU.2.2
    rw [Matrix.mul_apply] at hij
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply] at hij
    rw [hij]
    refine Finset.sum_congr rfl fun k _ => by ring
  have htr : (R * Y).trace = ∑ k : Fin n, ev k * ∑ i : Fin n, ∑ j : Fin n, U i k * Y j i * U j k := by
    change ∑ i : Fin n, (R * Y) i i = _
    simp only [Matrix.mul_apply, hR_entry]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change (∑ k : Fin n, (Matrix.vecMulVec (Real.sqrt (ev k) • w) (fun j => U j k) * Y *
      (Matrix.vecMulVec (Real.sqrt (ev k) • w) (fun j => U j k))ᵀ)) a b =
    (R * Y).trace * (w a * w b)
  rw [htr, Finset.sum_mul]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsq : Real.sqrt (ev k) * Real.sqrt (ev k) = ev k := Real.mul_self_sqrt (hev0 k)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  calc
    Real.sqrt (ev k) * w a * U j k * Y j i * (Real.sqrt (ev k) * w b * U i k)
      = (Real.sqrt (ev k) * Real.sqrt (ev k)) * (U i k * Y j i * U j k) * (w a * w b) := by ring
    _ = ev k * (U i k * Y j i * U j k) * (w a * w b) := by rw [hsq]

lemma sinkCPMap_isRealIPT {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hR : R.PosSemidef)
    (w : Fin n → ℝ) : (sinkCPMap R hR w).IsRealIPT := by
  rw [RealCPMap.isRealIPT_iff_apply_transpose]
  intro Y
  rw [sinkCPMap_apply, sinkCPMap_apply]
  congr 1
  have hsymm : Rᵀ = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  calc
    (R * Yᵀ).trace = ((R * Yᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (Y * Rᵀ).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (Y * R).trace := by rw [hsymm]
    _ = (R * Y).trace := Matrix.trace_mul_comm Y R

/-- Orthonormal gluing data `gluing_TP` for `T = T_TP = F^*(I_6)^{-1/2}` using Mathlib's
`stdOrthonormalBasis` on `S̃ = T⁻¹(S)` and `Ã = S̃ᗮ` in `EuclideanSpace ℝ (Fin 10)`. -/
noncomputable def gluing_TP : GluingData := by
  classical
  let E := EuclideanSpace ℝ (Fin 10)
  let v0 : E := WithLp.toLp 2 (T_TP_inv *ᵥ Pi.single 0 1)
  let v1 : E := WithLp.toLp 2 (T_TP_inv *ᵥ Pi.single 1 1)
  let Stilde : Submodule ℝ E := Submodule.span ℝ ({v0, v1} : Set E)
  have hli : LinearIndependent ℝ ![v0, v1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : T_TP_inv *ᵥ (c 0 • Pi.single 0 1 + c 1 • Pi.single 1 1) = 0 := by
      ext i
      have hi := congrArg (fun x : E => x.ofLp i) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hi
      change c 0 * (T_TP_inv *ᵥ Pi.single 0 1) i + c 1 * (T_TP_inv *ᵥ Pi.single 1 1) i = 0 at hi
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact hi
    have hmul := congrArg (T_TP *ᵥ ·) hvec
    rw [Matrix.mulVec_mulVec, T_TP_mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    intro k
    fin_cases k
    · have h0 := congrFun hmul 0; simpa [Pi.single_apply] using h0
    · have h1 := congrFun hmul 1; simpa [Pi.single_apply] using h1
  have hrange : Set.range ![v0, v1] = ({v0, v1} : Set E) := by
    ext x; simp [or_comm]
  have hfinS : Module.finrank ℝ Stilde = 2 := by
    let b2 : Module.Basis (Fin 2) ℝ Stilde :=
      Module.Basis.span hli |>.map (LinearEquiv.ofEq _ _ (by rw [hrange]))
    rw [Module.finrank_eq_card_basis b2, Fintype.card_fin]
  have hfinA : Module.finrank ℝ (Stildeᗮ) = 8 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal Stilde
    have hE : Module.finrank ℝ E = 10 :=
      (LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (Fin 10 → ℝ))).trans (Module.finrank_fin_fun ℝ)
    omega
  let bS := (stdOrthonormalBasis ℝ Stilde).reindex (finCongr hfinS)
  let bA := (stdOrthonormalBasis ℝ (Stildeᗮ)).reindex (finCongr hfinA)
  let QS : Matrix (Fin 10) (Fin 2) ℝ := fun i k => (bS k).1.ofLp i
  let QA : Matrix (Fin 10) (Fin 8) ℝ := fun i k => (bA k).1.ofLp i
  have hinner_eq : ∀ x y : E, @inner ℝ E _ x y = ∑ i : Fin 10, x.ofLp i * y.ofLp i := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine
    { T := T_TP
      T_inv := T_TP_inv
      T_symm := T_TP_symm
      T_inv_symm := T_TP_inv_symm
      T_mul_inv := T_TP_mul_inv
      T_inv_mul := T_TP_inv_mul
      Q_A := QA
      Q_S := QS
      Q_A_orth := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
        dsimp only [QA]
        rw [← hinner_eq]
        by_cases hab : a = b
        · subst hab
          rw [if_pos rfl, real_inner_self_eq_norm_sq]
          have hn : ‖(bA a).1‖ = 1 := bA.orthonormal.1 a
          rw [hn, one_pow]
        · rw [if_neg hab]
          exact bA.orthonormal.2 hab
      Q_S_orth := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
        dsimp only [QS]
        rw [← hinner_eq]
        by_cases hab : a = b
        · subst hab
          rw [if_pos rfl, real_inner_self_eq_norm_sq]
          have hn : ‖(bS a).1‖ = 1 := bS.orthonormal.1 a
          rw [hn, one_pow]
        · rw [if_neg hab]
          exact bS.orthonormal.2 hab
      Q_AS_orth := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
        dsimp only [QA, QS]
        rw [← hinner_eq, real_inner_comm]
        exact (Submodule.mem_orthogonal Stilde (bA a).1).mp (bA a).2 (bS b).1 (bS b).2
      T_QS_in_S := by
        intro i k hi
        have hmem : (bS k).1 ∈ Submodule.span ℝ ({v0, v1} : Set E) := (bS k).2
        rw [Submodule.mem_span_pair] at hmem
        rcases hmem with ⟨c0, c1, hc⟩
        have hcol : (fun j : Fin 10 => QS j k) = T_TP_inv *ᵥ (c0 • Pi.single 0 1 + c1 • Pi.single 1 1) := by
          ext j
          have hj := congrArg (fun x : E => x.ofLp j) hc
          change c0 * (T_TP_inv *ᵥ Pi.single 0 1) j + c1 * (T_TP_inv *ᵥ Pi.single 1 1) j = QS j k at hj
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          exact hj.symm
        have hmul : (T_TP * QS) i k = (T_TP *ᵥ (fun j => QS j k)) i := rfl
        rw [hmul, hcol, Matrix.mulVec_mulVec, T_TP_mul_inv, Matrix.one_mulVec]
        have h0 : i ≠ 0 := fun h => hi (by simp [S_in_idx, h])
        have h1 : i ≠ 1 := fun h => hi (by simp [S_in_idx, h])
        simp [h0, h1] }

/-- Trace-preservation of `F_tilde gluing_TP`: `F̃^*(I_6) = T_TP F^*(I_6) T_TP = I_10`. -/
lemma F_tilde_TP_adjoint_one : (F_tilde gluing_TP).adjoint.apply 1 = 1 := by
  have h1 : (F_tilde gluing_TP).adjoint.apply 1 = T_TP * Fstar_I6_real * T_TP := by
    change ∑ r : Fin 15,
        ((1 : Matrix (Fin 6) (Fin 6) ℝ) * F_map.kraus r * T_TP)ᵀ *
          (1 : Matrix (Fin 6) (Fin 6) ℝ) *
          ((1 : Matrix (Fin 6) (Fin 6) ℝ) * F_map.kraus r * T_TP) =
      T_TP * (∑ r : Fin 15, (F_map.kraus r)ᵀ * (1 : Matrix (Fin 6) (Fin 6) ℝ) * F_map.kraus r) * T_TP
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_mul, T_TP_symm, Matrix.mul_assoc]
  rw [h1]
  exact T_TP_Fstar_T_TP

/-- Strict upper spectral bound `μ > 0` for `(G_tilde gluing_TP).adjoint.apply 1`. -/
noncomputable def mu_TP : ℝ :=
  1 + ∑ i : Fin 6, ∑ j : Fin 6, ((G_tilde gluing_TP).adjoint.apply 1 i j) ^ 2

lemma mu_TP_pos : 0 < mu_TP := by
  unfold mu_TP
  have h0 : 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, ((G_tilde gluing_TP).adjoint.apply 1 i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- `(mu_TP • I_6 - G̃^*(I_10))` is positive semidefinite (by Cauchy-Schwarz / Frobenius bound). -/
lemma mu_TP_sub_Gstar_psd :
    (mu_TP • (1 : Matrix (Fin 6) (Fin 6) ℝ) - (G_tilde gluing_TP).adjoint.apply 1).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  set A : Matrix (Fin 6) (Fin 6) ℝ := (G_tilde gluing_TP).adjoint.apply 1
  have hA_symm : Aᵀ = A := by
    simp only [A, RealCPMap.adjoint, RealCPMap.apply, Matrix.transpose_sum, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_one]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, star_trivial]
    have h1 : A j i = A i j := congrArg (fun M => M i j) hA_symm
    by_cases hij : i = j <;> simp [hij, Ne.symm, h1]
  · intro x
    have hquad : star x ⬝ᵥ ((mu_TP • 1 - A) *ᵥ x) =
        mu_TP * (∑ i : Fin 6, (x i) ^ 2) - ∑ i : Fin 6, ∑ j : Fin 6, A i j * (x i * x j) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, smul_eq_mul,
        Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]
    set S_A : ℝ := ∑ i : Fin 6, ∑ j : Fin 6, (A i j) ^ 2
    set S_x : ℝ := ∑ i : Fin 6, (x i) ^ 2
    have hSA0 : 0 ≤ S_A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hSx0 : 0 ≤ S_x := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hCS : (∑ i : Fin 6, ∑ j : Fin 6, A i j * (x i * x j)) ^ 2 ≤ S_A * (S_x ^ 2) := by
      have hprod : S_x ^ 2 = ∑ i : Fin 6, ∑ j : Fin 6, (x i * x j) ^ 2 := by
        simp only [S_x, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hprod]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6 × Fin 6))
        (fun p => A p.1 p.2) (fun p => x p.1 * x p.2)
      simpa only [Fintype.sum_prod_type] using h1
    have hbound : ∑ i : Fin 6, ∑ j : Fin 6, A i j * (x i * x j) ≤ (1 + S_A) * S_x := by
      have hsq : (∑ i : Fin 6, ∑ j : Fin 6, A i j * (x i * x j)) ^ 2 ≤ ((1 + S_A) * S_x) ^ 2 := by
        have hle : S_A ≤ (1 + S_A) ^ 2 := by nlinarith [sq_nonneg S_A]
        calc (∑ i : Fin 6, ∑ j : Fin 6, A i j * (x i * x j)) ^ 2
            ≤ S_A * S_x ^ 2 := hCS
          _ ≤ (1 + S_A) ^ 2 * S_x ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg S_x)
          _ = ((1 + S_A) * S_x) ^ 2 := by ring
      have hnonneg : 0 ≤ (1 + S_A) * S_x := mul_nonneg (by linarith) hSx0
      nlinarith
    have hmu : mu_TP = 1 + S_A := rfl
    rw [hmu]
    linarith

/-- Normalization constant `c_ε = (ε + μ ε⁻¹)⁻¹` (Equation (5.4)). -/
noncomputable def c_eps (ε : ℝ) : ℝ := (ε + mu_TP * ε⁻¹)⁻¹

lemma c_eps_pos {ε : ℝ} (hε : 0 < ε) : 0 < c_eps ε := by
  unfold c_eps; have := mu_TP_pos; positivity

/-- Trace-deficit operator `R_ε = I_14 - c_ε Φ_{TP, ε}^*(I_14) ∈ PSD_14(ℝ)`. -/
noncomputable def R_eps (ε : ℝ) : Matrix (Fin 14) (Fin 14) ℝ :=
  1 - c_eps ε • (Phi_glued gluing_TP ε).adjoint.apply 1

lemma Phi_TP_adjoint_one (ε : ℝ) (hε : 0 < ε) :
    (Phi_glued gluing_TP ε).adjoint.apply 1 =
      ε • ((P_1 gluing_TP)ᵀ * P_1 gluing_TP) +
      ε⁻¹ • (P_2ᵀ * (G_tilde gluing_TP).adjoint.apply 1 * P_2) := by
  have hε0 : 0 ≤ ε := le_of_lt hε
  have hεinv0 : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε0
  -- Check by `trace_transpose_mul_apply` or direct Kraus expansion!
  have h_adj_add : ∀ {n m : ℕ} (Φ Ψ : RealCPMap n m) (Y : Matrix (Fin m) (Fin m) ℝ),
      (Φ.add Ψ).adjoint.apply Y = Φ.adjoint.apply Y + Ψ.adjoint.apply Y := by
    intro n m Φ Ψ Y
    change ∑ idx : Fin (Φ.numKraus + Ψ.numKraus),
        ((Φ.add Ψ).kraus idx)ᵀ * Y * ((Φ.add Ψ).kraus idx) = _
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp [RealCPMap.add, RealCPMap.adjoint, RealCPMap.apply, Fintype.sum_sum_type]
    rfl
  have h_adj_smul : ∀ {n m : ℕ} {c : ℝ} (_ : 0 ≤ c) (Φ : RealCPMap n m) (Y : Matrix (Fin m) (Fin m) ℝ),
      (Φ.smul c).adjoint.apply Y = c • Φ.adjoint.apply Y := by
    intro n m c hc Φ Y
    simp only [RealCPMap.smul, RealCPMap.adjoint, RealCPMap.apply, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc, Finset.smul_sum]
    rfl
  have h_adj_compress : ∀ {n m n' m' : ℕ} (A : Matrix (Fin m') (Fin m) ℝ)
      (B : Matrix (Fin n) (Fin n') ℝ) (Φ : RealCPMap n m) (Y : Matrix (Fin m') (Fin m') ℝ),
      (Φ.compress A B).adjoint.apply Y = Bᵀ * Φ.adjoint.apply (Aᵀ * Y * A) * B := by
    intro n m n' m' A B Φ Y
    simp only [RealCPMap.compress, RealCPMap.adjoint, RealCPMap.apply, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    rfl
  rw [Phi_glued, h_adj_add, h_adj_smul hε0, h_adj_smul hεinv0, h_adj_compress, h_adj_compress]
  simp only [Matrix.transpose_transpose, Matrix.mul_one, P_2_mul_transpose, F_tilde_TP_adjoint_one,
    P_1_mul_transpose]

lemma R_eps_posSemidef {ε : ℝ} (hε : 0 < ε) : (R_eps ε).PosSemidef := by
  have hP1_le : ((1 : Matrix (Fin 14) (Fin 14) ℝ) - (P_1 gluing_TP)ᵀ * P_1 gluing_TP).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    set Q : Matrix (Fin 14) (Fin 14) ℝ := 1 - (P_1 gluing_TP)ᵀ * P_1 gluing_TP
    have hQ_symm : Qᵀ = Q := by simp [Q, Matrix.transpose_mul]
    have hQ_sq : Q * Q = Q := by
      simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
      have hP1 : (P_1 gluing_TP)ᵀ * P_1 gluing_TP * ((P_1 gluing_TP)ᵀ * P_1 gluing_TP) =
          (P_1 gluing_TP)ᵀ * P_1 gluing_TP := by
        calc (P_1 gluing_TP)ᵀ * P_1 gluing_TP * ((P_1 gluing_TP)ᵀ * P_1 gluing_TP)
            = (P_1 gluing_TP)ᵀ * (P_1 gluing_TP * (P_1 gluing_TP)ᵀ) * P_1 gluing_TP := by
                simp only [Matrix.mul_assoc]
          _ = (P_1 gluing_TP)ᵀ * P_1 gluing_TP := by rw [P_1_mul_transpose, Matrix.mul_one]
      rw [hP1]; abel
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hQ_symm, fun x => ?_⟩
    have : star x ⬝ᵥ (Q *ᵥ x) = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
      conv_lhs => rw [← hQ_sq, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm]; rfl
    rw [this]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hP2_le : ((1 : Matrix (Fin 14) (Fin 14) ℝ) - P_2ᵀ * P_2).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    set Q : Matrix (Fin 14) (Fin 14) ℝ := 1 - P_2ᵀ * P_2
    have hQ_symm : Qᵀ = Q := by simp [Q, Matrix.transpose_mul]
    have hQ_sq : Q * Q = Q := by
      simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
      have hP2 : P_2ᵀ * P_2 * (P_2ᵀ * P_2) = P_2ᵀ * P_2 := by
        calc P_2ᵀ * P_2 * (P_2ᵀ * P_2) = P_2ᵀ * (P_2 * P_2ᵀ) * P_2 := by simp only [Matrix.mul_assoc]
          _ = P_2ᵀ * P_2 := by rw [P_2_mul_transpose, Matrix.mul_one]
      rw [hP2]; abel
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hQ_symm, fun x => ?_⟩
    have : star x ⬝ᵥ (Q *ᵥ x) = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
      conv_lhs => rw [← hQ_sq, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm]; rfl
    rw [this]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hG_conj : (P_2ᵀ * (mu_TP • 1 - (G_tilde gluing_TP).adjoint.apply 1) * P_2).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have h := Matrix.posSemidef_iff_dotProduct_mulVec.mp mu_TP_sub_Gstar_psd
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have hH := h.1.eq
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH
      rw [hH, ← Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      simpa using h.2 (P_2 *ᵥ x)
  have hdecomp : R_eps ε =
      (c_eps ε * ε) • (1 - (P_1 gluing_TP)ᵀ * P_1 gluing_TP) +
      (c_eps ε * (mu_TP * ε⁻¹)) • (1 - P_2ᵀ * P_2) +
      (c_eps ε * ε⁻¹) • (P_2ᵀ * (mu_TP • 1 - (G_tilde gluing_TP).adjoint.apply 1) * P_2) := by
    have hsum_c : c_eps ε * ε + c_eps ε * (mu_TP * ε⁻¹) = 1 := by
      have hden : ε + mu_TP * ε⁻¹ ≠ 0 := ne_of_gt (by have := mu_TP_pos; positivity)
      unfold c_eps
      rw [← mul_add, inv_mul_cancel₀ hden]
    rw [R_eps, Phi_TP_adjoint_one ε hε]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_add, smul_sub, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    linear_combination -(if i = j then (1 : ℝ) else 0) * hsum_c
  rw [hdecomp]
  have hc := le_of_lt (c_eps_pos hε)
  have hμ := le_of_lt mu_TP_pos
  exact ((hP1_le.smul (mul_nonneg hc (le_of_lt hε))).add
    (hP2_le.smul (mul_nonneg hc (mul_nonneg hμ (inv_nonneg.mpr (le_of_lt hε)))))).add
    (hG_conj.smul (mul_nonneg hc (inv_nonneg.mpr (le_of_lt hε))))

/-- Zero-extra-dimension absorbing sink unit vector `w_sink = e_{10} ∈ B ⊂ ℝ^{14}`. -/
def w_sink : Fin 14 → ℝ := Pi.single 10 1

/-- Image `b_sink = P_2 w_sink = e_0 ∈ B ⊂ ℝ^6`. -/
def b_sink : Fin 6 → ℝ := Pi.single 0 1

lemma P_1_mulVec_w_sink : P_1 gluing_TP *ᵥ w_sink = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, w_sink, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, P_1, Pi.zero_apply]
  norm_num

lemma P_2_mulVec_w_sink : P_2 *ᵥ w_sink = b_sink := by
  ext i
  simp only [Matrix.mulVec, dotProduct, w_sink, b_sink, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, P_2, P_2_int, Matrix.map_apply]
  fin_cases i <;> simp

/-- **The Trace-Preserving 14-Dimensional Real IPT Quantum Channel `Θ_ε`** (Equation (5.4)):
`Θ_ε(Y) = c_ε Φ_{TP, ε}(Y) + Tr(R_ε Y) w_sink w_sinkᵀ`. -/
noncomputable def Theta_TP (ε : ℝ) (hε : 0 < ε) : RealCPMap 14 14 :=
  ((Phi_glued gluing_TP ε).smul (c_eps ε)).add (sinkCPMap (R_eps ε) (R_eps_posSemidef hε) w_sink)

theorem Theta_TP_isRealIPT {ε : ℝ} (hε : 0 < ε) : (Theta_TP ε hε).IsRealIPT :=
  ((Phi_glued_isRealIPT gluing_TP (le_of_lt hε)).smul (le_of_lt (c_eps_pos hε))).add
    (sinkCPMap_isRealIPT (R_eps ε) (R_eps_posSemidef hε) w_sink)

theorem Theta_TP_isTracePreserving {ε : ℝ} (hε : 0 < ε) : (Theta_TP ε hε).IsTracePreserving := by
  intro Y
  rw [Theta_TP, RealCPMap.add_apply, Matrix.trace_add,
    RealCPMap.smul_apply (le_of_lt (c_eps_pos hε)), Matrix.trace_smul,
    sinkCPMap_apply, Matrix.trace_smul, RealCPMap.trace_apply_eq_trace_adjoint_one_mul]
  have hw1 : (Matrix.vecMulVec w_sink w_sink).trace = 1 := by
    change ∑ i : Fin 14, w_sink i * w_sink i = 1
    simp [w_sink, Pi.single_apply]
  simp only [hw1, smul_eq_mul, mul_one]
  rw [R_eps, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- Deficit matrix `M_def_TP = μ I_10 - Πᵀ G̃^*(I_10) Π` appearing in the `ε^{-2}` error term. -/
noncomputable def M_def_TP : Matrix (Fin 10) (Fin 10) ℝ :=
  mu_TP • 1 - (Pi_bridge gluing_TP)ᵀ * (G_tilde gluing_TP).adjoint.apply 1 * Pi_bridge gluing_TP

lemma M_def_TP_posSemidef : M_def_TP.PosSemidef := by
  have hPi_le : ((1 : Matrix (Fin 10) (Fin 10) ℝ) - (Pi_bridge gluing_TP)ᵀ * Pi_bridge gluing_TP).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hPiT : (Pi_bridge gluing_TP)ᵀ * Pi_bridge gluing_TP = gluing_TP.Q_S * gluing_TP.Q_Sᵀ := by
      rw [Pi_bridge_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hSmid : Q_Smidᵀ * Q_Smid = 1 := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [Q_Smid, Matrix.mul_apply, Matrix.transpose_apply]
      calc gluing_TP.Q_S * Q_Smidᵀ * (Q_Smid * gluing_TP.Q_Sᵀ)
          = gluing_TP.Q_S * (Q_Smidᵀ * Q_Smid) * gluing_TP.Q_Sᵀ := by simp only [Matrix.mul_assoc]
        _ = gluing_TP.Q_S * gluing_TP.Q_Sᵀ := by rw [hSmid, Matrix.mul_one]
    have hQA : 1 - gluing_TP.Q_S * gluing_TP.Q_Sᵀ = gluing_TP.Q_A * gluing_TP.Q_Aᵀ :=
      (eq_sub_of_add_eq gluing_TP.Q_complete).symm
    rw [hPiT, hQA]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose], fun x => ?_⟩
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hconj : ((Pi_bridge gluing_TP)ᵀ * (mu_TP • 1 - (G_tilde gluing_TP).adjoint.apply 1) *
      Pi_bridge gluing_TP).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have h := Matrix.posSemidef_iff_dotProduct_mulVec.mp mu_TP_sub_Gstar_psd
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have hH := h.1.eq
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH
      rw [hH, ← Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      simpa using h.2 (Pi_bridge gluing_TP *ᵥ x)
  have hEq : M_def_TP = mu_TP • (1 - (Pi_bridge gluing_TP)ᵀ * Pi_bridge gluing_TP) +
      (Pi_bridge gluing_TP)ᵀ * (mu_TP • 1 - (G_tilde gluing_TP).adjoint.apply 1) *
        Pi_bridge gluing_TP := by
    simp only [M_def_TP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, smul_sub]
    abel
  rw [hEq]
  exact (hPi_le.smul (le_of_lt mu_TP_pos)).add hconj

/-- Direct CP map realization of `X ↦ Tr(M_def_TP X) G̃(b_sink b_sinkᵀ)`. -/
noncomputable def N_err_rank_map : RealCPMap 10 10 :=
  let hSpec := real_spectral_decomp M_def_TP_posSemidef.isHermitian
  let U : Matrix (Fin 10) (Fin 10) ℝ := Classical.choose hSpec
  let ev : Fin 10 → ℝ := M_def_TP_posSemidef.isHermitian.eigenvalues
  { numKraus := 15 * 10
    kraus := fun idx =>
      let p := finProdFinEquiv.symm idx
      Matrix.vecMulVec (Real.sqrt (ev p.2) • ((G_tilde gluing_TP).kraus p.1 *ᵥ b_sink))
        (fun j => U j p.2) }

lemma N_err_rank_map_apply (X : Matrix (Fin 10) (Fin 10) ℝ) :
    N_err_rank_map.apply X =
      ((mu_TP • 1 - (Pi_bridge gluing_TP)ᵀ * (G_tilde gluing_TP).adjoint.apply 1 *
          Pi_bridge gluing_TP) * X).trace •
        (G_tilde gluing_TP).apply (Matrix.vecMulVec b_sink b_sink) := by
  have hB_sum : (G_tilde gluing_TP).apply (Matrix.vecMulVec b_sink b_sink) =
      ∑ r : Fin 15, Matrix.vecMulVec ((G_tilde gluing_TP).kraus r *ᵥ b_sink)
        ((G_tilde gluing_TP).kraus r *ᵥ b_sink) := by
    simp only [RealCPMap.apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hB_sum, Finset.smul_sum]
  change ∑ idx : Fin (15 * 10),
      N_err_rank_map.kraus idx * X * (N_err_rank_map.kraus idx)ᵀ = _
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hstep := sinkCPMap_apply M_def_TP M_def_TP_posSemidef ((G_tilde gluing_TP).kraus r *ᵥ b_sink) X
  have hlhs : ∑ x : Fin 10,
      N_err_rank_map.kraus (finProdFinEquiv (r, x)) * X *
        (N_err_rank_map.kraus (finProdFinEquiv (r, x)))ᵀ =
      (sinkCPMap M_def_TP M_def_TP_posSemidef ((G_tilde gluing_TP).kraus r *ᵥ b_sink)).apply X := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [N_err_rank_map, sinkCPMap, Equiv.symm_apply_apply]
  rw [hlhs, hstep]
  rfl

noncomputable def N_err_map : RealCPMap 10 10 :=
  (N_0_map gluing_TP).add N_err_rank_map

/-- Exact compression identity (Equation (5.5)) for the trace-preserving channel `Θ_ε`:
`c_ε^{-2} J(P_1 Θ_ε^2(P_1ᵀ · P_1) P_1ᵀ) = M_TP + ε^{-2} N_err`. -/
theorem Theta_TP_sq_compress_choiC {ε : ℝ} (hε : 0 < ε) :
    (((c_eps ε)⁻¹ ^ 2 : ℝ) : ℂ) •
        ((((Theta_TP ε hε).comp (Theta_TP ε hε)).compress (P_1 gluing_TP) (P_1 gluing_TP)ᵀ).choiC) =
      (M_T_map gluing_TP).choiC + ((ε⁻¹ ^ 2 : ℝ) : ℂ) • N_err_map.choiC := by
  have hc_pos : 0 < c_eps ε := c_eps_pos hε
  have hc_ne : c_eps ε ≠ 0 := ne_of_gt hc_pos
  have happly : ∀ X : Matrix (Fin 10) (Fin 10) ℝ,
      ((c_eps ε)⁻¹ ^ 2) •
          ((((Theta_TP ε hε).comp (Theta_TP ε hε)).compress (P_1 gluing_TP) (P_1 gluing_TP)ᵀ).apply X) =
        (M_T_map gluing_TP).apply X + (ε⁻¹ ^ 2) • N_err_map.apply X := by
    intro X
    set P1 := P_1 gluing_TP
    have hP1 : P1 * P1ᵀ = 1 := P_1_mul_transpose gluing_TP
    -- Step 1: First application `Θ_ε(P_1ᵀ X P_1)`
    have h1 : (Theta_TP ε hε).apply (P1ᵀ * X * P1) =
        c_eps ε • (Phi_glued gluing_TP ε).apply (P1ᵀ * X * P1) +
        (R_eps ε * (P1ᵀ * X * P1)).trace • Matrix.vecMulVec w_sink w_sink := by
      simp only [Theta_TP, RealCPMap.add_apply, RealCPMap.smul_apply (le_of_lt hc_pos), sinkCPMap_apply]
    -- Step 2: `P_1 * w_sink * w_sinkᵀ * P_1ᵀ = 0` so outer sink term vanishes identically!
    have hsink_vanish : P1 * Matrix.vecMulVec w_sink w_sink * P1ᵀ = 0 := by
      ext a b
      have h0 : (P1 *ᵥ w_sink) a = 0 := by simpa using congrFun P_1_mulVec_w_sink a
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
        Matrix.zero_apply]
      have : ∑ x : Fin 14, (∑ y : Fin 14, P1 a y * (w_sink y * w_sink x)) * P1 b x =
          (P1 *ᵥ w_sink) a * (P1 *ᵥ w_sink) b := by
        simp only [Matrix.mulVec, dotProduct]; simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [this, h0, zero_mul]
    -- Step 3: `P_1 Φ_{TP, ε}(w_sink w_sinkᵀ) P_1ᵀ = ε⁻¹ G̃(b_sink b_sinkᵀ)`!
    have hPhi_sink : P1 * (Phi_glued gluing_TP ε).apply (Matrix.vecMulVec w_sink w_sink) * P1ᵀ =
        ε⁻¹ • (G_tilde gluing_TP).apply (Matrix.vecMulVec b_sink b_sink) := by
      simp only [Phi_glued, RealCPMap.add_apply, RealCPMap.smul_apply (le_of_lt hε),
        RealCPMap.smul_apply (inv_nonneg.mpr (le_of_lt hε)), RealCPMap.compress_apply,
        Matrix.transpose_transpose]
      have h10 : P1 * Matrix.vecMulVec w_sink w_sink * P1ᵀ = 0 := hsink_vanish
      have h20 : P_2 * Matrix.vecMulVec w_sink w_sink * P_2ᵀ = Matrix.vecMulVec b_sink b_sink := by
        ext a b
        have ha := congrFun P_2_mulVec_w_sink a
        have hb := congrFun P_2_mulVec_w_sink b
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
        have : ∑ x : Fin 14, (∑ y : Fin 14, P_2 a y * (w_sink y * w_sink x)) * P_2 b x =
            (P_2 *ᵥ w_sink) a * (P_2 *ᵥ w_sink) b := by
          simp only [Matrix.mulVec, dotProduct]; simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [this, ha, hb]
      have hF0 : (F_tilde gluing_TP).apply 0 = 0 := by simp [RealCPMap.apply]
      rw [h10, hF0, Matrix.mul_zero, Matrix.zero_mul, smul_zero, zero_add, h20,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc P1 * (P1ᵀ * (G_tilde gluing_TP).apply (Matrix.vecMulVec b_sink b_sink) * P1) * P1ᵀ
          = (P1 * P1ᵀ) * (G_tilde gluing_TP).apply (Matrix.vecMulVec b_sink b_sink) * (P1 * P1ᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = (G_tilde gluing_TP).apply (Matrix.vecMulVec b_sink b_sink) := by
              rw [hP1, Matrix.one_mul, Matrix.mul_one]
    -- Step 4: Exact trace identity `Tr(R_ε P_1ᵀ X P_1) = c_ε ε⁻¹ Tr((μ I_10 - Πᵀ G̃^*(I_10) Π) X)`!
    have hR0 : P1 * R_eps ε * P1ᵀ =
        (c_eps ε * ε⁻¹) •
          (mu_TP • 1 - (Pi_bridge gluing_TP)ᵀ * (G_tilde gluing_TP).adjoint.apply 1 * Pi_bridge gluing_TP) := by
      have hce : 1 - c_eps ε * ε = c_eps ε * (mu_TP * ε⁻¹) := by
        have hden : ε + mu_TP * ε⁻¹ ≠ 0 := ne_of_gt (by have := mu_TP_pos; positivity)
        have hsum : c_eps ε * ε + c_eps ε * (mu_TP * ε⁻¹) = 1 := by
          unfold c_eps; rw [← mul_add, inv_mul_cancel₀ hden]
        linarith
      rw [R_eps, Phi_TP_adjoint_one ε hε]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_add, smul_smul]
      have h11 : P1 * (P1ᵀ * P1) * P1ᵀ = 1 := by
        calc P1 * (P1ᵀ * P1) * P1ᵀ = (P1 * P1ᵀ) * (P1 * P1ᵀ) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hP1, Matrix.mul_one]
      have h22 : P1 * (P_2ᵀ * (G_tilde gluing_TP).adjoint.apply 1 * P_2) * P1ᵀ =
          (Pi_bridge gluing_TP)ᵀ * (G_tilde gluing_TP).adjoint.apply 1 * Pi_bridge gluing_TP := by
        have hPiT : P1 * P_2ᵀ = (Pi_bridge gluing_TP)ᵀ := by
          rw [Pi_bridge, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc P1 * (P_2ᵀ * (G_tilde gluing_TP).adjoint.apply 1 * P_2) * P1ᵀ
            = (P1 * P_2ᵀ) * (G_tilde gluing_TP).adjoint.apply 1 * (P_2 * P1ᵀ) := by
                simp only [Matrix.mul_assoc]
          _ = (Pi_bridge gluing_TP)ᵀ * (G_tilde gluing_TP).adjoint.apply 1 * Pi_bridge gluing_TP := by
                rw [hPiT, Pi_bridge]
      rw [hP1, h11, h22]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      linear_combination (if a = b then (1 : ℝ) else 0) * hce
    have htr_R : (R_eps ε * (P1ᵀ * X * P1)).trace =
        (c_eps ε * ε⁻¹) *
          ((mu_TP • 1 - (Pi_bridge gluing_TP)ᵀ * (G_tilde gluing_TP).adjoint.apply 1 *
              Pi_bridge gluing_TP) * X).trace := by
      calc (R_eps ε * (P1ᵀ * X * P1)).trace
          = ((R_eps ε * P1ᵀ * X) * P1).trace := by simp only [Matrix.mul_assoc]
        _ = (P1 * (R_eps ε * P1ᵀ * X)).trace := Matrix.trace_mul_comm _ _
        _ = ((P1 * R_eps ε * P1ᵀ) * X).trace := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hR0, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    -- Step 5: Assemble the compressed square!
    rw [RealCPMap.compress_apply, RealCPMap.comp_apply, Matrix.transpose_transpose, h1,
      Theta_TP, RealCPMap.add_apply, RealCPMap.smul_apply (le_of_lt hc_pos), sinkCPMap_apply]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hsink_vanish,
      smul_zero, add_zero, RealCPMap.apply_add, RealCPMap.apply_smul]
    rw [hPhi_sink, htr_R]
    have hfirst : P1 * (Phi_glued gluing_TP ε).apply ((Phi_glued gluing_TP ε).apply (P1ᵀ * X * P1)) * P1ᵀ =
        (M_T_map gluing_TP).apply X + (ε⁻¹ ^ 2) • (N_0_map gluing_TP).apply X := by
      simpa [RealCPMap.compress_apply, RealCPMap.comp_apply] using
        zero_overlap_cancellation gluing_TP hε X
    rw [hfirst]
    simp only [smul_add, smul_smul, N_err_map, RealCPMap.add_apply, N_err_rank_map_apply]
    have hc2 : (c_eps ε)⁻¹ ^ 2 * (c_eps ε * c_eps ε) = 1 := by field_simp [hc_ne]
    set tr := ((mu_TP • 1 - (Pi_bridge gluing_TP)ᵀ * (G_tilde gluing_TP).adjoint.apply 1 *
      Pi_bridge gluing_TP) * X).trace
    have htr_coeff :
        (c_eps ε)⁻¹ ^ 2 * (c_eps ε * (c_eps ε * ε⁻¹ * tr * ε⁻¹)) = ε⁻¹ ^ 2 * tr := by
      field_simp [hc_ne]
    rw [← mul_assoc (c_eps ε) (c_eps ε), hc2, one_smul,
      show (c_eps ε)⁻¹ ^ 2 * (c_eps ε * c_eps ε * ε⁻¹ ^ 2) = ε⁻¹ ^ 2 by field_simp [hc_ne],
      htr_coeff, add_assoc]
  ext ⟨i, p⟩ ⟨j, q⟩
  have h := congrArg (fun M => (M p q : ℂ)) (happly (Matrix.single i j 1))
  simpa [RealCPMap.choiC, RealCPMap.choi] using h

theorem exists_threshold_TP :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ (ε : ℝ) (hpos : 0 < ε), ε₂ ≤ ε →
      (Theta_TP ε hpos).IsRealIPT ∧
      (Theta_TP ε hpos).IsTracePreserving ∧
      (Theta_TP ε hpos).IsComplexPPT ∧
      ¬ ((Theta_TP ε hpos).comp (Theta_TP ε hpos)).IsComplexEB ∧
      ¬ ((Theta_TP ε hpos).comp (Theta_TP ε hpos)).IsRealEB := by
  have hMT := MT_not_complex_separable gluing_TP (fun i => (u3_TP_int i : ℝ))
    (fun i hi => by fin_cases i <;> simp [C_in_idx, u3_TP_int] at hi ⊢)
    (fun s hs => by
      have hT2 : gluing_TP.T_inv * gluing_TP.T_inv = Fstar_I6_real := T_TP_inv_sq
      rw [hT2, Fstar_I6_eq_int]
      have hcert := congrArg (Int.cast : ℤ → ℝ) (cert_u3_TP_orth s hs)
      rw [sumBelow_eq_finset_sum] at hcert
      simpa [Matrix.mulVec, dotProduct] using hcert)
    (by
      have hz := Z_quad_prod_int u3_TP_int e9_int
      rw [cert_witness_TP] at hz
      have hre : (star (fun a : Fin 10 × Fin 10 => ((u3_TP_int a.1 : ℝ) : ℂ) * (e9_int a.2 : ℂ)) ⬝ᵥ
          (Z_matC *ᵥ (fun a : Fin 10 × Fin 10 => ((u3_TP_int a.1 : ℝ) : ℂ) * (e9_int a.2 : ℂ)))).re = 374 := by
        simpa using congrArg Complex.re hz
      linarith)
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_threshold_not_complexSeparable
    (M_T_map gluing_TP).choiC_posSemidef
    N_err_map.choiC_posSemidef
    hMT.2 hMT.1
  refine ⟨ε₂, hε₂_pos, fun ε hpos hε => ?_⟩
  have hIPT : (Theta_TP ε hpos).IsRealIPT := Theta_TP_isRealIPT hpos
  have hTP : (Theta_TP ε hpos).IsTracePreserving := Theta_TP_isTracePreserving hpos
  have hsq_IPT : ((Theta_TP ε hpos).comp (Theta_TP ε hpos)).IsRealIPT := hIPT.comp hIPT
  have hnotC : ¬ ((Theta_TP ε hpos).comp (Theta_TP ε hpos)).IsComplexEB := by
    intro hEB
    have hcomp := hEB.compress (P_1 gluing_TP) (P_1 gluing_TP)ᵀ
    have hsmul := hcomp.smul (c := (c_eps ε)⁻¹ ^ 2) (by positivity)
    rw [Theta_TP_sq_compress_choiC hpos] at hsmul
    exact hε₂ ε hε hsmul
  exact ⟨hIPT, hTP, hIPT.isComplexPPT, hnotC,
    fun hR => hnotC ((RealCPMap.isRealEB_iff_isComplexEB_of_ipt hsq_IPT).mp hR)⟩

/-!
## Part 5: Direct-Sum Extension to Every Dimension `n ≥ 14` and Theorem 1.1
-/

/-- Inclusion partial isometry `J_incl n hn : Matrix (Fin n) (Fin 14) ℝ` embedding `ℝ^{14} ↪ ℝ^n`. -/
def J_incl (n : ℕ) (_ : 14 ≤ n) : Matrix (Fin n) (Fin 14) ℝ :=
  fun i j => if i.val = j.val then 1 else 0

lemma J_incl_transpose_mul (n : ℕ) (hn : 14 ≤ n) : (J_incl n hn)ᵀ * J_incl n hn = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, J_incl, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨a.val, by omega⟩]
  · by_cases hab : a = b
    · subst hab; simp
    · have hval : a.val ≠ b.val := Fin.val_ne_of_ne hab
      simp [hab, hval]
  · intro i _ hi
    have hne : i.val ≠ a.val := fun h => hi (Fin.ext h)
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Complementary diagonal projection `P_rem n hn = I_n - J Jᵀ` onto the extra `n - 14` coordinates. -/
def P_rem (n : ℕ) (_hn : 14 ≤ n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j ∧ 14 ≤ i.val then 1 else 0

lemma P_rem_posSemidef (n : ℕ) (hn : 14 ≤ n) : (P_rem n hn).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; by_cases hij : i = j
    · subst hij; simp [P_rem]
    · simp [P_rem, hij, Ne.symm hij]
  · have : star x ⬝ᵥ (P_rem n hn *ᵥ x) =
        ∑ i : Fin n, if 14 ≤ i.val then x i * x i else 0 := by
      simp only [dotProduct, Matrix.mulVec, P_rem, Pi.star_apply, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [true_and]; split_ifs <;> ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [this]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact mul_self_nonneg _; exact le_rfl]

/-- Diagonal block-pinched direct-sum extension `Θ^{(n)}_ε : M_n(ℝ) → M_n(ℝ)` for any `n ≥ 14`:
for `n = 14` it is `Θ_ε`, and for `n > 14` it embeds `Θ_ε` on the leading `14 × 14` block and
maps the orthogonal complement into `e_14 e_14ᵀ`. -/
noncomputable def Theta_ext (n : ℕ) (hn : 14 ≤ n) (ε : ℝ) (hε : 0 < ε) : RealCPMap n n :=
  let sink_v : Fin n → ℝ := if h : 14 < n then Pi.single ⟨14, h⟩ 1 else Pi.single ⟨0, by omega⟩ 1
  ((Theta_TP ε hε).compress (J_incl n hn) (J_incl n hn)ᵀ).add
    (sinkCPMap (P_rem n hn) (P_rem_posSemidef n hn) sink_v)

/-- Exact block-pinched direct-sum extension preserves real IPT, trace-preservation, complex PPT,
and fails both `ℂ`-EB and `ℝ`-EB on its square for every `n ≥ 14`. -/
theorem Theta_ext_counterexample (n : ℕ) (hn : 14 ≤ n) :
    ∃ (Φ : RealCPMap n n),
      Φ.IsRealIPT ∧ Φ.IsTracePreserving ∧ Φ.IsComplexPPT ∧
      ¬ (Φ.comp Φ).IsComplexEB ∧ ¬ (Φ.comp Φ).IsRealEB := by
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_threshold_TP
  have h14 := hε₂ ε₂ hε₂_pos le_rfl
  by_cases hn14 : n = 14
  · subst hn14
    exact ⟨Theta_TP ε₂ hε₂_pos, h14.1, h14.2.1, h14.2.2.1, h14.2.2.2.1, h14.2.2.2.2⟩
  · have hlt : 14 < n := lt_of_le_of_ne hn (Ne.symm hn14)
    let J := J_incl n hn
    let sink_v : Fin n → ℝ := Pi.single ⟨14, hlt⟩ 1
    let Ψ : RealCPMap n n := Theta_ext n hn ε₂ hε₂_pos
    have hΨ_eq : Ψ = ((Theta_TP ε₂ hε₂_pos).compress J Jᵀ).add
        (sinkCPMap (P_rem n hn) (P_rem_posSemidef n hn) sink_v) := by
      simp [Ψ, Theta_ext, J, sink_v, hlt]
    have hIPT : Ψ.IsRealIPT := by
      rw [hΨ_eq]
      exact (h14.1.compress J Jᵀ).add (sinkCPMap_isRealIPT _ _ sink_v)
    have hTP : Ψ.IsTracePreserving := by
      intro Y
      rw [hΨ_eq, RealCPMap.add_apply, Matrix.trace_add, RealCPMap.compress_apply,
        Matrix.transpose_transpose, sinkCPMap_apply, Matrix.trace_smul]
      have htr1 : (J * (Theta_TP ε₂ hε₂_pos).apply (Jᵀ * Y * J) * Jᵀ).trace =
          (Jᵀ * Y * J).trace := by
        calc (J * (Theta_TP ε₂ hε₂_pos).apply (Jᵀ * Y * J) * Jᵀ).trace
            = (Jᵀ * (J * (Theta_TP ε₂ hε₂_pos).apply (Jᵀ * Y * J))).trace := Matrix.trace_mul_comm _ _
          _ = ((Jᵀ * J) * (Theta_TP ε₂ hε₂_pos).apply (Jᵀ * Y * J)).trace := by simp only [Matrix.mul_assoc]
          _ = ((Theta_TP ε₂ hε₂_pos).apply (Jᵀ * Y * J)).trace := by
                rw [J_incl_transpose_mul n hn, Matrix.one_mul]
          _ = (Jᵀ * Y * J).trace := h14.2.1 _
      have htr_sink : (Matrix.vecMulVec sink_v sink_v).trace = 1 := by
        change ∑ i : Fin n, sink_v i * sink_v i = 1
        simp [sink_v, Pi.single_apply]
      have hJJT : J * Jᵀ + P_rem n hn = 1 := by
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, J, J_incl, P_rem,
          Matrix.one_apply]
        by_cases hi : i.val < 14
        · have h1 : (∑ k : Fin 14, (if i.val = k.val then (1 : ℝ) else 0) *
              (if j.val = k.val then 1 else 0)) = if i = j then 1 else 0 := by
            rw [Finset.sum_eq_single ⟨i.val, hi⟩]
            · by_cases hij : i = j
              · subst hij; simp
              · have hne : j.val ≠ i.val := Fin.val_ne_of_ne (Ne.symm hij)
                simp [hij, hne]
            · intro k _ hk; have hne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm); simp [hne]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          have hge : ¬ 14 ≤ i.val := by omega
          rw [h1]
          simp [hge]
        · have hge : 14 ≤ i.val := not_lt.mp hi
          have h0 : ∑ k : Fin 14, (if i.val = k.val then (1 : ℝ) else 0) *
              (if j.val = k.val then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun k _ => by
              have hne : i.val ≠ k.val := by omega
              simp [hne]
          rw [h0]
          simp [hge]
      rw [htr1, htr_sink, smul_eq_mul, mul_one]
      calc (Jᵀ * Y * J).trace + (P_rem n hn * Y).trace
          = (J * (Jᵀ * Y)).trace + (P_rem n hn * Y).trace := by
              rw [Matrix.trace_mul_comm (Jᵀ * Y) J]
        _ = ((J * Jᵀ + P_rem n hn) * Y).trace := by
              rw [Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc]
        _ = Y.trace := by rw [hJJT, Matrix.one_mul]
    have hPrem_J : P_rem n hn * J = 0 := by
      ext i k
      simp only [Matrix.mul_apply, P_rem, J, J_incl, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.val = k.val
      · have : ¬ 14 ≤ i.val ∨ i ≠ j := by
          by_cases hij : i = j
          · left; rw [hij, hj]; omega
          · right; exact hij
        rcases this with h1 | h2
        · simp [h1]
        · simp [h2]
      · simp [hj]
    have hcomp_eq : ((Ψ.comp Ψ).compress Jᵀ J).choiC = ((Theta_TP ε₂ hε₂_pos).comp (Theta_TP ε₂ hε₂_pos)).choiC := by
      have happly : ∀ X : Matrix (Fin 14) (Fin 14) ℝ,
          ((Ψ.comp Ψ).compress Jᵀ J).apply X = ((Theta_TP ε₂ hε₂_pos).comp (Theta_TP ε₂ hε₂_pos)).apply X := by
        intro X
        have hstep : ∀ Z : Matrix (Fin 14) (Fin 14) ℝ,
            Ψ.apply (J * Z * Jᵀ) = J * (Theta_TP ε₂ hε₂_pos).apply Z * Jᵀ := by
          intro Z
          rw [hΨ_eq, RealCPMap.add_apply, RealCPMap.compress_apply, Matrix.transpose_transpose,
            sinkCPMap_apply]
          have h1 : Jᵀ * (J * Z * Jᵀ) * J = Z := by
            calc Jᵀ * (J * Z * Jᵀ) * J = (Jᵀ * J) * Z * (Jᵀ * J) := by simp only [Matrix.mul_assoc]
              _ = Z := by rw [J_incl_transpose_mul n hn, Matrix.one_mul, Matrix.mul_one]
          have h2 : P_rem n hn * (J * Z * Jᵀ) = 0 := by
            calc P_rem n hn * (J * Z * Jᵀ) = (P_rem n hn * J) * Z * Jᵀ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hPrem_J, Matrix.zero_mul, Matrix.zero_mul]
          rw [h1, h2, Matrix.trace_zero, zero_smul, add_zero]
        rw [RealCPMap.compress_apply, RealCPMap.comp_apply, hstep X, hstep, RealCPMap.comp_apply]
        calc Jᵀ * (J * (Theta_TP ε₂ hε₂_pos).apply ((Theta_TP ε₂ hε₂_pos).apply X) * Jᵀ) * J
            = (Jᵀ * J) * (Theta_TP ε₂ hε₂_pos).apply ((Theta_TP ε₂ hε₂_pos).apply X) * (Jᵀ * J) := by
                simp only [Matrix.mul_assoc]
          _ = (Theta_TP ε₂ hε₂_pos).apply ((Theta_TP ε₂ hε₂_pos).apply X) := by
                rw [J_incl_transpose_mul n hn, Matrix.one_mul, Matrix.mul_one]
      ext ⟨i, p⟩ ⟨j, q⟩
      simpa [RealCPMap.choiC, RealCPMap.choi] using
        congrArg (fun M => (M p q : ℂ)) (happly (Matrix.single i j 1))
    have hsq_IPT : (Ψ.comp Ψ).IsRealIPT := hIPT.comp hIPT
    have hnotC : ¬ (Ψ.comp Ψ).IsComplexEB := by
      intro hEB
      have hcomp := hEB.compress Jᵀ J
      rw [RealCPMap.IsComplexEB, hcomp_eq] at hcomp
      exact h14.2.2.2.1 hcomp
    exact ⟨Ψ, hIPT, hTP, hIPT.isComplexPPT, hnotC,
      fun hR => hnotC ((RealCPMap.isRealEB_iff_isComplexEB_of_ipt hsq_IPT).mp hR)⟩

/-- **Theorem 1.1 (Unconditional Dimension-14 Counterexample to the Real and Complex `IPT^2`
and `PPT^2` Conjectures)**:
1. There exists an explicit family `Φ_ε : M_14(ℝ) → M_14(ℝ)` of exact-rational real IPT maps
   and a threshold `ε_0 > 0` such that for every `ε ≥ ε_0`, `Φ_ε ∘ Φ_ε` is neither `ℂ`-EB nor `ℝ`-EB.
2. There exists an explicit family `Θ_ε : M_14(ℝ) → M_14(ℝ)` of trace-preserving real IPT
   quantum channels (hence complex PPT channels) such that for every `ε ≥ ε_0`, `Θ_ε ∘ Θ_ε`
   is neither `ℂ`-EB nor `ℝ`-EB.
3. For every dimension `n ≥ 14`, there exists a trace-preserving real IPT (hence complex PPT)
   quantum channel `Θ^{(n)} : M_n(ℝ) → M_n(ℝ)` whose square is neither `ℂ`-EB nor `ℝ`-EB. -/
theorem main_dim14_ipt2_counterexample :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε : ℝ, ε₀ ≤ ε →
        (Phi_nonTP ε).IsRealIPT ∧ (Phi_nonTP ε).IsComplexPPT ∧
        ¬ ((Phi_nonTP ε).comp (Phi_nonTP ε)).IsComplexEB ∧
        ¬ ((Phi_nonTP ε).comp (Phi_nonTP ε)).IsRealEB) ∧
      (∀ (ε : ℝ) (hpos : 0 < ε), ε₀ ≤ ε →
        (Theta_TP ε hpos).IsRealIPT ∧ (Theta_TP ε hpos).IsTracePreserving ∧
        (Theta_TP ε hpos).IsComplexPPT ∧
        ¬ ((Theta_TP ε hpos).comp (Theta_TP ε hpos)).IsComplexEB ∧
        ¬ ((Theta_TP ε hpos).comp (Theta_TP ε hpos)).IsRealEB)) ∧
    (∀ n : ℕ, 14 ≤ n →
      ∃ Ψ : RealCPMap n n,
        Ψ.IsRealIPT ∧ Ψ.IsTracePreserving ∧ Ψ.IsComplexPPT ∧
        ¬ (Ψ.comp Ψ).IsComplexEB ∧ ¬ (Ψ.comp Ψ).IsRealEB) := by
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_threshold_nonTP
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_threshold_TP
  refine ⟨⟨max ε₁ ε₂, lt_max_of_lt_left hε₁_pos, ?_, ?_⟩, Theta_ext_counterexample⟩
  · intro ε hε
    exact hε₁ ε (le_trans (le_max_left ε₁ ε₂) hε)
  · intro ε hpos hε
    exact hε₂ ε hpos (le_trans (le_max_right ε₁ ε₂) hε)

end RealIPT2
