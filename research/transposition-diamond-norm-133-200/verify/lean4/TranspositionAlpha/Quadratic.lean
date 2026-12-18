module

public import TranspositionAlpha.MatrixAnalysis
public import TranspositionAlpha.Bipartite
public import TranspositionAlpha.Unitary
public import TranspositionAlpha.Optimality

@[expose] public section

/-!
# Section 5: Leading-Vector Discrepancy and Quadratic Comparison

This module formalizes Section 5 of the paper:
* Spectral leading-vector splitting of `P` and `Q` at an optimizer `X = P - Q`, yielding
  leading eigenvalues `p = 1 - e`, `q = 1 - f`, total residual weight `s = e + f`, leading
  vectors `a, b`, and residual marginals `E, F`.
* The basic Hilbert-Schmidt bound (5.1) `4 c^2 ≤ Tr(P^2 + Q^2) ≤ 2 - s` and the sharper
  purity bound `Tr(P^2 + Q^2) ≤ 2 - 2 s + 2 s^2`.
* Lemma 5.1 (`lem:discrepancy`): the operator bound (5.2) on `supp R`
  `4 c^2 d R ≤ (2 - s) I_{supp R} - (1 - 2 s)(L_E + L_F)` and `h ≤ (2 - s - 4 c^2)/(1 - 2 s)`,
  together with the discrepancy estimates (5.3)
  `ℓ ≤ min(s, (1 + s) h / (4 c^2))` and `(∑ σ_j(z))^2 ≤ d s h`.
* Proposition 5.2 (`prop:quad`): the quadratic discrepancy inequality (5.4)
  `(c - k_d)(4 - 2 s - ℓ) ≤ c ℓ + s h` (as well as the pre-substitution bound in terms of
  `traceNorm (matOfVec z) ^ 2` reused in Section 6).
-/

namespace TranspositionAlpha

open scoped Matrix MatrixOrder ComplexOrder Kronecker
open Matrix

section LeadingSplit

/-- Spectral splitting of any density matrix `P` (`P ≥ 0`, `Tr P = 1`) into its leading
eigenprojector `|a⟩⟨a|` (`‖a‖^2 = p`, `p` maximal eigenvalue) and positive residual `P_res`. -/
lemma exists_density_leading_decomp {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℂ} (hP : P.PosSemidef) (hP_tr : P.trace = 1) :
    ∃ (p : ℝ) (a : n → ℂ),
      0 ≤ p ∧ p ≤ 1 ∧
      vecNorm a ^ 2 = p ∧
      P *ᵥ a = (p : ℂ) • a ∧
      (P - pureState a).PosSemidef ∧
      (P - pureState a) * pureState a = 0 ∧
      (P - pureState a).trace = ((1 - p : ℝ) : ℂ) ∧
      P - pureState a ≤ ((1 - p : ℝ) : ℂ) • (1 : Matrix n n ℂ) ∧
      P * P ≤ (p : ℂ) • pureState a + ((1 - p : ℝ) : ℂ) • (P - pureState a) ∧
      P * P ≤ (p : ℂ) • P := by
  let lam : n → ℝ := hP.isHermitian.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := hP.eigenvalues_nonneg
  have hlam_sum : ∑ i : n, lam i = 1 := by
    have h := congrArg Complex.re hP.isHermitian.trace_eq_sum_eigenvalues
    rw [hP_tr, Complex.one_re, Complex.re_sum] at h
    simpa [lam] using h.symm
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset n) lam Finset.univ_nonempty
  let p : ℝ := lam i₀
  have hp_nn : 0 ≤ p := hlam_nn i₀
  have hp_le1 : p ≤ 1 := by
    rw [← hlam_sum]
    exact Finset.single_le_sum (fun i _ => hlam_nn i) (Finset.mem_univ i₀)
  let e₀ : n → ℂ := (hP.isHermitian.eigenvectorBasis i₀).ofLp
  have he₀_norm : vecNorm e₀ = 1 := hP.isHermitian.eigenvectorBasis.orthonormal.1 i₀
  let a : n → ℂ := (Real.sqrt p : ℂ) • e₀
  have ha_norm : vecNorm a ^ 2 = p := by
    rw [vecNorm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), he₀_norm,
      mul_one, Real.sq_sqrt hp_nn]
  have hPa : P *ᵥ a = (p : ℂ) • a := by
    simp only [a, Matrix.mulVec_smul]
    have h1 : P *ᵥ e₀ = (p : ℂ) • e₀ := by
      simpa [e₀, p, lam] using hP.isHermitian.mulVec_eigenvectorBasis i₀
    rw [h1, smul_comm]
  let U : Matrix n n ℂ := hP.isHermitian.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hP.isHermitian.eigenvectorUnitary.2
  have hP_spec : P = U * diagonal (fun j => (lam j : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hP.isHermitian.spectral_theorem
  have ha_spec : pureState a = U * diagonal (fun j => if j = i₀ then (p : ℂ) else 0) * Uᴴ := by
    ext r s
    simp only [pureState, ketBra, vecMulVec_apply, a, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ite_mul, zero_mul, U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    have hsq : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp_nn]
    change ((Real.sqrt p : ℝ) : ℂ) * e₀ r * (((Real.sqrt p : ℝ) : ℂ) * (starRingEnd ℂ) (e₀ s)) =
      e₀ r * (p : ℂ) * (starRingEnd ℂ) (e₀ s)
    linear_combination e₀ r * (starRingEnd ℂ) (e₀ s) * hsq
  let lam_res : n → ℝ := fun j => if j = i₀ then 0 else lam j
  have hres_spec : P - pureState a = U * diagonal (fun j => (lam_res j : ℂ)) * Uᴴ := by
    rw [hP_spec, ha_spec, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext j k
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, lam_res]
      by_cases hj : j = i₀
      · subst hj; simp [p]
      · simp [hj]
    · simp [hjk]
  have hres_nn : ∀ j, 0 ≤ lam_res j := fun j => by
    simp only [lam_res]; split_ifs
    · exact le_rfl
    · exact hlam_nn j
  have hres_sum : ∑ j : n, lam_res j = 1 - p := by
    have h := Finset.add_sum_erase (Finset.univ : Finset n) lam (Finset.mem_univ i₀)
    have h1 : ∑ j : n, lam_res j = ∑ j ∈ Finset.univ.erase i₀, lam j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [lam_res, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [h1]
    linarith
  have hres_le_e : ∀ j, lam_res j ≤ 1 - p := fun j => by
    rw [← hres_sum]
    exact Finset.single_le_sum (fun k _ => hres_nn k) (Finset.mem_univ j)
  have hres_psd : (P - pureState a).PosSemidef := by
    rw [hres_spec]
    have hdiag : (diagonal (fun j => (lam_res j : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro j; exact_mod_cast hres_nn j
    have h1 := hdiag.mul_mul_conjTranspose_same U
    simpa [Matrix.mul_assoc] using h1
  have hres_orth : (P - pureState a) * pureState a = 0 := by
    rw [hres_spec, ha_spec]
    have hmid : (U * diagonal (fun j => (lam_res j : ℂ)) * Uᴴ) *
        (U * diagonal (fun j => if j = i₀ then (p : ℂ) else 0) * Uᴴ) =
        U * (diagonal (fun j => (lam_res j : ℂ)) *
          diagonal (fun j => if j = i₀ then (p : ℂ) else 0)) * Uᴴ := by
      calc (U * diagonal (fun j => (lam_res j : ℂ)) * Uᴴ) *
            (U * diagonal (fun j => if j = i₀ then (p : ℂ) else 0) * Uᴴ)
          = U * diagonal (fun j => (lam_res j : ℂ)) * (Uᴴ * U) *
            diagonal (fun j => if j = i₀ then (p : ℂ) else 0) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun j => (lam_res j : ℂ)) *
            diagonal (fun j => if j = i₀ then (p : ℂ) else 0)) * Uᴴ := by
              rw [unitary_conjTranspose_mul_self hU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [hmid, Matrix.diagonal_mul_diagonal]
    have h0 : diagonal (fun j => (lam_res j : ℂ) * if j = i₀ then (p : ℂ) else 0) = 0 := by
      ext j k
      by_cases hjk : j = k
      · subst hjk; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, lam_res]
        split_ifs <;> simp
      · simp [hjk]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hres_tr : (P - pureState a).trace = ((1 - p : ℝ) : ℂ) := by
    rw [hres_spec, Matrix.trace_mul_cycle, unitary_conjTranspose_mul_self hU, Matrix.one_mul,
      Matrix.trace_diagonal, ← Complex.ofReal_sum, hres_sum]
  have hres_le : P - pureState a ≤ ((1 - p : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [Matrix.le_iff]
    have h1 : ((1 - p : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        U * diagonal (fun _ : n => ((1 - p : ℝ) : ℂ)) * Uᴴ := by
      have hdc : diagonal (fun _ : n => ((1 - p : ℝ) : ℂ)) =
          ((1 - p : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        ext j k; by_cases hjk : j = k <;> simp [hjk]
      rw [hdc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        unitary_mul_conjTranspose_self hU]
    rw [h1, hres_spec, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hsub : diagonal (fun _ : n => ((1 - p : ℝ) : ℂ)) - diagonal (fun j => (lam_res j : ℂ)) =
        diagonal (fun j => ((1 - p - lam_res j : ℝ) : ℂ)) := by
      ext j k; by_cases hjk : j = k <;> simp [hjk, Complex.ofReal_sub]
    rw [hsub]
    have hdiag : (diagonal (fun j => ((1 - p - lam_res j : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro j; exact_mod_cast sub_nonneg.mpr (hres_le_e j)
    simpa [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same U
  have hP_sq_spec : P * P = U * diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hP_spec]
    calc (U * diagonal (fun j => (lam j : ℂ)) * Uᴴ) * (U * diagonal (fun j => (lam j : ℂ)) * Uᴴ)
        = U * diagonal (fun j => (lam j : ℂ)) * (Uᴴ * U) * diagonal (fun j => (lam j : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun j => (lam j : ℂ)) * diagonal (fun j => (lam j : ℂ))) * Uᴴ := by
            rw [unitary_conjTranspose_mul_self hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext j; simp [sq, Complex.ofReal_mul]
  have hP_sq_le : P * P ≤ (p : ℂ) • pureState a + ((1 - p : ℝ) : ℂ) • (P - pureState a) := by
    rw [Matrix.le_iff, hP_sq_spec, hres_spec, ha_spec]
    have hrhs : (p : ℂ) • (U * diagonal (fun j => if j = i₀ then (p : ℂ) else 0) * Uᴴ) +
        ((1 - p : ℝ) : ℂ) • (U * diagonal (fun j => (lam_res j : ℂ)) * Uᴴ) =
        U * diagonal (fun j =>
          ((if j = i₀ then p ^ 2 else (1 - p) * lam j : ℝ) : ℂ)) * Uᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext j k
      by_cases hjk : j = k
      · subst hjk
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
          lam_res]
        by_cases hj : j = i₀
        · subst hj; simp [sq, Complex.ofReal_mul]
        · simp [hj, Complex.ofReal_mul]
      · simp [hjk]
    rw [hrhs, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hsub : diagonal (fun j => ((if j = i₀ then p ^ 2 else (1 - p) * lam j : ℝ) : ℂ)) -
        diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) =
        diagonal (fun j => (((if j = i₀ then p ^ 2 else (1 - p) * lam j) - lam j ^ 2 : ℝ) : ℂ)) := by
      ext j k; by_cases hjk : j = k <;> simp [hjk, Complex.ofReal_sub]
    rw [hsub]
    have hdiag : (diagonal (fun j =>
        (((if j = i₀ then p ^ 2 else (1 - p) * lam j) - lam j ^ 2 : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro j
      have hge : 0 ≤ (if j = i₀ then p ^ 2 else (1 - p) * lam j) - lam j ^ 2 := by
        by_cases hj : j = i₀
        · subst hj; simp [p]
        · simp only [hj, ↓reduceIte]
          have hle : lam j ≤ 1 - p := by simpa [lam_res, hj] using hres_le_e j
          nlinarith [hlam_nn j]
      exact_mod_cast hge
    simpa [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same U
  have hP_sq_le_p : P * P ≤ (p : ℂ) • P := by
    rw [Matrix.le_iff, hP_sq_spec, hP_spec, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hsub : (p : ℂ) • diagonal (fun j => (lam j : ℂ)) -
        diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) =
        diagonal (fun j => ((p * lam j - lam j ^ 2 : ℝ) : ℂ)) := by
      ext j k; by_cases hjk : j = k <;> simp [hjk, Complex.ofReal_sub, Complex.ofReal_mul]
    rw [hsub]
    have hdiag : (diagonal (fun j => ((p * lam j - lam j ^ 2 : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro j
      have hge : 0 ≤ p * lam j - lam j ^ 2 := by
        nlinarith [hi₀_max j (Finset.mem_univ j), hlam_nn j]
      exact_mod_cast hge
    simpa [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same U
  exact ⟨p, a, hp_nn, hp_le1, ha_norm, hPa, hres_psd, hres_orth, hres_tr, hres_le,
    hP_sq_le, hP_sq_le_p⟩

/-- For any Hermitian matrix `S₀`, `vecOfMat S₀ᵀ` has first-factor partial trace `S₀ * S₀`. -/
lemma partialTrace₁_pureState_vecOfMat_transpose {d : ℕ} {S₀ : Matrix (Fin d) (Fin d) ℂ}
    (hS₀ : S₀.IsHermitian) :
    partialTrace₁ (pureState (vecOfMat S₀ᵀ)) = S₀ * S₀ := by
  rw [partialTrace₁_pureState_vecOfMat]
  ext k l
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : star (S₀ l i) = S₀ i l := by
    have h := congrFun (congrFun hS₀.eq i) l
    simpa [Matrix.conjTranspose_apply] using h
  rw [hi, mul_comm]

/-- Bundled Section 5 leading-vector data at an optimizer `opt : BetaOptimizer d`. -/
structure LeadingData {d : ℕ} (opt : BetaOptimizer d) where
  p : ℝ
  q : ℝ
  a : Fin d × Fin d → ℂ
  b : Fin d × Fin d → ℂ
  V_pos : Matrix (Fin d) (Fin d) ℂ
  V_neg : Matrix (Fin d) (Fin d) ℂ
  hp_nn : 0 ≤ p
  hp_le1 : p ≤ 1
  hq_nn : 0 ≤ q
  hq_le1 : q ≤ 1
  ha_norm : vecNorm a ^ 2 = p
  hb_norm : vecNorm b ^ 2 = q
  hPa : opt.P *ᵥ a = (p : ℂ) • a
  hQb : opt.Q *ᵥ b = (q : ℂ) • b
  hPres_psd : (opt.P - pureState a).PosSemidef
  hQres_psd : (opt.Q - pureState b).PosSemidef
  hPres_orth : (opt.P - pureState a) * pureState a = 0
  hQres_orth : (opt.Q - pureState b) * pureState b = 0
  hPres_tr : (opt.P - pureState a).trace = ((1 - p : ℝ) : ℂ)
  hQres_tr : (opt.Q - pureState b).trace = ((1 - q : ℝ) : ℂ)
  hP_sq_le : opt.P * opt.P ≤ (p : ℂ) • pureState a + ((1 - p : ℝ) : ℂ) • (opt.P - pureState a)
  hQ_sq_le : opt.Q * opt.Q ≤ (q : ℂ) • pureState b + ((1 - q : ℝ) : ℂ) • (opt.Q - pureState b)
  hP_sq_le_p : opt.P * opt.P ≤ (p : ℂ) • opt.P
  hQ_sq_le_q : opt.Q * opt.Q ≤ (q : ℂ) • opt.Q
  hV_pos : V_pos ∈ Matrix.unitaryGroup (Fin d) ℂ
  hV_neg : V_neg ∈ Matrix.unitaryGroup (Fin d) ℂ
  ha_eq : a = (V_pos ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
    vecOfMat (sqrtMat (opt.R - partialTrace₁ (opt.P - pureState a)))ᵀ
  hb_eq : b = (V_neg ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
    vecOfMat (sqrtMat (opt.R - partialTrace₁ (opt.Q - pureState b)))ᵀ

namespace LeadingData

variable {d : ℕ} {opt : BetaOptimizer d} (ld : LeadingData opt)

def e : ℝ := 1 - ld.p
def f : ℝ := 1 - ld.q
def s : ℝ := ld.e + ld.f
def E : Matrix (Fin d) (Fin d) ℂ := partialTrace₁ (opt.P - pureState ld.a)
def F : Matrix (Fin d) (Fin d) ℂ := partialTrace₁ (opt.Q - pureState ld.b)
noncomputable def S_E : Matrix (Fin d) (Fin d) ℂ := sqrtMat (opt.R - ld.E)
noncomputable def S_F : Matrix (Fin d) (Fin d) ℂ := sqrtMat (opt.R - ld.F)
noncomputable def u : Fin d × Fin d → ℂ := vecOfMat ld.S_Eᵀ
noncomputable def v : Fin d × Fin d → ℂ := vecOfMat ld.S_Fᵀ
noncomputable def y : Fin d × Fin d → ℂ := ld.u + ld.v
noncomputable def z : Fin d × Fin d → ℂ := ld.u - ld.v
noncomputable def ell : ℝ := vecNorm ld.z ^ 2
noncomputable def D_E : Matrix (Fin d) (Fin d) ℂ := sqrtMat opt.R - ld.S_E
noncomputable def D_F : Matrix (Fin d) (Fin d) ℂ := sqrtMat opt.R - ld.S_F
noncomputable def L_E : Matrix (Fin d) (Fin d) ℂ := pinvSqrt opt.R * ld.E * pinvSqrt opt.R
noncomputable def L_F : Matrix (Fin d) (Fin d) ℂ := pinvSqrt opt.R * ld.F * pinvSqrt opt.R
noncomputable def h : ℝ := (d : ℝ)⁻¹ * (ld.L_E + ld.L_F).trace.re

lemma he_nn : 0 ≤ ld.e := sub_nonneg.mpr ld.hp_le1
lemma hf_nn : 0 ≤ ld.f := sub_nonneg.mpr ld.hq_le1
lemma hs_nn : 0 ≤ ld.s := add_nonneg ld.he_nn ld.hf_nn
lemma hp_eq : ld.p = 1 - ld.e := by simp [e]
lemma hq_eq : ld.q = 1 - ld.f := by simp [f]
lemma hp_add_q : ld.p + ld.q = 2 - ld.s := by simp [s, e, f]; ring

lemma hE_psd : ld.E.PosSemidef := partialTrace₁_posSemidef ld.hPres_psd
lemma hF_psd : ld.F.PosSemidef := partialTrace₁_posSemidef ld.hQres_psd

lemma hR_sub_E_eq : opt.R - ld.E = partialTrace₁ (pureState ld.a) := by
  simp only [E, partialTrace₁_sub, opt.hPR]; abel

lemma hR_sub_F_eq : opt.R - ld.F = partialTrace₁ (pureState ld.b) := by
  simp only [F, partialTrace₁_sub, opt.hQR]; abel

lemma hR_sub_E_psd : (opt.R - ld.E).PosSemidef := by
  rw [ld.hR_sub_E_eq]; exact partialTrace₁_posSemidef (pureState_posSemidef ld.a)

lemma hR_sub_F_psd : (opt.R - ld.F).PosSemidef := by
  rw [ld.hR_sub_F_eq]; exact partialTrace₁_posSemidef (pureState_posSemidef ld.b)

lemma hE_le_R : ld.E ≤ opt.R := Matrix.le_iff.mpr ld.hR_sub_E_psd
lemma hF_le_R : ld.F ≤ opt.R := Matrix.le_iff.mpr ld.hR_sub_F_psd

lemma hE_tr : ld.E.trace = (ld.e : ℂ) := by
  rw [E, trace_partialTrace₁, ld.hPres_tr]; rfl

lemma hF_tr : ld.F.trace = (ld.f : ℂ) := by
  rw [F, trace_partialTrace₁, ld.hQres_tr]; rfl

lemma hS_E_psd : ld.S_E.PosSemidef := sqrtMat_posSemidef ld.hR_sub_E_psd
lemma hS_F_psd : ld.S_F.PosSemidef := sqrtMat_posSemidef ld.hR_sub_F_psd
lemma hS_E_sq : ld.S_E * ld.S_E = opt.R - ld.E := sqrtMat_mul_self ld.hR_sub_E_psd
lemma hS_F_sq : ld.S_F * ld.S_F = opt.R - ld.F := sqrtMat_mul_self ld.hR_sub_F_psd

lemma hD_E_psd : ld.D_E.PosSemidef :=
  Matrix.le_iff.mp (sqrtMat_mono ld.hR_sub_E_psd opt.hR (Matrix.le_iff.mpr (by
    simpa [sub_sub_cancel] using ld.hE_psd)))

lemma hD_F_psd : ld.D_F.PosSemidef :=
  Matrix.le_iff.mp (sqrtMat_mono ld.hR_sub_F_psd opt.hR (Matrix.le_iff.mpr (by
    simpa [sub_sub_cancel] using ld.hF_psd)))

lemma hS_E_le_sqrtR : ld.S_E ≤ sqrtMat opt.R := Matrix.le_iff.mpr ld.hD_E_psd
lemma hS_F_le_sqrtR : ld.S_F ≤ sqrtMat opt.R := Matrix.le_iff.mpr ld.hD_F_psd

lemma hL_E_psd : ld.L_E.PosSemidef := pinvSqrt_conj_posSemidef opt.hR ld.hE_psd
lemma hL_F_psd : ld.L_F.PosSemidef := pinvSqrt_conj_posSemidef opt.hR ld.hF_psd
lemma hL_E_le_supp : ld.L_E ≤ suppProj opt.R := pinvSqrt_conj_le_suppProj opt.hR ld.hE_le_R
lemma hL_F_le_supp : ld.L_F ≤ suppProj opt.R := pinvSqrt_conj_le_suppProj opt.hR ld.hF_le_R
lemma hL_E_le_one : ld.L_E ≤ (1 : Matrix (Fin d) (Fin d) ℂ) := pinvSqrt_conj_le_one opt.hR ld.hE_le_R
lemma hL_F_le_one : ld.L_F ≤ (1 : Matrix (Fin d) (Fin d) ℂ) := pinvSqrt_conj_le_one opt.hR ld.hF_le_R

lemma hh_nn (hd : 1 ≤ d) : 0 ≤ ld.h := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have htr_nn : 0 ≤ (ld.L_E + ld.L_F).trace.re := by
    have hpsd : ((ld.L_E + ld.L_F) - 0).PosSemidef := by
      simpa [sub_zero] using ld.hL_E_psd.add ld.hL_F_psd
    have h := trace_re_le_of_le (Matrix.le_iff.mpr hpsd)
    simpa using h
  exact mul_nonneg (inv_nonneg.mpr hd_pos.le) htr_nn

lemma hu_norm : vecNorm ld.u ^ 2 = ld.p := by
  have hVK : (ld.V_pos ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈
      Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      unitary_conjTranspose_mul_self ld.hV_pos, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [← ld.ha_norm, ld.ha_eq, vecNorm_unitary_mulVec hVK]; rfl

lemma hv_norm : vecNorm ld.v ^ 2 = ld.q := by
  have hVK : (ld.V_neg ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈
      Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      unitary_conjTranspose_mul_self ld.hV_neg, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [← ld.hb_norm, ld.hb_eq, vecNorm_unitary_mulVec hVK]; rfl

lemma hmatOfVec_z : matOfVec ld.z = (ld.D_F - ld.D_E)ᵀ := by
  ext i j
  simp only [z, u, v, D_E, D_F, matOfVec, vecOfMat, Pi.sub_apply,
    Matrix.transpose_apply, Matrix.sub_apply]
  ring

lemma hell_eq_hsNorm_sq : ld.ell = hsNorm (ld.D_E - ld.D_F) ^ 2 := by
  rw [ell, vecNorm_sq, hsNorm_sq, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : ld.z (j, i) = -(ld.D_E - ld.D_F) i j := by
    simp only [z, u, v, D_E, D_F, vecOfMat, Pi.sub_apply, Matrix.transpose_apply, Matrix.sub_apply]
    ring
  rw [h1, norm_neg]

lemma htraceNorm_z : traceNorm (matOfVec ld.z) = traceNorm (ld.D_E - ld.D_F) := by
  rw [ld.hmatOfVec_z, traceNorm_transpose, ← neg_sub ld.D_E ld.D_F, traceNorm_neg]

lemma hy_norm_sq : vecNorm ld.y ^ 2 = 4 - 2 * ld.s - ld.ell := by
  have hpar : vecNorm ld.y ^ 2 + vecNorm ld.z ^ 2 = 2 * (vecNorm ld.u ^ 2 + vecNorm ld.v ^ 2) := by
    rw [y, z, vecNorm_sq, vecNorm_sq, vecNorm_sq, vecNorm_sq, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [ld.hu_norm, ld.hv_norm, ld.hp_add_q] at hpar
  simp only [ell]
  linarith

/-- Eq. (5.1): Basic Hilbert-Schmidt bound `4 β(d)^2 ≤ Tr(P^2 + Q^2) ≤ 2 - s`, plus the
stronger purity bound `Tr(P^2 + Q^2) ≤ 2 - 2 s + 2(e^2 + f^2) ≤ 2 - 2 s + 2 s^2` used in Section 7. -/
theorem hs_purity_bounds (hd : 2 ≤ d) :
    4 * beta d ^ 2 ≤ (opt.P * opt.P + opt.Q * opt.Q).trace.re ∧
    (opt.P * opt.P + opt.Q * opt.Q).trace.re ≤ 2 - 2 * ld.s + 2 * (ld.e ^ 2 + ld.f ^ 2) ∧
    (opt.P * opt.P + opt.Q * opt.Q).trace.re ≤ 2 - ld.s := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 4 * beta d ^ 2 ≤ (opt.P * opt.P + opt.Q * opt.Q).trace.re := by
    have hcs := traceNorm_le_sqrt_card_mul_hsNorm (partialTranspose opt.X)
    rw [opt.hopt, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Real.sqrt_mul_self hd_pos.le, hsNorm_partialTranspose] at hcs
    have h2c : 2 * beta d ≤ hsNorm opt.X := by nlinarith
    have hsq : (2 * beta d) ^ 2 ≤ hsNorm opt.X ^ 2 :=
      pow_le_pow_left₀ (by linarith [beta_nonneg hd]) h2c 2
    rw [hsNorm_sq_eq_trace_re, opt.hX.eq, opt.hX_sq] at hsq
    linarith
  have h2 : (opt.P * opt.P + opt.Q * opt.Q).trace.re ≤ 2 - 2 * ld.s + 2 * (ld.e ^ 2 + ld.f ^ 2) := by
    have hP_tr := trace_re_le_of_le ld.hP_sq_le
    have hQ_tr := trace_re_le_of_le ld.hQ_sq_le
    have ha_tr : (pureState ld.a).trace = (ld.p : ℂ) := by
      have h := traceNorm_pureState ld.a
      rw [ld.ha_norm] at h
      rw [traceNorm_of_posSemidef (pureState_posSemidef ld.a)] at h
      have him : (pureState ld.a).trace.im = 0 := by
        have h1 := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M.trace.im)
          (pureState_posSemidef ld.a).isHermitian.eq
        rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_im] at h1
        linarith
      exact Complex.ext (by simpa using h) (by simpa using him)
    have hb_tr : (pureState ld.b).trace = (ld.q : ℂ) := by
      have h := traceNorm_pureState ld.b
      rw [ld.hb_norm] at h
      rw [traceNorm_of_posSemidef (pureState_posSemidef ld.b)] at h
      have him : (pureState ld.b).trace.im = 0 := by
        have h1 := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M.trace.im)
          (pureState_posSemidef ld.b).isHermitian.eq
        rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_im] at h1
        linarith
      exact Complex.ext (by simpa using h) (by simpa using him)
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      ha_tr, ld.hPres_tr, Complex.add_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_re] at hP_tr
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      hb_tr, ld.hQres_tr, Complex.add_re, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_re] at hQ_tr
    rw [Matrix.trace_add, Complex.add_re]
    have hcalc : ld.p * ld.p + (1 - ld.p) * (1 - ld.p) + (ld.q * ld.q + (1 - ld.q) * (1 - ld.q)) =
        2 - 2 * ld.s + 2 * (ld.e ^ 2 + ld.f ^ 2) := by
      simp only [s, e, f]; ring
    linarith
  have h3 : (opt.P * opt.P + opt.Q * opt.Q).trace.re ≤ 2 - ld.s := by
    have hP_tr := trace_re_le_of_le ld.hP_sq_le_p
    have hQ_tr := trace_re_le_of_le ld.hQ_sq_le_q
    rw [Matrix.trace_smul, smul_eq_mul, opt.hP_tr, mul_one, Complex.ofReal_re] at hP_tr
    rw [Matrix.trace_smul, smul_eq_mul, opt.hQ_tr, mul_one, Complex.ofReal_re] at hQ_tr
    rw [Matrix.trace_add, Complex.add_re]
    linarith [ld.hp_add_q]
  exact ⟨h1, h2, h3⟩

/-- From `4 β(d)^2 > 3/2`, we have `s < 1/2`. -/
lemma hs_lt_half (hd : 2 ≤ d) (hc : (3 / 2 : ℝ) < 4 * beta d ^ 2) : ld.s < 1 / 2 := by
  have ⟨h1, _, h3⟩ := ld.hs_purity_bounds hd
  linarith

/-- Helper: `suppProj R` acts as the identity on any `0 ≤ A ≤ sqrtMat R`. -/
lemma suppProj_mul_eq_self_of_le_sqrtR (ld : LeadingData opt) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hAle : A ≤ sqrtMat opt.R) :
    suppProj opt.R * A = A ∧ A * suppProj opt.R = A := by
  have _ := ld
  have hQ : (1 - suppProj opt.R).PosSemidef := Matrix.le_iff.mp (suppProj_le_one opt.hR)
  have hRQ : sqrtMat opt.R * (1 - suppProj opt.R) = 0 := by
    have hmul : sqrtMat opt.R * suppProj opt.R = sqrtMat opt.R := by
      rw [sqrtMat_eq_cfc opt.hR, suppProj, cfc_mul_cfc opt.hR.isHermitian]
      refine cfc_congr_eigenvalues opt.hR.isHermitian fun i => ?_
      split_ifs with h
      · ring
      · have hnn := opt.hR.eigenvalues_nonneg i
        have h0 : opt.hR.isHermitian.eigenvalues i = 0 := by linarith
        simp [h0]
    rw [Matrix.mul_sub, Matrix.mul_one, hmul, sub_self]
  have htr_le : ((1 - suppProj opt.R) * A).trace.re ≤ ((1 - suppProj opt.R) * sqrtMat opt.R).trace.re :=
    trace_re_mul_le_of_le hQ hAle
  have htr_0 : ((1 - suppProj opt.R) * sqrtMat opt.R).trace.re = 0 := by
    rw [Matrix.trace_mul_comm, hRQ, Matrix.trace_zero, Complex.zero_re]
  have h0 : (1 - suppProj opt.R) * A = 0 :=
    posSemidef_mul_eq_zero_of_trace_re_eq_zero hQ hA
      (le_antisymm (htr_le.trans_eq htr_0) (trace_re_mul_nonneg hQ hA))
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
  have hleft : suppProj opt.R * A = A := h0.symm
  have hright : A * suppProj opt.R = A := by
    have h := congrArg Matrix.conjTranspose hleft
    rw [Matrix.conjTranspose_mul, hA.isHermitian.eq,
      (suppProj_posSemidef opt.hR).isHermitian.eq] at h
    exact h
  exact ⟨hleft, hright⟩

/-- Key quadratic inequality `Tr_1(X^2) ≤ (2 - s) R - (1 - 2 s)(E + F)` (used in both Lemma 5.1
and Lemma 7.1!). -/
lemma partialTrace₁_X_sq_le (hd : 2 ≤ d) :
    partialTrace₁ (opt.X * opt.X) ≤
      ((2 - ld.s : ℝ) : ℂ) • opt.R - ((1 - 2 * ld.s : ℝ) : ℂ) • (ld.E + ld.F) := by
  have hP1 : partialTrace₁ (opt.P * opt.P) ≤
      (ld.p : ℂ) • opt.R - ((1 - 2 * ld.e : ℝ) : ℂ) • ld.E := by
    have h := partialTrace₁_le_partialTrace₁ ld.hP_sq_le
    rw [partialTrace₁_add, partialTrace₁_smul, partialTrace₁_smul, ← ld.hR_sub_E_eq] at h
    change partialTrace₁ (opt.P * opt.P) ≤
      (ld.p : ℂ) • (opt.R - ld.E) + ((1 - ld.p : ℝ) : ℂ) • ld.E at h
    have heq : (ld.p : ℂ) • (opt.R - ld.E) + ((1 - ld.p : ℝ) : ℂ) • ld.E =
        (ld.p : ℂ) • opt.R - ((1 - 2 * ld.e : ℝ) : ℂ) • ld.E := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e]
      push_cast; ring
    rwa [heq] at h
  have hQ1 : partialTrace₁ (opt.Q * opt.Q) ≤
      (ld.q : ℂ) • opt.R - ((1 - 2 * ld.f : ℝ) : ℂ) • ld.F := by
    have h := partialTrace₁_le_partialTrace₁ ld.hQ_sq_le
    rw [partialTrace₁_add, partialTrace₁_smul, partialTrace₁_smul, ← ld.hR_sub_F_eq] at h
    change partialTrace₁ (opt.Q * opt.Q) ≤
      (ld.q : ℂ) • (opt.R - ld.F) + ((1 - ld.q : ℝ) : ℂ) • ld.F at h
    have heq : (ld.q : ℂ) • (opt.R - ld.F) + ((1 - ld.q : ℝ) : ℂ) • ld.F =
        (ld.q : ℂ) • opt.R - ((1 - 2 * ld.f : ℝ) : ℂ) • ld.F := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, f]
      push_cast; ring
    rwa [heq] at h
  have hsum : partialTrace₁ (opt.X * opt.X) ≤
      ((2 - ld.s : ℝ) : ℂ) • opt.R - ((1 - 2 * ld.e : ℝ) : ℂ) • ld.E -
        ((1 - 2 * ld.f : ℝ) : ℂ) • ld.F := by
    rw [opt.hX_sq, partialTrace₁_add]
    have h1 := add_le_add hP1 hQ1
    have heq : ((ld.p : ℂ) • opt.R - ((1 - 2 * ld.e : ℝ) : ℂ) • ld.E) +
        ((ld.q : ℂ) • opt.R - ((1 - 2 * ld.f : ℝ) : ℂ) • ld.F) =
        ((2 - ld.s : ℝ) : ℂ) • opt.R - ((1 - 2 * ld.e : ℝ) : ℂ) • ld.E -
          ((1 - 2 * ld.f : ℝ) : ℂ) • ld.F := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hpq_c : (ld.p : ℂ) + (ld.q : ℂ) = ((2 - ld.s : ℝ) : ℂ) := by
        rw [← Complex.ofReal_add, ld.hp_add_q]
      linear_combination opt.R i j * hpq_c
    rwa [heq] at h1
  refine hsum.trans ?_
  rw [Matrix.le_iff]
  have hdiff : (((2 - ld.s : ℝ) : ℂ) • opt.R - ((1 - 2 * ld.s : ℝ) : ℂ) • (ld.E + ld.F)) -
      (((2 - ld.s : ℝ) : ℂ) • opt.R - ((1 - 2 * ld.e : ℝ) : ℂ) • ld.E -
        ((1 - 2 * ld.f : ℝ) : ℂ) • ld.F) =
      ((2 * ld.f : ℝ) : ℂ) • ld.E + ((2 * ld.e : ℝ) : ℂ) • ld.F := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, s]
    push_cast; ring
  rw [hdiff]
  have h1 : (((2 * ld.f : ℝ) : ℂ) • ld.E).PosSemidef :=
    ld.hE_psd.smul (by exact_mod_cast (show 0 ≤ 2 * ld.f by linarith [ld.hf_nn]))
  have h2 : (((2 * ld.e : ℝ) : ℂ) • ld.F).PosSemidef :=
    ld.hF_psd.smul (by exact_mod_cast (show 0 ≤ 2 * ld.e by linarith [ld.he_nn]))
  have _ := hd
  exact h1.add h2

/-- **Lemma 5.1 (`lem:discrepancy`), part 1 (Eq. 5.2)**: Operator bound on `supp R` and upper
bound on `h = d⁻¹ Tr(L_E + L_F)`. -/
theorem op_bound_and_h_le (hd : 2 ≤ d) (hc : (3 / 2 : ℝ) < 4 * beta d ^ 2) :
    ((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) • opt.R ≤
      ((2 - ld.s : ℝ) : ℂ) • suppProj opt.R - ((1 - 2 * ld.s : ℝ) : ℂ) • (ld.L_E + ld.L_F) ∧
    ld.h ≤ (2 - ld.s - 4 * beta d ^ 2) / (1 - 2 * ld.s) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_lt := ld.hs_lt_half hd hc
  have ⟨_, _, hcs, _⟩ := marginal_identity_and_cauchy_schwarz hd opt
  have hchain : ((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) • (opt.R * opt.R) ≤
      ((2 - ld.s : ℝ) : ℂ) • opt.R - ((1 - 2 * ld.s : ℝ) : ℂ) • (ld.E + ld.F) :=
    hcs.trans (ld.partialTrace₁_X_sq_le hd)
  -- Conjugate by pinvSqrt R
  have hconj := posSemidef_conj_le_conj hchain (pinvSqrt opt.R)
  have hp_h : (pinvSqrt opt.R)ᴴ = pinvSqrt opt.R := (pinvSqrt_posSemidef opt.hR).isHermitian.eq
  rw [hp_h] at hconj
  have hpinv_R : pinvSqrt opt.R * opt.R = sqrtMat opt.R := by
    have h1 : pinvSqrt opt.R * (sqrtMat opt.R * sqrtMat opt.R) = sqrtMat opt.R := by
      rw [← Matrix.mul_assoc, pinvSqrt_mul_sqrtMat opt.hR,
        (ld.suppProj_mul_eq_self_of_le_sqrtR (sqrtMat_posSemidef opt.hR) le_rfl).1]
    rwa [sqrtMat_mul_self opt.hR] at h1
  have hR_pinv : opt.R * pinvSqrt opt.R = sqrtMat opt.R := by
    have h1 : (sqrtMat opt.R * sqrtMat opt.R) * pinvSqrt opt.R = sqrtMat opt.R := by
      rw [Matrix.mul_assoc, sqrtMat_mul_pinvSqrt opt.hR,
        (ld.suppProj_mul_eq_self_of_le_sqrtR (sqrtMat_posSemidef opt.hR) le_rfl).2]
    rwa [sqrtMat_mul_self opt.hR] at h1
  have hRR : pinvSqrt opt.R * (opt.R * opt.R) * pinvSqrt opt.R = opt.R := by
    calc pinvSqrt opt.R * (opt.R * opt.R) * pinvSqrt opt.R
        = (pinvSqrt opt.R * opt.R) * (opt.R * pinvSqrt opt.R) := by simp only [Matrix.mul_assoc]
      _ = sqrtMat opt.R * sqrtMat opt.R := by rw [hpinv_R, hR_pinv]
      _ = opt.R := sqrtMat_mul_self opt.hR
  have hR1 : pinvSqrt opt.R * opt.R * pinvSqrt opt.R = suppProj opt.R := by
    rw [hpinv_R, sqrtMat_mul_pinvSqrt opt.hR]
  have hLHS : pinvSqrt opt.R * (((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) • (opt.R * opt.R)) *
      pinvSqrt opt.R = ((4 * beta d ^ 2 * (d : ℝ) : ℝ) : ℂ) • opt.R := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hRR]
  have hRHS : pinvSqrt opt.R *
      (((2 - ld.s : ℝ) : ℂ) • opt.R - ((1 - 2 * ld.s : ℝ) : ℂ) • (ld.E + ld.F)) *
      pinvSqrt opt.R =
      ((2 - ld.s : ℝ) : ℂ) • suppProj opt.R - ((1 - 2 * ld.s : ℝ) : ℂ) • (ld.L_E + ld.L_F) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hR1,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    rfl
  rw [hLHS, hRHS] at hconj
  refine ⟨hconj, ?_⟩
  have htr := trace_re_le_of_le hconj
  have hsupp_tr : (suppProj opt.R).trace.re ≤ (d : ℝ) := by
    have h1 := trace_re_le_of_le (suppProj_le_one opt.hR)
    simpa [Matrix.trace_one, Fintype.card_fin] using h1
  simp only [Matrix.trace_smul, smul_eq_mul, opt.hR_tr, mul_one, Complex.ofReal_re,
    Matrix.trace_sub, Complex.sub_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at htr
  have hh_tr : (ld.L_E + ld.L_F).trace.re = (d : ℝ) * ld.h := by
    simp only [h]; field_simp [hd_pos.ne']
  rw [hh_tr] at htr
  have h2s_nn : 0 ≤ 2 - ld.s := by linarith
  have hbound : 4 * beta d ^ 2 * (d : ℝ) ≤ (2 - ld.s) * (d : ℝ) - (1 - 2 * ld.s) * ((d : ℝ) * ld.h) := by
    nlinarith
  rw [le_div_iff₀ (by linarith : 0 < 1 - 2 * ld.s)]
  nlinarith

/-- Key intermediate inequality from the proof of Lemma 5.1:
`Tr(D_E^2) ≤ Tr(R L_E^2)`, `Tr(D_F^2) ≤ Tr(R L_F^2)`, and `ℓ ≤ Tr(R (L_E^2 + L_F^2))`.
Exported publicly because Sections 6 and 7 both reuse it directly! -/
lemma ell_le_trace_R_sq :
    (ld.D_E * ld.D_E).trace.re ≤ (opt.R * (ld.L_E * ld.L_E)).trace.re ∧
    (ld.D_F * ld.D_F).trace.re ≤ (opt.R * (ld.L_F * ld.L_F)).trace.re ∧
    ld.ell ≤ (ld.D_E * ld.D_E).trace.re + (ld.D_F * ld.D_F).trace.re ∧
    ld.ell ≤ (opt.R * (ld.L_E * ld.L_E + ld.L_F * ld.L_F)).trace.re := by
  have hsingle : ∀ {A S_A D_A L_A : Matrix (Fin d) (Fin d) ℂ},
      A.PosSemidef → A ≤ opt.R →
      S_A.PosSemidef → S_A * S_A = opt.R - A →
      D_A = sqrtMat opt.R - S_A → D_A.PosSemidef →
      L_A = pinvSqrt opt.R * A * pinvSqrt opt.R →
      (D_A * D_A).trace.re ≤ (opt.R * (L_A * L_A)).trace.re := by
    intro A S_A D_A L_A hA hAle hSA hSAsq hDA_eq hDA_psd hLA_eq
    have hDA_le : D_A ≤ sqrtMat opt.R := by
      rw [Matrix.le_iff, hDA_eq, sub_sub_cancel]; exact hSA
    have hDA_supp := (ld.suppProj_mul_eq_self_of_le_sqrtR hDA_psd hDA_le).1
    have hA_exp : A = sqrtMat opt.R * D_A + D_A * S_A := by
      have h2 : A = opt.R - S_A * S_A := by rw [hSAsq]; abel
      rw [hDA_eq]
      conv_lhs => rw [h2, ← sqrtMat_mul_self opt.hR]
      noncomm_ring
    have hM_eq : pinvSqrt opt.R * A = D_A + pinvSqrt opt.R * D_A * S_A := by
      calc pinvSqrt opt.R * A
          = pinvSqrt opt.R * (sqrtMat opt.R * D_A + D_A * S_A) := by rw [hA_exp]
        _ = (pinvSqrt opt.R * sqrtMat opt.R) * D_A + pinvSqrt opt.R * D_A * S_A := by
              rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = D_A + pinvSqrt opt.R * D_A * S_A := by rw [pinvSqrt_mul_sqrtMat opt.hR, hDA_supp]
    have hRLL : (opt.R * (L_A * L_A)).trace.re = hsNorm (pinvSqrt opt.R * A) ^ 2 := by
      rw [hsNorm_sq_eq_trace_re, Matrix.conjTranspose_mul, hA.isHermitian.eq,
        (pinvSqrt_posSemidef opt.hR).isHermitian.eq]
      congr 1
      have hRmid : pinvSqrt opt.R * opt.R * pinvSqrt opt.R = suppProj opt.R := by
        have h1 : pinvSqrt opt.R * (sqrtMat opt.R * sqrtMat opt.R) * pinvSqrt opt.R = suppProj opt.R := by
          calc pinvSqrt opt.R * (sqrtMat opt.R * sqrtMat opt.R) * pinvSqrt opt.R
              = (pinvSqrt opt.R * sqrtMat opt.R) * (sqrtMat opt.R * pinvSqrt opt.R) := by
                  simp only [Matrix.mul_assoc]
            _ = suppProj opt.R := by
                  rw [pinvSqrt_mul_sqrtMat opt.hR, sqrtMat_mul_pinvSqrt opt.hR,
                    suppProj_mul_self opt.hR]
        rwa [sqrtMat_mul_self opt.hR] at h1
      calc (opt.R * (L_A * L_A)).trace
          = (L_A * opt.R * L_A).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
        _ = (pinvSqrt opt.R * A * (pinvSqrt opt.R * opt.R * pinvSqrt opt.R) * A *
              pinvSqrt opt.R).trace := by rw [hLA_eq]; simp only [Matrix.mul_assoc]
        _ = (pinvSqrt opt.R * (A * suppProj opt.R) * A * pinvSqrt opt.R).trace := by
              rw [hRmid]; simp only [Matrix.mul_assoc]
        _ = (pinvSqrt opt.R * A * A * pinvSqrt opt.R).trace := by
              rw [mul_suppProj_eq_self_of_le opt.hR hA hAle]
        _ = (A * pinvSqrt opt.R * (pinvSqrt opt.R * A)).trace := by
              calc (pinvSqrt opt.R * A * A * pinvSqrt opt.R).trace
                  = ((pinvSqrt opt.R * A) * (A * pinvSqrt opt.R)).trace := by
                      simp only [Matrix.mul_assoc]
                _ = (A * pinvSqrt opt.R * (pinvSqrt opt.R * A)).trace :=
                      Matrix.trace_mul_comm _ _
    rw [hRLL, hM_eq, hsNorm_sq_eq_trace_re]
    let B := pinvSqrt opt.R * D_A * S_A
    have hB_exp : (D_A + B)ᴴ * (D_A + B) =
        D_A * D_A + D_A * B + Bᴴ * D_A + Bᴴ * B := by
      rw [Matrix.conjTranspose_add, hDA_psd.isHermitian.eq, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add]
      abel
    rw [hB_exp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re,
      Complex.add_re, Complex.add_re]
    have hcross1 : (D_A * B).trace.re = ((D_A * pinvSqrt opt.R * D_A) * S_A).trace.re := by
      simp only [B, Matrix.mul_assoc]
    have hcross2 : (Bᴴ * D_A).trace.re = (D_A * B).trace.re := by
      have h := congrArg Complex.re (Matrix.trace_conjTranspose (D_A * B))
      rw [Matrix.conjTranspose_mul, hDA_psd.isHermitian.eq, Complex.star_def, Complex.conj_re] at h
      exact h
    have hD_pinv_D : (D_A * pinvSqrt opt.R * D_A).PosSemidef := by
      have h := (pinvSqrt_posSemidef opt.hR).conjTranspose_mul_mul_same D_A
      simpa [hDA_psd.isHermitian.eq, Matrix.mul_assoc] using h
    have hc_nn : 0 ≤ (D_A * B).trace.re := by
      rw [hcross1]; exact trace_re_mul_nonneg hD_pinv_D hSA
    have hBB_nn : 0 ≤ (Bᴴ * B).trace.re := by
      rw [← hsNorm_sq_eq_trace_re]; exact sq_nonneg _
    linarith
  have h1 : (ld.D_E * ld.D_E).trace.re ≤ (opt.R * (ld.L_E * ld.L_E)).trace.re :=
    hsingle ld.hE_psd ld.hE_le_R ld.hS_E_psd ld.hS_E_sq rfl ld.hD_E_psd rfl
  have h2 : (ld.D_F * ld.D_F).trace.re ≤ (opt.R * (ld.L_F * ld.L_F)).trace.re :=
    hsingle ld.hF_psd ld.hF_le_R ld.hS_F_psd ld.hS_F_sq rfl ld.hD_F_psd rfl
  have h3 : ld.ell ≤ (ld.D_E * ld.D_E).trace.re + (ld.D_F * ld.D_F).trace.re := by
    rw [ld.hell_eq_hsNorm_sq, hsNorm_sq_eq_trace_re, Matrix.conjTranspose_sub,
      ld.hD_E_psd.isHermitian.eq, ld.hD_F_psd.isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re,
      Complex.sub_re, Complex.sub_re]
    have hDFDE : (ld.D_F * ld.D_E).trace.re = (ld.D_E * ld.D_F).trace.re := by
      rw [Matrix.trace_mul_comm]
    have hnn : 0 ≤ (ld.D_E * ld.D_F).trace.re := trace_re_mul_nonneg ld.hD_E_psd ld.hD_F_psd
    linarith
  have h4 : ld.ell ≤ (opt.R * (ld.L_E * ld.L_E + ld.L_F * ld.L_F)).trace.re := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- Helper: `Tr(D_E^2) ≤ e`, `Tr(D_F^2) ≤ f`, hence `ℓ ≤ s`. -/
lemma ell_le_s :
    (ld.D_E * ld.D_E).trace.re ≤ ld.e ∧
    (ld.D_F * ld.D_F).trace.re ≤ ld.f ∧
    ld.ell ≤ ld.s := by
  have hsingle : ∀ {A S_A D_A : Matrix (Fin d) (Fin d) ℂ} {t : ℝ},
      A.trace = (t : ℂ) → S_A.PosSemidef → S_A * S_A = opt.R - A →
      D_A = sqrtMat opt.R - S_A → D_A.PosSemidef →
      (D_A * D_A).trace.re ≤ t := by
    intro A S_A D_A t hAtr hSA hSAsq hDA_eq hDA_psd
    have hA_exp : A = D_A * D_A + D_A * S_A + S_A * D_A := by
      have h2 : A = opt.R - S_A * S_A := by rw [hSAsq]; abel
      rw [h2, ← sqrtMat_mul_self opt.hR, hDA_eq]
      noncomm_ring
    have htr := congrArg Complex.re (congrArg Matrix.trace hA_exp)
    rw [hAtr, Complex.ofReal_re, Matrix.trace_add, Matrix.trace_add, Complex.add_re,
      Complex.add_re, Matrix.trace_mul_comm S_A D_A] at htr
    have hnn : 0 ≤ (D_A * S_A).trace.re := trace_re_mul_nonneg hDA_psd hSA
    linarith
  have h1 : (ld.D_E * ld.D_E).trace.re ≤ ld.e :=
    hsingle ld.hE_tr ld.hS_E_psd ld.hS_E_sq rfl ld.hD_E_psd
  have h2 : (ld.D_F * ld.D_F).trace.re ≤ ld.f :=
    hsingle ld.hF_tr ld.hS_F_psd ld.hS_F_sq rfl ld.hD_F_psd
  have h3 : ld.ell ≤ ld.s := by
    have := ld.ell_le_trace_R_sq.2.2.1
    simp only [s]; linarith
  exact ⟨h1, h2, h3⟩

/-- Key exact trace bound for the cubic polynomial in `L_E, L_F` (reused in both Lemma 5.1 and
Proposition 6.2 Eq. (6.2)!):
`4 c^2 d Tr(R L_E^2) ≤ Tr((2 - s) L_E^2 - (1 - 2 s) L_E^3)` (and identically for `L_F`). -/
lemma trace_R_L_sq_le_cubic (hd : 2 ≤ d) (hc : (3 / 2 : ℝ) < 4 * beta d ^ 2) :
    4 * beta d ^ 2 * (d : ℝ) * (opt.R * (ld.L_E * ld.L_E)).trace.re ≤
      (((2 - ld.s : ℝ) : ℂ) • (ld.L_E * ld.L_E) -
        ((1 - 2 * ld.s : ℝ) : ℂ) • (ld.L_E * ld.L_E * ld.L_E)).trace.re ∧
    4 * beta d ^ 2 * (d : ℝ) * (opt.R * (ld.L_F * ld.L_F)).trace.re ≤
      (((2 - ld.s : ℝ) : ℂ) • (ld.L_F * ld.L_F) -
        ((1 - 2 * ld.s : ℝ) : ℂ) • (ld.L_F * ld.L_F * ld.L_F)).trace.re := by
  have hs_lt := ld.hs_lt_half hd hc
  have hop := (ld.op_bound_and_h_le hd hc).1
  have hsingle : ∀ {L₁ L₂ : Matrix (Fin d) (Fin d) ℂ},
      L₁.PosSemidef → L₂.PosSemidef → L₁ ≤ suppProj opt.R →
      L₁ + L₂ = ld.L_E + ld.L_F →
      4 * beta d ^ 2 * (d : ℝ) * (opt.R * (L₁ * L₁)).trace.re ≤
        (((2 - ld.s : ℝ) : ℂ) • (L₁ * L₁) -
          ((1 - 2 * ld.s : ℝ) : ℂ) • (L₁ * L₁ * L₁)).trace.re := by
    intro L₁ L₂ hL₁ hL₂ hL₁_supp hsum
    have hL₁_sq : (L₁ * L₁).PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self L₁
      rwa [hL₁.isHermitian.eq] at h
    have hmul := trace_re_mul_le_of_le hL₁_sq hop
    rw [Matrix.trace_mul_comm (L₁ * L₁), Matrix.trace_mul_comm (L₁ * L₁), ← hsum] at hmul
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hmul
    have hsupp_L₁ : suppProj opt.R * L₁ = L₁ := by
      have hQ : (1 - suppProj opt.R).PosSemidef := Matrix.le_iff.mp (suppProj_le_one opt.hR)
      have hQs : (1 - suppProj opt.R) * suppProj opt.R = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, suppProj_mul_self opt.hR, sub_self]
      have htr_le := trace_re_mul_le_of_le hQ hL₁_supp
      rw [hQs, Matrix.trace_zero, Complex.zero_re] at htr_le
      have h0 := posSemidef_mul_eq_zero_of_trace_re_eq_zero hQ hL₁
        (le_antisymm htr_le (trace_re_mul_nonneg hQ hL₁))
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
      exact h0.symm
    have hRHS_eq : (((2 - ld.s : ℝ) : ℂ) • suppProj opt.R -
        ((1 - 2 * ld.s : ℝ) : ℂ) • (L₁ + L₂)) * (L₁ * L₁) =
        (((2 - ld.s : ℝ) : ℂ) • (L₁ * L₁) - ((1 - 2 * ld.s : ℝ) : ℂ) • (L₁ * L₁ * L₁)) -
        ((1 - 2 * ld.s : ℝ) : ℂ) • (L₂ * (L₁ * L₁)) := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, smul_add,
        ← Matrix.mul_assoc (suppProj opt.R), hsupp_L₁, Matrix.mul_assoc L₁ L₁ L₁]
      abel
    rw [hRHS_eq, Matrix.trace_sub, Complex.sub_re, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hmul
    have hcross : 0 ≤ (1 - 2 * ld.s) * (L₂ * (L₁ * L₁)).trace.re :=
      mul_nonneg (by linarith) (trace_re_mul_nonneg hL₂ hL₁_sq)
    linarith
  exact ⟨hsingle ld.hL_E_psd ld.hL_F_psd ld.hL_E_le_supp rfl,
    hsingle ld.hL_F_psd ld.hL_E_psd ld.hL_F_le_supp (add_comm _ _)⟩

/-- Helper: `Tr(D_E) ≤ Tr(R^{-1/2} E) ≤ √(e Tr L_E)` (used in Lemma 5.1 Eq. 5.3). -/
lemma trace_D_le_sqrt_mul_trace_L :
    ld.D_E.trace.re ≤ Real.sqrt (ld.e * ld.L_E.trace.re) ∧
    ld.D_F.trace.re ≤ Real.sqrt (ld.f * ld.L_F.trace.re) ∧
    traceNorm (matOfVec ld.z) ^ 2 ≤ (d : ℝ) * ld.s * ld.h := by
  have hsingle : ∀ {A S_A D_A L_A : Matrix (Fin d) (Fin d) ℂ} {t : ℝ},
      A.PosSemidef → A ≤ opt.R → A.trace = (t : ℂ) → 0 ≤ t →
      S_A.PosSemidef → S_A ≤ sqrtMat opt.R → S_A * S_A = opt.R - A →
      D_A = sqrtMat opt.R - S_A → D_A.PosSemidef →
      L_A = pinvSqrt opt.R * A * pinvSqrt opt.R → L_A.PosSemidef →
      D_A.trace.re ≤ Real.sqrt (t * L_A.trace.re) := by
    intro A S_A D_A L_A t hA hAle hAtr ht_nn hSA hSA_le hSAsq hDA_eq hDA_psd hLA_eq hLA_psd
    let N : Matrix (Fin d) (Fin d) ℂ := pinvFourth opt.R * S_A * pinvFourth opt.R
    have hpf_h : (pinvFourth opt.R)ᴴ = pinvFourth opt.R :=
      (pinvFourth_posSemidef opt.hR).isHermitian.eq
    have hN_psd : N.PosSemidef := by
      simpa [N, hpf_h] using hSA.conjTranspose_mul_mul_same (pinvFourth opt.R)
    have hN_le1 : N ≤ (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h1 := posSemidef_conj_le_conj hSA_le (pinvFourth opt.R)
      rw [hpf_h] at h1
      have hmid : pinvFourth opt.R * sqrtMat opt.R * pinvFourth opt.R = suppProj opt.R := by
        rw [pinvFourth, sqrtMat_eq_cfc opt.hR, suppProj, cfc_mul_cfc opt.hR.isHermitian,
          cfc_mul_cfc opt.hR.isHermitian]
        refine cfc_congr_eigenvalues opt.hR.isHermitian fun i => ?_
        split_ifs with h
        · have hs : 0 < Real.sqrt (Real.sqrt (opt.hR.isHermitian.eigenvalues i)) :=
            Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)
          have hsq : Real.sqrt (Real.sqrt (opt.hR.isHermitian.eigenvalues i)) *
              Real.sqrt (Real.sqrt (opt.hR.isHermitian.eigenvalues i)) =
              Real.sqrt (opt.hR.isHermitian.eigenvalues i) :=
            Real.mul_self_sqrt (Real.sqrt_nonneg _)
          field_simp [hs.ne']
          linarith
        · ring
      rw [hmid] at h1
      exact h1.trans (suppProj_le_one opt.hR)
    have hN_sq_le : N * N ≤ N := by
      have hN_eigs : ∀ i, 0 ≤ hN_psd.isHermitian.eigenvalues i ∧
          hN_psd.isHermitian.eigenvalues i ≤ 1 := fun i => by
        refine ⟨hN_psd.eigenvalues_nonneg i, ?_⟩
        have h := (opNorm_le_iff_of_posSemidef hN_psd zero_le_one).mpr (by simpa using hN_le1)
        rw [opNorm_of_isHermitian hN_psd.isHermitian, pi_norm_le_iff_of_nonneg zero_le_one] at h
        have hi := h i
        rw [Real.norm_eq_abs, abs_of_nonneg (hN_psd.eigenvalues_nonneg i)] at hi
        exact hi
      have hNN : N * N = cfc (fun x : ℝ => x * x) N := by
        conv_lhs => rw [← cfc_id_eq hN_psd.isHermitian]
        rw [cfc_mul_cfc hN_psd.isHermitian]
      rw [hNN]
      conv_rhs => rw [← cfc_id_eq hN_psd.isHermitian]
      exact cfc_le_cfc_of_eigenvalues hN_psd.isHermitian fun i => by
        nlinarith [hN_eigs i]
    let R4 : Matrix (Fin d) (Fin d) ℂ := sqrtMat (sqrtMat opt.R)
    have hR4_psd : R4.PosSemidef := sqrtMat_posSemidef (sqrtMat_posSemidef opt.hR)
    have hR4_h : R4ᴴ = R4 := hR4_psd.isHermitian.eq
    have hR4_pf : R4 * pinvFourth opt.R = suppProj opt.R ∧
        pinvFourth opt.R * R4 = suppProj opt.R := by
      have hR4_cfc : R4 = cfc (fun x : ℝ => Real.sqrt (Real.sqrt x)) opt.R := by
        have hB : (cfc (fun x : ℝ => Real.sqrt (Real.sqrt x)) opt.R).PosSemidef :=
          cfc_posSemidef opt.hR.isHermitian fun _ => Real.sqrt_nonneg _
        have hsq : cfc (fun x : ℝ => Real.sqrt (Real.sqrt x)) opt.R *
            cfc (fun x : ℝ => Real.sqrt (Real.sqrt x)) opt.R = sqrtMat opt.R := by
          rw [cfc_mul_cfc opt.hR.isHermitian, sqrtMat_eq_cfc opt.hR]
          exact cfc_congr_eigenvalues opt.hR.isHermitian fun _ =>
            Real.mul_self_sqrt (Real.sqrt_nonneg _)
        exact sqrtMat_unique hB hsq
      constructor
      · rw [hR4_cfc, pinvFourth, suppProj, cfc_mul_cfc opt.hR.isHermitian]
        refine cfc_congr_eigenvalues opt.hR.isHermitian fun i => ?_
        split_ifs with h
        · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)).ne'
        · ring
      · rw [hR4_cfc, pinvFourth, suppProj, cfc_mul_cfc opt.hR.isHermitian]
        refine cfc_congr_eigenvalues opt.hR.isHermitian fun i => ?_
        split_ifs with h
        · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)).ne'
        · ring
    have hSA_supp := ld.suppProj_mul_eq_self_of_le_sqrtR hSA hSA_le
    have hconj := posSemidef_conj_le_conj hN_sq_le R4
    rw [hR4_h] at hconj
    have hRHS_eq : R4 * N * R4 = S_A := by
      calc R4 * N * R4 = (R4 * pinvFourth opt.R) * S_A * (pinvFourth opt.R * R4) := by
            simp only [N, Matrix.mul_assoc]
        _ = suppProj opt.R * S_A * suppProj opt.R := by rw [hR4_pf.1, hR4_pf.2]
        _ = S_A := by rw [hSA_supp.1, hSA_supp.2]
    have hLHS_eq : R4 * (N * N) * R4 = S_A * pinvSqrt opt.R * S_A := by
      calc R4 * (N * N) * R4
          = (R4 * pinvFourth opt.R) * S_A * (pinvFourth opt.R * pinvFourth opt.R) * S_A *
              (pinvFourth opt.R * R4) := by simp only [N, Matrix.mul_assoc]
        _ = (suppProj opt.R * S_A) * pinvSqrt opt.R * (S_A * suppProj opt.R) := by
              rw [hR4_pf.1, hR4_pf.2, pinvFourth_mul_self opt.hR]; simp only [Matrix.mul_assoc]
        _ = S_A * pinvSqrt opt.R * S_A := by rw [hSA_supp.1, hSA_supp.2]
    rw [hLHS_eq, hRHS_eq] at hconj
    have hstep1 : D_A.trace.re ≤ (pinvSqrt opt.R * A).trace.re := by
      have htr_le := trace_re_le_of_le hconj
      have hpinvR_R : pinvSqrt opt.R * opt.R = sqrtMat opt.R := by
        have h1 : pinvSqrt opt.R * (sqrtMat opt.R * sqrtMat opt.R) = sqrtMat opt.R := by
          rw [← Matrix.mul_assoc, pinvSqrt_mul_sqrtMat opt.hR,
            (ld.suppProj_mul_eq_self_of_le_sqrtR (sqrtMat_posSemidef opt.hR) le_rfl).1]
        rwa [sqrtMat_mul_self opt.hR] at h1
      have htr_eq : (pinvSqrt opt.R * A).trace =
          (sqrtMat opt.R).trace - (S_A * pinvSqrt opt.R * S_A).trace := by
        have hA_eq : A = opt.R - S_A * S_A := by rw [hSAsq]; abel
        rw [hA_eq, Matrix.mul_sub, Matrix.trace_sub, hpinvR_R]
        congr 1
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (pinvSqrt opt.R * S_A), Matrix.mul_assoc]
      rw [hDA_eq, Matrix.trace_sub, Complex.sub_re, htr_eq, Complex.sub_re]
      linarith
    have hstep2 : (pinvSqrt opt.R * A).trace.re ≤ Real.sqrt (t * L_A.trace.re) := by
      have hfact : (pinvSqrt opt.R * A).trace =
          (sqrtMat A * (pinvSqrt opt.R * sqrtMat A)).trace := by
        have h1 : (pinvSqrt opt.R * (sqrtMat A * sqrtMat A)).trace =
            (sqrtMat A * (pinvSqrt opt.R * sqrtMat A)).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (pinvSqrt opt.R * sqrtMat A)]
        rwa [sqrtMat_mul_self hA] at h1
      have hcs : (pinvSqrt opt.R * A).trace.re ≤
          hsNorm (sqrtMat A) * hsNorm (pinvSqrt opt.R * sqrtMat A) := by
        rw [hfact]
        calc (sqrtMat A * (pinvSqrt opt.R * sqrtMat A)).trace.re
            ≤ ‖(sqrtMat A * (pinvSqrt opt.R * sqrtMat A)).trace‖ := Complex.re_le_norm _
          _ ≤ hsNorm (sqrtMat A) * hsNorm (pinvSqrt opt.R * sqrtMat A) :=
                norm_trace_mul_le_hsNorm _ _
      have hhs1 : hsNorm (sqrtMat A) = Real.sqrt t := by
        have hsq : hsNorm (sqrtMat A) ^ 2 = t := by
          rw [hsNorm_sq_eq_trace_re, (sqrtMat_posSemidef hA).isHermitian.eq, sqrtMat_mul_self hA,
            hAtr, Complex.ofReal_re]
        rw [← Real.sqrt_sq (hsNorm_nonneg _), hsq]
      have hhs2 : hsNorm (pinvSqrt opt.R * sqrtMat A) = Real.sqrt L_A.trace.re := by
        have hsq : hsNorm (pinvSqrt opt.R * sqrtMat A) ^ 2 = L_A.trace.re := by
          rw [hsNorm_sq_eq_trace_re, Matrix.conjTranspose_mul, (sqrtMat_posSemidef hA).isHermitian.eq,
            (pinvSqrt_posSemidef opt.hR).isHermitian.eq]
          congr 1
          calc (sqrtMat A * pinvSqrt opt.R * (pinvSqrt opt.R * sqrtMat A)).trace
              = (pinvSqrt opt.R * (sqrtMat A * sqrtMat A) * pinvSqrt opt.R).trace := by
                  rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
            _ = L_A.trace := by rw [sqrtMat_mul_self hA, hLA_eq]
        rw [← Real.sqrt_sq (hsNorm_nonneg _), hsq]
      rw [hhs1, hhs2, ← Real.sqrt_mul ht_nn] at hcs
      exact hcs
    exact hstep1.trans hstep2
  have h1 : ld.D_E.trace.re ≤ Real.sqrt (ld.e * ld.L_E.trace.re) :=
    hsingle ld.hE_psd ld.hE_le_R ld.hE_tr ld.he_nn ld.hS_E_psd ld.hS_E_le_sqrtR
      ld.hS_E_sq rfl ld.hD_E_psd rfl ld.hL_E_psd
  have h2 : ld.D_F.trace.re ≤ Real.sqrt (ld.f * ld.L_F.trace.re) :=
    hsingle ld.hF_psd ld.hF_le_R ld.hF_tr ld.hf_nn ld.hS_F_psd ld.hS_F_le_sqrtR
      ld.hS_F_sq rfl ld.hD_F_psd rfl ld.hL_F_psd
  have h3 : traceNorm (matOfVec ld.z) ^ 2 ≤ (d : ℝ) * ld.s * ld.h := by
    have htn_le : traceNorm (matOfVec ld.z) ≤
        Real.sqrt (ld.e * ld.L_E.trace.re) + Real.sqrt (ld.f * ld.L_F.trace.re) := by
      calc traceNorm (matOfVec ld.z) = traceNorm (ld.D_E - ld.D_F) := ld.htraceNorm_z
        _ ≤ traceNorm ld.D_E + traceNorm ld.D_F := traceNorm_sub_le _ _
        _ = ld.D_E.trace.re + ld.D_F.trace.re := by
              rw [traceNorm_of_posSemidef ld.hD_E_psd, traceNorm_of_posSemidef ld.hD_F_psd]
        _ ≤ Real.sqrt (ld.e * ld.L_E.trace.re) + Real.sqrt (ld.f * ld.L_F.trace.re) :=
              add_le_add h1 h2
    have hLE_nn : 0 ≤ ld.L_E.trace.re := by
      have hpsd : (ld.L_E - 0).PosSemidef := by simpa [sub_zero] using ld.hL_E_psd
      simpa using trace_re_le_of_le (Matrix.le_iff.mpr hpsd)
    have hLF_nn : 0 ≤ ld.L_F.trace.re := by
      have hpsd : (ld.L_F - 0).PosSemidef := by simpa [sub_zero] using ld.hL_F_psd
      simpa using trace_re_le_of_le (Matrix.le_iff.mpr hpsd)
    have hcs_sq : (Real.sqrt (ld.e * ld.L_E.trace.re) + Real.sqrt (ld.f * ld.L_F.trace.re)) ^ 2 ≤
        (ld.e + ld.f) * (ld.L_E.trace.re + ld.L_F.trace.re) := by
      have hsq1 : Real.sqrt (ld.e * ld.L_E.trace.re) ^ 2 = ld.e * ld.L_E.trace.re :=
        Real.sq_sqrt (mul_nonneg ld.he_nn hLE_nn)
      have hsq2 : Real.sqrt (ld.f * ld.L_F.trace.re) ^ 2 = ld.f * ld.L_F.trace.re :=
        Real.sq_sqrt (mul_nonneg ld.hf_nn hLF_nn)
      have ham : 2 * Real.sqrt (ld.e * ld.L_E.trace.re) * Real.sqrt (ld.f * ld.L_F.trace.re) ≤
          ld.e * ld.L_F.trace.re + ld.f * ld.L_E.trace.re := by
        have hprod : Real.sqrt (ld.e * ld.L_E.trace.re) * Real.sqrt (ld.f * ld.L_F.trace.re) =
            Real.sqrt (ld.e * ld.L_F.trace.re) * Real.sqrt (ld.f * ld.L_E.trace.re) := by
          rw [← Real.sqrt_mul (mul_nonneg ld.he_nn hLE_nn),
            ← Real.sqrt_mul (mul_nonneg ld.he_nn hLF_nn)]
          congr 1; ring
        rw [mul_assoc, hprod]
        nlinarith [sq_nonneg (Real.sqrt (ld.e * ld.L_F.trace.re) - Real.sqrt (ld.f * ld.L_E.trace.re)),
          Real.sq_sqrt (mul_nonneg ld.he_nn hLF_nn), Real.sq_sqrt (mul_nonneg ld.hf_nn hLE_nn)]
      nlinarith [hsq1, hsq2, ham]
    have hdh : (ld.L_E.trace.re + ld.L_F.trace.re) = (d : ℝ) * ld.h := by
      by_cases hd0 : d = 0
      · subst hd0; simp [Matrix.trace]
      · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
        simp only [h, Matrix.trace_add, Complex.add_re]
        field_simp [hd_pos.ne']
    have hpow := pow_le_pow_left₀ (traceNorm_nonneg _) htn_le 2
    have hrhs : (ld.e + ld.f) * (ld.L_E.trace.re + ld.L_F.trace.re) = (d : ℝ) * ld.s * ld.h := by
      rw [hdh]; simp only [s]; ring
    linarith
  exact ⟨h1, h2, h3⟩

/-- **Lemma 5.1 (`lem:discrepancy`), part 2 (Eq. 5.3)**:
`ℓ ≤ min(s, (1 + s) h / (4 β(d)^2))` and `traceNorm (matOfVec z) ^ 2 ≤ d s h`. -/
theorem discrepancy_estimates (hd : 2 ≤ d) (hc : (3 / 2 : ℝ) < 4 * beta d ^ 2) :
    ld.ell ≤ min ld.s ((1 + ld.s) * ld.h / (4 * beta d ^ 2)) ∧
    traceNorm (matOfVec ld.z) ^ 2 ≤ (d : ℝ) * ld.s * ld.h := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_lt := ld.hs_lt_half hd hc
  have hcubic := ld.trace_R_L_sq_le_cubic hd hc
  have hpoly : ∀ {L : Matrix (Fin d) (Fin d) ℂ},
      L.PosSemidef → L ≤ (1 : Matrix (Fin d) (Fin d) ℂ) →
      (((2 - ld.s : ℝ) : ℂ) • (L * L) - ((1 - 2 * ld.s : ℝ) : ℂ) • (L * L * L)).trace.re ≤
        (1 + ld.s) * L.trace.re := by
    intro L hL hL1
    have hLeig : ∀ i, 0 ≤ hL.isHermitian.eigenvalues i ∧ hL.isHermitian.eigenvalues i ≤ 1 := fun i => by
      refine ⟨hL.eigenvalues_nonneg i, ?_⟩
      have h := (opNorm_le_iff_of_posSemidef hL zero_le_one).mpr (by simpa using hL1)
      rw [opNorm_of_isHermitian hL.isHermitian, pi_norm_le_iff_of_nonneg zero_le_one] at h
      have hi := h i
      rw [Real.norm_eq_abs, abs_of_nonneg (hL.eigenvalues_nonneg i)] at hi
      exact hi
    have hcfc_eq : ((2 - ld.s : ℝ) : ℂ) • (L * L) - ((1 - 2 * ld.s : ℝ) : ℂ) • (L * L * L) =
        cfc (fun x : ℝ => (2 - ld.s) * (x * x) - (1 - 2 * ld.s) * (x * x * x)) L := by
      have h2 : L * L = cfc (fun x : ℝ => x * x) L := by
        conv_lhs => rw [← cfc_id_eq hL.isHermitian]
        rw [cfc_mul_cfc hL.isHermitian]
      have h3 : L * L * L = cfc (fun x : ℝ => x * x * x) L := by
        conv_lhs => rw [h2]; arg 2; rw [← cfc_id_eq hL.isHermitian]
        rw [cfc_mul_cfc hL.isHermitian]
      rw [h3, h2, cfc_smul_eq hL.isHermitian, cfc_smul_eq hL.isHermitian,
        cfc_sub_cfc hL.isHermitian]
    have hle_mat : ((2 - ld.s : ℝ) : ℂ) • (L * L) - ((1 - 2 * ld.s : ℝ) : ℂ) • (L * L * L) ≤
        ((1 + ld.s : ℝ) : ℂ) • L := by
      rw [hcfc_eq]
      conv_rhs => arg 2; rw [← cfc_id_eq hL.isHermitian]
      rw [cfc_smul_eq hL.isHermitian]
      refine cfc_le_cfc_of_eigenvalues hL.isHermitian fun i => ?_
      have ⟨h0, h1⟩ := hLeig i
      have hfact : (1 + ld.s) * hL.isHermitian.eigenvalues i -
          ((2 - ld.s) * (hL.isHermitian.eigenvalues i * hL.isHermitian.eigenvalues i) -
            (1 - 2 * ld.s) * (hL.isHermitian.eigenvalues i * hL.isHermitian.eigenvalues i *
              hL.isHermitian.eigenvalues i)) =
          hL.isHermitian.eigenvalues i * (1 - hL.isHermitian.eigenvalues i) *
            (1 + ld.s - (1 - 2 * ld.s) * hL.isHermitian.eigenvalues i) := by ring
      have hpos : 0 ≤ hL.isHermitian.eigenvalues i * (1 - hL.isHermitian.eigenvalues i) *
          (1 + ld.s - (1 - 2 * ld.s) * hL.isHermitian.eigenvalues i) := by
        apply mul_nonneg (mul_nonneg h0 (by linarith))
        nlinarith [ld.hs_nn]
      linarith
    have htr := trace_re_le_of_le hle_mat
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at htr
    exact htr
  have hE_bound := hcubic.1.trans (hpoly ld.hL_E_psd ld.hL_E_le_one)
  have hF_bound := hcubic.2.trans (hpoly ld.hL_F_psd ld.hL_F_le_one)
  have hell_le_frac : ld.ell ≤ (1 + ld.s) * ld.h / (4 * beta d ^ 2) := by
    rw [le_div_iff₀ (by linarith : 0 < 4 * beta d ^ 2)]
    have hsum_ell := ld.ell_le_trace_R_sq.2.2.2
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at hsum_ell
    have hdh : ld.L_E.trace.re + ld.L_F.trace.re = (d : ℝ) * ld.h := by
      simp only [h, Matrix.trace_add, Complex.add_re]
      field_simp [hd_pos.ne']
    have h4cd_nn : 0 ≤ 4 * beta d ^ 2 * (d : ℝ) := by positivity
    have h1 : 4 * beta d ^ 2 * (d : ℝ) * ld.ell ≤ (1 + ld.s) * ((d : ℝ) * ld.h) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_ell h4cd_nn
      rw [mul_add] at hmul
      have hrhs : (1 + ld.s) * ((d : ℝ) * ld.h) =
          (1 + ld.s) * ld.L_E.trace.re + (1 + ld.s) * ld.L_F.trace.re := by
        rw [← mul_add, hdh]
      linarith
    nlinarith
  exact ⟨le_min ld.ell_le_s.2.2 hell_le_frac, ld.trace_D_le_sqrt_mul_trace_L.2.2⟩

/-- **Pre-substitution quadratic discrepancy inequality (Proposition 5.2 before substituting
`traceNorm (matOfVec z) ^ 2 ≤ d s h`)**:
`(β(d) - k_d)(4 - 2 s - ℓ) ≤ β(d) ℓ + d⁻¹ (∑ σ_j(z))^2`.
Reused directly in Section 6 for the `ζ`-strengthened inequality (6.3)! -/
theorem quadratic_discrepancy_raw (hd : 2 ≤ d) :
    (beta d - kVal d) * (4 - 2 * ld.s - ld.ell) ≤
      beta d * ld.ell + (d : ℝ)⁻¹ * traceNorm (matOfVec ld.z) ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  let W := sgnMat (partialTranspose opt.X)
  let H := partialTranspose W
  have hW_op : opNorm W ≤ 1 := sgnMat_opNorm_le_one opt.hX_pt_herm
  obtain ⟨K, Λ, hK, _, _, hH_eq, hKP, hKQ⟩ := hahn_banach_optimality hd opt
  let Vp : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := ld.V_pos ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  let Vm : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := ld.V_neg ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  have hVp_u : Vp ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      unitary_conjTranspose_mul_self ld.hV_pos, Matrix.one_mul, Matrix.one_kronecker_one]
  have hVm_u : Vm ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      unitary_conjTranspose_mul_self ld.hV_neg, Matrix.one_mul, Matrix.one_kronecker_one]
  let G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Vpᴴ * H * Vp - Vmᴴ * H * Vm
  have hG_eq_K : G = Vpᴴ * K * Vp - Vmᴴ * K * Vm := by
    have hΛp : Vpᴴ * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ) * Vp =
        (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ := by
      simp only [Vp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        unitary_conjTranspose_mul_self ld.hV_pos]
    have hΛm : Vmᴴ * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ) * Vm =
        (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Λ := by
      simp only [Vm, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        unitary_conjTranspose_mul_self ld.hV_neg]
    simp only [G]
    change Vpᴴ * partialTranspose W * Vp - Vmᴴ * partialTranspose W * Vm = _
    rw [hH_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, hΛp, hΛm]
    abel
  -- Show K *ᵥ a = (c d) • a and K *ᵥ b = -(c d) • b
  have hKa : K *ᵥ ld.a = ((beta d * (d : ℝ) : ℝ) : ℂ) • ld.a := by
    by_cases hp0 : ld.p = 0
    · have ha0 : ld.a = 0 := by
        apply vecNorm_eq_zero.mp
        have h := ld.ha_norm; rw [hp0] at h; exact sq_eq_zero_iff.mp h
      rw [ha0, Matrix.mulVec_zero, smul_zero]
    · have hpc : (ld.p : ℂ) ≠ 0 := by exact_mod_cast hp0
      have h1 : (K * opt.P) *ᵥ ld.a = (((beta d * (d : ℝ) : ℝ) : ℂ) • opt.P) *ᵥ ld.a := by
        rw [hKP]
      rw [← Matrix.mulVec_mulVec, ld.hPa, Matrix.mulVec_smul, Matrix.smul_mulVec, ld.hPa,
        smul_smul, mul_comm ((beta d * (d : ℝ) : ℝ) : ℂ), ← smul_smul] at h1
      exact smul_right_injective _ hpc h1
  have hKb : K *ᵥ ld.b = -(((beta d * (d : ℝ) : ℝ) : ℂ) • ld.b) := by
    by_cases hq0 : ld.q = 0
    · have hb0 : ld.b = 0 := by
        apply vecNorm_eq_zero.mp
        have h := ld.hb_norm; rw [hq0] at h; exact sq_eq_zero_iff.mp h
      rw [hb0, Matrix.mulVec_zero, smul_zero, neg_zero]
    · have hqc : (ld.q : ℂ) ≠ 0 := by exact_mod_cast hq0
      have h1 : (K * opt.Q) *ᵥ ld.b = (-(((beta d * (d : ℝ) : ℝ) : ℂ) • opt.Q)) *ᵥ ld.b := by
        rw [hKQ]
      rw [← Matrix.mulVec_mulVec, ld.hQb, Matrix.mulVec_smul, Matrix.neg_mulVec,
        Matrix.smul_mulVec, ld.hQb, ← neg_smul, smul_comm (-((beta d * (d : ℝ) : ℝ) : ℂ))] at h1
      have h2 := smul_right_injective _ hqc h1
      simpa [neg_smul] using h2
  have hKpu : (Vpᴴ * K * Vp) *ᵥ ld.u = ((beta d * (d : ℝ) : ℝ) : ℂ) • ld.u := by
    have ha_u : Vp *ᵥ ld.u = ld.a := ld.ha_eq.symm
    calc (Vpᴴ * K * Vp) *ᵥ ld.u = Vpᴴ *ᵥ (K *ᵥ (Vp *ᵥ ld.u)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = Vpᴴ *ᵥ (((beta d * (d : ℝ) : ℝ) : ℂ) • ld.a) := by rw [ha_u, hKa]
      _ = ((beta d * (d : ℝ) : ℝ) : ℂ) • (Vpᴴ *ᵥ (Vp *ᵥ ld.u)) := by rw [Matrix.mulVec_smul, ha_u]
      _ = ((beta d * (d : ℝ) : ℝ) : ℂ) • ld.u := by
          rw [Matrix.mulVec_mulVec, unitary_conjTranspose_mul_self hVp_u, Matrix.one_mulVec]
  have hKmv : (Vmᴴ * K * Vm) *ᵥ ld.v = -(((beta d * (d : ℝ) : ℝ) : ℂ) • ld.v) := by
    have hb_v : Vm *ᵥ ld.v = ld.b := ld.hb_eq.symm
    calc (Vmᴴ * K * Vm) *ᵥ ld.v = Vmᴴ *ᵥ (K *ᵥ (Vm *ᵥ ld.v)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = Vmᴴ *ᵥ (-(((beta d * (d : ℝ) : ℝ) : ℂ) • ld.b)) := by rw [hb_v, hKb]
      _ = -(((beta d * (d : ℝ) : ℝ) : ℂ) • (Vmᴴ *ᵥ (Vm *ᵥ ld.v))) := by
          rw [Matrix.mulVec_neg, Matrix.mulVec_smul, hb_v]
      _ = -(((beta d * (d : ℝ) : ℝ) : ℂ) • ld.v) := by
          rw [Matrix.mulVec_mulVec, unitary_conjTranspose_mul_self hVm_u, Matrix.one_mulVec]
  -- Exact identity: Re⟨y, G y⟩ - Re⟨z, G z⟩ = 2 c d (‖y‖^2 - ‖z‖^2)
  have hG_herm : G.IsHermitian := by
    rw [hG_eq_K]
    have h1 : (Vpᴴ * K * Vp).IsHermitian := by
      change (Vpᴴ * K * Vp)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hK.eq, Matrix.mul_assoc]
    have h2 : (Vmᴴ * K * Vm).IsHermitian := by
      change (Vmᴴ * K * Vm)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hK.eq, Matrix.mul_assoc]
    exact h1.sub h2
  have huGv : star ld.u ⬝ᵥ (G *ᵥ ld.v) = ((2 * beta d * (d : ℝ) : ℝ) : ℂ) * (star ld.u ⬝ᵥ ld.v) := by
    rw [hG_eq_K, Matrix.sub_mulVec, dotProduct_sub, hKmv, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, sub_neg_eq_add]
    have h1 : star ld.u ⬝ᵥ ((Vpᴴ * K * Vp) *ᵥ ld.v) =
        ((beta d * (d : ℝ) : ℝ) : ℂ) * (star ld.u ⬝ᵥ ld.v) := by
      have hsym : (Vpᴴ * K * Vp)ᴴ = Vpᴴ * K * Vp := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hK.eq, Matrix.mul_assoc]
      calc star ld.u ⬝ᵥ ((Vpᴴ * K * Vp) *ᵥ ld.v)
          = star ((Vpᴴ * K * Vp)ᴴ *ᵥ ld.u) ⬝ᵥ ld.v := by
              rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = star (((beta d * (d : ℝ) : ℝ) : ℂ) • ld.u) ⬝ᵥ ld.v := by rw [hsym, hKpu]
        _ = ((beta d * (d : ℝ) : ℝ) : ℂ) * (star ld.u ⬝ᵥ ld.v) := by
              rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    rw [h1]; push_cast; ring
  have hvGu : star ld.v ⬝ᵥ (G *ᵥ ld.u) = star (star ld.u ⬝ᵥ (G *ᵥ ld.v)) := by
    have h := congrArg (fun M => star ld.v ⬝ᵥ (M *ᵥ ld.u)) hG_herm.eq
    simp only [dotProduct, mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.mul_sum] at h ⊢
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij := congrFun (congrFun hG_herm.eq j) i
    simp only [Matrix.conjTranspose_apply] at hij
    rw [hij]; ring
  have hquad_id : (star ld.y ⬝ᵥ (G *ᵥ ld.y)).re - (star ld.z ⬝ᵥ (G *ᵥ ld.z)).re =
      2 * beta d * (d : ℝ) * (vecNorm ld.y ^ 2 - vecNorm ld.z ^ 2) := by
    have hpol : star ld.y ⬝ᵥ (G *ᵥ ld.y) - star ld.z ⬝ᵥ (G *ᵥ ld.z) =
        2 * (star ld.u ⬝ᵥ (G *ᵥ ld.v) + star ld.v ⬝ᵥ (G *ᵥ ld.u)) := by
      simp only [y, z, star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
        add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
      ring
    have hre1 : (star ld.y ⬝ᵥ (G *ᵥ ld.y)).re - (star ld.z ⬝ᵥ (G *ᵥ ld.z)).re =
        4 * (star ld.u ⬝ᵥ (G *ᵥ ld.v)).re := by
      have h := congrArg Complex.re hpol
      rw [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.add_re, hvGu, Complex.star_def, Complex.conj_re] at h
      linarith
    have hnorm_diff : vecNorm ld.y ^ 2 - vecNorm ld.z ^ 2 = 4 * (star ld.u ⬝ᵥ ld.v).re := by
      rw [← star_dotProduct_self_re, ← star_dotProduct_self_re]
      have h1 : star ld.y ⬝ᵥ ld.y - star ld.z ⬝ᵥ ld.z =
          2 * (star ld.u ⬝ᵥ ld.v + star ld.v ⬝ᵥ ld.u) := by
        simp only [y, z, star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
          dotProduct_sub]
        ring
      have hvu : star ld.v ⬝ᵥ ld.u = star (star ld.u ⬝ᵥ ld.v) := by
        simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have h := congrArg Complex.re h1
      rw [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.add_re, hvu, Complex.star_def, Complex.conj_re] at h
      linarith
    rw [hre1, huGv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hnorm_diff]
    ring
  -- Helper expressing ⟨w, G w⟩ as Tr(W (|Vp w⟩⟨Vp w| - |Vm w⟩⟨Vm w|)^Γ)
  have hG_tr : ∀ w : Fin d × Fin d → ℂ,
      star w ⬝ᵥ (G *ᵥ w) =
        (W * partialTranspose (pureState (Vp *ᵥ w) - pureState (Vm *ᵥ w))).trace := by
    intro w
    have hquad_tr : ∀ (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (x : Fin d × Fin d → ℂ),
        star x ⬝ᵥ (M *ᵥ x) = (M * pureState x).trace := by
      intro M x
      simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState,
        ketBra, vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← trace_partialTranspose_mul W]
    change star w ⬝ᵥ (G *ᵥ w) = (H * (pureState (Vp *ᵥ w) - pureState (Vm *ᵥ w))).trace
    rw [Matrix.mul_sub, Matrix.trace_sub, ← hquad_tr H (Vp *ᵥ w), ← hquad_tr H (Vm *ᵥ w)]
    simp only [G, Matrix.sub_mulVec, dotProduct_sub]
    have hconj_quad : ∀ (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
        star w ⬝ᵥ ((Uᴴ * H * U) *ᵥ w) = star (U *ᵥ w) ⬝ᵥ (H *ᵥ (U *ᵥ w)) := by
      intro U
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
        ← Matrix.dotProduct_mulVec]
    rw [hconj_quad Vp, hconj_quad Vm]
  -- Upper bound on Re⟨y, G y⟩ ≤ 2 d k_d ‖y‖^2 via Proposition 3.1
  have hy_bound : (star ld.y ⬝ᵥ (G *ᵥ ld.y)).re ≤ 2 * (d : ℝ) * kVal d * vecNorm ld.y ^ 2 := by
    rw [hG_tr ld.y]
    let U' : Matrix (Fin d) (Fin d) ℂ := ld.V_neg * ld.V_posᴴ
    have hU' : U' ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      simp only [U', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc ld.V_pos * ld.V_negᴴ * (ld.V_neg * ld.V_posᴴ)
          = ld.V_pos * (ld.V_negᴴ * ld.V_neg) * ld.V_posᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [unitary_conjTranspose_mul_self ld.hV_neg, Matrix.mul_one,
                unitary_mul_conjTranspose_self ld.hV_pos]
    have hrel : Vm *ᵥ ld.y = (U' ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ (Vp *ᵥ ld.y) := by
      simp only [Vm, Vp, U', Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 2
      calc ld.V_neg = ld.V_neg * (ld.V_posᴴ * ld.V_pos) := by
              rw [unitary_conjTranspose_mul_self ld.hV_pos, Matrix.mul_one]
        _ = ld.V_neg * ld.V_posᴴ * ld.V_pos := by simp only [Matrix.mul_assoc]
    have hdk : 2 * tVal d = 2 * (d : ℝ) * kVal d := by
      rw [kVal]; field_simp [hd_pos.ne']
    calc (W * partialTranspose (pureState (Vp *ᵥ ld.y) - pureState (Vm *ᵥ ld.y))).trace.re
        ≤ ‖(W * partialTranspose (pureState (Vp *ᵥ ld.y) - pureState (Vm *ᵥ ld.y))).trace‖ :=
            Complex.re_le_norm _
      _ ≤ opNorm W * traceNorm (partialTranspose (pureState (Vp *ᵥ ld.y) - pureState (Vm *ᵥ ld.y))) :=
            norm_trace_mul_le _ _
      _ ≤ 1 * traceNorm (partialTranspose (pureState (Vp *ᵥ ld.y) - pureState (Vm *ᵥ ld.y))) :=
            mul_le_mul_of_nonneg_right hW_op (traceNorm_nonneg _)
      _ = traceNorm (partialTranspose (pureState (Vp *ᵥ ld.y) -
            pureState ((U' ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ (Vp *ᵥ ld.y)))) := by
            rw [one_mul, hrel]
      _ ≤ 2 * tVal d * vecNorm (Vp *ᵥ ld.y) ^ 2 :=
            traceNorm_partialTranspose_pureState_sub_unitary hd1 hU' (Vp *ᵥ ld.y)
      _ = 2 * (d : ℝ) * kVal d * vecNorm ld.y ^ 2 := by
            rw [vecNorm_unitary_mulVec hVp_u, hdk]
  -- Upper bound on -Re⟨z, G z⟩ ≤ 2 (∑ σ_j(z))^2 via Eq. (3.2)
  have hz_bound : -(star ld.z ⬝ᵥ (G *ᵥ ld.z)).re ≤ 2 * traceNorm (matOfVec ld.z) ^ 2 := by
    rw [hG_tr ld.z]
    have hneg : -(W * partialTranspose (pureState (Vp *ᵥ ld.z) - pureState (Vm *ᵥ ld.z))).trace.re =
        (W * partialTranspose (pureState (Vm *ᵥ ld.z) - pureState (Vp *ᵥ ld.z))).trace.re := by
      rw [← Complex.neg_re, ← Matrix.trace_neg, ← Matrix.mul_neg, ← partialTranspose_neg, neg_sub]
    rw [hneg]
    have hpt_Vp : traceNorm (partialTranspose (pureState (Vp *ᵥ ld.z))) =
        traceNorm (matOfVec ld.z) ^ 2 := by
      rw [← pureState_mulVec_conj]
      simp only [Vp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [traceNorm_partialTranspose_local_unitary_left ld.hV_pos,
        traceNorm_partialTranspose_pureState]
    have hpt_Vm : traceNorm (partialTranspose (pureState (Vm *ᵥ ld.z))) =
        traceNorm (matOfVec ld.z) ^ 2 := by
      rw [← pureState_mulVec_conj]
      simp only [Vm, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [traceNorm_partialTranspose_local_unitary_left ld.hV_neg,
        traceNorm_partialTranspose_pureState]
    calc (W * partialTranspose (pureState (Vm *ᵥ ld.z) - pureState (Vp *ᵥ ld.z))).trace.re
        ≤ ‖(W * partialTranspose (pureState (Vm *ᵥ ld.z) - pureState (Vp *ᵥ ld.z))).trace‖ :=
            Complex.re_le_norm _
      _ ≤ opNorm W * traceNorm (partialTranspose (pureState (Vm *ᵥ ld.z) - pureState (Vp *ᵥ ld.z))) :=
            norm_trace_mul_le _ _
      _ ≤ 1 * traceNorm (partialTranspose (pureState (Vm *ᵥ ld.z) - pureState (Vp *ᵥ ld.z))) :=
            mul_le_mul_of_nonneg_right hW_op (traceNorm_nonneg _)
      _ = traceNorm (partialTranspose (pureState (Vm *ᵥ ld.z)) -
            partialTranspose (pureState (Vp *ᵥ ld.z))) := by
            rw [one_mul, partialTranspose_sub]
      _ ≤ traceNorm (partialTranspose (pureState (Vm *ᵥ ld.z))) +
            traceNorm (partialTranspose (pureState (Vp *ᵥ ld.z))) := traceNorm_sub_le _ _
      _ = 2 * traceNorm (matOfVec ld.z) ^ 2 := by rw [hpt_Vm, hpt_Vp]; ring
  -- Combine and divide by 2 d
  have hcomb : 2 * beta d * (d : ℝ) * (vecNorm ld.y ^ 2 - ld.ell) ≤
      2 * (d : ℝ) * kVal d * vecNorm ld.y ^ 2 + 2 * traceNorm (matOfVec ld.z) ^ 2 := by
    have h1 : vecNorm ld.z ^ 2 = ld.ell := rfl
    rw [h1] at hquad_id
    linarith
  rw [ld.hy_norm_sq] at hcomb
  have hdiv : 2 * (d : ℝ) * ((beta d - kVal d) * (4 - 2 * ld.s - ld.ell)) ≤
      2 * (d : ℝ) * (beta d * ld.ell + (d : ℝ)⁻¹ * traceNorm (matOfVec ld.z) ^ 2) := by
    have hrhs : 2 * (d : ℝ) * (beta d * ld.ell + (d : ℝ)⁻¹ * traceNorm (matOfVec ld.z) ^ 2) =
        2 * (d : ℝ) * beta d * ld.ell + 2 * traceNorm (matOfVec ld.z) ^ 2 := by
      field_simp [hd_pos.ne']
    rw [hrhs]
    linarith
  nlinarith [mul_pos zero_lt_two hd_pos]

/-- **Proposition 5.2 (`prop:quad`, Eq. 5.4)**: Quadratic discrepancy inequality
`(β(d) - k_d)(4 - 2 s - ℓ) ≤ β(d) ℓ + s h`. -/
theorem quadratic_discrepancy_inequality (hd : 2 ≤ d) (hc : (3 / 2 : ℝ) < 4 * beta d ^ 2) :
    (beta d - kVal d) * (4 - 2 * ld.s - ld.ell) ≤ beta d * ld.ell + ld.s * ld.h := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hraw := ld.quadratic_discrepancy_raw hd
  have hdisc := (ld.discrepancy_estimates hd hc).2
  have hdiv : (d : ℝ)⁻¹ * traceNorm (matOfVec ld.z) ^ 2 ≤ ld.s * ld.h := by
    calc (d : ℝ)⁻¹ * traceNorm (matOfVec ld.z) ^ 2
        ≤ (d : ℝ)⁻¹ * ((d : ℝ) * ld.s * ld.h) :=
            mul_le_mul_of_nonneg_left hdisc (inv_nonneg.mpr hd_pos.le)
      _ = ld.s * ld.h := by field_simp [hd_pos.ne']
  linarith

end LeadingData

/-- Existence of `LeadingData opt` for any optimizer `opt : BetaOptimizer d` (`d ≥ 2`). -/
theorem exists_leadingData {d : ℕ} (hd : 2 ≤ d) (opt : BetaOptimizer d) :
    Nonempty (LeadingData opt) := by
  let _ : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨p, a, hp_nn, hp_le1, ha_norm, hPa, hPres_psd, hPres_orth, hPres_tr, _, hP_sq_le, hP_sq_le_p⟩ :=
    exists_density_leading_decomp opt.hP opt.hP_tr
  obtain ⟨q, b, hq_nn, hq_le1, hb_norm, hQb, hQres_psd, hQres_orth, hQres_tr, _, hQ_sq_le, hQ_sq_le_q⟩ :=
    exists_density_leading_decomp opt.hQ opt.hQ_tr
  let E := partialTrace₁ (opt.P - pureState a)
  let F := partialTrace₁ (opt.Q - pureState b)
  have hRE_eq : opt.R - E = partialTrace₁ (pureState a) := by
    simp only [E, partialTrace₁_sub, opt.hPR]; abel
  have hRF_eq : opt.R - F = partialTrace₁ (pureState b) := by
    simp only [F, partialTrace₁_sub, opt.hQR]; abel
  have hRE_psd : (opt.R - E).PosSemidef := by
    rw [hRE_eq]; exact partialTrace₁_posSemidef (pureState_posSemidef a)
  have hRF_psd : (opt.R - F).PosSemidef := by
    rw [hRF_eq]; exact partialTrace₁_posSemidef (pureState_posSemidef b)
  have hGram_a : (matOfVec (vecOfMat (sqrtMat (opt.R - E))ᵀ))ᴴ *
      matOfVec (vecOfMat (sqrtMat (opt.R - E))ᵀ) = (matOfVec a)ᴴ * matOfVec a := by
    have h1 := partialTrace₁_pureState_vecOfMat_transpose (sqrtMat_posSemidef hRE_psd).isHermitian
    rw [sqrtMat_mul_self hRE_psd] at h1
    conv_rhs at h1 => rw [hRE_eq]
    have h2 := partialTrace₁_pureState_vecOfMat (matOfVec a)
    change partialTrace₁ (pureState a) = ((matOfVec a)ᴴ * matOfVec a)ᵀ at h2
    have h3 := partialTrace₁_pureState_vecOfMat (matOfVec (vecOfMat (sqrtMat (opt.R - E))ᵀ))
    change partialTrace₁ (pureState (vecOfMat (sqrtMat (opt.R - E))ᵀ)) = _ at h3
    rw [h3, h2] at h1
    have h4 := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_transpose] using h4
  have hGram_b : (matOfVec (vecOfMat (sqrtMat (opt.R - F))ᵀ))ᴴ *
      matOfVec (vecOfMat (sqrtMat (opt.R - F))ᵀ) = (matOfVec b)ᴴ * matOfVec b := by
    have h1 := partialTrace₁_pureState_vecOfMat_transpose (sqrtMat_posSemidef hRF_psd).isHermitian
    rw [sqrtMat_mul_self hRF_psd] at h1
    conv_rhs at h1 => rw [hRF_eq]
    have h2 := partialTrace₁_pureState_vecOfMat (matOfVec b)
    change partialTrace₁ (pureState b) = ((matOfVec b)ᴴ * matOfVec b)ᵀ at h2
    have h3 := partialTrace₁_pureState_vecOfMat (matOfVec (vecOfMat (sqrtMat (opt.R - F))ᵀ))
    change partialTrace₁ (pureState (vecOfMat (sqrtMat (opt.R - F))ᵀ)) = _ at h3
    rw [h3, h2] at h1
    have h4 := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_transpose] using h4
  obtain ⟨V_pos, hV_pos, hVp_eq⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq hGram_a
  obtain ⟨V_neg, hV_neg, hVm_eq⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq hGram_b
  have ha_eq : a = (V_pos ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
      vecOfMat (sqrtMat (opt.R - E))ᵀ := by
    have h := kronecker_mulVec_vecOfMat V_pos (1 : Matrix (Fin d) (Fin d) ℂ)
      (matOfVec (vecOfMat (sqrtMat (opt.R - E))ᵀ))
    rw [Matrix.transpose_one, Matrix.mul_one, hVp_eq] at h
    exact h.symm
  have hb_eq : b = (V_neg ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
      vecOfMat (sqrtMat (opt.R - F))ᵀ := by
    have h := kronecker_mulVec_vecOfMat V_neg (1 : Matrix (Fin d) (Fin d) ℂ)
      (matOfVec (vecOfMat (sqrtMat (opt.R - F))ᵀ))
    rw [Matrix.transpose_one, Matrix.mul_one, hVm_eq] at h
    exact h.symm
  exact ⟨⟨p, q, a, b, V_pos, V_neg, hp_nn, hp_le1, hq_nn, hq_le1, ha_norm, hb_norm, hPa, hQb,
    hPres_psd, hQres_psd, hPres_orth, hQres_orth, hPres_tr, hQres_tr, hP_sq_le, hQ_sq_le,
    hP_sq_le_p, hQ_sq_le_q, hV_pos, hV_neg, ha_eq, hb_eq⟩⟩

end LeadingSplit

end TranspositionAlpha
