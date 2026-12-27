module

public import ChristandlPPT2.TheoremsDEFG
public import ChristandlPPT2.TheoremH_WitnessData

/-!
# Theorem H: Universal Nonlinear `sp(2)` Separability Bound, Exact Gaussian-Integer Witness, and Example `ex:bt22`

This module proves:
- `theoremH_part1_separable_bound` and `theoremH_part1_sharp` (Theorem H(1)):
  For every `d ≥ 1`, every separable bipartite operator `C ∈ Sep(ℂ^d ⊗ ℂ^4)`, and every
  `T ∈ GL_4(ℂ)`, `S_E(T) ≼ 2 F₀(T)`, with sharp constant `2` achieved identically on classical
  dephasing for every `T ∈ GL_4(ℂ)`.
- `theoremH_part2_witness` (Theorem H(2)):
  Pure-kernel certification of the exact `16 × 16` Gaussian-integer witness `C_int = R + i I`
  from Appendix A: `C_int ≻ 0`, `C_int^{T_B} ≻ 0`, `Tr(C_int) = 80034`, `¬ (S_E ≼ 2 F₀)`,
  `¬ IsSeparable C_int`, `Tr(W_BH C_int) = 45497 > 0`, `Tr(W_BH^{T_B} C_int) = 46011 > 0`,
  `ccnrNorm (C_int / 80034) < 1`, and `cmcVal (C_int / 80034) < 0`.
- `example_bt22_falsification` (Example `ex:bt22`):
  Exact `0/1/2`-entry `2 + 2` block-upper-triangular PPT witness `X_BT` whose Schur-complement
  cross-block composition `M_QP` is NPT (`M_QP^{T_B}` has a strictly negative quadratic form).
-/

@[expose] public section

namespace ChristandlPPT2

open scoped Matrix BigOperators ComplexOrder

/-! ### Part 1: Theorem H(1) - Universal Nonlinear `sp(2)` Separable Bound and Sharpness -/

/-- Gauge-transformed bipartite operator `(I_d ⊗ T⁻¹) C (I_d ⊗ T⁻¹)ᴴ`. -/
noncomputable def tildeState {d : ℕ} (C : BiMat d 4) (T : GL (Fin 4) ℂ) : BiMat d 4 :=
  kron (1 : Mat d) (T⁻¹ : Mat 4) * C * (kron (1 : Mat d) (T⁻¹ : Mat 4))ᴴ

/-- Gauge-relative marginal `F₀(C, T) = Tr_B((I_d ⊗ T⁻¹) C (I_d ⊗ T⁻¹)ᴴ)`. -/
noncomputable def stateF0 {d : ℕ} (C : BiMat d 4) (T : GL (Fin 4) ℂ) : Mat d :=
  partialTraceB (tildeState C T)

/-- Gauge-relative `i sp(2)` coefficient `E_a(C, T) = Tr_B(C̃ (I_d ⊗ L_a))`. -/
noncomputable def stateEa {d : ℕ} (C : BiMat d 4) (T : GL (Fin 4) ℂ) (a : Fin 10) : Mat d :=
  partialTraceB (tildeState C T * kron 1 (Lgen a))

/-- Gauge-relative `sp(2)` quadratic form `S_E(C, T) = ∑_{a=1}^{10} E_a F₀⁺ E_a`. -/
noncomputable def stateSE {d : ℕ} (C : BiMat d 4) (T : GL (Fin 4) ℂ) (hC : C.PosSemidef) : Mat d :=
  ∑ a : Fin 10, stateEa C T a *
    psdPinv (stateF0 C T) (partialTraceB_posSemidef (hC.mul_mul_conjTranspose_same _)) *
    stateEa C T a

lemma tildeState_choi {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) :
    tildeState (choi Φ) T = choi (tildePhi1 Φ T) := by
  rw [tildePhi1, choi_adMap_comp]; rfl

lemma stateF0_choi {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) :
    stateF0 (choi Φ) T = F0 Φ T := by
  simp only [stateF0, F0, tildeState_choi]

lemma stateEa_choi {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (a : Fin 10) :
    stateEa (choi Φ) T a = Ea Φ T a := by
  simp only [stateEa, Ea, tildeState_choi]

lemma stateSE_choi {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (hΦ : IsCP Φ) :
    stateSE (choi Φ) T hΦ = SE Φ T hΦ := by
  unfold stateSE SE
  refine Finset.sum_congr rfl fun a _ => ?_
  have hF0 : stateF0 (choi Φ) T = F0 Φ T := stateF0_choi Φ T
  have hEa : stateEa (choi Φ) T a = Ea Φ T a := stateEa_choi Φ T a
  rw [hEa]
  refine congrArg (fun M => Ea Φ T a * M * Ea Φ T a) ?_
  have hgen : ∀ (M N : Mat d) (hM : M.PosSemidef) (hN : N.PosSemidef), M = N →
      psdPinv M hM = psdPinv N hN := by
    rintro M _ hM hN rfl; rfl
  exact hgen _ _ _ _ hF0

/-- **Theorem H(1) (Universal nonlinear `sp(2)` separability bound)**:
For every `d ≥ 1`, every separable bipartite operator `C ∈ Sep(ℂ^d ⊗ ℂ^4)`, and every
`T ∈ GL_4(ℂ)`, `S_E(C, T) ≼ 2 F₀(C, T)`. -/
theorem theoremH_part1_separable_bound {d : ℕ}
    (C : BiMat d 4) (hSep : IsSeparable C) (T : GL (Fin 4) ℂ) :
    LoewnerLE (stateSE C T (isSeparable_posSemidef hSep)) ((2 : ℝ) • stateF0 C T) := by
  have htilde_sep : IsSeparable (tildeState C T) :=
    isSeparable_local_cong (1 : Mat d) (T⁻¹ : Mat 4) hSep
  rw [isSeparable_iff_sum_rankOne] at htilde_sep
  rcases htilde_sep with ⟨N, a0, v0, hdecomp⟩
  -- Normalize every `v0 t` to a unit vector (absorbing its norm into `a0 t`, or setting `a t = 0` when `v0 t = 0`).
  let nrm : Fin N → ℝ := fun t => Real.sqrt (∑ i : Fin 4, Complex.normSq (v0 t i))
  let a : Fin N → Fin d → ℂ := fun t i => (nrm t : ℂ) * a0 t i
  let v : Fin N → Fin 4 → ℂ := fun t j =>
    if nrm t = 0 then (if j = 0 then 1 else 0) else (((nrm t)⁻¹ : ℝ) : ℂ) * v0 t j
  have hv_unit : ∀ t : Fin N, ∑ j : Fin 4, Complex.normSq (v t j) = 1 := by
    intro t
    by_cases h0 : nrm t = 0
    · simp only [v, h0, ↓reduceIte, Fin.sum_univ_four, Fin.reduceEq]
      norm_num
    · have hnn : 0 ≤ ∑ j : Fin 4, Complex.normSq (v0 t j) :=
        Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
      have hnrm_sq : nrm t * nrm t = ∑ j : Fin 4, Complex.normSq (v0 t j) :=
        Real.mul_self_sqrt hnn
      simp only [v, h0, ↓reduceIte, map_mul, Complex.normSq_ofReal]
      rw [← Finset.mul_sum, ← hnrm_sq]
      field_simp [h0]
  have hdecomp' : tildeState C T =
      ∑ t : Fin N, kron (Matrix.vecMulVec (a t) (star (a t)))
        (Matrix.vecMulVec (v t) (star (v t))) := by
    rw [hdecomp]
    refine Finset.sum_congr rfl fun t _ => ?_
    ext ⟨i, p⟩ ⟨j, q⟩
    simp only [kron, kronRect, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases h0 : nrm t = 0
    · have hv0_zero : ∀ r : Fin 4, v0 t r = 0 := by
        intro r
        have hsum0 : ∑ k : Fin 4, Complex.normSq (v0 t k) = 0 := by
          have hnn : 0 ≤ ∑ k : Fin 4, Complex.normSq (v0 t k) :=
            Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
          have := Real.mul_self_sqrt hnn
          dsimp only [nrm] at h0
          rw [h0, zero_mul] at this
          exact this.symm
        have hr0 : Complex.normSq (v0 t r) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp
            hsum0 r (Finset.mem_univ r)
        exact Complex.normSq_eq_zero.mp hr0
      simp [a, h0, hv0_zero p]
    · simp only [a, v, h0, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hne : (nrm t : ℂ) ≠ 0 := by exact_mod_cast h0
      have hcancel : (nrm t : ℂ) * (((nrm t)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_inv, mul_inv_cancel₀ hne]
      calc
        a0 t i * (starRingEnd ℂ) (a0 t j) * (v0 t p * (starRingEnd ℂ) (v0 t q))
          = ((nrm t : ℂ) * (((nrm t)⁻¹ : ℝ) : ℂ)) * ((nrm t : ℂ) * (((nrm t)⁻¹ : ℝ) : ℂ)) *
              (a0 t i * (starRingEnd ℂ) (a0 t j) * (v0 t p * (starRingEnd ℂ) (v0 t q))) := by
                rw [hcancel, one_mul, one_mul]
        _ = (nrm t : ℂ) * a0 t i * ((starRingEnd ℂ) (a0 t j) * (nrm t : ℂ)) *
              ((((nrm t)⁻¹ : ℝ) : ℂ) * v0 t p * ((starRingEnd ℂ) (v0 t q) * (((nrm t)⁻¹ : ℝ) : ℂ))) := by
                ring
        _ = (nrm t : ℂ) * a0 t i * ((nrm t : ℂ) * (starRingEnd ℂ) (a0 t j)) *
              ((((nrm t)⁻¹ : ℝ) : ℂ) * v0 t p * ((((nrm t)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (v0 t q))) := by
                ring
  -- Define `V ∈ M_{d × N}(ℂ)` and diagonal `D_r ∈ M_N(ℂ)` (`r : Fin 10`).
  let V : Matrix (Fin d) (Fin N) ℂ := fun i t => a t i
  let D : Fin 10 → Mat N := fun r => Matrix.diagonal (fun t => star (v t) ⬝ᵥ (Lgen r *ᵥ v t))
  have hF0_eq : stateF0 C T = V * Vᴴ := by
    rw [stateF0, hdecomp', partialTraceB_sum]
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.sum_apply, partialTraceB_kron, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    have htr1 : (Matrix.vecMulVec (v t) (star (v t))).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
      have : ∑ p : Fin 4, v t p * star (v t p) = ((∑ p : Fin 4, Complex.normSq (v t p) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun p _ => by
          rw [Complex.star_def, Complex.mul_conj]
      rw [this, hv_unit t, Complex.ofReal_one]
    rw [htr1, one_mul]
  have hEa_eq : ∀ r : Fin 10, stateEa C T r = V * D r * Vᴴ := by
    intro r
    rw [stateEa, hdecomp', Matrix.sum_mul, partialTraceB_sum]
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.sum_apply, kron_mul, Matrix.mul_one, partialTraceB_kron, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [V, D, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte]
      have htrL : (Matrix.vecMulVec (v t) (star (v t)) * Lgen r).trace =
          star (v t) ⬝ᵥ (Lgen r *ᵥ v t) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [htrL]; ring
    · intro s _ hst; simp [hst]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  have hD_H : ∀ r : Fin 10, (D r)ᴴ = D r := by
    intro r
    ext s t
    by_cases hst : s = t
    · subst hst
      simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
      have hre := posSemidef_re_dotProduct_eq_dotProduct (Lgen_isHermitian r) (v s)
      rw [← hre]; simp
    · simp [D, Matrix.conjTranspose_apply, hst, Ne.symm hst]
  -- Orthogonal projection `P := Vᴴ * F₀⁺ * V ≼ 1`.
  let hF0_psd : (stateF0 C T).PosSemidef :=
    partialTraceB_posSemidef ((isSeparable_posSemidef hSep).mul_mul_conjTranspose_same _)
  let P : Mat N := Vᴴ * psdPinv (stateF0 C T) hF0_psd * V
  have hP_H : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (psdPinv_isHermitian _ hF0_psd).eq, Matrix.mul_assoc]
  have hP_idem : P * P = P := by
    calc
      P * P = Vᴴ * (psdPinv (stateF0 C T) hF0_psd * (V * Vᴴ) * psdPinv (stateF0 C T) hF0_psd) * V := by
        simp only [P, Matrix.mul_assoc]
      _ = Vᴴ * (psdPinv (stateF0 C T) hF0_psd * stateF0 C T * psdPinv (stateF0 C T) hF0_psd) * V := by
        rw [← hF0_eq]
      _ = P := by rw [psdPinv_mul_self_mul_psdPinv]
  have hP_le : LoewnerLE P 1 := by
    rw [LoewnerLE]
    have hsq : (1 - P) = (1 - P)ᴴ * (1 - P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_H, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP_idem, sub_self, sub_zero]
    rw [hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  -- Sum over `r : Fin 10`: `∑_r D_r * D_r = 2 • 1` from `prop_blindspot_pure_norms`!
  have hD_sq_sum : ∑ r : Fin 10, D r * D r = (2 : ℝ) • (1 : Mat N) := by
    ext s t
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul,
      Matrix.diagonal_apply, Matrix.one_apply, D]
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte, mul_one]
      have hterm : ∀ r : Fin 10,
          ∑ k : Fin N, (if s = k then star (v s) ⬝ᵥ (Lgen r *ᵥ v s) else 0) *
            (if k = s then star (v k) ⬝ᵥ (Lgen r *ᵥ v k) else 0) =
          (((Complex.re (star (v s) ⬝ᵥ (Lgen r *ᵥ v s))) ^ 2 : ℝ) : ℂ) := by
        intro r
        rw [Finset.sum_eq_single s]
        · simp only [↓reduceIte]
          have hre := posSemidef_re_dotProduct_eq_dotProduct (Lgen_isHermitian r) (v s)
          conv_lhs => rw [← hre]
          rw [← Complex.ofReal_mul, sq]
        · intro k _ hks; simp [hks]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      simp_rw [hterm, ← Complex.ofReal_sum]
      have hnorm := (prop_blindspot_pure_norms (v s)).2
      rw [hv_unit s, one_pow, mul_one] at hnorm
      rw [hnorm]
    · simp only [hst, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hsk : s = k
      · subst hsk; simp [hst]
      · simp [hsk]
  have hmid_le : LoewnerLE (∑ r : Fin 10, D r * P * D r) ((2 : ℝ) • (1 : Mat N)) := by
    rw [← hD_sq_sum]
    rw [LoewnerLE, ← Finset.sum_sub_distrib]
    refine Matrix.posSemidef_sum Finset.univ fun r _ => ?_
    have hconj := loewnerLE_conj hP_le (D r)
    rwa [Matrix.mul_one, hD_H r] at hconj
  have hV_conj := loewnerLE_conj hmid_le V
  have hLHS : V * (∑ r : Fin 10, D r * P * D r) * Vᴴ =
      stateSE C T (isSeparable_posSemidef hSep) := by
    unfold stateSE
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hEa_eq r]
    simp only [P, Matrix.mul_assoc]
  have hRHS : V * ((2 : ℝ) • (1 : Mat N)) * Vᴴ = (2 : ℝ) • stateF0 C T := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← hF0_eq]
  rw [hLHS, hRHS] at hV_conj
  exact hV_conj

/-- **Theorem H(1) Sharpness**: The constant `2` in `S_E(T) ≼ 2 F₀(T)` is sharp, achieved
identically on classical dephasing `choi dephasingMap ∈ Sep(ℂ^4 ⊗ ℂ^4)` for every `T ∈ GL_4(ℂ)`. -/
theorem theoremH_part1_sharp :
    IsSeparable (choi dephasingMap) ∧
    ∀ T : GL (Fin 4) ℂ,
      stateSE (choi dephasingMap) T (isSeparable_posSemidef dephasingMap_isSeparable) =
        (2 : ℝ) • stateF0 (choi dephasingMap) T := by
  refine ⟨dephasingMap_isSeparable, fun T => ?_⟩
  have hSE := stateSE_choi dephasingMap T (isSeparable_posSemidef dephasingMap_isSeparable)
  rw [hSE, stateF0_choi]
  exact (prop_blindspot_dephasing T).2.1

/-! ### Part 2: Pure-Kernel Integer Matrix Certification Infrastructure -/

/-- Canonical bijection `Fin 4 × Fin 4 ≃ Fin 16` via `(i, a) ↦ 4i + a`. -/
def fin4ProdToFin16 : Fin 4 × Fin 4 ≃ Fin 16 where
  toFun p := ⟨4 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 4, by omega⟩, ⟨k.val % 4, by omega⟩)
  left_inv p := by
    ext
    · dsimp; omega
    · dsimp; omega
  right_inv k := by
    ext; dsimp; omega

/-- Complex matrix from exact integer real and imaginary parts `R + i I`. -/
def intMatToMat {n : ℕ} (R I : Fin n → Fin n → ℤ) : Mat n :=
  fun i j => (R i j : ℂ) + (I i j : ℂ) * Complex.I

/-- Bipartite `4 × 4` complex matrix from `16 × 16` integer real and imaginary parts. -/
def intBiMat16 (R I : Fin 16 → Fin 16 → ℤ) : BiMat 4 4 :=
  fun p q => intMatToMat R I (fin4ProdToFin16 p) (fin4ProdToFin16 q)

lemma sum4_eq_finset_sum (f : Fin 4 → ℤ) : sum4 f = ∑ i : Fin 4, f i := by
  simp only [sum4, Fin.sum_univ_four]

lemma sum16_eq_finset_sum (f : Fin 16 → ℤ) : sum16 f = ∑ i : Fin 16, f i := by
  simp only [sum16, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

lemma of_all4 {p : Fin 4 → Bool} (h : all4 p = true) (i : Fin 4) : p i = true := by
  fin_cases i <;> simp_all [all4]

lemma of_all16 {p : Fin 16 → Bool} (h : all16 p = true) (i : Fin 16) : p i = true := by
  fin_cases i <;> simp_all [all16]

lemma intMatToMat_isHermitian {n : ℕ} {R I : Fin n → Fin n → ℤ}
    (hR : ∀ i j, R i j = R j i) (hI : ∀ i j, I i j = -I j i) :
    (intMatToMat R I).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, intMatToMat, map_add, map_mul, Complex.star_def,
    Complex.conj_I, hR j i, hI j i, Int.cast_neg, map_neg, map_intCast]
  ring

/-- Strict `ℓ¹`-diagonal dominance certifies strict positive definiteness `E ≻ 0` for any
Hermitian complex matrix `E ∈ M_n(ℂ)`. -/
theorem posDef_of_strictL1DiagDom {n : ℕ} (E : Mat n) (hH : E.IsHermitian)
    (hdd : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, (|Complex.re (E i j)| + |Complex.im (E i j)|) <
        Complex.re (E i i)) :
    E.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx => ?_⟩
  rw [← posSemidef_re_dotProduct_eq_dotProduct hH x]
  refine complex_ofReal_pos ?_
  -- Split quadratic form into diagonal and off-diagonal sums.
  have hsplit : Complex.re (star x ⬝ᵥ (E *ᵥ x)) =
      ∑ i : Fin n, Complex.re (E i i) * Complex.normSq (x i) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        Complex.re (star (x i) * E i j * x j) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · have him : Complex.im (E i i) = 0 := by
        have h := congrFun (congrFun hH.eq i) i
        have := congrArg Complex.im h
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
        linarith
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply, him]
      ring
    · refine Finset.sum_congr rfl fun j _ => by ring_nf
  -- Pointwise off-diagonal bound:
  -- `-Re(x_i^* E_{ij} x_j) ≤ (|Re E_{ij}| + |Im E_{ij}|) * (‖x_i‖² + ‖x_j‖²) / 2`.
  have hoff_term : ∀ i j : Fin n,
      -(|Complex.re (E i j)| + |Complex.im (E i j)|) *
          ((Complex.normSq (x i) + Complex.normSq (x j)) / 2) ≤
        Complex.re (star (x i) * E i j * x j) := by
    intro i j
    have h1 : |Complex.re (star (x i) * E i j * x j)| ≤ ‖star (x i) * E i j * x j‖ :=
      Complex.abs_re_le_norm _
    have h2 : ‖star (x i) * E i j * x j‖ = ‖x i‖ * ‖E i j‖ * ‖x j‖ := by
      rw [norm_mul, norm_mul, norm_star]
    have h3 : ‖E i j‖ ≤ |Complex.re (E i j)| + |Complex.im (E i j)| := by
      have hsq : ‖E i j‖ ^ 2 ≤ (|Complex.re (E i j)| + |Complex.im (E i j)|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_abs (Complex.re (E i j)), sq_abs (Complex.im (E i j)),
          abs_nonneg (Complex.re (E i j)), abs_nonneg (Complex.im (E i j))]
      nlinarith [norm_nonneg (E i j), abs_nonneg (Complex.re (E i j)),
        abs_nonneg (Complex.im (E i j))]
    have h4 : ‖x i‖ * ‖x j‖ ≤ (Complex.normSq (x i) + Complex.normSq (x j)) / 2 := by
      have hi : ‖x i‖ ^ 2 = Complex.normSq (x i) := Complex.sq_norm (x i)
      have hj : ‖x j‖ ^ 2 = Complex.normSq (x j) := Complex.sq_norm (x j)
      nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
    have h5 : ‖x i‖ * ‖E i j‖ * ‖x j‖ ≤
        (|Complex.re (E i j)| + |Complex.im (E i j)|) *
          ((Complex.normSq (x i) + Complex.normSq (x j)) / 2) := by
      have hnn1 : 0 ≤ ‖x i‖ * ‖x j‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hnn2 : 0 ≤ |Complex.re (E i j)| + |Complex.im (E i j)| := by positivity
      calc
        ‖x i‖ * ‖E i j‖ * ‖x j‖ = ‖E i j‖ * (‖x i‖ * ‖x j‖) := by ring
        _ ≤ (|Complex.re (E i j)| + |Complex.im (E i j)|) *
              ((Complex.normSq (x i) + Complex.normSq (x j)) / 2) :=
            mul_le_mul h3 h4 hnn1 hnn2
    have h6 : |Complex.re (star (x i) * E i j * x j)| ≤
        (|Complex.re (E i j)| + |Complex.im (E i j)|) *
          ((Complex.normSq (x i) + Complex.normSq (x j)) / 2) := by linarith
    linarith [neg_abs_le (Complex.re (star (x i) * E i j * x j))]
  -- Symmetrize the off-diagonal majorant using Hermitian symmetry of `E`.
  let w : Fin n → Fin n → ℝ := fun i j => |Complex.re (E i j)| + |Complex.im (E i j)|
  have hw_symm : ∀ i j, w i j = w j i := by
    intro i j
    have h := congrFun (congrFun hH.eq j) i
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re,
      Complex.conj_im] at hre him
    simp only [w, ← hre, ← him, abs_neg]
  have hoff_sum : -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, w i j) * Complex.normSq (x i)) ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Complex.re (star (x i) * E i j * x j) := by
    have hle : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (-(w i j) * ((Complex.normSq (x i) + Complex.normSq (x j)) / 2)) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Complex.re (star (x i) * E i j * x j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hoff_term i j
    have heq : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (-(w i j) * ((Complex.normSq (x i) + Complex.normSq (x j)) / 2)) =
        -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, w i j) * Complex.normSq (x i)) := by
      have hzero_diag : ∀ f : Fin n → Fin n → ℝ,
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
            ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [hzero_diag]
      have hsplit2 : ∑ i : Fin n, ∑ j : Fin n,
            (if j = i then (0 : ℝ) else -(w i j) * ((Complex.normSq (x i) + Complex.normSq (x j)) / 2)) =
          -(∑ i : Fin n, ∑ j : Fin n, (if j = i then (0 : ℝ) else w i j * (Complex.normSq (x i) / 2))) -
          (∑ i : Fin n, ∑ j : Fin n, (if j = i then (0 : ℝ) else w i j * (Complex.normSq (x j) / 2))) := by
        rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      have hsym_part : ∑ i : Fin n, ∑ j : Fin n,
            (if j = i then (0 : ℝ) else w i j * (Complex.normSq (x j) / 2)) =
          ∑ i : Fin n, ∑ j : Fin n,
            (if j = i then (0 : ℝ) else w i j * (Complex.normSq (x i) / 2)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji, hw_symm j i]
      rw [hsplit2, hsym_part]
      have hcombine : -(∑ i : Fin n, ∑ j : Fin n, (if j = i then (0 : ℝ) else w i j * (Complex.normSq (x i) / 2))) -
          (∑ i : Fin n, ∑ j : Fin n, (if j = i then (0 : ℝ) else w i j * (Complex.normSq (x i) / 2))) =
          -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, w i j) * Complex.normSq (x i)) := by
        have hhalf : ∀ i : Fin n,
            (∑ j : Fin n, (if j = i then (0 : ℝ) else w i j * (Complex.normSq (x i) / 2))) +
            (∑ j : Fin n, (if j = i then (0 : ℝ) else w i j * (Complex.normSq (x i) / 2))) =
            (∑ j ∈ Finset.univ.erase i, w i j) * Complex.normSq (x i) := by
          intro i
          rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, add_zero, zero_add]
          refine Finset.sum_congr rfl fun j hj => by
            simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]; ring
        rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => hhalf i
      exact hcombine
    linarith
  -- Conclude strict positivity since `x ≠ 0` gives some `i₀` with `normSq (x i₀) > 0`.
  have hlower : ∑ i : Fin n, (Complex.re (E i i) - ∑ j ∈ Finset.univ.erase i, w i j) *
        Complex.normSq (x i) ≤ Complex.re (star x ⬝ᵥ (E *ᵥ x)) := by
    rw [hsplit]
    have hsub : ∑ i : Fin n, (Complex.re (E i i) - ∑ j ∈ Finset.univ.erase i, w i j) *
          Complex.normSq (x i) =
        ∑ i : Fin n, Complex.re (E i i) * Complex.normSq (x i) -
        ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, w i j) * Complex.normSq (x i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hterm_pos : 0 < (Complex.re (E i₀ i₀) - ∑ j ∈ Finset.univ.erase i₀, w i₀ j) *
      Complex.normSq (x i₀) :=
    mul_pos (sub_pos.mpr (hdd i₀)) (Complex.normSq_pos.mpr hi₀)
  have hsum_pos : 0 < ∑ i : Fin n, (Complex.re (E i i) - ∑ j ∈ Finset.univ.erase i, w i j) *
      Complex.normSq (x i) :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (fun i _ => mul_nonneg (le_of_lt (sub_pos.mpr (hdd i))) (Complex.normSq_nonneg _))
      (Finset.mem_univ i₀))
  linarith

/-- Integer remainder `E = K² M - L Lᴴ` (real part) for pure-kernel Cholesky certification. -/
def cholRemR (K : ℤ) (MR LR LI : Fin 16 → Fin 16 → ℤ) (i j : Fin 16) : ℤ :=
  K * K * MR i j - sum16 (fun k => LR i k * LR j k + LI i k * LI j k)

/-- Integer remainder `E = K² M - L Lᴴ` (imaginary part) for pure-kernel Cholesky certification. -/
def cholRemI (K : ℤ) (MI LR LI : Fin 16 → Fin 16 → ℤ) (i j : Fin 16) : ℤ :=
  K * K * MI i j - sum16 (fun k => LI i k * LR j k - LR i k * LI j k)

/-- Pure-kernel `16 × 16` Cholesky + strict `ℓ¹`-diagonal dominance certificate:
if `M` is Hermitian and `E = K² M - L Lᴴ` is strictly `ℓ¹`-diagonally dominant, then `M ≻ 0`. -/
theorem posDef_of_int_cholesky16 (K : ℤ) (hK : 0 < K)
    (MR MI LR LI : Fin 16 → Fin 16 → ℤ)
    (hHerm : all16 (fun i => all16 (fun j => decide (MR i j = MR j i ∧ MI i j = -MI j i))) = true)
    (hDD : all16 (fun i => decide
      (sum16 (fun j => if j = i then 0 else |cholRemR K MR LR LI i j| + |cholRemI K MI LR LI i j|) <
        cholRemR K MR LR LI i i)) = true) :
    (intMatToMat MR MI).PosDef := by
  have hR_symm : ∀ i j, MR i j = MR j i := fun i j =>
    (of_decide_eq_true (of_all16 (of_all16 hHerm i) j)).1
  have hI_skew : ∀ i j, MI i j = -MI j i := fun i j =>
    (of_decide_eq_true (of_all16 (of_all16 hHerm i) j)).2
  let M : Mat 16 := intMatToMat MR MI
  let L : Mat 16 := intMatToMat LR LI
  let E : Mat 16 := intMatToMat (cholRemR K MR LR LI) (cholRemI K MI LR LI)
  have hdecomp : ((K * K : ℤ) : ℝ) • M = L * Lᴴ + E := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, M, L, E, intMatToMat, cholRemR, cholRemI, sum16_eq_finset_sum]
    push_cast
    simp only [Complex.star_def, map_add, map_mul, map_intCast, Complex.conj_I]
    have hLL : ∑ k : Fin 16,
        ((LR i k : ℂ) + (LI i k : ℂ) * Complex.I) *
          ((LR j k : ℂ) + (LI j k : ℂ) * (-Complex.I)) =
        ∑ k : Fin 16, (((LR i k : ℂ) * (LR j k : ℂ) + (LI i k : ℂ) * (LI j k : ℂ)) +
          ((LI i k : ℂ) * (LR j k : ℂ) - (LR i k : ℂ) * (LI j k : ℂ)) * Complex.I) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      ring_nf; simp [Complex.I_sq]
    rw [hLL]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hE_H : E.IsHermitian := by
    refine intMatToMat_isHermitian ?_ ?_
    · intro i j
      simp only [cholRemR, hR_symm i j]
      refine congrArg (K * K * MR j i - ·) ?_
      simp only [sum16_eq_finset_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    · intro i j
      simp only [cholRemI, hI_skew i j, sum16_eq_finset_sum]
      have hneg : ∑ k : Fin 16, (LI i k * LR j k - LR i k * LI j k) =
          -(∑ k : Fin 16, (LI j k * LR i k - LR j k * LI i k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hneg]; ring
  have hE_pd : E.PosDef := by
    refine posDef_of_strictL1DiagDom E hE_H fun i => ?_
    have hi : sum16 (fun j => if j = i then 0 else
        |cholRemR K MR LR LI i j| + |cholRemI K MI LR LI i j|) < cholRemR K MR LR LI i i :=
      of_decide_eq_true (of_all16 hDD i)
    rw [sum16_eq_finset_sum] at hi
    have hcast : ∑ j : Fin 16, (if j = i then (0 : ℝ) else
        (|(cholRemR K MR LR LI i j : ℝ)| + |(cholRemI K MI LR LI i j : ℝ)|)) <
        ((cholRemR K MR LR LI i i : ℤ) : ℝ) := by
      have h1 := (Int.cast_lt (R := ℝ)).mpr hi
      simpa only [Int.cast_sum, apply_ite Int.cast, Int.cast_zero, Int.cast_add, Int.cast_abs] using h1
    have hLHS : ∑ j ∈ Finset.univ.erase i, (|Complex.re (E i j)| + |Complex.im (E i j)|) =
        ∑ j : Fin 16, (if j = i then (0 : ℝ) else
          (|(cholRemR K MR LR LI i j : ℝ)| + |(cholRemI K MI LR LI i j : ℝ)|)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte, E, intMatToMat,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        zero_add]
    have hRHS : Complex.re (E i i) = ((cholRemR K MR LR LI i i : ℤ) : ℝ) := by
      simp [E, intMatToMat]
    rw [hLHS, hRHS]
    exact hcast
  have hK2_pos : (0 : ℝ) < ((K * K : ℤ) : ℝ) := by
    exact_mod_cast mul_pos hK hK
  have hKM_pd : (((K * K : ℤ) : ℝ) • M).PosDef := by
    rw [hdecomp]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.posSemidef_self_mul_conjTranspose L).isHermitian.add hE_H, fun x hx => ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add]
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.posSemidef_self_mul_conjTranspose L)).2 x
    have h2 := (Matrix.posDef_iff_dotProduct_mulVec.mp hE_pd).2 hx
    exact add_pos_of_nonneg_of_pos h1 h2
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨intMatToMat_isHermitian hR_symm hI_skew, fun x hx => ?_⟩
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hKM_pd).2 hx
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] at hpos
  have hre : 0 < Complex.re (((((K * K : ℤ) : ℝ) : ℂ)) * (star x ⬝ᵥ (M *ᵥ x))) :=
    (Complex.lt_def.mp hpos).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  have hreM : 0 < Complex.re (star x ⬝ᵥ (M *ᵥ x)) := by nlinarith
  rw [← posSemidef_re_dotProduct_eq_dotProduct (intMatToMat_isHermitian hR_symm hI_skew) x]
  exact complex_ofReal_pos hreM

lemma posDef_intBiMat16_of_posDef {R I : Fin 16 → Fin 16 → ℤ}
    (h : (intMatToMat R I).PosDef) : (intBiMat16 R I).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext p q
    have hent := congrFun (congrFun h.isHermitian.eq (fin4ProdToFin16 p)) (fin4ProdToFin16 q)
    simpa [Matrix.conjTranspose_apply, intBiMat16] using hent
  · let y : Fin 16 → ℂ := fun k => x (fin4ProdToFin16.symm k)
    have hy : y ≠ 0 := by
      intro hy0; apply hx; ext p
      have := congrFun hy0 (fin4ProdToFin16 p)
      simpa [y] using this
    have heq : star x ⬝ᵥ (intBiMat16 R I *ᵥ x) = star y ⬝ᵥ (intMatToMat R I *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, intBiMat16]
      rw [← fin4ProdToFin16.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine congrArg₂ (· * ·) (by simp [y]) ?_
      rw [← fin4ProdToFin16.sum_comp]
      refine Finset.sum_congr rfl fun q _ => by simp [y]
    rw [heq]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 hy

/-! ### Part 3: Theorem H(2) - Pure-Kernel Certification of the Exact Witness `C_int` -/

/-- The exact `16 × 16` Gaussian-integer PPT bound-entangled witness `C_int = R + i I` (Appendix A). -/
def cIntBiMat : BiMat 4 4 := intBiMat16 cIntR cIntI

/-- Index map on `Fin 16` corresponding to partial transpose `T_B` on `Fin 4 × Fin 4`. -/
def ptIndex (p q : Fin 16) : Fin 16 × Fin 16 :=
  (⟨4 * (p.val / 4) + q.val % 4, by omega⟩, ⟨4 * (q.val / 4) + p.val % 4, by omega⟩)

/-- Real part of `C_int^{T_B}` on `Fin 16`. -/
def cIntTBR (p q : Fin 16) : ℤ := cIntR (ptIndex p q).1 (ptIndex p q).2

/-- Imaginary part of `C_int^{T_B}` on `Fin 16`. -/
def cIntTBI (p q : Fin 16) : ℤ := cIntI (ptIndex p q).1 (ptIndex p q).2

lemma partialTransposeB_cIntBiMat :
    partialTransposeB cIntBiMat = intBiMat16 cIntTBR cIntTBI := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [partialTransposeB, cIntBiMat, intBiMat16, cIntTBR, cIntTBI, ptIndex, fin4ProdToFin16,
    Equiv.coe_fn_mk, intMatToMat]
  have h1 : (⟨4 * ((4 * i.val + a.val) / 4) + (4 * j.val + b.val) % 4, by omega⟩ : Fin 16) =
      ⟨4 * i.val + b.val, by omega⟩ := Fin.ext (show 4 * ((4 * i.val + a.val) / 4) + (4 * j.val + b.val) % 4 =
        4 * i.val + b.val by omega)
  have h2 : (⟨4 * ((4 * j.val + b.val) / 4) + (4 * i.val + a.val) % 4, by omega⟩ : Fin 16) =
      ⟨4 * j.val + a.val, by omega⟩ := Fin.ext (show 4 * ((4 * j.val + b.val) / 4) + (4 * i.val + a.val) % 4 =
        4 * j.val + a.val by omega)
  rw [h1, h2]

/-- Pure-kernel certification of `C_int ≻ 0`. -/
theorem cIntBiMat_posDef : cIntBiMat.PosDef := by
  refine posDef_intBiMat16_of_posDef
    (posDef_of_int_cholesky16 cholScale (by decide) cIntR cIntI cholCintR cholCintI ?_ ?_)
  · decide
  · decide

/-- Pure-kernel certification of `C_int^{T_B} ≻ 0`. -/
theorem cIntBiMat_TB_posDef : (partialTransposeB cIntBiMat).PosDef := by
  rw [partialTransposeB_cIntBiMat]
  refine posDef_intBiMat16_of_posDef
    (posDef_of_int_cholesky16 cholScale (by decide) cIntTBR cIntTBI cholCintTBR cholCintTBI ?_ ?_)
  · decide
  · decide

/-- Exact integer trace `Tr(C_int) = 80034`. -/
theorem cIntBiMat_trace : cIntBiMat.trace = 80034 := by
  have htr : cIntBiMat.trace = ((sum16 (fun k => cIntR k k) : ℤ) : ℂ) +
      ((sum16 (fun k => cIntI k k) : ℤ) : ℂ) * Complex.I := by
    simp only [Matrix.trace, Matrix.diag, cIntBiMat, intBiMat16]
    rw [fin4ProdToFin16.sum_comp (fun k => intMatToMat cIntR cIntI k k)]
    simp only [intMatToMat, sum16_eq_finset_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_add_distrib]
  have hR : sum16 (fun k => cIntR k k) = 80034 := by decide
  have hI : sum16 (fun k => cIntI k k) = 0 := by decide
  rw [htr, hR, hI]; norm_num

/-- Exact integer real part of `gamma k`. -/
def gammaIntR (k : Fin 5) (i j : Fin 4) : ℤ :=
  match k.val, i.val, j.val with
  | 0, 0, 2 | 0, 1, 3 | 0, 2, 0 | 0, 3, 1 => 1
  | 2, 0, 1 | 2, 1, 0 => 1
  | 2, 2, 3 | 2, 3, 2 => -1
  | 4, 0, 0 | 4, 3, 3 => 1
  | 4, 1, 1 | 4, 2, 2 => -1
  | _, _, _ => 0

/-- Exact integer imaginary part of `gamma k`. -/
def gammaIntI (k : Fin 5) (i j : Fin 4) : ℤ :=
  match k.val, i.val, j.val with
  | 1, 0, 2 | 1, 1, 3 => -1
  | 1, 2, 0 | 1, 3, 1 => 1
  | 3, 0, 1 | 3, 3, 2 => -1
  | 3, 1, 0 | 3, 2, 3 => 1
  | _, _, _ => 0

lemma gamma_eq_intMat (k : Fin 5) : gamma k = intMatToMat (gammaIntR k) (gammaIntI k) := by
  fin_cases k <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gamma, kron2, fin4Hi, fin4Lo, pauliI, pauliX, pauliY, pauliZ, intMatToMat,
        gammaIntR, gammaIntI])

/-- Exact integer real part of `Lgen a = -i γ_p γ_q`. -/
def lgenIntR (a : Fin 10) (i j : Fin 4) : ℤ :=
  let p := (sp2Pair a).1
  let q := (sp2Pair a).2
  sum4 (fun m => gammaIntR p i m * gammaIntI q m j + gammaIntI p i m * gammaIntR q m j)

/-- Exact integer imaginary part of `Lgen a = -i γ_p γ_q`. -/
def lgenIntI (a : Fin 10) (i j : Fin 4) : ℤ :=
  let p := (sp2Pair a).1
  let q := (sp2Pair a).2;
  -(sum4 (fun m => gammaIntR p i m * gammaIntR q m j - gammaIntI p i m * gammaIntI q m j))

lemma Lgen_eq_intMat (a : Fin 10) : Lgen a = intMatToMat (lgenIntR a) (lgenIntI a) := by
  ext i j
  unfold Lgen
  rw [gamma_eq_intMat, gamma_eq_intMat]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, intMatToMat, lgenIntR, lgenIntI,
    sum4_eq_finset_sum]
  push_cast
  rw [Finset.mul_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring_nf; simp [Complex.I_sq]; ring

/-- Integer real part of `F₀ = Tr_B(C_int)`. -/
def f0IntR (i j : Fin 4) : ℤ :=
  sum4 (fun a => cIntR ⟨4 * i.val + a.val, by omega⟩ ⟨4 * j.val + a.val, by omega⟩)

/-- Integer imaginary part of `F₀ = Tr_B(C_int)`. -/
def f0IntI (i j : Fin 4) : ℤ :=
  sum4 (fun a => cIntI ⟨4 * i.val + a.val, by omega⟩ ⟨4 * j.val + a.val, by omega⟩)

/-- Integer real part of `G₀ = Tr_A(C_int)`. -/
def g0IntR (a b : Fin 4) : ℤ :=
  sum4 (fun i => cIntR ⟨4 * i.val + a.val, by omega⟩ ⟨4 * i.val + b.val, by omega⟩)

/-- Integer imaginary part of `G₀ = Tr_A(C_int)`. -/
def g0IntI (a b : Fin 4) : ℤ :=
  sum4 (fun i => cIntI ⟨4 * i.val + a.val, by omega⟩ ⟨4 * i.val + b.val, by omega⟩)

/-- Integer real part of `E_a = Tr_B(C_int (I_4 ⊗ L_a))`. -/
def eaIntR (r : Fin 10) (i j : Fin 4) : ℤ :=
  sum4 (fun a => sum4 (fun b =>
    cIntR ⟨4 * i.val + a.val, by omega⟩ ⟨4 * j.val + b.val, by omega⟩ * lgenIntR r b a -
    cIntI ⟨4 * i.val + a.val, by omega⟩ ⟨4 * j.val + b.val, by omega⟩ * lgenIntI r b a))

/-- Integer imaginary part of `E_a = Tr_B(C_int (I_4 ⊗ L_a))`. -/
def eaIntI (r : Fin 10) (i j : Fin 4) : ℤ :=
  sum4 (fun a => sum4 (fun b =>
    cIntR ⟨4 * i.val + a.val, by omega⟩ ⟨4 * j.val + b.val, by omega⟩ * lgenIntI r b a +
    cIntI ⟨4 * i.val + a.val, by omega⟩ ⟨4 * j.val + b.val, by omega⟩ * lgenIntR r b a))

lemma stateF0_cInt_eq : stateF0 cIntBiMat 1 = intMatToMat f0IntR f0IntI := by
  have htilde : tildeState cIntBiMat 1 = cIntBiMat := by
    simp [tildeState, kron_one_one]
  rw [stateF0, htilde]
  ext i j
  simp only [partialTraceB, cIntBiMat, intBiMat16, fin4ProdToFin16, Equiv.coe_fn_mk,
    intMatToMat, f0IntR, f0IntI, sum4_eq_finset_sum]
  push_cast
  simp only [Finset.sum_mul, Finset.sum_add_distrib]

lemma partialTraceA_cInt_eq : partialTraceA cIntBiMat = intMatToMat g0IntR g0IntI := by
  ext a b
  simp only [partialTraceA, cIntBiMat, intBiMat16, fin4ProdToFin16, Equiv.coe_fn_mk,
    intMatToMat, g0IntR, g0IntI, sum4_eq_finset_sum]
  push_cast
  simp only [Finset.sum_mul, Finset.sum_add_distrib]

lemma stateEa_cInt_eq (r : Fin 10) : stateEa cIntBiMat 1 r = intMatToMat (eaIntR r) (eaIntI r) := by
  have htilde : tildeState cIntBiMat 1 = cIntBiMat := by
    simp [tildeState, kron_one_one]
  rw [stateEa, htilde, Lgen_eq_intMat r]
  ext i j
  rw [partialTraceB_mul_kron_entry]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, cIntBiMat, intBiMat16,
    fin4ProdToFin16, Equiv.coe_fn_mk, intMatToMat, eaIntR, eaIntI, sum4_eq_finset_sum]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring_nf; simp [Complex.I_sq]; ring

/-- `F₀ = Tr_B(C_int) ≻ 0` by strict `ℓ¹`-diagonal dominance (`diag ~ 20000`, `off-diag ≤ 3`). -/
lemma f0Int_posDef : (stateF0 cIntBiMat 1).PosDef := by
  rw [stateF0_cInt_eq]
  have hHerm : all4 (fun i => all4 (fun j => decide (f0IntR i j = f0IntR j i ∧ f0IntI i j = -f0IntI j i))) = true := by
    decide
  have hH : (intMatToMat f0IntR f0IntI).IsHermitian :=
    intMatToMat_isHermitian
      (fun i j => (of_decide_eq_true (of_all4 (of_all4 hHerm i) j)).1)
      (fun i j => (of_decide_eq_true (of_all4 (of_all4 hHerm i) j)).2)
  have hDD : all4 (fun i => decide
      (sum4 (fun j => if j = i then 0 else |f0IntR i j| + |f0IntI i j|) < f0IntR i i)) = true := by
    decide
  refine posDef_of_strictL1DiagDom _ hH fun i => ?_
  have hi : sum4 (fun j => if j = i then 0 else |f0IntR i j| + |f0IntI i j|) < f0IntR i i :=
    of_decide_eq_true (of_all4 hDD i)
  rw [sum4_eq_finset_sum] at hi
  have hcast : ∑ j : Fin 4, (if j = i then (0 : ℝ) else
      (|(f0IntR i j : ℝ)| + |(f0IntI i j : ℝ)|)) < ((f0IntR i i : ℤ) : ℝ) := by
    have h1 := (Int.cast_lt (R := ℝ)).mpr hi
    simpa only [Int.cast_sum, apply_ite Int.cast, Int.cast_zero, Int.cast_add, Int.cast_abs] using h1
  have hLHS : ∑ j ∈ Finset.univ.erase i,
        (|Complex.re (intMatToMat f0IntR f0IntI i j)| + |Complex.im (intMatToMat f0IntR f0IntI i j)|) =
      ∑ j : Fin 4, (if j = i then (0 : ℝ) else (|(f0IntR i j : ℝ)| + |(f0IntI i j : ℝ)|)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj => by
      simp [(Finset.mem_erase.mp hj).1, intMatToMat]
  have hRHS : Complex.re (intMatToMat f0IntR f0IntI i i) = ((f0IntR i i : ℤ) : ℝ) := by
    simp [intMatToMat]
  rw [hLHS, hRHS]
  exact hcast

/-- Exact `4 × 4` Gaussian-integer identity `F₀ * adj(F₀) = det(F₀) I_4`. -/
lemma f0Int_mul_adjF0 :
    stateF0 cIntBiMat 1 * intMatToMat adjF0R adjF0I = (detF0Int : ℂ) • (1 : Mat 4) := by
  have hcheck : all4 (fun i => all4 (fun j => decide
      (sum4 (fun k => f0IntR i k * adjF0R k j - f0IntI i k * adjF0I k j) =
        (if i = j then detF0Int else 0) ∧
       sum4 (fun k => f0IntR i k * adjF0I k j + f0IntI i k * adjF0R k j) = 0))) = true := by
    decide
  rw [stateF0_cInt_eq]
  ext i j
  have hij := of_decide_eq_true (of_all4 (of_all4 hcheck i) j)
  have hR : ((sum4 (fun k => f0IntR i k * adjF0R k j - f0IntI i k * adjF0I k j) : ℤ) : ℂ) =
      ((if i = j then detF0Int else 0 : ℤ) : ℂ) := by exact_mod_cast hij.1
  have hI : ((sum4 (fun k => f0IntR i k * adjF0I k j + f0IntI i k * adjF0R k j) : ℤ) : ℂ) = 0 := by
    exact_mod_cast hij.2
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, intMatToMat]
  have hmul : ∑ k : Fin 4,
      ((f0IntR i k : ℂ) + (f0IntI i k : ℂ) * Complex.I) *
        ((adjF0R k j : ℂ) + (adjF0I k j : ℂ) * Complex.I) =
      ((sum4 (fun k => f0IntR i k * adjF0R k j - f0IntI i k * adjF0I k j) : ℤ) : ℂ) +
      ((sum4 (fun k => f0IntR i k * adjF0I k j + f0IntI i k * adjF0R k j) : ℤ) : ℂ) * Complex.I := by
    simp only [sum4_eq_finset_sum]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf; simp [Complex.I_sq]; ring
  rw [hmul, hR, hI, zero_mul, add_zero]
  by_cases h : i = j <;> simp [h]

/-- Exact pseudoinverse `F₀⁺ = det(F₀)⁻¹ • adj(F₀)`. -/
lemma f0Int_psdPinv (hF0 : (stateF0 cIntBiMat 1).PosSemidef) :
    psdPinv (stateF0 cIntBiMat 1) hF0 = ((detF0Int : ℂ)⁻¹) • intMatToMat adjF0R adjF0I := by
  have hF0_pd : (stateF0 cIntBiMat 1).PosDef := f0Int_posDef
  have hP1 : psdPinv (stateF0 cIntBiMat 1) hF0 * stateF0 cIntBiMat 1 = 1 := by
    rw [psdPinv_mul_self_eq_psdProj]
    have hproj : psdProj (stateF0 cIntBiMat 1) hF0 = 1 := by
      unfold psdProj hermFunc
      dsimp only
      have hdiag : Matrix.diagonal (fun i : Fin 4 =>
          (((if 0 < hF0.isHermitian.eigenvalues i then (1 : ℝ) else 0) : ℝ) : ℂ)) = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [hF0_pd.eigenvalues_pos i]
        · simp [hij]
      rw [hdiag, Matrix.mul_one]
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hF0.isHermitian.eigenvectorUnitary
    exact hproj
  have hdet_ne : (detF0Int : ℂ) ≠ 0 := by
    have : detF0Int ≠ 0 := by decide
    exact_mod_cast this
  have hmul : (detF0Int : ℂ) • psdPinv (stateF0 cIntBiMat 1) hF0 = intMatToMat adjF0R adjF0I := by
    calc
      (detF0Int : ℂ) • psdPinv (stateF0 cIntBiMat 1) hF0
        = psdPinv (stateF0 cIntBiMat 1) hF0 * ((detF0Int : ℂ) • (1 : Mat 4)) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
      _ = psdPinv (stateF0 cIntBiMat 1) hF0 * (stateF0 cIntBiMat 1 * intMatToMat adjF0R adjF0I) := by
            rw [← f0Int_mul_adjF0]
      _ = (psdPinv (stateF0 cIntBiMat 1) hF0 * stateF0 cIntBiMat 1) * intMatToMat adjF0R adjF0I := by
            rw [Matrix.mul_assoc]
      _ = intMatToMat adjF0R adjF0I := by rw [hP1, Matrix.one_mul]
  rw [← hmul, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]

/-- Integer `(0, 0)` real part of `E_r * adj(F₀) * E_r`. -/
def eaAdjEa00R (r : Fin 10) : ℤ :=
  sum4 (fun k => sum4 (fun m =>
    (eaIntR r 0 k * adjF0R k m - eaIntI r 0 k * adjF0I k m) * eaIntR r m 0 -
    (eaIntR r 0 k * adjF0I k m + eaIntI r 0 k * adjF0R k m) * eaIntI r m 0))

/-- Fast unrolled sum over `Fin 10`. -/
def sum10 (f : Fin 10 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9

lemma sum10_eq_finset_sum (f : Fin 10 → ℤ) : sum10 f = ∑ r : Fin 10, f r := by
  simp only [sum10, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-- Exact pure-kernel certification that `¬ (S_E(C_int, I_4) ≼ 2 F₀(C_int, I_4))`:
the `(0, 0)` entry of `det(F₀) (2 F₀ - S_E)` equals `-6465588859477594440 < 0`. -/
theorem cIntBiMat_violates_sp2_bound :
    ¬ LoewnerLE (stateSE cIntBiMat 1 cIntBiMat_posDef.posSemidef)
        ((2 : ℝ) • stateF0 cIntBiMat 1) := by
  intro hle
  let e0 : Fin 4 → ℂ := Pi.single 0 1
  have hnn := hle.re_dotProduct_nonneg e0
  simp only [RCLike.re_to_complex] at hnn
  have hquad_eq : Complex.re (star e0 ⬝ᵥ
        (((2 : ℝ) • stateF0 cIntBiMat 1 - stateSE cIntBiMat 1 cIntBiMat_posDef.posSemidef) *ᵥ e0)) =
      Complex.re (((2 : ℝ) • stateF0 cIntBiMat 1 -
        stateSE cIntBiMat 1 cIntBiMat_posDef.posSemidef) 0 0) := by
    have h1 : star e0 ⬝ᵥ
        (((2 : ℝ) • stateF0 cIntBiMat 1 - stateSE cIntBiMat 1 cIntBiMat_posDef.posSemidef) *ᵥ e0) =
        ((2 : ℝ) • stateF0 cIntBiMat 1 - stateSE cIntBiMat 1 cIntBiMat_posDef.posSemidef) 0 0 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, e0]
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · simp only [Pi.single_eq_same, star_one, one_mul]
        rw [Finset.sum_eq_single (0 : Fin 4)]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [h1]
  rw [hquad_eq, Matrix.sub_apply, Complex.sub_re] at hnn
  -- Evaluate `(stateSE 0 0).re` via exact adjugate formula!
  have hF0_00 : Complex.re (((2 : ℝ) • stateF0 cIntBiMat 1) 0 0) = ((2 * f0IntR 0 0 : ℤ) : ℝ) := by
    rw [stateF0_cInt_eq]
    simp [Matrix.smul_apply, Complex.real_smul, intMatToMat]
  have hSE_00 : Complex.re (stateSE cIntBiMat 1 cIntBiMat_posDef.posSemidef 0 0) =
      ((sum10 eaAdjEa00R : ℤ) : ℝ) / ((detF0Int : ℤ) : ℝ) := by
    unfold stateSE
    simp only [Matrix.sum_apply, Complex.re_sum, sum10_eq_finset_sum, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpinv : psdPinv (stateF0 cIntBiMat 1)
        (partialTraceB_posSemidef (cIntBiMat_posDef.posSemidef.mul_mul_conjTranspose_same _)) =
        ((detF0Int : ℂ)⁻¹) • intMatToMat adjF0R adjF0I :=
      f0Int_psdPinv _
    rw [stateEa_cInt_eq r, hpinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul]
    have hre_term : Complex.re ((intMatToMat (eaIntR r) (eaIntI r) *
        intMatToMat adjF0R adjF0I * intMatToMat (eaIntR r) (eaIntI r)) 0 0) =
        ((eaAdjEa00R r : ℤ) : ℝ) := by
      simp only [Matrix.mul_apply, intMatToMat, eaAdjEa00R, sum4_eq_finset_sum]
      simp only [Finset.sum_mul, Complex.re_sum]
      rw [Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
      ring
    rw [show ((detF0Int : ℂ)⁻¹) = (((((detF0Int : ℤ) : ℝ)⁻¹ : ℝ) : ℂ)) by simp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hre_term, inv_mul_eq_div]
  have hdiff_exact : 2 * detF0Int * f0IntR 0 0 - sum10 eaAdjEa00R = -6465588859477594440 := by
    decide
  have hdet_pos : (0 : ℝ) < ((detF0Int : ℤ) : ℝ) := by
    have : (0 : ℤ) < detF0Int := by decide
    exact_mod_cast this
  have hnum_neg : (2 : ℝ) * ((detF0Int : ℤ) : ℝ) * ((f0IntR 0 0 : ℤ) : ℝ) -
      ((sum10 eaAdjEa00R : ℤ) : ℝ) < 0 := by
    have hcast : ((2 * detF0Int * f0IntR 0 0 - sum10 eaAdjEa00R : ℤ) : ℝ) =
        (-6465588859477594440 : ℝ) := by exact_mod_cast hdiff_exact
    push_cast at hcast
    linarith
  rw [hF0_00, hSE_00] at hnn
  have hmul_nn : 0 ≤ ((detF0Int : ℤ) : ℝ) *
      (((2 * f0IntR 0 0 : ℤ) : ℝ) - ((sum10 eaAdjEa00R : ℤ) : ℝ) / ((detF0Int : ℤ) : ℝ)) :=
    mul_nonneg (le_of_lt hdet_pos) hnn
  have hmul_eq : ((detF0Int : ℤ) : ℝ) *
      (((2 * f0IntR 0 0 : ℤ) : ℝ) - ((sum10 eaAdjEa00R : ℤ) : ℝ) / ((detF0Int : ℤ) : ℝ)) =
      2 * ((detF0Int : ℤ) : ℝ) * ((f0IntR 0 0 : ℤ) : ℝ) - ((sum10 eaAdjEa00R : ℤ) : ℝ) := by
    push_cast; field_simp [ne_of_gt hdet_pos]
  linarith

/-- Pure-kernel certification that `C_int` is entangled (`¬ IsSeparable C_int`). -/
theorem cIntBiMat_not_separable : ¬ IsSeparable cIntBiMat := fun hsep =>
  cIntBiMat_violates_sp2_bound (theoremH_part1_separable_bound cIntBiMat hsep 1)

/-- Integer real part of `2 W_BH = I_16 - ∑_{k=1}^5 γ_kᵀ ⊗ γ_k`. -/
def wbh2IntR (p q : Fin 16) : ℤ :=
  let i : Fin 4 := ⟨p.val / 4, by omega⟩
  let a : Fin 4 := ⟨p.val % 4, by omega⟩
  let j : Fin 4 := ⟨q.val / 4, by omega⟩
  let b : Fin 4 := ⟨q.val % 4, by omega⟩
  (if p = q then 1 else 0) -
    (gammaIntR 0 j i * gammaIntR 0 a b - gammaIntI 0 j i * gammaIntI 0 a b +
    (gammaIntR 1 j i * gammaIntR 1 a b - gammaIntI 1 j i * gammaIntI 1 a b) +
    (gammaIntR 2 j i * gammaIntR 2 a b - gammaIntI 2 j i * gammaIntI 2 a b) +
    (gammaIntR 3 j i * gammaIntR 3 a b - gammaIntI 3 j i * gammaIntI 3 a b) +
    (gammaIntR 4 j i * gammaIntR 4 a b - gammaIntI 4 j i * gammaIntI 4 a b))

/-- Integer imaginary part of `2 W_BH`. -/
def wbh2IntI (p q : Fin 16) : ℤ :=
  let i : Fin 4 := ⟨p.val / 4, by omega⟩
  let a : Fin 4 := ⟨p.val % 4, by omega⟩
  let j : Fin 4 := ⟨q.val / 4, by omega⟩
  let b : Fin 4 := ⟨q.val % 4, by omega⟩;
  -(gammaIntR 0 j i * gammaIntI 0 a b + gammaIntI 0 j i * gammaIntR 0 a b +
   (gammaIntR 1 j i * gammaIntI 1 a b + gammaIntI 1 j i * gammaIntR 1 a b) +
   (gammaIntR 2 j i * gammaIntI 2 a b + gammaIntI 2 j i * gammaIntR 2 a b) +
   (gammaIntR 3 j i * gammaIntI 3 a b + gammaIntI 3 j i * gammaIntR 3 a b) +
   (gammaIntR 4 j i * gammaIntI 4 a b + gammaIntI 4 j i * gammaIntR 4 a b))

lemma two_smul_breuerHallWitness :
    (2 : ℂ) • breuerHallWitness = intBiMat16 wbh2IntR wbh2IntI := by
  ext ⟨i, a⟩ ⟨j, b⟩
  unfold breuerHallWitness breuerHallWitnessO
  rw [smul_smul]
  have h1 : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
  rw [h1, one_smul]
  simp only [Matrix.sub_apply, Matrix.sum_apply, kron, kronRect, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, intBiMat16,
    intMatToMat, fin4ProdToFin16, Equiv.coe_fn_mk, wbh2IntR, wbh2IntI]
  have hsum5 : ∑ k : Fin 5, (gamma k) j i *
      ∑ l : Fin 5, ((if k = l then (1 : ℝ) else 0 : ℝ) : ℂ) * gamma l a b =
      ∑ k : Fin 5, (gamma k) j i * (gamma k) a b := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [Ne.symm hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum5]
  simp_rw [gamma_eq_intMat, intMatToMat]
  simp only [Fin.sum_univ_five]
  have hi : (⟨(4 * i.val + a.val) / 4, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
  have ha : (⟨(4 * i.val + a.val) % 4, by omega⟩ : Fin 4) = a := Fin.ext (by dsimp; omega)
  have hj : (⟨(4 * j.val + b.val) / 4, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp; omega)
  have hb : (⟨(4 * j.val + b.val) % 4, by omega⟩ : Fin 4) = b := Fin.ext (by dsimp; omega)
  rw [hi, ha, hj, hb]
  have hdiag : (if i = j then (1 : ℂ) else 0) * (if a = b then (1 : ℂ) else 0) =
      ((if (⟨4 * i.val + a.val, by omega⟩ : Fin 16) = ⟨4 * j.val + b.val, by omega⟩ then (1 : ℤ) else 0 : ℤ) : ℂ) := by
    by_cases h1 : i = j <;> by_cases h2 : a = b
    · subst h1 h2; simp
    · subst h1
      have hne : (⟨4 * i.val + a.val, by omega⟩ : Fin 16) ≠ ⟨4 * i.val + b.val, by omega⟩ := by
        intro h; apply h2; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [h2, hne]
    · have hne : (⟨4 * i.val + a.val, by omega⟩ : Fin 16) ≠ ⟨4 * j.val + b.val, by omega⟩ := by
        intro h; apply h1; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [h1, hne]
    · have hne : (⟨4 * i.val + a.val, by omega⟩ : Fin 16) ≠ ⟨4 * j.val + b.val, by omega⟩ := by
        intro h; apply h1; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [h1, hne]
  rw [hdiag]
  push_cast
  ring_nf; simp [Complex.I_sq]; ring

/-- Pure-kernel certification that `C_int` strictly escapes both `W_BH` and `W_BH^{T_B}`:
`Tr(W_BH C_int) = 45497 > 0` and `Tr(W_BH^{T_B} C_int) = 46011 > 0`. -/
theorem cIntBiMat_escapes_BH :
    Complex.re (breuerHallWitness * cIntBiMat).trace = 45497 ∧
    Complex.re (partialTransposeB breuerHallWitness * cIntBiMat).trace = 46011 := by
  have h1 : sum16 (fun p => sum16 (fun q => wbh2IntR p q * cIntR q p - wbh2IntI p q * cIntI q p)) =
      2 * 45497 := by decide
  have h2 : sum16 (fun p => sum16 (fun q => wbh2IntR p q * cIntTBR q p - wbh2IntI p q * cIntTBI q p)) =
      2 * 46011 := by decide
  have htr_pair : ∀ (AR AI BR BI : Fin 16 → Fin 16 → ℤ),
      Complex.re (intBiMat16 AR AI * intBiMat16 BR BI).trace =
        ((sum16 (fun p => sum16 (fun q => AR p q * BR q p - AI p q * BI q p)) : ℤ) : ℝ) := by
    intro AR AI BR BI
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, intBiMat16, Complex.re_sum]
    rw [fin4ProdToFin16.sum_comp (fun p =>
      ∑ q : Fin 4 × Fin 4, Complex.re (intMatToMat AR AI p (fin4ProdToFin16 q) *
        intMatToMat BR BI (fin4ProdToFin16 q) p))]
    simp only [sum16_eq_finset_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [fin4ProdToFin16.sum_comp (fun q => Complex.re (intMatToMat AR AI p q * intMatToMat BR BI q p))]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [intMatToMat, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, Int.cast_sub, Int.cast_mul]
    ring
  refine ⟨?_, ?_⟩
  · have h2re : 2 * Complex.re (breuerHallWitness * cIntBiMat).trace =
        Complex.re (((2 : ℂ) • breuerHallWitness * cIntBiMat).trace) := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      simp
    conv_rhs at h2re => rw [two_smul_breuerHallWitness, cIntBiMat, htr_pair, h1]
    push_cast at h2re; linarith
  · have htb_comm : (partialTransposeB breuerHallWitness * cIntBiMat).trace =
        (breuerHallWitness * partialTransposeB cIntBiMat).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTransposeB, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    have h2re : 2 * Complex.re (partialTransposeB breuerHallWitness * cIntBiMat).trace =
        Complex.re (((2 : ℂ) • breuerHallWitness * partialTransposeB cIntBiMat).trace) := by
      rw [htb_comm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      simp
    conv_rhs at h2re => rw [two_smul_breuerHallWitness, partialTransposeB_cIntBiMat, htr_pair, h2]
    push_cast at h2re; linarith

/-- Realignment index map on `Fin 16`: `((i, j), (a, b)) ↦ ((i, a), (j, b))`. -/
def realignIdx (p q : Fin 16) : Fin 16 × Fin 16 :=
  (⟨4 * (p.val / 4) + q.val / 4, by omega⟩, ⟨4 * (p.val % 4) + q.val % 4, by omega⟩)

/-- Integer real part of `R(C_int)` on `Fin 16`. -/
def rCintR (p q : Fin 16) : ℤ := cIntR (realignIdx p q).1 (realignIdx p q).2

/-- Integer imaginary part of `R(C_int)` on `Fin 16`. -/
def rCintI (p q : Fin 16) : ℤ := cIntI (realignIdx p q).1 (realignIdx p q).2

lemma realign_cIntBiMat : realign cIntBiMat = intBiMat16 rCintR rCintI := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [realign, cIntBiMat, intBiMat16, rCintR, rCintI, realignIdx, fin4ProdToFin16,
    Equiv.coe_fn_mk, intMatToMat]
  have h1 : (⟨4 * ((4 * i.val + j.val) / 4) + (4 * a.val + b.val) / 4, by omega⟩ : Fin 16) =
      ⟨4 * i.val + a.val, by omega⟩ := Fin.ext (show 4 * ((4 * i.val + j.val) / 4) + (4 * a.val + b.val) / 4 =
        4 * i.val + a.val by omega)
  have h2 : (⟨4 * ((4 * i.val + j.val) % 4) + (4 * a.val + b.val) % 4, by omega⟩ : Fin 16) =
      ⟨4 * j.val + b.val, by omega⟩ := Fin.ext (show 4 * ((4 * i.val + j.val) % 4) + (4 * a.val + b.val) % 4 =
        4 * j.val + b.val by omega)
  rw [h1, h2]

lemma frobSq_intBiMat16 (R I : Fin 16 → Fin 16 → ℤ) :
    Complex.re ((intBiMat16 R I)ᴴ * intBiMat16 R I).trace =
      ((sum16 (fun p => sum16 (fun q => R p q * R p q + I p q * I p q)) : ℤ) : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, intBiMat16,
    Complex.re_sum]
  rw [Finset.sum_comm]
  rw [fin4ProdToFin16.sum_comp (fun p =>
    ∑ q : Fin 4 × Fin 4, Complex.re (star (intMatToMat R I p (fin4ProdToFin16 q)) *
      intMatToMat R I p (fin4ProdToFin16 q)))]
  simp only [sum16_eq_finset_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fin4ProdToFin16.sum_comp (fun q => Complex.re (star (intMatToMat R I p q) * intMatToMat R I p q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [intMatToMat, Complex.star_def, map_add, map_mul, map_intCast, Complex.conj_I,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, Int.cast_add, Int.cast_mul]
  ring

lemma intBiMat16_mul (AR AI BR BI : Fin 16 → Fin 16 → ℤ) :
    intBiMat16 AR AI * intBiMat16 BR BI =
      intBiMat16
        (fun p q => sum16 (fun k => AR p k * BR k q - AI p k * BI k q))
        (fun p q => sum16 (fun k => AR p k * BI k q + AI p k * BR k q)) := by
  ext p q
  simp only [Matrix.mul_apply, intBiMat16]
  rw [fin4ProdToFin16.sum_comp (fun k =>
    intMatToMat AR AI (fin4ProdToFin16 p) k * intMatToMat BR BI k (fin4ProdToFin16 q))]
  simp only [intMatToMat, sum16_eq_finset_sum]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring_nf; simp [Complex.I_sq]; ring

lemma nuclearNorm_rsmul_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : 0 ≤ c) (A : Matrix m n ℂ) :
    nuclearNorm ((c : ℂ) • A) = c * nuclearNorm A := by
  unfold nuclearNorm
  have htr_hermFunc : ∀ (M : Matrix n n ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ),
      (hermFunc M hM f).trace = ∑ i : n, (f (hM.eigenvalues i) : ℂ) := by
    intro M hM f
    unfold hermFunc
    rw [Matrix.trace_mul_cycle]
    have hUU : (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hM.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
    rw [hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have hmat : ((c : ℂ) • A)ᴴ * ((c : ℂ) • A) = ((c ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [sq, Complex.ofReal_mul]
  have h1 : ∑ i : n, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self ((c : ℂ) • A)).eigenvalues i) =
      Complex.re (hermFunc (((c : ℂ) • A)ᴴ * ((c : ℂ) • A))
        (Matrix.isHermitian_conjTranspose_mul_self _) Real.sqrt).trace := by
    rw [htr_hermFunc, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by simp
  have h2 : ∑ i : n, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i) =
      Complex.re (hermFunc (Aᴴ * A) (Matrix.isHermitian_conjTranspose_mul_self A) Real.sqrt).trace := by
    rw [htr_hermFunc, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [h1, h2]
  -- Uniqueness of PSD square root: `(c • √(Aᴴ A))² = c² (Aᴴ A) = ((c A)ᴴ (c A))`!
  let S1 := hermFunc (((c : ℂ) • A)ᴴ * ((c : ℂ) • A))
    (Matrix.isHermitian_conjTranspose_mul_self _) Real.sqrt
  let S2 := (c : ℂ) • hermFunc (Aᴴ * A) (Matrix.isHermitian_conjTranspose_mul_self A) Real.sqrt
  have hS1_psd : S1.PosSemidef := hermFunc_posSemidef _ _ fun _ => Real.sqrt_nonneg _
  have hS2_psd : S2.PosSemidef := posSemidef_real_smul hc
    (hermFunc_posSemidef _ _ fun _ => Real.sqrt_nonneg _)
  have hS1_sq : S1 * S1 = ((c : ℂ) • A)ᴴ * ((c : ℂ) • A) := by
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self ((c : ℂ) • A)
    simpa [S1, psdSqrt] using psdSqrt_mul_self _ hpsd
  have hS2_sq : S2 * S2 = ((c : ℂ) • A)ᴴ * ((c : ℂ) • A) := by
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self A
    have hsq : hermFunc (Aᴴ * A) (Matrix.isHermitian_conjTranspose_mul_self A) Real.sqrt *
        hermFunc (Aᴴ * A) (Matrix.isHermitian_conjTranspose_mul_self A) Real.sqrt = Aᴴ * A :=
      psdSqrt_mul_self _ hpsd
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, hmat]
    congr 1; simp [sq, Complex.ofReal_mul]
  have hS1_eq_S2_tr : Complex.re S1.trace =
      c * Complex.re (hermFunc (Aᴴ * A) (Matrix.isHermitian_conjTranspose_mul_self A) Real.sqrt).trace := by
    have hvec : S1 = S2 := by
      have heig : ∀ (μ : ℝ) (u : n → ℂ), 0 ≤ μ → S1 *ᵥ u = (μ : ℂ) • u → S2 *ᵥ u = (μ : ℂ) • u := by
        intro μ u hμ hu
        have hS2sq_u : (S2 * S2) *ᵥ u = ((μ ^ 2 : ℝ) : ℂ) • u := by
          rw [hS2_sq, ← hS1_sq, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul, hu, smul_smul]
          congr 1; simp [sq, Complex.ofReal_mul]
        let w : n → ℂ := S2 *ᵥ u - (μ : ℂ) • u
        have hprod : S2 *ᵥ w + (μ : ℂ) • w = 0 := by
          dsimp only [w]
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hS2sq_u, Matrix.mulVec_smul, smul_sub, smul_smul]
          have : (μ : ℂ) * (μ : ℂ) = ((μ ^ 2 : ℝ) : ℂ) := by simp [sq, Complex.ofReal_mul]
          rw [this]; abel
        have hq : Complex.re (star w ⬝ᵥ (S2 *ᵥ w)) + μ * ∑ i : n, Complex.normSq (w i) = 0 := by
          have h0 := congrArg (fun z => Complex.re (star w ⬝ᵥ z)) hprod
          rw [dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
            dotProduct_zero, Complex.zero_re] at h0
          have hnorm : Complex.re ((μ : ℂ) * (star w ⬝ᵥ w)) = μ * ∑ i : n, Complex.normSq (w i) := by
            have hww : star w ⬝ᵥ w = ((∑ i : n, Complex.normSq (w i) : ℝ) : ℂ) := by
              simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun i _ => by
                rw [mul_comm, Complex.star_def, Complex.mul_conj]
            rw [hww, ← Complex.ofReal_mul, Complex.ofReal_re]
          linarith
        have hq1 : 0 ≤ Complex.re (star w ⬝ᵥ (S2 *ᵥ w)) := by
          simpa only [RCLike.re_to_complex] using hS2_psd.re_dotProduct_nonneg w
        have hq2 : 0 ≤ μ * ∑ i : n, Complex.normSq (w i) :=
          mul_nonneg hμ (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
        have hS2w0 : S2 *ᵥ w = 0 := by
          have hre0 : Complex.re (star w ⬝ᵥ (S2 *ᵥ w)) = 0 := by linarith
          have hc0 : star w ⬝ᵥ (S2 *ᵥ w) = 0 := by
            rw [← posSemidef_re_dotProduct_eq_dotProduct hS2_psd.isHermitian w, hre0]; simp
          exact (posSemidef_mulVec_eq_zero_iff hS2_psd w).mp hc0
        rcases eq_or_lt_of_le hμ with rfl | hμ_pos
        · have hnorm0 : star (S2 *ᵥ u) ⬝ᵥ (S2 *ᵥ u) = 0 := by
            calc
              star (S2 *ᵥ u) ⬝ᵥ (S2 *ᵥ u) = (star u ᵥ* S2ᴴ) ⬝ᵥ (S2 *ᵥ u) := by rw [Matrix.star_mulVec]
              _ = star u ⬝ᵥ ((S2 * S2) *ᵥ u) := by
                    rw [hS2_psd.isHermitian.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
              _ = 0 := by rw [hS2sq_u]; simp
          have hsum0 : ∑ i : n, Complex.normSq ((S2 *ᵥ u) i) = 0 := by
            have := congrArg Complex.re hnorm0
            simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at this
            convert this using 1
            refine Finset.sum_congr rfl fun i _ => by
              simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
                Complex.normSq_apply]; ring
          ext i
          have hi0 : Complex.normSq ((S2 *ᵥ u) i) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp
              hsum0 i (Finset.mem_univ i)
          simpa using Complex.normSq_eq_zero.mp hi0
        · rw [hS2w0, zero_add] at hprod
          have hw0 : w = 0 := (smul_eq_zero.mp hprod).resolve_left (by exact_mod_cast ne_of_gt hμ_pos)
          exact sub_eq_zero.mp hw0
      let U := (hS1_psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
      have hcol : ∀ j : n, S1 *ᵥ (fun i => U i j) =
          (hS1_psd.isHermitian.eigenvalues j : ℂ) • (fun i => U i j) := by
        intro j
        have hspec := hS1_psd.isHermitian.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hspec
        have hUU : Uᴴ * U = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hS1_psd.isHermitian.eigenvectorUnitary
        have hSU : S1 * U = U * Matrix.diagonal (fun k => (hS1_psd.isHermitian.eigenvalues k : ℂ)) := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
          have h1 : (hS1_psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ * U = 1 := hUU
          rw [h1, Matrix.mul_one]
          rfl
        ext i
        have hent := congrFun (congrFun hSU i) j
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
          Pi.smul_apply, smul_eq_mul] at hent ⊢
        rw [hent, Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hS12U : S1 * U = S2 * U := by
        ext i j
        have h2 := congrFun (heig _ _ (hS1_psd.eigenvalues_nonneg j) (hcol j)) i
        have h1 := congrFun (hcol j) i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1.trans h2.symm
      have hUU' : U * Uᴴ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hS1_psd.isHermitian.eigenvectorUnitary
      calc S1 = S1 * (U * Uᴴ) := by rw [hUU', Matrix.mul_one]
        _ = (S1 * U) * Uᴴ := by rw [Matrix.mul_assoc]
        _ = (S2 * U) * Uᴴ := by rw [hS12U]
        _ = S2 * (U * Uᴴ) := by rw [Matrix.mul_assoc]
        _ = S2 := by rw [hUU', Matrix.mul_one]
    rw [hvec]; simp [S2, Matrix.trace_smul]
  exact hS1_eq_S2_tr

/-- Pure-kernel certification that `C_int / 80034` strictly escapes CCNR (`ccnrNorm < 1`). -/
theorem cIntBiMat_escapes_CCNR : ccnrNorm ((80034 : ℂ)⁻¹ • cIntBiMat) < 1 := by
  have hX2 : sum16 (fun p => sum16 (fun q => xCcnrR p q * xCcnrR p q + xCcnrI p q * xCcnrI p q)) =
      67527 := by decide
  have hY2 : sum16 (fun p => sum16 (fun q => yCcnrR p q * yCcnrR p q + yCcnrI p q * yCcnrI p q)) =
      67801 := by decide
  have hE2 : sum16 (fun p => sum16 (fun q =>
      (rCintR p q - sum16 (fun k => xCcnrR p k * yCcnrR k q - xCcnrI p k * yCcnrI k q)) ^ 2 +
      (rCintI p q - sum16 (fun k => xCcnrR p k * yCcnrI k q + xCcnrI p k * yCcnrR k q)) ^ 2)) =
      260212 := by decide
  have hbound := nuclearNorm_le_frob_mul_add_err (realign cIntBiMat)
    (intBiMat16 xCcnrR xCcnrI) (intBiMat16 yCcnrR yCcnrI)
  rw [realign_cIntBiMat, frobSq_intBiMat16, frobSq_intBiMat16, intBiMat16_mul] at hbound
  have hsub : intBiMat16 rCintR rCintI -
      intBiMat16 (fun p q => sum16 (fun k => xCcnrR p k * yCcnrR k q - xCcnrI p k * yCcnrI k q))
        (fun p q => sum16 (fun k => xCcnrR p k * yCcnrI k q + xCcnrI p k * yCcnrR k q)) =
      intBiMat16 (fun p q => rCintR p q - sum16 (fun k => xCcnrR p k * yCcnrR k q - xCcnrI p k * yCcnrI k q))
        (fun p q => rCintI p q - sum16 (fun k => xCcnrR p k * yCcnrI k q + xCcnrI p k * yCcnrR k q)) := by
    ext p q; simp [intBiMat16, intMatToMat]; ring
  rw [hsub, frobSq_intBiMat16] at hbound
  have hE2' : sum16 (fun p => sum16 (fun q =>
      (rCintR p q - sum16 (fun k => xCcnrR p k * yCcnrR k q - xCcnrI p k * yCcnrI k q)) *
      (rCintR p q - sum16 (fun k => xCcnrR p k * yCcnrR k q - xCcnrI p k * yCcnrI k q)) +
      (rCintI p q - sum16 (fun k => xCcnrR p k * yCcnrI k q + xCcnrI p k * yCcnrR k q)) *
      (rCintI p q - sum16 (fun k => xCcnrR p k * yCcnrI k q + xCcnrI p k * yCcnrR k q)))) =
      260212 := by simpa only [sq] using hE2
  rw [hX2, hY2, hE2'] at hbound
  have hcard16 : (Fintype.card (Fin 4 × Fin 4) : ℝ) = 16 := by norm_num
  rw [hcard16] at hbound
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt16] at hbound
  -- `√67527 * √67801 + 4 * √260212 ≤ (67527 + 67801)/2 + 4 * 511 = 69708 < 80034`.
  have hnum : Real.sqrt (67527 : ℝ) * Real.sqrt (67801 : ℝ) + 4 * Real.sqrt (260212 : ℝ) < 80034 := by
    have h1 : Real.sqrt (67527 : ℝ) * Real.sqrt (67801 : ℝ) ≤ (67527 + 67801 : ℝ) / 2 := by
      nlinarith [sq_nonneg (Real.sqrt (67527 : ℝ) - Real.sqrt (67801 : ℝ)),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 67527),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 67801)]
    have h2 : Real.sqrt (260212 : ℝ) ≤ 511 := by
      have hsq : Real.sqrt (260212 : ℝ) ^ 2 ≤ (511 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (260212 : ℝ)]
    linarith
  have hlt : nuclearNorm (realign cIntBiMat) < 80034 := by
    rw [realign_cIntBiMat]; norm_num at hbound; linarith
  have hscale : ccnrNorm ((80034 : ℂ)⁻¹ • cIntBiMat) = (80034 : ℝ)⁻¹ * nuclearNorm (realign cIntBiMat) := by
    unfold ccnrNorm
    have hrealign_smul : realign ((80034 : ℂ)⁻¹ • cIntBiMat) =
        (((80034 : ℝ)⁻¹ : ℝ) : ℂ) • realign cIntBiMat := by
      ext ⟨i, j⟩ ⟨a, b⟩; simp [realign]
    rw [hrealign_smul, nuclearNorm_rsmul_nonneg (by norm_num)]
  rw [hscale]
  rw [inv_mul_lt_iff₀ (by norm_num)]
  linarith

/-- Integer real part of `D_int = 80034 C_int - F₀ ⊗ G₀` on `Fin 16`. -/
def dCmcR (p q : Fin 16) : ℤ :=
  let i : Fin 4 := ⟨p.val / 4, by omega⟩
  let a : Fin 4 := ⟨p.val % 4, by omega⟩
  let j : Fin 4 := ⟨q.val / 4, by omega⟩
  let b : Fin 4 := ⟨q.val % 4, by omega⟩
  80034 * cIntR p q - (f0IntR i j * g0IntR a b - f0IntI i j * g0IntI a b)

/-- Integer imaginary part of `D_int = 80034 C_int - F₀ ⊗ G₀` on `Fin 16`. -/
def dCmcI (p q : Fin 16) : ℤ :=
  let i : Fin 4 := ⟨p.val / 4, by omega⟩
  let a : Fin 4 := ⟨p.val % 4, by omega⟩
  let j : Fin 4 := ⟨q.val / 4, by omega⟩
  let b : Fin 4 := ⟨q.val % 4, by omega⟩
  80034 * cIntI p q - (f0IntR i j * g0IntI a b + f0IntI i j * g0IntR a b)

/-- Integer real part of `R(D_int)` on `Fin 16`. -/
def rDcmcR (p q : Fin 16) : ℤ := dCmcR (realignIdx p q).1 (realignIdx p q).2

/-- Integer imaginary part of `R(D_int)` on `Fin 16`. -/
def rDcmcI (p q : Fin 16) : ℤ := dCmcI (realignIdx p q).1 (realignIdx p q).2

private lemma hXm2_cert :
    sum16 (fun p => sum16 (fun q => xCmcR p q * xCmcR p q + xCmcI p q * xCmcI p q)) = 3337 := by
  decide

private lemma hYm2_cert :
    sum16 (fun p => sum16 (fun q => yCmcR p q * yCmcR p q + yCmcI p q * yCmcI p q)) = 3275 := by
  decide

private lemma hEm2_cert :
    sum16 (fun p => sum16 (fun q =>
      (rDcmcR p q - 1000000 * sum16 (fun k => xCmcR p k * yCmcR k q - xCmcI p k * yCmcI k q)) ^ 2 +
      (rDcmcI p q - 1000000 * sum16 (fun k => xCmcR p k * yCmcI k q + xCmcI p k * yCmcR k q)) ^ 2)) =
    12373571397682864 := by
  decide

private lemma hTrF02_cert :
    sum4 (fun i => sum4 (fun j => f0IntR i j * f0IntR j i - f0IntI i j * f0IntI j i)) =
      1601360888 := by
  decide

private lemma hTrG02_cert :
    sum4 (fun i => sum4 (fun j => g0IntR i j * g0IntR j i - g0IntI i j * g0IntI j i)) =
      2904180772 := by
  decide

/-- Pure-kernel certification that `C_int / 80034` strictly escapes CMC (`cmcVal < 0`). -/
theorem cIntBiMat_escapes_CMC : cmcVal ((80034 : ℂ)⁻¹ • cIntBiMat) < 0 := by
  have hXm2 := hXm2_cert
  have hYm2 := hYm2_cert
  have hEm2 := hEm2_cert
  have hTrF02 := hTrF02_cert
  have hTrG02 := hTrG02_cert
  -- Show `D_int = intBiMat16 dCmcR dCmcI` and relate `ρ - ρ_A ⊗ ρ_B = 80034⁻² • D_int`.
  let ρ : BiMat 4 4 := (80034 : ℂ)⁻¹ • cIntBiMat
  have hρA : partialTraceB ρ = (80034 : ℂ)⁻¹ • partialTraceB cIntBiMat := by
    ext i j; simp [ρ, partialTraceB, Finset.mul_sum]
  have hρB : partialTraceA ρ = (80034 : ℂ)⁻¹ • partialTraceA cIntBiMat := by
    ext a b; simp [ρ, partialTraceA, Finset.mul_sum]
  let Dint : BiMat 4 4 := (80034 : ℂ) • cIntBiMat - kron (partialTraceB cIntBiMat) (partialTraceA cIntBiMat)
  have hDint_eq : Dint = intBiMat16 dCmcR dCmcI := by
    have hF0 : partialTraceB cIntBiMat = intMatToMat f0IntR f0IntI := by
      have h := stateF0_cInt_eq
      simpa [stateF0, tildeState, kron_one_one] using h
    rw [show Dint = (80034 : ℂ) • cIntBiMat - kron (partialTraceB cIntBiMat) (partialTraceA cIntBiMat) from rfl,
      hF0, partialTraceA_cInt_eq]
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, cIntBiMat, intBiMat16,
      fin4ProdToFin16, Equiv.coe_fn_mk, kron, kronRect, Matrix.kroneckerMap_apply, intMatToMat,
      dCmcR, dCmcI]
    have hi : (⟨(4 * i.val + a.val) / 4, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
    have ha : (⟨(4 * i.val + a.val) % 4, by omega⟩ : Fin 4) = a := Fin.ext (by dsimp; omega)
    have hj : (⟨(4 * j.val + b.val) / 4, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp; omega)
    have hb : (⟨(4 * j.val + b.val) % 4, by omega⟩ : Fin 4) = b := Fin.ext (by dsimp; omega)
    rw [hi, ha, hj, hb]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  have hrealign_D : realign Dint = intBiMat16 rDcmcR rDcmcI := by
    rw [hDint_eq]
    ext ⟨i, j⟩ ⟨a, b⟩
    simp only [realign, intBiMat16, rDcmcR, rDcmcI, realignIdx, fin4ProdToFin16, Equiv.coe_fn_mk,
      intMatToMat]
    have h1 : (⟨4 * ((4 * i.val + j.val) / 4) + (4 * a.val + b.val) / 4, by omega⟩ : Fin 16) =
        ⟨4 * i.val + a.val, by omega⟩ := Fin.ext (show 4 * ((4 * i.val + j.val) / 4) + (4 * a.val + b.val) / 4 =
          4 * i.val + a.val by omega)
    have h2 : (⟨4 * ((4 * i.val + j.val) % 4) + (4 * a.val + b.val) % 4, by omega⟩ : Fin 16) =
        ⟨4 * j.val + b.val, by omega⟩ := Fin.ext (show 4 * ((4 * i.val + j.val) % 4) + (4 * a.val + b.val) % 4 =
          4 * j.val + b.val by omega)
    rw [h1, h2]
  have hdiff_scale : ρ - kron (partialTraceB ρ) (partialTraceA ρ) =
      (((80034 : ℝ) ^ 2)⁻¹ : ℂ) • Dint := by
    rw [hρA, hρB, kron_smul_left, kron_smul_right, smul_smul]
    ext p q
    simp only [ρ, Dint, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hccnr_scale : ccnrNorm (ρ - kron (partialTraceB ρ) (partialTraceA ρ)) =
      ((80034 : ℝ) ^ 2)⁻¹ * nuclearNorm (realign Dint) := by
    unfold ccnrNorm
    have hrealign_smul : realign (ρ - kron (partialTraceB ρ) (partialTraceA ρ)) =
        ((((80034 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • realign Dint := by
      rw [hdiff_scale]; ext ⟨i, j⟩ ⟨a, b⟩; simp [realign]
    rw [hrealign_smul, nuclearNorm_rsmul_nonneg (by positivity)]
  -- Bound `nuclearNorm (realign Dint)` with `X = 1000 • X_cmc`, `Y = 1000 • Y_cmc`.
  let Xm : BiMat 4 4 := intBiMat16 (fun p q => 1000 * xCmcR p q) (fun p q => 1000 * xCmcI p q)
  let Ym : BiMat 4 4 := intBiMat16 (fun p q => 1000 * yCmcR p q) (fun p q => 1000 * yCmcI p q)
  have hbound := nuclearNorm_le_frob_mul_add_err (realign Dint) Xm Ym
  rw [hrealign_D] at hbound
  have hXm_frob : Complex.re (Xmᴴ * Xm).trace = 1000000 * (3337 : ℝ) := by
    rw [frobSq_intBiMat16]
    have h1 : sum16 (fun p => sum16 (fun q =>
        (1000 * xCmcR p q) * (1000 * xCmcR p q) + (1000 * xCmcI p q) * (1000 * xCmcI p q))) =
        1000000 * sum16 (fun p => sum16 (fun q => xCmcR p q * xCmcR p q + xCmcI p q * xCmcI p q)) := by
      simp only [sum16_eq_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [h1, hXm2]; norm_num
  have hYm_frob : Complex.re (Ymᴴ * Ym).trace = 1000000 * (3275 : ℝ) := by
    rw [frobSq_intBiMat16]
    have h1 : sum16 (fun p => sum16 (fun q =>
        (1000 * yCmcR p q) * (1000 * yCmcR p q) + (1000 * yCmcI p q) * (1000 * yCmcI p q))) =
        1000000 * sum16 (fun p => sum16 (fun q => yCmcR p q * yCmcR p q + yCmcI p q * yCmcI p q)) := by
      simp only [sum16_eq_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [h1, hYm2]; norm_num
  have hEm_frob : Complex.re ((intBiMat16 rDcmcR rDcmcI - Xm * Ym)ᴴ *
        (intBiMat16 rDcmcR rDcmcI - Xm * Ym)).trace = (12373571397682864 : ℝ) := by
    have hsub : intBiMat16 rDcmcR rDcmcI - Xm * Ym =
        intBiMat16
          (fun p q => rDcmcR p q - 1000000 * sum16 (fun k => xCmcR p k * yCmcR k q - xCmcI p k * yCmcI k q))
          (fun p q => rDcmcI p q - 1000000 * sum16 (fun k => xCmcR p k * yCmcI k q + xCmcI p k * yCmcR k q)) := by
      dsimp only [Xm, Ym]
      rw [intBiMat16_mul]
      ext p q
      simp only [Matrix.sub_apply, intBiMat16, intMatToMat, sum16_eq_finset_sum]
      push_cast
      have h1 : ∑ k : Fin 16, ((1000 : ℂ) * (xCmcR (fin4ProdToFin16 p) k : ℂ) * ((1000 : ℂ) * (yCmcR k (fin4ProdToFin16 q) : ℂ)) -
          (1000 : ℂ) * (xCmcI (fin4ProdToFin16 p) k : ℂ) * ((1000 : ℂ) * (yCmcI k (fin4ProdToFin16 q) : ℂ))) =
          (1000000 : ℂ) * ∑ k : Fin 16, ((xCmcR (fin4ProdToFin16 p) k : ℂ) * (yCmcR k (fin4ProdToFin16 q) : ℂ) -
            (xCmcI (fin4ProdToFin16 p) k : ℂ) * (yCmcI k (fin4ProdToFin16 q) : ℂ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      have h2 : ∑ k : Fin 16, ((1000 : ℂ) * (xCmcR (fin4ProdToFin16 p) k : ℂ) * ((1000 : ℂ) * (yCmcI k (fin4ProdToFin16 q) : ℂ)) +
          (1000 : ℂ) * (xCmcI (fin4ProdToFin16 p) k : ℂ) * ((1000 : ℂ) * (yCmcR k (fin4ProdToFin16 q) : ℂ))) =
          (1000000 : ℂ) * ∑ k : Fin 16, ((xCmcR (fin4ProdToFin16 p) k : ℂ) * (yCmcI k (fin4ProdToFin16 q) : ℂ) +
            (xCmcI (fin4ProdToFin16 p) k : ℂ) * (yCmcR k (fin4ProdToFin16 q) : ℂ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2]; ring
    rw [hsub, frobSq_intBiMat16]
    have hsq : sum16 (fun p => sum16 (fun q =>
        (rDcmcR p q - 1000000 * sum16 (fun k => xCmcR p k * yCmcR k q - xCmcI p k * yCmcI k q)) *
        (rDcmcR p q - 1000000 * sum16 (fun k => xCmcR p k * yCmcR k q - xCmcI p k * yCmcI k q)) +
        (rDcmcI p q - 1000000 * sum16 (fun k => xCmcR p k * yCmcI k q + xCmcI p k * yCmcR k q)) *
        (rDcmcI p q - 1000000 * sum16 (fun k => xCmcR p k * yCmcI k q + xCmcI p k * yCmcR k q)))) =
        12373571397682864 := by simpa only [sq] using hEm2
    rw [hsq]; norm_num
  rw [hXm_frob, hYm_frob, hEm_frob] at hbound
  have hcard16 : (Fintype.card (Fin 4 × Fin 4) : ℝ) = 16 := by norm_num
  rw [hcard16, show Real.sqrt 16 = 4 from by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hbound
  -- Evaluate `Tr(ρ_A²)` and `Tr(ρ_B²)`.
  have htr_sq4 : ∀ (AR AI : Fin 4 → Fin 4 → ℤ),
      Complex.re (intMatToMat AR AI * intMatToMat AR AI).trace =
        ((sum4 (fun i => sum4 (fun j => AR i j * AR j i - AI i j * AI j i)) : ℤ) : ℝ) := by
    intro AR AI
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, sum4_eq_finset_sum,
      Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [intMatToMat, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, Int.cast_sub, Int.cast_mul]
    ring
  have htrA : Complex.re (partialTraceB ρ * partialTraceB ρ).trace =
      (1601360888 : ℝ) / (80034 : ℝ) ^ 2 := by
    have hF0 : partialTraceB cIntBiMat = intMatToMat f0IntR f0IntI := by
      have h := stateF0_cInt_eq; simpa [stateF0, tildeState, kron_one_one] using h
    rw [hρA, hF0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [show ((80034 : ℂ)⁻¹ * (80034 : ℂ)⁻¹) = ((((80034 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      htr_sq4, hTrF02]
    norm_num
  have htrB : Complex.re (partialTraceA ρ * partialTraceA ρ).trace =
      (2904180772 : ℝ) / (80034 : ℝ) ^ 2 := by
    rw [hρB, partialTraceA_cInt_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul]
    rw [show ((80034 : ℂ)⁻¹ * (80034 : ℂ)⁻¹) = ((((80034 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      htr_sq4, hTrG02]
    norm_num
  -- Numerical comparison: `nuclearNorm (realign Dint) ≤ 3750946240 < √((80034² - 1601360888)(80034² - 2904180772))`.
  have hD_lt : nuclearNorm (realign Dint) <
      Real.sqrt (((80034 : ℝ) ^ 2 - 1601360888) * ((80034 : ℝ) ^ 2 - 2904180772)) := by
    have h1 : Real.sqrt (1000000 * (3337 : ℝ)) * Real.sqrt (1000000 * (3275 : ℝ)) ≤ 3306000000 := by
      nlinarith [sq_nonneg (Real.sqrt (1000000 * (3337 : ℝ)) - Real.sqrt (1000000 * (3275 : ℝ))),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000000 * 3337),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1000000 * 3275)]
    have h2 : Real.sqrt (12373571397682864 : ℝ) ≤ 111236560 := by
      have hsq : Real.sqrt (12373571397682864 : ℝ) ^ 2 ≤ (111236560 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (12373571397682864 : ℝ)]
    have h3 : (3750946240 : ℝ) <
        Real.sqrt (((80034 : ℝ) ^ 2 - 1601360888) * ((80034 : ℝ) ^ 2 - 2904180772)) := by
      have hsq : (3750946240 : ℝ) ^ 2 <
          Real.sqrt (((80034 : ℝ) ^ 2 - 1601360888) * ((80034 : ℝ) ^ 2 - 2904180772)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (((80034 : ℝ) ^ 2 - 1601360888) * ((80034 : ℝ) ^ 2 - 2904180772))]
    rw [hrealign_D]
    linarith
  unfold cmcVal
  change ccnrNorm (ρ - kron (partialTraceB ρ) (partialTraceA ρ)) -
      Real.sqrt ((1 - Complex.re (partialTraceB ρ * partialTraceB ρ).trace) *
        (1 - Complex.re (partialTraceA ρ * partialTraceA ρ).trace)) < 0
  rw [hccnr_scale, htrA, htrB]
  have hrhs_eq : Real.sqrt ((1 - (1601360888 : ℝ) / (80034 : ℝ) ^ 2) *
        (1 - (2904180772 : ℝ) / (80034 : ℝ) ^ 2)) =
      ((80034 : ℝ) ^ 2)⁻¹ *
        Real.sqrt (((80034 : ℝ) ^ 2 - 1601360888) * ((80034 : ℝ) ^ 2 - 2904180772)) := by
    have hfactor : (1 - (1601360888 : ℝ) / (80034 : ℝ) ^ 2) *
        (1 - (2904180772 : ℝ) / (80034 : ℝ) ^ 2) =
        (((80034 : ℝ) ^ 2)⁻¹) ^ 2 *
          (((80034 : ℝ) ^ 2 - 1601360888) * ((80034 : ℝ) ^ 2 - 2904180772)) := by
      field_simp
    rw [hfactor, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hrhs_eq]
  have hpos : (0 : ℝ) < ((80034 : ℝ) ^ 2)⁻¹ := by positivity
  exact sub_neg.mpr (mul_lt_mul_of_pos_left hD_lt hpos)

/-- **Theorem H(2) (Exact Gaussian-integer PPT bound-entangled witness)**:
The explicit `16 × 16` Gaussian-integer operator `C_int = R + i I` (Appendix A, `Tr(C_int) = 80034`)
is strict-interior PPT (`C_int ≻ 0` and `C_int^{T_B} ≻ 0`), strictly violates `S_E ≼ 2 F₀`, is
therefore genuinely bound-entangled (`¬ IsSeparable C_int`), and simultaneously escapes Breuer-Hall
(`Tr(W_BH C_int) = 45497 > 0`, `Tr(W_BH^{T_B} C_int) = 46011 > 0`), CCNR
(`ccnrNorm (C_int / 80034) < 1`), and CMC (`cmcVal (C_int / 80034) < 0`). -/
theorem theoremH_part2_witness :
    cIntBiMat.PosDef ∧
    (partialTransposeB cIntBiMat).PosDef ∧
    cIntBiMat.trace = 80034 ∧
    ¬ LoewnerLE (stateSE cIntBiMat 1 cIntBiMat_posDef.posSemidef) ((2 : ℝ) • stateF0 cIntBiMat 1) ∧
    ¬ IsSeparable cIntBiMat ∧
    0 < Complex.re (breuerHallWitness * cIntBiMat).trace ∧
    0 < Complex.re (partialTransposeB breuerHallWitness * cIntBiMat).trace ∧
    ccnrNorm ((80034 : ℂ)⁻¹ • cIntBiMat) < 1 ∧
    cmcVal ((80034 : ℂ)⁻¹ • cIntBiMat) < 0 := by
  refine ⟨cIntBiMat_posDef, cIntBiMat_TB_posDef, cIntBiMat_trace, cIntBiMat_violates_sp2_bound,
    cIntBiMat_not_separable, ?_, ?_, cIntBiMat_escapes_CCNR, cIntBiMat_escapes_CMC⟩
  · rw [cIntBiMat_escapes_BH.1]; norm_num
  · rw [cIntBiMat_escapes_BH.2]; norm_num

/-! ### Part 4: Example `ex:bt22` - Exact Integer `2 + 2` Block-Transposition Falsification -/

/-- Exact `0/1/2`-entry `2 + 2` block-upper-triangular PPT witness `X_BT` (Example `ex:bt22`). -/
noncomputable def xBT : BiMat 4 4 :=
  let k1 : Fin 4 × Fin 4 → ℂ := fun p => (if p = (0, 0) then 1 else 0) + (if p = (3, 1) then 1 else 0)
  let k2 : Fin 4 × Fin 4 → ℂ := fun p => if p = (0, 1) then 1 else 0
  let m1 : Fin 4 × Fin 4 → ℂ := fun p => (if p = (2, 0) then 1 else 0) + (if p = (3, 3) then 1 else 0)
  let m2 : Fin 4 × Fin 4 → ℂ := fun p => if p = (2, 3) then 1 else 0
  let e30 : Fin 4 × Fin 4 → ℂ := fun p => if p = (3, 0) then 1 else 0
  Matrix.vecMulVec k1 (star k1) + Matrix.vecMulVec k2 (star k2) +
  Matrix.vecMulVec m1 (star m1) + Matrix.vecMulVec m2 (star m2) +
  (2 : ℝ) • Matrix.vecMulVec e30 (star e30)

/-- Cross-block composition `M_QP = C_{C_L ∘ C_R}|_{QP}` on `ℂ^2 ⊗ ℂ^2` (Example `ex:bt22`). -/
def mQP_BT : BiMat 2 2 :=
  fun (i, a) (j, b) =>
    match i.val, a.val, j.val, b.val with
    | 0, 0, 0, 0 => 1
    | 0, 0, 1, 1 => 1
    | 1, 1, 0, 0 => 1
    | 1, 1, 1, 1 => 1
    | 0, 1, 0, 1 => 2
    | _, _, _, _ => 0

/-- **Example `ex:bt22` (Exact integer `2 + 2` Schur-complement falsification)**:
The exact `0/1/2`-entry matrix `X_BT` is PPT (`X_BT ⪰ 0` and `X_BT^{T_B} ⪰ 0`), whereas the
Schur-complement cross-block composition `M_QP` is strictly NPT (`¬ M_QP^{T_B} ⪰ 0`). -/
theorem example_bt22_falsification :
    xBT.PosSemidef ∧ (partialTransposeB xBT).PosSemidef ∧ ¬ (partialTransposeB mQP_BT).PosSemidef := by
  have hrank1 : ∀ v : Fin 4 × Fin 4 → ℂ, (Matrix.vecMulVec v (star v)).PosSemidef := fun v => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext p q; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm], fun x => ?_⟩
    have hval : star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) =
        ((Complex.normSq (∑ p, star (x p) * v p) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      have hfac : ∑ p, ∑ q, star (x p) * (v p * star (v q) * x q) =
          (∑ p, star (x p) * v p) * star (∑ q, star (x q) * v q) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [star_sum, star_mul', star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hfac, Complex.star_def, Complex.mul_conj]
    rw [hval]
    exact complex_ofReal_nonneg (Complex.normSq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · unfold xBT
    exact ((((hrank1 _).add (hrank1 _)).add (hrank1 _)).add (hrank1 _)).add
      (posSemidef_real_smul (by norm_num) (hrank1 _))
  · let u1 : Fin 4 × Fin 4 → ℂ := fun p => if p = (0, 0) then 1 else 0
    let u2 : Fin 4 × Fin 4 → ℂ := fun p => if p = (3, 1) then 1 else 0
    let u3 : Fin 4 × Fin 4 → ℂ := fun p => (if p = (0, 1) then 1 else 0) + (if p = (3, 0) then 1 else 0)
    let u4 : Fin 4 × Fin 4 → ℂ := fun p => if p = (2, 0) then 1 else 0
    let u5 : Fin 4 × Fin 4 → ℂ := fun p => if p = (3, 3) then 1 else 0
    let u6 : Fin 4 × Fin 4 → ℂ := fun p => (if p = (2, 3) then 1 else 0) + (if p = (3, 0) then 1 else 0)
    have htb_eq : partialTransposeB xBT =
        Matrix.vecMulVec u1 (star u1) + Matrix.vecMulVec u2 (star u2) +
        Matrix.vecMulVec u3 (star u3) + Matrix.vecMulVec u4 (star u4) +
        Matrix.vecMulVec u5 (star u5) + Matrix.vecMulVec u6 (star u6) := by
      have hstar_mul : ∀ (x y u v : Fin 4),
          star ((if x = u then (1 : ℂ) else 0) * (if y = v then 1 else 0)) =
            (if x = u then 1 else 0) * (if y = v then 1 else 0) := by
        intro x y u v; by_cases h1 : x = u <;> by_cases h2 : y = v <;> simp [h1, h2]
      have hpair : ∀ (x y u v : Fin 4),
          (if (x, y) = (u, v) then (1 : ℂ) else 0) =
            (if x = u then 1 else 0) * (if y = v then 1 else 0) := by
        intro x y u v; by_cases h1 : x = u <;> by_cases h2 : y = v <;> simp [h1, h2]
      have hpoly : ∀ (x0 x1 y0 y1 z0 z1 w0 w1 : ℂ),
          (x0 * w0 + x1 * w1) * (y0 * z0 + y1 * z1) + x0 * w1 * (y0 * z1) + x1 * w0 * (y1 * z0) =
          x0 * z0 * (y0 * w0) + x1 * z1 * (y1 * w1) + (x0 * z1 + x1 * z0) * (y0 * w1 + y1 * w0) := by
        intro x0 x1 y0 y1 z0 z1 w0 w1; ring
      have hcomb : ∀ (a0 a1 a3 b0 b1 b3 i0 i2 i3 j0 j2 j3 : ℂ),
          (i0 * b0 + i3 * b1) * (j0 * a0 + j3 * a1) + i0 * b1 * (j0 * a1) +
          (i2 * b0 + i3 * b3) * (j2 * a0 + j3 * a3) + i2 * b3 * (j2 * a3) +
          (2 : ℂ) * (i3 * b0 * (j3 * a0)) =
          i0 * a0 * (j0 * b0) + i3 * a1 * (j3 * b1) + (i0 * a1 + i3 * a0) * (j0 * b1 + j3 * b0) +
          i2 * a0 * (j2 * b0) + i3 * a3 * (j3 * b3) + (i2 * a3 + i3 * a0) * (j2 * b3 + j3 * b0) := by
        intro a0 a1 a3 b0 b1 b3 i0 i2 i3 j0 j2 j3
        have h1 := hpoly i0 i3 j0 j3 a0 a1 b0 b1
        have h2 := hpoly i2 i3 j2 j3 a0 a3 b0 b3
        linear_combination h1 + h2
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [partialTransposeB, xBT, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        Matrix.vecMulVec_apply, Pi.star_apply, star_add, u1, u2, u3, u4, u5, u6, hpair, hstar_mul]
      rw [show ((2 : ℝ) : ℂ) = 2 by norm_num]
      exact hcomb (if a = 0 then 1 else 0) (if a = 1 then 1 else 0) (if a = 3 then 1 else 0)
        (if b = 0 then 1 else 0) (if b = 1 then 1 else 0) (if b = 3 then 1 else 0)
        (if i = 0 then 1 else 0) (if i = 2 then 1 else 0) (if i = 3 then 1 else 0)
        (if j = 0 then 1 else 0) (if j = 2 then 1 else 0) (if j = 3 then 1 else 0)
    rw [htb_eq]
    exact (((((hrank1 _).add (hrank1 _)).add (hrank1 _)).add (hrank1 _)).add (hrank1 _)).add
      (hrank1 _)
  · intro hpsd
    -- Witness vector `(0, 1, -3, 0)` gives quadratic form `2 * 1² + 2 * 1 * (-3) = -4 < 0`!
    let v : Fin 2 × Fin 2 → ℂ := fun p =>
      if p = (0, 1) then 1 else if p = (1, 0) then (-3 : ℂ) else 0
    have hnn := hpsd.re_dotProduct_nonneg v
    simp only [RCLike.re_to_complex] at hnn
    have hval : star v ⬝ᵥ (partialTransposeB mQP_BT *ᵥ v) = (-4 : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        partialTransposeB, mQP_BT, v]
      norm_num
    rw [hval] at hnn
    norm_num at hnn

end ChristandlPPT2
