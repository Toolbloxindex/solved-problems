module

public import ChristandlPPT2.CliffordSp2

/-!
# Lemma 1: Singular-Marginal Clifford Matrix-Ball Inequality and PPT Spin-Factor Symmetrization

This module proves:
- `lemma1_clifford_ball` (Lemma 1 of the manuscript): if `F₀ ⊗ I_4 + ∑_{k=1}^5 F_k ⊗ γ_k ⪰ 0`
  with Hermitian `F₀, F_k`, then `F₀ ⪰ 0`, `ker(F₀) ⊆ ker(F_k)`, and `∑_k F_k F₀⁺ F_k ≼ F₀`,
  via spectral range compression and the 4-line Stinespring isometry argument.
- `ppt_ker_inclusions_left`, `ppt_ker_inclusions_right`, `ppt_SF_le_F0`, `ppt_SG_le_G0`:
  the common Section 3.1 PPT spin-factor symmetrization bounds `S_F(T) ≼ F₀(T)` and `S_G(T) ≼ G₀(T)`.
-/

@[expose] public section

namespace ChristandlPPT2

open scoped Matrix BigOperators ComplexOrder

/-- Helper: trace of any product of three Clifford gamma matrices vanishes. -/
lemma gamma_triple_trace_zero (k i j : Fin 5) :
    (gamma k * (gamma i * gamma j)).trace = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [gamma_sq, Matrix.mul_one]
    exact gamma_trace_zero k
  · -- Find the `a : Fin 10` matching `{i, j}` so `gamma i * gamma j = ± i L_a`.
    have hex : ∃ a : Fin 10, (sp2Pair a = (i, j) ∨ sp2Pair a = (j, i)) := by
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | exact ⟨0, by decide⟩
        | exact ⟨1, by decide⟩
        | exact ⟨2, by decide⟩
        | exact ⟨3, by decide⟩
        | exact ⟨4, by decide⟩
        | exact ⟨5, by decide⟩
        | exact ⟨6, by decide⟩
        | exact ⟨7, by decide⟩
        | exact ⟨8, by decide⟩
        | exact ⟨9, by decide⟩
    rcases hex with ⟨a, ha | ha⟩
    · have hL : gamma i * gamma j = Complex.I • Lgen a := by
        unfold Lgen
        rw [ha, smul_smul]
        have hI : Complex.I * (-Complex.I) = 1 := by simp
        rw [hI, one_smul]
      rw [hL, Matrix.mul_smul, Matrix.trace_smul, gamma_mul_Lgen_trace_zero k a, smul_zero]
    · have hanti : gamma i * gamma j = -(gamma j * gamma i) :=
        eq_neg_of_add_eq_zero_left (gamma_anticomm hij)
      have hL : gamma j * gamma i = Complex.I • Lgen a := by
        unfold Lgen
        rw [ha, smul_smul]
        have hI : Complex.I * (-Complex.I) = 1 := by simp
        rw [hI, one_smul]
      rw [hanti, hL, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul,
        gamma_mul_Lgen_trace_zero k a, smul_zero, neg_zero]

/-- Helper: `Tr(γ_i γ_j) = 4 δ_{ij}`. -/
lemma gamma_mul_trace (i j : Fin 5) :
    (gamma i * gamma j).trace = if i = j then 4 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, gamma_sq]; simp [Matrix.trace_one]
  · rw [ite_eq_right hij]; exact gamma_mul_trace_zero hij

/-- **Lemma 1 (Singular-marginal Clifford matrix-ball inequality)**:
If `F₀, F₁, ..., F₅ ∈ Herm(M_d(ℂ))` satisfy `F₀ ⊗ I_4 + ∑_{k=1}^5 F_k ⊗ γ_k ⪰ 0`, then
`F₀ ⪰ 0`, `ker(F₀) ⊆ ker(F_k)` for all `k`, and `∑_{k=1}^5 F_k F₀⁺ F_k ≼ F₀`. -/
theorem lemma1_clifford_ball {d : ℕ}
    (F₀ : Mat d) (F : Fin 5 → Mat d)
    (_hH0 : F₀.IsHermitian) (hHk : ∀ k, (F k).IsHermitian)
    (hρ : (kron F₀ 1 + ∑ k : Fin 5, kron (F k) (gamma k)).PosSemidef) :
    ∃ hF0 : F₀.PosSemidef,
      (∀ k v, F₀ *ᵥ v = 0 → F k *ᵥ v = 0) ∧
      LoewnerLE (∑ k : Fin 5, F k * psdPinv F₀ hF0 * F k) F₀ := by
  set ρ : BiMat d 4 := kron F₀ 1 + ∑ k : Fin 5, kron (F k) (gamma k)
  -- Step 1: `Tr_B(ρ) = 4 • F₀`, so `F₀ ⪰ 0`.
  have htrB : partialTraceB ρ = (4 : ℝ) • F₀ := by
    rw [partialTraceB_add, partialTraceB_kron, partialTraceB_sum]
    have hsum0 : ∑ k : Fin 5, partialTraceB (kron (F k) (gamma k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [partialTraceB_kron, gamma_trace_zero k, zero_smul]
    rw [hsum0, add_zero]
    ext i j
    simp [Matrix.trace_one, Complex.real_smul]
  have hF0 : F₀.PosSemidef := by
    have h4 : ((4 : ℝ) • F₀).PosSemidef := htrB ▸ partialTraceB_posSemidef hρ
    have heq : F₀ = ((1 / 4 : ℝ) • ((4 : ℝ) • F₀)) := by
      rw [smul_smul]; norm_num
    rw [heq]
    exact posSemidef_real_smul (by norm_num) h4
  -- Step 2: Kernel inclusion `ker(F₀) ⊆ ker(F_k)`.
  have hker : ∀ k v, F₀ *ᵥ v = 0 → F k *ᵥ v = 0 := by
    intro k v hv
    let em : Fin 4 → Fin d × Fin 4 → ℂ := fun m p => if p.2 = m then v p.1 else 0
    have hsum_zero : ∑ m : Fin 4, Complex.re (star (em m) ⬝ᵥ (ρ *ᵥ em m)) = 0 := by
      have hsum_eq : ∑ m : Fin 4, star (em m) ⬝ᵥ (ρ *ᵥ em m) =
          star v ⬝ᵥ (partialTraceB ρ *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, partialTraceB, Pi.star_apply, Fintype.sum_prod_type, em]
        have hterm : ∀ m : Fin 4,
            ∑ i : Fin d, ∑ b : Fin 4,
              star (if b = m then v i else 0) *
                ∑ j : Fin d, ∑ c : Fin 4, ρ (i, b) (j, c) * (if c = m then v j else 0) =
            ∑ i : Fin d, star (v i) * ∑ j : Fin d, ρ (i, m) (j, m) * v j := by
          intro m
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single m]
            · simp
            · intro c _ hcm; simp [hcm]
            · intro hm; exact absurd (Finset.mem_univ m) hm
          · intro b _ hbm; simp [hbm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        simp_rw [hterm]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [← Complex.re_sum, hsum_eq, htrB, Matrix.smul_mulVec, hv, smul_zero,
        dotProduct_zero, Complex.zero_re]
    have hρ_em : ∀ m : Fin 4, ρ *ᵥ em m = 0 := by
      intro m
      have hre0 : Complex.re (star (em m) ⬝ᵥ (ρ *ᵥ em m)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hρ.re_dotProduct_nonneg (em a)).mp
          hsum_zero m (Finset.mem_univ m)
      have h0 : star (em m) ⬝ᵥ (ρ *ᵥ em m) = 0 := by
        rw [← posSemidef_re_dotProduct_eq_dotProduct hρ.isHermitian (em m), hre0]
        simp
      exact (posSemidef_mulVec_eq_zero_iff hρ (em m)).mp h0
    ext w
    have hmat0 : ∑ l : Fin 5, ((F l *ᵥ v) w) • gamma l = (0 : Mat 4) := by
      ext x m
      have hent := congrFun (hρ_em m) (w, x)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, em, ρ, Matrix.add_apply,
        Matrix.sum_apply, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Pi.zero_apply] at hent
      have hsimp : ∑ j : Fin d, ∑ c : Fin 4,
          (F₀ w j * (if x = c then (1 : ℂ) else 0) + ∑ l : Fin 5, F l w j * gamma l x c) *
            (if c = m then v j else 0) =
          (F₀ *ᵥ v) w * (if x = m then (1 : ℂ) else 0) +
            ∑ l : Fin 5, (F l *ᵥ v) w * gamma l x m := by
        have h1 : ∀ j : Fin d,
            ∑ c : Fin 4,
              (F₀ w j * (if x = c then (1 : ℂ) else 0) + ∑ l : Fin 5, F l w j * gamma l x c) *
                (if c = m then v j else 0) =
            (F₀ w j * v j) * (if x = m then (1 : ℂ) else 0) +
              ∑ l : Fin 5, (F l w j * v j) * gamma l x m := by
          intro j
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte, add_mul, Finset.sum_mul]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun l _ => by ring
          · intro c _ hcm; simp [hcm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_mul]; rfl
      rw [hsimp, hv, Pi.zero_apply, zero_mul, zero_add] at hent
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hent
    have htr := congrArg (fun M : Mat 4 => (M * gamma k).trace) hmat0
    simp only [Matrix.zero_mul, Matrix.trace_zero, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, gamma_mul_trace] at htr
    rw [Finset.sum_eq_single k] at htr
    · simp only [↓reduceIte] at htr
      exact (mul_eq_zero.mp htr).resolve_right (by norm_num)
    · intro l _ hlk; simp [hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  refine ⟨hF0, hker, ?_⟩
  -- Step 3: Spectral range compression onto `Fin r`, `r := psdRank F₀ hF0`.
  set r := psdRank F₀ hF0
  set U₀ : Matrix (Fin d) (Fin r) ℂ := psdRangeIso F₀ hF0
  set S : Mat r := psdRangeSqrt F₀ hF0
  set Si : Mat r := psdRangeInvSqrt F₀ hF0
  have hSi_H : Siᴴ = Si := (psdRangeInvSqrt_isHermitian F₀ hF0).eq
  have hS_H : Sᴴ = S := (psdRangeSqrt_isHermitian F₀ hF0).eq
  let F_tilde : Fin 5 → Mat r := fun k => Si * (U₀ᴴ * F k * U₀) * Si
  have hFt_H : ∀ k, (F_tilde k).IsHermitian := by
    intro k
    change (Si * (U₀ᴴ * F k * U₀) * Si)ᴴ = Si * (U₀ᴴ * F k * U₀) * Si
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSi_H, (hHk k).eq,
      Matrix.mul_assoc]
  -- Whitened PSD state `ρ_tilde = I_r ⊗ I_4 + ∑_k F_tilde_k ⊗ γ_k`.
  let ρ_tilde : BiMat r 4 := kron (1 : Mat r) (1 : Mat 4) + ∑ k : Fin 5, kron (F_tilde k) (gamma k)
  have hρ_tilde_eq : ρ_tilde = kronRect (Si * U₀ᴴ) (1 : Mat 4) * ρ * (kronRect (Si * U₀ᴴ) (1 : Mat 4))ᴴ := by
    have h1H : (1 : Mat 4)ᴴ = 1 := Matrix.conjTranspose_one
    have hconj : (kronRect (Si * U₀ᴴ) (1 : Mat 4))ᴴ = kronRect (U₀ * Si) (1 : Mat 4) := by
      rw [kronRect_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSi_H, h1H]
    rw [hconj]
    dsimp only [ρ_tilde, ρ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    · simp only [kron, kronRect_mul, Matrix.mul_one]
      rw [psdRange_whitened_eq_one F₀ hF0]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [kron, kronRect_mul, Matrix.one_mul, Matrix.mul_one, F_tilde, Matrix.mul_assoc]
  have hρ_tilde : ρ_tilde.PosSemidef := by
    rw [hρ_tilde_eq]
    exact hρ.mul_mul_conjTranspose_same _
  -- Step 4: Partial transpose `ρ_TB = (I_r ⊗ V) ρ_tilde (I_r ⊗ V)ᴴ ⪰ 0`.
  have hTB_eq : partialTransposeB ρ_tilde =
      kron (1 : Mat r) Vsymp * ρ_tilde * (kron (1 : Mat r) Vsymp)ᴴ := by
    rw [kron_conjTranspose, Matrix.conjTranspose_one]
    simp only [ρ_tilde, partialTransposeB_add, partialTransposeB_kron, partialTransposeB_sum,
      Matrix.transpose_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
      kron_mul, Matrix.one_mul, Matrix.mul_one, Vsymp_unitary']
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gamma_transpose k]
  have hTB : (partialTransposeB ρ_tilde).PosSemidef := by
    rw [hTB_eq]
    exact hρ_tilde.mul_mul_conjTranspose_same _
  -- Step 5: Spectral Kraus representation of `Θ(W) = (1/4) Tr_B(ρ_tilde (I_r ⊗ W))`.
  let M : Fin r × Fin 4 → Matrix (Fin r) (Fin 4) ℂ := fun t a x =>
    (Real.sqrt (hTB.1.eigenvalues t) : ℂ) * (hTB.1.eigenvectorUnitary : BiMat r 4) (a, x) t
  have hTB_sum : ∀ a x b y,
      partialTransposeB ρ_tilde (a, x) (b, y) = ∑ t : Fin r × Fin 4, M t a x * star (M t b y) := by
    intro a x b y
    have hspec := hTB.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hent := congrFun (congrFun hspec (a, x)) (b, y)
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at hent
    rw [hent]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte, M, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (hTB.1.eigenvalues t) : ℂ) * (Real.sqrt (hTB.1.eigenvalues t) : ℂ)) =
          (hTB.1.eigenvalues t : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hTB.eigenvalues_nonneg t)]
      calc
        (hTB.1.eigenvectorUnitary : BiMat r 4) (a, x) t * (hTB.1.eigenvalues t : ℂ) *
            (starRingEnd ℂ) ((hTB.1.eigenvectorUnitary : BiMat r 4) (b, y) t)
          = (hTB.1.eigenvectorUnitary : BiMat r 4) (a, x) t *
              ((Real.sqrt (hTB.1.eigenvalues t) : ℂ) * (Real.sqrt (hTB.1.eigenvalues t) : ℂ)) *
              (starRingEnd ℂ) ((hTB.1.eigenvectorUnitary : BiMat r 4) (b, y) t) := by rw [hsq]
        _ = _ := by ring
    · intro s _ hst; simp [hst]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  let Θ : Mat 4 → Mat r := fun W => (1 / 4 : ℂ) • partialTraceB (ρ_tilde * kron 1 W)
  -- Stinespring isometry `V_Θ : Matrix (Fin 4 × (Fin r × Fin 4)) (Fin r) ℂ`.
  let VΘ : Matrix (Fin 4 × (Fin r × Fin 4)) (Fin r) ℂ :=
    fun (x, t) a => (1 / 2 : ℂ) * (M t)ᴴ x a
  have hStinespring : ∀ W : Mat 4,
      VΘᴴ * Matrix.kroneckerMap (· * ·) W (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) * VΘ =
        Θ W := by
    intro W
    ext a b
    have hLHS_expand : (VΘᴴ * Matrix.kroneckerMap (· * ·) W
          (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) * VΘ) a b =
        ∑ y : Fin 4, ∑ t : Fin r × Fin 4,
          (∑ x : Fin 4, ∑ s : Fin r × Fin 4,
            star ((1 / 2 : ℂ) * star (M s a x)) * (W x y * if s = t then (1 : ℂ) else 0)) *
          ((1 / 2 : ℂ) * star (M t b y)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      congr 1
    have hRHS_expand : Θ W a b =
        (1 / 4 : ℂ) * ∑ x : Fin 4, ∑ c : Fin r, ∑ y : Fin 4,
          ρ_tilde (a, x) (c, y) * ((if c = b then (1 : ℂ) else 0) * W y x) := by
      simp only [Θ, Matrix.smul_apply, smul_eq_mul, partialTraceB, Matrix.mul_apply, kron, kronRect,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hL : ∑ y : Fin 4, ∑ t : Fin r × Fin 4,
        (∑ x : Fin 4, ∑ s : Fin r × Fin 4,
          star ((1 / 2 : ℂ) * star (M s a x)) * (W x y * if s = t then (1 : ℂ) else 0)) *
        ((1 / 2 : ℂ) * star (M t b y)) =
        (1 / 4 : ℂ) * ∑ x : Fin 4, ∑ y : Fin 4,
          (∑ t : Fin r × Fin 4, M t a x * star (M t b y)) * W x y := by
      have hinner : ∀ (y : Fin 4) (t : Fin r × Fin 4),
          ∑ x : Fin 4, ∑ s : Fin r × Fin 4,
            star ((1 / 2 : ℂ) * star (M s a x)) * (W x y * if s = t then (1 : ℂ) else 0) =
          ∑ x : Fin 4, (1 / 2 : ℂ) * M t a x * W x y := by
        intro y t
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single t]
        · have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by simp
          simp only [↓reduceIte, mul_one, star_mul', star_star, hhalf]
        · intro s _ hst; simp [hst]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      simp_rw [hinner]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext t
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext x
        rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hR : (1 / 4 : ℂ) * ∑ x : Fin 4, ∑ c : Fin r, ∑ y : Fin 4,
        ρ_tilde (a, x) (c, y) * ((if c = b then (1 : ℂ) else 0) * W y x) =
        (1 / 4 : ℂ) * ∑ x : Fin 4, ∑ y : Fin 4, partialTransposeB ρ_tilde (a, x) (b, y) * W x y := by
      congr 1
      have h1 : ∀ x : Fin 4,
          ∑ c : Fin r, ∑ y : Fin 4,
            ρ_tilde (a, x) (c, y) * ((if c = b then (1 : ℂ) else 0) * W y x) =
          ∑ y : Fin 4, ρ_tilde (a, x) (b, y) * W y x := by
        intro x
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb; simp [hcb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun y _ => rfl
    rw [hLHS_expand, hRHS_expand, hL, hR]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hTB_sum a x b y]
  -- Evaluate `Θ` on `1`, `γ_k`, and `γ_i γ_j`.
  have hΘ_formula : ∀ W : Mat 4,
      Θ W = (1 / 4 : ℂ) • (W.trace • (1 : Mat r) + ∑ l : Fin 5, (gamma l * W).trace • F_tilde l) := by
    intro W
    unfold Θ
    congr 1
    simp only [ρ_tilde, Matrix.add_mul, Matrix.sum_mul, kron_mul, Matrix.mul_one, Matrix.one_mul,
      partialTraceB_add, partialTraceB_sum, partialTraceB_kron]
  have hΘ_one : Θ 1 = 1 := by
    rw [hΘ_formula]
    have hsum0 : ∑ l : Fin 5, (gamma l * 1).trace • F_tilde l = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [Matrix.mul_one, gamma_trace_zero l, zero_smul]
    rw [hsum0, add_zero, Matrix.trace_one, Fintype.card_fin, smul_smul]
    norm_num
  have hΘ_gamma : ∀ k : Fin 5, Θ (gamma k) = F_tilde k := by
    intro k
    rw [hΘ_formula, gamma_trace_zero k, zero_smul, zero_add]
    simp_rw [gamma_mul_trace]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, smul_smul]; norm_num
    · intro l _ hlk; simp [hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hΘ_gamma_mul : ∀ i j : Fin 5, Θ (gamma i * gamma j) = if i = j then 1 else 0 := by
    intro i j
    rw [hΘ_formula, gamma_mul_trace i j]
    have hsum0 : ∑ l : Fin 5, (gamma l * (gamma i * gamma j)).trace • F_tilde l = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [gamma_triple_trace_zero l i j, zero_smul]
    rw [hsum0, add_zero]
    split_ifs with hij
    · rw [smul_smul]; norm_num
    · simp
  -- Step 6: Block-row isometry `R` with `Rᴴ * R = 1` and `X = VΘᴴ * R`.
  let R : Matrix (Fin 4 × (Fin r × Fin 4)) (Fin 5 × Fin r) ℂ :=
    fun p (k, b) => (Matrix.kroneckerMap (· * ·) (gamma k)
      (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) * VΘ) p b
  have hR_iso : Rᴴ * R = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hcol : ∀ k : Fin 5,
        (Matrix.kroneckerMap (· * ·) (gamma k)
          (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ))ᴴ =
        Matrix.kroneckerMap (· * ·) (gamma k)
          (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) := by
      intro k
      ext ⟨x, s⟩ ⟨y, t⟩
      have hgk := congrFun (congrFun (gamma_isHermitian k).eq x) y
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] at hgk ⊢
      rw [star_mul', hgk]
      by_cases hst : s = t <;> simp [hst, Ne.symm]
    have hent : (Rᴴ * R) (i, a) (j, b) =
        (VΘᴴ * Matrix.kroneckerMap (· * ·) (gamma i * gamma j)
          (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) * VΘ) a b := by
      have h1 : (Rᴴ * R) (i, a) (j, b) =
          ((Matrix.kroneckerMap (· * ·) (gamma i) (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) * VΘ)ᴴ *
           (Matrix.kroneckerMap (· * ·) (gamma j) (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) * VΘ)) a b := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      rw [h1, Matrix.conjTranspose_mul, hcol i, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ VΘ]
      have hmul : Matrix.kroneckerMap (· * ·) (gamma i) (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) *
          Matrix.kroneckerMap (· * ·) (gamma j) (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) =
          Matrix.kroneckerMap (· * ·) (gamma i * gamma j) (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [hmul, Matrix.mul_assoc]
    rw [hent, hStinespring (gamma i * gamma j), hΘ_gamma_mul i j]
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    · simp [hij]
  have hRR_le : LoewnerLE (R * Rᴴ) 1 := loewner_proj_le_one_of_iso R hR_iso
  let X : Matrix (Fin r) (Fin 5 × Fin r) ℂ := VΘᴴ * R
  have hX_entry : ∀ a k b, X a (k, b) = F_tilde k a b := by
    intro a k b
    have h1 : X a (k, b) =
        (VΘᴴ * Matrix.kroneckerMap (· * ·) (gamma k)
          (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) * VΘ) a b := by
      rw [Matrix.mul_assoc]
      change (VΘᴴ * R) a (k, b) = _
      rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [h1, hStinespring (gamma k), hΘ_gamma k]
  have hXX : X * Xᴴ = ∑ k : Fin 5, F_tilde k * F_tilde k := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hX_entry a k c, hX_entry b k c]
    have hH := congrFun (congrFun (hFt_H k).eq c) b
    simpa [Matrix.conjTranspose_apply] using congrArg (F_tilde k a c * ·) hH
  have hVΘ_iso : VΘᴴ * VΘ = 1 := by
    have h1 := hStinespring 1
    have hk1 : Matrix.kroneckerMap (· * ·) (1 : Mat 4)
        (1 : Matrix (Fin r × Fin 4) (Fin r × Fin 4) ℂ) = 1 := by
      ext ⟨x, s⟩ ⟨y, t⟩
      by_cases hxy : x = y <;> by_cases hst : s = t <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hxy, hst]
    rw [hk1, Matrix.mul_one, hΘ_one] at h1
    exact h1
  have htilde_le : LoewnerLE (∑ k : Fin 5, F_tilde k * F_tilde k) 1 := by
    rw [← hXX]
    have hX_mul : X * Xᴴ = VΘᴴ * (R * Rᴴ) * VΘ := by
      simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hX_mul, ← hVΘ_iso]
    simpa [Matrix.mul_one] using loewnerLE_conj' hRR_le VΘ
  -- Step 7: Conjugate back by `U₀ * S`.
  have hconj_le := loewnerLE_conj htilde_le (U₀ * S)
  have hLHS : (U₀ * S) * (∑ k : Fin 5, F_tilde k * F_tilde k) * (U₀ * S)ᴴ =
      ∑ k : Fin 5, F k * psdPinv F₀ hF0 * F k := by
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ =>
      psdRange_reconstruct_quad hF0 (hHk k) (hker k)
  have hRHS : (U₀ * S) * (1 : Mat r) * (U₀ * S)ᴴ = F₀ := by
    rw [Matrix.mul_one, Matrix.conjTranspose_mul, hS_H]
    calc
      U₀ * S * (S * U₀ᴴ) = U₀ * (S * S) * U₀ᴴ := by simp only [Matrix.mul_assoc]
      _ = U₀ * psdRangeDiag F₀ hF0 * U₀ᴴ := by rw [psdRangeSqrt_sq]
      _ = F₀ := psdRange_eq_self F₀ hF0
  rw [hLHS, hRHS] at hconj_le
  exact hconj_le

/-! ### Common Section 3.1 preliminary: PPT spin-factor symmetrization -/

/-- For any CP map `Φ₁ : M_{d₁} → M_4`, `ker(F₀(T)) ⊆ ker(F_k(T)) ∩ ker(E_a(T))`. -/
lemma cp_left_ker_inclusions {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ)
    (hΦ₁ : IsCP Φ₁) :
    (∀ k v, F0 Φ₁ T *ᵥ v = 0 → Fk Φ₁ T k *ᵥ v = 0) ∧
    (∀ a v, F0 Φ₁ T *ᵥ v = 0 → Ea Φ₁ T a *ᵥ v = 0) := by
  set C : BiMat d₁ 4 := choi (tildePhi1 Φ₁ T)
  have hC : C.PosSemidef := by
    change (choi (tildePhi1 Φ₁ T)).PosSemidef
    rw [tildePhi1, choi_adMap_comp]; exact hΦ₁.mul_mul_conjTranspose_same _
  have hC_em : ∀ v : Fin d₁ → ℂ, F0 Φ₁ T *ᵥ v = 0 →
      ∀ m : Fin 4, C *ᵥ (fun p : Fin d₁ × Fin 4 => if p.2 = m then v p.1 else 0) = 0 := by
    intro v hv m
    let em : Fin 4 → Fin d₁ × Fin 4 → ℂ := fun a p => if p.2 = a then v p.1 else 0
    have hsum0 : ∑ a : Fin 4, Complex.re (star (em a) ⬝ᵥ (C *ᵥ em a)) = 0 := by
      have hsum_eq : ∑ a : Fin 4, star (em a) ⬝ᵥ (C *ᵥ em a) = star v ⬝ᵥ (F0 Φ₁ T *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, F0, partialTraceB, Pi.star_apply, Fintype.sum_prod_type, em, C]
        have hterm : ∀ a : Fin 4,
            ∑ i : Fin d₁, ∑ b : Fin 4,
              star (if b = a then v i else 0) *
                ∑ j : Fin d₁, ∑ c : Fin 4, choi (tildePhi1 Φ₁ T) (i, b) (j, c) * (if c = a then v j else 0) =
            ∑ i : Fin d₁, star (v i) * ∑ j : Fin d₁, choi (tildePhi1 Φ₁ T) (i, a) (j, a) * v j := by
          intro a
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro c _ hca; simp [hca]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · intro b _ hba; simp [hba]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        simp_rw [hterm]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [← Complex.re_sum, hsum_eq, hv, dotProduct_zero, Complex.zero_re]
    have hre0 : Complex.re (star (em m) ⬝ᵥ (C *ᵥ em m)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hC.re_dotProduct_nonneg (em a)).mp
        hsum0 m (Finset.mem_univ m)
    have h0 : star (em m) ⬝ᵥ (C *ᵥ em m) = 0 := by
      rw [← posSemidef_re_dotProduct_eq_dotProduct hC.isHermitian (em m), hre0]; simp
    exact (posSemidef_mulVec_eq_zero_iff hC (em m)).mp h0
  have hgen : ∀ (B : Mat 4) (v : Fin d₁ → ℂ), F0 Φ₁ T *ᵥ v = 0 →
      partialTraceB (C * kron 1 B) *ᵥ v = 0 := by
    intro B v hv
    ext i
    simp only [Matrix.mulVec, dotProduct, partialTraceB, Matrix.mul_apply, kron, kronRect,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Pi.zero_apply]
    have h1 : ∀ j : Fin d₁,
        (∑ a : Fin 4, ∑ k : Fin d₁, ∑ b : Fin 4, C (i, a) (k, b) * ((if k = j then (1 : ℂ) else 0) * B b a)) * v j =
        ∑ a : Fin 4, ∑ b : Fin 4, (C (i, a) (j, b) * v j) * B b a := by
      intro j
      have h2 : ∀ a : Fin 4,
          ∑ k : Fin d₁, ∑ b : Fin 4, C (i, a) (k, b) * ((if k = j then (1 : ℂ) else 0) * B b a) =
          ∑ b : Fin 4, C (i, a) (j, b) * B b a := by
        intro a
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_mul]
    have hent := congrFun (hC_em v hv b) (i, a)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at hent
    have hcol : ∑ j : Fin d₁, C (i, a) (j, b) * v j = 0 := by
      have h3 : ∀ j : Fin d₁,
          ∑ c : Fin 4, C (i, a) (j, c) * (if c = b then v j else 0) = C (i, a) (j, b) * v j := by
        intro j
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb; simp [hcb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      simpa [h3] using hent
    rw [hcol, zero_mul]
  exact ⟨fun k v hv => hgen (gamma k) v hv, fun a v hv => hgen (Lgen a) v hv⟩

/-- For any CP map `Φ₂ : M_4 → M_{d₂}`, `ker(G₀(T)) ⊆ ker(G_k(T)) ∩ ker(H_a(T))`. -/
lemma cp_right_ker_inclusions {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ)
    (hΦ₂ : IsCP Φ₂) :
    (∀ k v, G0 Φ₂ T *ᵥ v = 0 → Gk Φ₂ T k *ᵥ v = 0) ∧
    (∀ a v, G0 Φ₂ T *ᵥ v = 0 → Ha Φ₂ T a *ᵥ v = 0) := by
  set C : BiMat 4 d₂ := choi (tildePhi2 Φ₂ T)
  have hC : C.PosSemidef := by
    change (choi (tildePhi2 Φ₂ T)).PosSemidef
    rw [tildePhi2, choi_comp_adMap]; exact hΦ₂.mul_mul_conjTranspose_same _
  have hC_em : ∀ v : Fin d₂ → ℂ, G0 Φ₂ T *ᵥ v = 0 →
      ∀ r : Fin 4, C *ᵥ (fun p : Fin 4 × Fin d₂ => if p.1 = r then v p.2 else 0) = 0 := by
    intro v hv r
    let er : Fin 4 → Fin 4 × Fin d₂ → ℂ := fun s p => if p.1 = s then v p.2 else 0
    have hsum0 : ∑ s : Fin 4, Complex.re (star (er s) ⬝ᵥ (C *ᵥ er s)) = 0 := by
      have hsum_eq : ∑ s : Fin 4, star (er s) ⬝ᵥ (C *ᵥ er s) = star v ⬝ᵥ (G0 Φ₂ T *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, G0, partialTraceA, Pi.star_apply, Fintype.sum_prod_type, er, C]
        have hterm : ∀ s : Fin 4,
            ∑ i : Fin 4, ∑ a : Fin d₂,
              star (if i = s then v a else 0) *
                ∑ j : Fin 4, ∑ b : Fin d₂, choi (tildePhi2 Φ₂ T) (i, a) (j, b) * (if j = s then v b else 0) =
            ∑ a : Fin d₂, star (v a) * ∑ b : Fin d₂, choi (tildePhi2 Φ₂ T) (s, a) (s, b) * v b := by
          intro s
          rw [Finset.sum_eq_single s]
          · refine Finset.sum_congr rfl fun a _ => ?_
            simp only [↓reduceIte]
            congr 1
            rw [Finset.sum_eq_single s]
            · simp
            · intro j _ hjs; simp [hjs]
            · intro hs; exact absurd (Finset.mem_univ s) hs
          · intro i _ his; simp [his]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        simp_rw [hterm]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
      rw [← Complex.re_sum, hsum_eq, hv, dotProduct_zero, Complex.zero_re]
    have hre0 : Complex.re (star (er r) ⬝ᵥ (C *ᵥ er r)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hC.re_dotProduct_nonneg (er s)).mp
        hsum0 r (Finset.mem_univ r)
    have h0 : star (er r) ⬝ᵥ (C *ᵥ er r) = 0 := by
      rw [← posSemidef_re_dotProduct_eq_dotProduct hC.isHermitian (er r), hre0]; simp
    exact (posSemidef_mulVec_eq_zero_iff hC (er r)).mp h0
  have hgen : ∀ (B : Mat 4) (v : Fin d₂ → ℂ), G0 Φ₂ T *ᵥ v = 0 →
      tildePhi2 Φ₂ T B *ᵥ v = 0 := by
    intro B v hv
    ext a
    simp only [Matrix.mulVec, dotProduct, choi_apply_entry, Pi.zero_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hent := congrFun (hC_em v hv s) (r, a)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at hent
    have hcol : ∑ b : Fin d₂, C (r, a) (s, b) * v b = 0 := by
      rw [Finset.sum_eq_single s] at hent
      · simpa using hent
      · intro j _ hjs; simp [hjs]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    have hfac : ∑ b : Fin d₂, B r s * C (r, a) (s, b) * v b =
        B r s * ∑ b : Fin d₂, C (r, a) (s, b) * v b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    change ∑ b : Fin d₂, B r s * C (r, a) (s, b) * v b = 0
    rw [hfac, hcol, mul_zero]
  exact ⟨fun k v hv => hgen (gamma k) v hv, fun a v hv => hgen (Lgen a) v hv⟩

/-- Section 3.1 Eq. (3.1): For every PPT map `Φ₁ : M_{d₁} → M_4` and every `T ∈ GL_4(ℂ)`,
`S_F(T) ≼ F₀(T)` (equivalently `Δ₁(T) ⪰ 0`). -/
theorem ppt_SF_le_F0 {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (hΦ₁ : IsPPT Φ₁) :
    LoewnerLE (SF Φ₁ T hΦ₁.1) (F0 Φ₁ T) := by
  have htilde : IsPPT (tildePhi1 Φ₁ T) := isPPT_adMap_comp (T⁻¹ : Mat 4) hΦ₁
  have h1 : ((4 : ℝ) • choi (tildePhi1 Φ₁ T)).PosSemidef :=
    posSemidef_real_smul (by norm_num : (0 : ℝ) ≤ 4) htilde.1
  have h2 : (kron (1 : Mat d₁) Vsympᴴ * ((4 : ℝ) • partialTransposeB (choi (tildePhi1 Φ₁ T))) *
      (kron (1 : Mat d₁) Vsympᴴ)ᴴ).PosSemidef := by
    have h4tb : ((4 : ℝ) • partialTransposeB (choi (tildePhi1 Φ₁ T))).PosSemidef :=
      posSemidef_real_smul (by norm_num : (0 : ℝ) ≤ 4) htilde.2
    exact h4tb.mul_mul_conjTranspose_same _
  have hexp1 : (4 : ℝ) • choi (tildePhi1 Φ₁ T) =
      kron (F0 Φ₁ T) 1 + ∑ k : Fin 5, kron (Fk Φ₁ T k) (gamma k) +
      ∑ a : Fin 10, kron (Ea Φ₁ T a) (Lgen a) := by
    have h4 : (4 : ℝ) • choi (tildePhi1 Φ₁ T) = (4 : ℂ) • choi (tildePhi1 Φ₁ T) := by
      ext p q; simp [Complex.real_smul]
    rw [h4, choi_tildePhi1_expand]
  have hexp2 : kron (1 : Mat d₁) Vsympᴴ * ((4 : ℝ) • partialTransposeB (choi (tildePhi1 Φ₁ T))) *
      (kron (1 : Mat d₁) Vsympᴴ)ᴴ =
      kron (F0 Φ₁ T) 1 + ∑ k : Fin 5, kron (Fk Φ₁ T k) (gamma k) -
      ∑ a : Fin 10, kron (Ea Φ₁ T a) (Lgen a) := by
    have h4 : (4 : ℝ) • partialTransposeB (choi (tildePhi1 Φ₁ T)) =
        partialTransposeB ((4 : ℝ) • choi (tildePhi1 Φ₁ T)) := (partialTransposeB_rsmul 4 _).symm
    rw [h4, hexp1, partialTransposeB_add, partialTransposeB_add, partialTransposeB_kron,
      partialTransposeB_sum, partialTransposeB_sum, Matrix.transpose_one, kron_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, partialTransposeB_kron,
      kron_mul, Matrix.one_mul, Matrix.mul_one, Vsymp_unitary]
    have hgk : ∀ k : Fin 5, Vsympᴴ * (gamma k)ᵀ * Vsymp = gamma k := tau_gamma
    have hLa : ∀ a : Fin 10, Vsympᴴ * (Lgen a)ᵀ * Vsymp = -Lgen a := tau_Lgen
    simp only [hgk, hLa, kron_neg_right, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hsum : ((2 : ℝ) • (kron (F0 Φ₁ T) 1 + ∑ k : Fin 5, kron (Fk Φ₁ T k) (gamma k))).PosSemidef := by
    have heq : (2 : ℝ) • (kron (F0 Φ₁ T) 1 + ∑ k : Fin 5, kron (Fk Φ₁ T k) (gamma k)) =
        (4 : ℝ) • choi (tildePhi1 Φ₁ T) +
        kron (1 : Mat d₁) Vsympᴴ * ((4 : ℝ) • partialTransposeB (choi (tildePhi1 Φ₁ T))) *
          (kron (1 : Mat d₁) Vsympᴴ)ᴴ := by
      rw [hexp1, hexp2, two_smul]; abel
    rw [heq]
    exact h1.add h2
  have hsym : (kron (F0 Φ₁ T) 1 + ∑ k : Fin 5, kron (Fk Φ₁ T k) (gamma k)).PosSemidef := by
    have heq : kron (F0 Φ₁ T) 1 + ∑ k : Fin 5, kron (Fk Φ₁ T k) (gamma k) =
        (1 / 2 : ℝ) • ((2 : ℝ) • (kron (F0 Φ₁ T) 1 + ∑ k : Fin 5, kron (Fk Φ₁ T k) (gamma k))) := by
      rw [smul_smul]; norm_num
    rw [heq]
    exact posSemidef_real_smul (by norm_num) hsum
  obtain ⟨_, _, hle⟩ := lemma1_clifford_ball (F0 Φ₁ T) (Fk Φ₁ T)
    (F0_posSemidef Φ₁ T hΦ₁.1).isHermitian (Fk_isHermitian Φ₁ T hΦ₁.1) hsym
  exact hle

/-- Section 3.1 Eq. (3.2): For every PPT map `Φ₂ : M_4 → M_{d₂}` and every `T ∈ GL_4(ℂ)`,
`S_G(T) ≼ G₀(T)` (equivalently `Δ₂(T) ⪰ 0`). -/
theorem ppt_SG_le_G0 {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) (hΦ₂ : IsPPT Φ₂) :
    LoewnerLE (SG Φ₂ T hΦ₂.1) (G0 Φ₂ T) := by
  have htilde : IsPPT (tildePhi2 Φ₂ T) := isPPT_comp_adMap (T : Mat 4) hΦ₂
  have h1 : ((4 : ℝ) • choi (tildePhi2 Φ₂ T)).PosSemidef :=
    posSemidef_real_smul (by norm_num : (0 : ℝ) ≤ 4) htilde.1
  have hTA : (partialTransposeA (choi (tildePhi2 Φ₂ T))).PosSemidef :=
    (partialTransposeB_posSemidef_iff_partialTransposeA _).mp htilde.2
  have h2 : (kron Vsymp (1 : Mat d₂) * ((4 : ℝ) • partialTransposeA (choi (tildePhi2 Φ₂ T))) *
      (kron Vsymp (1 : Mat d₂))ᴴ).PosSemidef :=
    (posSemidef_real_smul (by norm_num : (0 : ℝ) ≤ 4) hTA).mul_mul_conjTranspose_same _
  have hexp1 : (4 : ℝ) • choi (tildePhi2 Φ₂ T) =
      kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k)ᵀ (Gk Φ₂ T k) +
      ∑ a : Fin 10, kron (Lgen a)ᵀ (Ha Φ₂ T a) := by
    have h4 : (4 : ℝ) • choi (tildePhi2 Φ₂ T) = (4 : ℂ) • choi (tildePhi2 Φ₂ T) := by
      ext p q; simp [Complex.real_smul]
    rw [h4, choi_tildePhi2_expand]
  have hexp2 : kron Vsymp (1 : Mat d₂) * ((4 : ℝ) • partialTransposeA (choi (tildePhi2 Φ₂ T))) *
      (kron Vsymp (1 : Mat d₂))ᴴ =
      kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k)ᵀ (Gk Φ₂ T k) -
      ∑ a : Fin 10, kron (Lgen a)ᵀ (Ha Φ₂ T a) := by
    have h4 : (4 : ℝ) • partialTransposeA (choi (tildePhi2 Φ₂ T)) =
        partialTransposeA ((4 : ℝ) • choi (tildePhi2 Φ₂ T)) := by
      ext ⟨i, a⟩ ⟨j, b⟩; rfl
    rw [h4, hexp1, partialTransposeA_add, partialTransposeA_add, partialTransposeA_kron,
      partialTransposeA_sum, partialTransposeA_sum, Matrix.transpose_one, kron_conjTranspose,
      Matrix.conjTranspose_one]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, partialTransposeA_kron,
      Matrix.transpose_transpose, kron_mul, Matrix.one_mul, Matrix.mul_one, Vsymp_unitary']
    have hgk : ∀ k : Fin 5, Vsymp * gamma k * Vsympᴴ = (gamma k)ᵀ := fun k => (gamma_transpose k).symm
    have hLa : ∀ a : Fin 10, Vsymp * Lgen a * Vsympᴴ = -(Lgen a)ᵀ := fun a => by
      rw [Lgen_transpose a, neg_neg]
    simp only [hgk, hLa, kron_neg_left, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hsum : ((2 : ℝ) • (kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k)ᵀ (Gk Φ₂ T k))).PosSemidef := by
    have heq : (2 : ℝ) • (kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k)ᵀ (Gk Φ₂ T k)) =
        (4 : ℝ) • choi (tildePhi2 Φ₂ T) +
        kron Vsymp (1 : Mat d₂) * ((4 : ℝ) • partialTransposeA (choi (tildePhi2 Φ₂ T))) *
          (kron Vsymp (1 : Mat d₂))ᴴ := by
      rw [hexp1, hexp2, two_smul]; abel
    rw [heq]; exact h1.add h2
  have hsym1 : (kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k)ᵀ (Gk Φ₂ T k)).PosSemidef := by
    have heq : kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k)ᵀ (Gk Φ₂ T k) =
        (1 / 2 : ℝ) • ((2 : ℝ) • (kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k)ᵀ (Gk Φ₂ T k))) := by
      rw [smul_smul]; norm_num
    rw [heq]; exact posSemidef_real_smul (by norm_num) hsum
  -- Conjugate first factor by `Vsympᴴ` to restore `gamma k`, then swap tensor factors.
  have hsym2 : (kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k) (Gk Φ₂ T k)).PosSemidef := by
    have hconj := hsym1.mul_mul_conjTranspose_same (kron Vsympᴴ (1 : Mat d₂))
    have heq : kron Vsympᴴ (1 : Mat d₂) *
        (kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k)ᵀ (Gk Φ₂ T k)) *
        (kron Vsympᴴ (1 : Mat d₂))ᴴ =
        kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k) (Gk Φ₂ T k) := by
      rw [kron_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, kron_mul,
        Matrix.one_mul, Matrix.mul_one, Vsymp_unitary]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      change kron (tau (gamma k)) (Gk Φ₂ T k) = kron (gamma k) (Gk Φ₂ T k)
      rw [tau_gamma k]
    rwa [heq] at hconj
  have hswap : (kron (G0 Φ₂ T) 1 + ∑ k : Fin 5, kron (Gk Φ₂ T k) (gamma k)).PosSemidef := by
    have heq : kron (G0 Φ₂ T) 1 + ∑ k : Fin 5, kron (Gk Φ₂ T k) (gamma k) =
        swapBi (kron 1 (G0 Φ₂ T) + ∑ k : Fin 5, kron (gamma k) (Gk Φ₂ T k)) := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp [swapBi, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.sum_apply, mul_comm]
    rw [heq]
    exact (swapBi_posSemidef_iff _).mpr hsym2
  obtain ⟨_, _, hle⟩ := lemma1_clifford_ball (G0 Φ₂ T) (Gk Φ₂ T)
    (G0_posSemidef Φ₂ T hΦ₂.1).isHermitian (Gk_isHermitian Φ₂ T hΦ₂.1) hswap
  exact hle

end ChristandlPPT2
