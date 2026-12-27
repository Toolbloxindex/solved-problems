module

public import NonnegProj.Disproof

/-!
# Unconditional Minimum-Residual Peeling Rescue (Proposition 10, Theorem 11) & Algorithm 2 Repair

Formalizes Section 6 of the manuscript:
1. Signal peeling linear identity and exact residual `‖G y - G_{-k} x^{(k)}(y)‖₂² = y_k² / P_{kk}`.
2. Proposition 10: Quantifier equivalence between Conjecture 1 and existence of a universal
   (signal-independent) peeling column, plus explicit failure on `G_4` and `W_5` at `y = 9 e_k + 1`.
3. Theorem 11(a) (Unconditional rescue of Appendix H, Lemma 2): Minimum-residual column selection
   `k* ∈ argmin_k (y_k² / P_{kk})` unconditionally guarantees `x^{(k*)}(y) ≥ 0` (and strictly
   `x^{(k*)}(y) > 0` whenever `y > 0`) for EVERY full-column-rank real matrix `G`, WITHOUT
   Conjecture 1 and WITHOUT entrywise nonnegativity.
4. Theorem 11(b) (Unconditional rescue of Appendix H, Lemma 3 & Theorem 7): Iterated peeling chain
   producing a column permutation `σ` with nonnegative (strictly positive for `y > 0`) prefix
   projections `g^{(t)}` and strictly positive residual correlations
   `⟨r_{t-1}, (G_σ)_t⟩ = (‖r_{t-1}‖₂² - ‖r_t‖₂²) / g^{(t)}_t > 0` for all `1 ≤ t ≤ n`.
5. Remark 3: Exact formalization of the Algorithm 2 depth-`s` boundary termination bug on
   `(A_bug, h_bug, s = 2)`, the literal one-line patch on Line 18, and the unconditional
   completeness guarantee rescuing Theorem 7 of Zhang & Tepedelenlioglu (2014).
-/

@[expose] public section

namespace NonnegProj

open scoped Matrix BigOperators

/-! ### Signal Peeling Formula & Proposition 10 -/

/-- Closed-form unconstrained least-squares projection `x^{(k)}(y)` of `G y` onto `G_{-k}`:
`(x^{(k)}(y))_j = y_j - y_k * (P_{jk} / P_{kk})`. -/
noncomputable def peelCoord {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin n → ℝ) (k : Fin n) : {j : Fin n // j ≠ k} → ℝ :=
  fun j => y j.1 - y k * ((gram G)⁻¹ j.1 k / (gram G)⁻¹ k k)

/-- Exact signal peeling identity (Eqs. (17)-(18)): `peelCoord G y k` is the unique unconstrained
least-squares minimizer of `‖G y - G_{-k} x‖₂²`, with exact squared residual `y_k² / P_{kk}`. -/
theorem peelCoord_lsMinimizer_and_residual {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) (y : Fin n → ℝ) (k : Fin n) :
    IsLSMinimizer (colSubmatrix G k) (G *ᵥ y) (peelCoord G y k) ∧
    sqNorm (G *ᵥ y - colSubmatrix G k *ᵥ peelCoord G y k) =
      (y k) ^ 2 / (gram G)⁻¹ k k := by
  obtain ⟨_, hmin_col, hres_col⟩ := lemma2_schur_projection G hG k
  let xhat_k : {j : Fin n // j ≠ k} → ℝ := fun j => -((gram G)⁻¹ j.1 k) / (gram G)⁻¹ k k
  let y_rest : {j : Fin n // j ≠ k} → ℝ := fun j => y j.1
  have hpeel_eq : peelCoord G y k = y k • xhat_k + y_rest := by
    funext j
    simp only [peelCoord, xhat_k, y_rest, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsplit : G *ᵥ y = y k • (fun i => G i k) + colSubmatrix G k *ᵥ y_rest :=
    mulVec_split_col G k y
  have hmin_smul : IsLSMinimizer (colSubmatrix G k) (y k • (fun i => G i k)) (y k • xhat_k) :=
    lsMinimizer_smul _ _ (y k) hmin_col
  have hmin : IsLSMinimizer (colSubmatrix G k) (G *ᵥ y) (peelCoord G y k) := by
    rw [hsplit, hpeel_eq]
    exact (lsMinimizer_add_mulVec (colSubmatrix G k) (y k • (fun i => G i k)) y_rest
      (y k • xhat_k)).mpr hmin_smul
  have hdiff : G *ᵥ y - colSubmatrix G k *ᵥ peelCoord G y k =
      y k • ((fun i => G i k) - colSubmatrix G k *ᵥ xhat_k) := by
    rw [hsplit, hpeel_eq, Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
    abel
  have hres : sqNorm (G *ᵥ y - colSubmatrix G k *ᵥ peelCoord G y k) =
      (y k) ^ 2 / (gram G)⁻¹ k k := by
    rw [hdiff, sqNorm_smul, hres_col]
    ring
  exact ⟨hmin, hres⟩

/-- **Proposition 10 (Part 1: Quantifier equivalence):**
A fixed column `k` yields `x^{(k)}(y) ≥ 0` for ALL `y ∈ ℝ_{\ge 0}^n` simultaneously if and only if
`P_{jk} ≤ 0` for all `j ≠ k` (equivalently `xhat^{(k)} ≥ 0`). Consequently, Conjecture 1 is
logically equivalent to the existence of a signal-independent (universal) peeling column. -/
theorem prop10_universal_peeling_iff {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) :
    (∀ k : Fin n,
      (∀ y : Fin n → ℝ, (∀ j, 0 ≤ y j) → ∀ j, 0 ≤ peelCoord G y k j) ↔
      (∀ j : Fin n, j ≠ k → (gram G)⁻¹ j k ≤ 0)) ∧
    (SatisfiesConj1 G ↔
      ∃ k : Fin n, ∀ y : Fin n → ℝ, (∀ j, 0 ≤ y j) → ∀ j, 0 ≤ peelCoord G y k j) := by
  have hcol : ∀ k : Fin n,
      (∀ y : Fin n → ℝ, (∀ j, 0 ≤ y j) → ∀ j, 0 ≤ peelCoord G y k j) ↔
      (∀ j : Fin n, j ≠ k → (gram G)⁻¹ j k ≤ 0) := by
    intro k
    have hPkk : 0 < (gram G)⁻¹ k k := (inv_gram_posDef hG).diag_pos
    constructor
    · intro huniv j hjk
      let ek : Fin n → ℝ := Pi.single k (1 : ℝ)
      have hek_nn : ∀ t, 0 ≤ ek t := by
        intro t
        by_cases htk : t = k
        · subst htk; simp [ek]
        · simp [ek, Pi.single_eq_of_ne htk]
      have h0 := huniv ek hek_nn ⟨j, hjk⟩
      simp only [peelCoord, ek, Pi.single_eq_same, Pi.single_eq_of_ne hjk, one_mul, zero_sub] at h0
      have hle : (gram G)⁻¹ j k / (gram G)⁻¹ k k ≤ 0 := by linarith
      have hmul := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hPkk)
      rwa [div_mul_cancel₀ _ (ne_of_gt hPkk)] at hmul
    · intro hle y hy ⟨j, hjk⟩
      dsimp only [peelCoord]
      have hratio : (gram G)⁻¹ j k / (gram G)⁻¹ k k ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hle j hjk) (le_of_lt hPkk)
      have hprod : y k * ((gram G)⁻¹ j k / (gram G)⁻¹ k k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hy k) hratio
      linarith [hy j]
  refine ⟨hcol, ?_⟩
  rw [lemma2_conj1_iff_invGram G hG]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, (hcol k).mpr hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, (hcol k).mp hk⟩

/-- **Proposition 10 (Part 2: Explicit failure of universal peeling on `G_4` and `W_5`):**
For every column `k` of `G_4` and every column `k` of `W_5 = (I_5 + C_5)/2`, setting
`y = 9 e_k + 1` (so `y_k = 10` and `y_j = 1` for `j ≠ k`, strictly positive) produces a strictly
negative least-squares coordinate (`≤ -5` on `G_4`, `= -1` on `W_5`). -/
theorem prop10_failure_G4_W5 :
    (∀ k : Fin 4,
      let y : Fin 4 → ℝ := fun j => if j = k then 10 else 1
      (∀ j, 0 < y j) ∧ ∃ j : {j : Fin 4 // j ≠ k}, peelCoord G4 y k j ≤ -5) ∧
    (∀ k : Fin 5,
      let y : Fin 5 → ℝ := fun j => if j = k then 10 else 1
      (∀ j, 0 < y j) ∧ ∃ j : {j : Fin 5 // j ≠ k}, peelCoord (oddCirculantMat 5) y k j = -1) := by
  constructor
  · intro k y
    have hy : ∀ j, 0 < y j := by intro j; dsimp [y]; split_ifs <;> norm_num
    have hy_k : y k = 10 := ite_eq_left rfl
    have hy_ne : ∀ j, j ≠ k → y j = 1 := fun j h => ite_eq_right h
    obtain ⟨_, _, _, _, _, h0, h1, h2, h3, _⟩ := theorem5a_G4
    refine ⟨hy, ?_⟩
    fin_cases k
    · refine ⟨⟨2, by decide⟩, ?_⟩
      dsimp only [peelCoord]
      rw [hy_ne 2 (by decide), hy_k, neg_div] at *
      have : (gram G4)⁻¹ 2 0 / (gram G4)⁻¹ 0 0 = 9 / 7 := by linarith
      change (1 : ℝ) - 10 * ((gram G4)⁻¹ 2 0 / (gram G4)⁻¹ 0 0) ≤ -5
      rw [this]; norm_num
    · refine ⟨⟨3, by decide⟩, ?_⟩
      dsimp only [peelCoord]
      rw [hy_ne 3 (by decide), hy_k, neg_div] at *
      have : (gram G4)⁻¹ 3 1 / (gram G4)⁻¹ 1 1 = 3 / 5 := by linarith
      change (1 : ℝ) - 10 * ((gram G4)⁻¹ 3 1 / (gram G4)⁻¹ 1 1) ≤ -5
      rw [this]; norm_num
    · refine ⟨⟨0, by decide⟩, ?_⟩
      dsimp only [peelCoord]
      rw [hy_ne 0 (by decide), hy_k, neg_div] at *
      have : (gram G4)⁻¹ 0 2 / (gram G4)⁻¹ 2 2 = 9 / 13 := by linarith
      change (1 : ℝ) - 10 * ((gram G4)⁻¹ 0 2 / (gram G4)⁻¹ 2 2) ≤ -5
      rw [this]; norm_num
    · refine ⟨⟨1, by decide⟩, ?_⟩
      dsimp only [peelCoord]
      rw [hy_ne 1 (by decide), hy_k, neg_div] at *
      have : (gram G4)⁻¹ 1 3 / (gram G4)⁻¹ 3 3 = 3 / 2 := by linarith
      change (1 : ℝ) - 10 * ((gram G4)⁻¹ 1 3 / (gram G4)⁻¹ 3 3) ≤ -5
      rw [this]; norm_num
  · intro k y
    have hy : ∀ j, 0 < y j := by intro j; dsimp [y]; split_ifs <;> norm_num
    have hy_k : y k = 10 := ite_eq_left rfl
    have hy_ne : ∀ j, j ≠ k → y j = 1 := fun j h => ite_eq_right h
    obtain ⟨_, _, _, _, hcoord, _, _, _⟩ := theorem6_odd_circulant 5 (le_refl 5) ⟨2, rfl⟩
    obtain ⟨hne, hval⟩ := hcoord k 2 (by omega) (by omega)
    let j : Fin 5 := ⟨(k.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
    refine ⟨hy, ⟨j, hne⟩, ?_⟩
    dsimp only [peelCoord]
    rw [hy_ne j hne, hy_k]
    have hrat : (gram (oddCirculantMat 5))⁻¹ j k / (gram (oddCirculantMat 5))⁻¹ k k = 1 / 5 := by
      have h1 : -((gram (oddCirculantMat 5))⁻¹ j k / (gram (oddCirculantMat 5))⁻¹ k k) = -1 / 5 := by
        rw [← neg_div]
        change -((gram (oddCirculantMat 5))⁻¹ ⟨(k.val + 2) % 5, _⟩ k) /
          (gram (oddCirculantMat 5))⁻¹ k k = -1 / 5
        rw [hval]; norm_num
      linarith
    rw [hrat]; norm_num

/-! ### Theorem 11(a): Unconditional Single-Step Minimum-Residual Peeling (Appendix H, Lemma 2) -/

/-- **Theorem 11(a) (Core minimum-residual peeling rule, Appendix H Lemma 2):**
For ANY full-column-rank real matrix `G` (no nonnegativity assumption, no Conjecture 1!) and ANY
`y ∈ ℝ_{\ge 0}^n`, if `k*` minimizes the squared deletion residual `y_k² / P_{kk}`, then
`peelCoord G y k*` is entrywise nonnegative, and strictly positive in every entry whenever `y > 0`. -/
theorem theorem11a_min_residual_peeling_rule {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j)
    {k_star : Fin n}
    (hmin : ∀ j : Fin n, (y k_star) ^ 2 / (gram G)⁻¹ k_star k_star ≤ (y j) ^ 2 / (gram G)⁻¹ j j) :
    (∀ j : {j : Fin n // j ≠ k_star}, 0 ≤ peelCoord G y k_star j) ∧
    ((∀ j, 0 < y j) → ∀ j : {j : Fin n // j ≠ k_star}, 0 < peelCoord G y k_star j) := by
  set P := (gram G)⁻¹
  have hP : P.PosDef := inv_gram_posDef hG
  have hPkk : 0 < P k_star k_star := hP.diag_pos
  have hstrict : (∀ j, 0 < y j) → ∀ j : {j : Fin n // j ≠ k_star}, 0 < peelCoord G y k_star j := by
    intro hypos ⟨j, hjk⟩
    have hPjj : 0 < P j j := hP.diag_pos
    have hyj : 0 < y j := hypos j
    have hyk : 0 < y k_star := hypos k_star
    dsimp only [peelCoord]
    by_cases hPjk : P j k_star ≤ 0
    · have hrat : P j k_star / P k_star k_star ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hPjk (le_of_lt hPkk)
      have hmul : y k_star * (P j k_star / P k_star k_star) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hyk) hrat
      linarith
    · push Not at hPjk
      have hcs : (P j k_star) ^ 2 < P j j * P k_star k_star := posDef_cauchy_schwarz_strict hP hjk
      have hopt : (y k_star) ^ 2 * P j j ≤ (y j) ^ 2 * P k_star k_star := by
        have h1 := hmin j
        rwa [div_le_div_iff₀ hPkk hPjj] at h1
      have hsq_lt : (y k_star * P j k_star) ^ 2 < (y j * P k_star k_star) ^ 2 := by
        calc
          (y k_star * P j k_star) ^ 2 = (y k_star) ^ 2 * (P j k_star) ^ 2 := by ring
          _ < (y k_star) ^ 2 * (P j j * P k_star k_star) :=
            mul_lt_mul_of_pos_left hcs (sq_pos_of_pos hyk)
          _ = ((y k_star) ^ 2 * P j j) * P k_star k_star := by ring
          _ ≤ ((y j) ^ 2 * P k_star k_star) * P k_star k_star :=
            mul_le_mul_of_nonneg_right hopt (le_of_lt hPkk)
          _ = (y j * P k_star k_star) ^ 2 := by ring
      have hprod_pos : 0 < y k_star * P j k_star := mul_pos hyk hPjk
      have hrhs_pos : 0 < y j * P k_star k_star := mul_pos hyj hPkk
      have hlt : y k_star * P j k_star < y j * P k_star k_star := by
        nlinarith [sq_nonneg (y j * P k_star k_star - y k_star * P j k_star)]
      have hdiv : y k_star * (P j k_star / P k_star k_star) < y j := by
        rw [← mul_div_assoc, div_lt_iff₀ hPkk]
        exact hlt
      linarith
  refine ⟨?_, hstrict⟩
  by_cases hyk0 : y k_star = 0
  · intro ⟨j, hjk⟩
    simp only [peelCoord, hyk0, zero_mul, sub_zero]
    exact hy j
  · have hyk_pos : 0 < y k_star := lt_of_le_of_ne (hy k_star) (Ne.symm hyk0)
    have hall_pos : ∀ j, 0 < y j := by
      intro j
      have hPjj : 0 < P j j := hP.diag_pos
      have hpos_res : 0 < (y k_star) ^ 2 / P k_star k_star := div_pos (sq_pos_of_pos hyk_pos) hPkk
      have hj_pos_res : 0 < (y j) ^ 2 / P j j := lt_of_lt_of_le hpos_res (hmin j)
      have hj_sq : 0 < (y j) ^ 2 := (div_pos_iff_of_pos_right hPjj).mp hj_pos_res
      have hj_ne : y j ≠ 0 := fun h0 => by simp [h0] at hj_sq
      exact lt_of_le_of_ne (hy j) (Ne.symm hj_ne)
    intro j
    exact le_of_lt (hstrict hall_pos j)

/-- **Theorem 11(a) (Unconditional single-step peeling existence, Appendix H Lemma 2):**
For any `n ≥ 2`, any full-column-rank real matrix `G ∈ ℝ^{m × n}`, and any `y ∈ ℝ_{\ge 0}^n`,
there exists a column `k` minimizing `y_k² / P_{kk}` such that the unconstrained least-squares
projection `xhat` of `G y` onto `G_{-k}` is entrywise nonnegative (and strictly positive if `y > 0`). -/
theorem theorem11a_peeling_step {m n : ℕ} (hn : 2 ≤ n)
    (G : Matrix (Fin m) (Fin n) ℝ) (hG : HasIndepCols G)
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) :
    ∃ k : Fin n,
      (∀ j : Fin n, (y k) ^ 2 / (gram G)⁻¹ k k ≤ (y j) ^ 2 / (gram G)⁻¹ j j) ∧
      IsLSMinimizer (colSubmatrix G k) (G *ᵥ y) (peelCoord G y k) ∧
      (∀ j, 0 ≤ peelCoord G y k j) ∧
      ((∀ j, 0 < y j) → ∀ j, 0 < peelCoord G y k j) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hkmin⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin n => (y j) ^ 2 / (gram G)⁻¹ j j) hne
  have hkmin' : ∀ j : Fin n, (y k) ^ 2 / (gram G)⁻¹ k k ≤ (y j) ^ 2 / (gram G)⁻¹ j j :=
    fun j => hkmin j (Finset.mem_univ j)
  obtain ⟨hnn, hpos⟩ := theorem11a_min_residual_peeling_rule G hG y hy hkmin'
  obtain ⟨hmin, _⟩ := peelCoord_lsMinimizer_and_residual G hG y k
  exact ⟨k, hkmin', hmin, hnn, hpos⟩

/-! ### Theorem 11(b): Tower of Projections, Positive Residual Correlations, & Peeling Chain -/

/-- Zero-extension of a vector indexed by `{j : Fin n // j ∈ S}` to `Fin n → ℝ`. -/
def extendZero {n : ℕ} {S : Finset (Fin n)} (v : {j : Fin n // j ∈ S} → ℝ) : Fin n → ℝ :=
  fun j => if h : j ∈ S then v ⟨j, h⟩ else 0

lemma mulVec_extendZero {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) {S : Finset (Fin n)}
    (v : {j : Fin n // j ∈ S} → ℝ) :
    G *ᵥ extendZero v = submatrixCols G S *ᵥ v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, extendZero, submatrixCols]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [← Finset.sum_attach S (fun j => G i j * if h : j ∈ S then v ⟨j, h⟩ else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.2]
  · intro j _ hj
    simp [hj]

/-- **Tower-of-projections lemma:** If `S ⊆ T`, `x_T` minimizes `‖h - G_T x‖₂²`, and `x_S`
minimizes `‖G_T x_T - G_S x‖₂²`, then `x_S` minimizes `‖h - G_S x‖₂²`. -/
theorem lsMinimizer_tower {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    {S T : Finset (Fin n)} (hST : S ⊆ T) (h : Fin m → ℝ)
    {xT : {j : Fin n // j ∈ T} → ℝ} {xS : {j : Fin n // j ∈ S} → ℝ}
    (hT : IsLSMinimizer (submatrixCols G T) h xT)
    (hS : IsLSMinimizer (submatrixCols G S) (submatrixCols G T *ᵥ xT) xS) :
    IsLSMinimizer (submatrixCols G S) h xS := by
  rw [lsMinimizer_iff_normalEq] at hT hS ⊢
  funext j
  have hjT : j.1 ∈ T := hST j.2
  have hT_j : ((submatrixCols G T)ᵀ *ᵥ (h - submatrixCols G T *ᵥ xT)) ⟨j.1, hjT⟩ = 0 :=
    congr_fun hT ⟨j.1, hjT⟩
  have hS_j : ((submatrixCols G S)ᵀ *ᵥ (submatrixCols G T *ᵥ xT - submatrixCols G S *ᵥ xS)) j = 0 :=
    congr_fun hS j
  have hsub : h - submatrixCols G S *ᵥ xS =
      (h - submatrixCols G T *ᵥ xT) + (submatrixCols G T *ᵥ xT - submatrixCols G S *ᵥ xS) := by
    abel
  rw [hsub, Matrix.mulVec_add, Pi.add_apply, hS_j, add_zero]
  simpa [submatrixCols, Matrix.mulVec, dotProduct] using hT_j

/-- **Pythagorean positive residual inner-product identity (Eq. (21)):**
When adding column `k ∉ S` to prefix `S` (`T = insert k S`) with strictly positive coefficient
`g_T(k) > 0`, the inner product of the preceding residual `r_S` with column `g_k` equals
`(‖r_S‖₂² - ‖r_T‖₂²) / g_T(k)` and is strictly positive. -/
theorem peeling_step_pos_inner_product {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) {S T : Finset (Fin n)} {k : Fin n}
    (hkS : k ∉ S) (hT_eq : T = insert k S) (h : Fin m → ℝ)
    {gS : {j : Fin n // j ∈ S} → ℝ} {gT : {j : Fin n // j ∈ T} → ℝ}
    (hminS : IsLSMinimizer (submatrixCols G S) h gS)
    (hminT : IsLSMinimizer (submatrixCols G T) h gT)
    (hkT : k ∈ T) (hgTk : 0 < gT ⟨k, hkT⟩) :
    let rS := h - submatrixCols G S *ᵥ gS
    let rT := h - submatrixCols G T *ᵥ gT
    rS ⬝ᵥ (fun i => G i k) = (sqNorm rS - sqNorm rT) / gT ⟨k, hkT⟩ ∧
    0 < rS ⬝ᵥ (fun i => G i k) := by
  intro rS rT
  have hST : S ⊆ T := by rw [hT_eq]; exact Finset.subset_insert k S
  have hnormS := (lsMinimizer_iff_normalEq _ _ _).mp hminS
  have hnormT := (lsMinimizer_iff_normalEq _ _ _).mp hminT
  let liftS : {j : Fin n // j ∈ T} → ℝ := fun j => if hs : j.1 ∈ S then gS ⟨j.1, hs⟩ else 0
  have hlift_ext : extendZero liftS = extendZero gS := by
    funext j
    simp only [extendZero, liftS]
    by_cases hS : j ∈ S
    · simp [hS, hST hS]
    · by_cases hT : j ∈ T <;> simp [hS, hT]
  have hliftS : submatrixCols G S *ᵥ gS = submatrixCols G T *ᵥ liftS := by
    rw [← mulVec_extendZero G gS, ← mulVec_extendZero G liftS, hlift_ext]
  have hr_diff : rS - rT = submatrixCols G T *ᵥ (gT - liftS) := by
    simp only [rS, rT, hliftS, Matrix.mulVec_sub]
    abel
  -- rT is orthogonal to col(G_T), hence to rS - rT
  have hrT_orth : rT ⬝ᵥ (rS - rT) = 0 := by
    rw [hr_diff, ← dotProduct_transpose_mulVec, hnormT, zero_dotProduct]
  have hrS_dot_diff : rS ⬝ᵥ (rS - rT) = sqNorm (rS - rT) := by
    rw [sqNorm_eq_dotProduct]
    have hsub : (rS - rT) ⬝ᵥ (rS - rT) = rS ⬝ᵥ (rS - rT) - rT ⬝ᵥ (rS - rT) :=
      sub_dotProduct rS rT (rS - rT)
    linarith
  have hpyth : sqNorm rS - sqNorm rT = sqNorm (rS - rT) := by
    have hsum : rS = rT + (rS - rT) := by abel
    conv_lhs => arg 1; rw [hsum]
    rw [sqNorm_add_expand, hrT_orth]
    ring
  -- Express rS - rT = gT(k) * g_k + submatrixCols G S *ᵥ (gT|_S - gS)
  let diffS : {j : Fin n // j ∈ S} → ℝ := fun j => gT ⟨j.1, hST j.2⟩ - gS j
  have hdecomp : extendZero gT - extendZero gS =
      gT ⟨k, hkT⟩ • Pi.single k (1 : ℝ) + extendZero diffS := by
    funext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, extendZero, diffS]
    by_cases hjk : j = k
    · subst hjk
      simp [hkT, hkS]
    · rw [Pi.single_eq_of_ne hjk, mul_zero, zero_add]
      by_cases hjS : j ∈ S
      · simp [hjS, hST hjS]
      · have hjT : j ∉ T := by
          rw [hT_eq, Finset.mem_insert]
          push Not
          exact ⟨hjk, hjS⟩
        simp [hjS, hjT]
  have hr_diff_decomp : rS - rT =
      gT ⟨k, hkT⟩ • (fun i => G i k) + submatrixCols G S *ᵥ diffS := by
    rw [hr_diff, Matrix.mulVec_sub, ← hliftS, ← mulVec_extendZero G gT, ← mulVec_extendZero G gS,
      ← Matrix.mulVec_sub, hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_extendZero]
    congr 2
    funext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  -- rS is orthogonal to col(G_S)
  have hrS_orth : rS ⬝ᵥ (submatrixCols G S *ᵥ diffS) = 0 := by
    rw [← dotProduct_transpose_mulVec, hnormS, zero_dotProduct]
  have hinner_eq : gT ⟨k, hkT⟩ * (rS ⬝ᵥ (fun i => G i k)) = sqNorm rS - sqNorm rT := by
    rw [hpyth, ← hrS_dot_diff, hr_diff_decomp, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hrS_orth, add_zero]
  have hdiff_ne : rS - rT ≠ 0 := by
    intro h0
    have hG0 : G *ᵥ (extendZero gT - extendZero gS) = 0 := by
      rw [Matrix.mulVec_sub, mulVec_extendZero, mulVec_extendZero]
      have : submatrixCols G T *ᵥ gT - submatrixCols G S *ᵥ gS = rS - rT := by
        simp only [rS, rT]; abel
      rw [this, h0]
    have hzero := (hasIndepCols_iff_mulVec_eq_zero G).mp hG _ hG0
    have hk0 : (extendZero gT - extendZero gS) k = 0 := by rw [hzero]; rfl
    simp only [Pi.sub_apply, extendZero, hkT, hkS, ↓reduceDIte, sub_zero] at hk0
    linarith
  have hsq_pos : 0 < sqNorm rS - sqNorm rT := by
    rw [hpyth]
    exact sqNorm_pos_of_ne_zero hdiff_ne
  have hformula : rS ⬝ᵥ (fun i => G i k) = (sqNorm rS - sqNorm rT) / gT ⟨k, hkT⟩ := by
    rw [← hinner_eq, mul_div_cancel_left₀ _ (ne_of_gt hgTk)]
  refine ⟨hformula, ?_⟩
  rw [hformula]
  exact div_pos hsq_pos hgTk

/-- Core induction for Theorem 11(b): produces a column permutation `σ` such that every prefix
`S_t = {j | (σ⁻¹ j).val < t}` (`1 ≤ t ≤ n`) has a nonnegative (strictly positive if `y > 0`)
least-squares minimizer of `‖G y - G_{S_t} x‖₂²`. -/
lemma peeling_chain_core : ∀ (n : ℕ) (m : ℕ), 1 ≤ n →
    ∀ (G : Matrix (Fin m) (Fin n) ℝ), HasIndepCols G →
    ∀ (y : Fin n → ℝ), (∀ j, 0 ≤ y j) →
    ∃ σ : Equiv.Perm (Fin n),
      ∀ t : ℕ, 1 ≤ t → t ≤ n →
        let S : Finset (Fin n) := Finset.univ.filter (fun j => (σ.symm j).val < t)
        ∃ g : {j : Fin n // j ∈ S} → ℝ,
          IsLSMinimizer (submatrixCols G S) (G *ᵥ y) g ∧
          (∀ j, 0 ≤ g j) ∧
          ((∀ j, 0 < y j) → ∀ j, 0 < g j)
  | 0, _, hn, _, _, _, _ => by omega
  | 1, m, _, G, _, y, hy => by
    refine ⟨Equiv.refl (Fin 1), ?_⟩
    intro t ht1 ht2 S
    have ht : t = 1 := by omega
    refine ⟨fun j => y j.1, ?_, fun j => hy j.1, fun hypos j => hypos j.1⟩
    have hS : S = Finset.univ := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ht, Equiv.refl_symm,
        Equiv.refl_apply, j.isLt]
    have heq : submatrixCols G S *ᵥ (fun j => y j.1) = G *ᵥ y := by
      rw [← mulVec_extendZero]
      congr 1
      funext j
      have hj : j ∈ S := by rw [hS]; exact Finset.mem_univ j
      simp [extendZero, hj]
    rw [← heq]
    exact lsMinimizer_mulVec _ _
  | n + 2, m, _, G, hG, y, hy => by
    obtain ⟨k_star, _, hmin_peel, hnn_peel, hpos_peel⟩ :=
      theorem11a_peeling_step (by omega : 2 ≤ n + 2) G hG y hy
    let G' : Matrix (Fin m) (Fin (n + 1)) ℝ := fun i j => G i (k_star.succAbove j)
    let y' : Fin (n + 1) → ℝ := fun j => peelCoord G y k_star ⟨k_star.succAbove j, k_star.succAbove_ne j⟩
    have hG' : HasIndepCols G' := hG.comp k_star.succAbove (Fin.succAbove_right_injective)
    have hy' : ∀ j, 0 ≤ y' j := fun j => hnn_peel ⟨k_star.succAbove j, k_star.succAbove_ne j⟩
    obtain ⟨σ', hσ'⟩ := peeling_chain_core (n + 1) m (by omega) G' hG' y' hy'
    -- Extend σ' to Fin (n + 2) by sending Fin.last (n + 1) ↦ k_star and i.castSucc ↦ k_star.succAbove (σ' i)
    let f : Fin (n + 2) → Fin (n + 2) :=
      Fin.lastCases k_star (fun i => k_star.succAbove (σ' i))
    have hf_inj : Function.Injective f := by
      intro a b
      refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;> intro hab
      · rfl
      · simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact absurd hab.symm (k_star.succAbove_ne (σ' j))
      · simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact absurd hab (k_star.succAbove_ne (σ' i))
      · simp only [f, Fin.lastCases_castSucc] at hab
        have h1 := Fin.succAbove_right_injective hab
        have h2 := σ'.injective h1
        rw [h2]
    let σ : Equiv.Perm (Fin (n + 2)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hσ_last : σ (Fin.last (n + 1)) = k_star := by
      simp [σ, f]
    have hσ_cast : ∀ i : Fin (n + 1), σ i.castSucc = k_star.succAbove (σ' i) := by
      intro i; simp [σ, f]
    -- Link G' *ᵥ y' to submatrixCols G T *ᵥ yT where T = univ.erase k_star
    let T : Finset (Fin (n + 2)) := Finset.univ.erase k_star
    let yT : {j : Fin (n + 2) // j ∈ T} → ℝ :=
      fun j => peelCoord G y k_star ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
    have hGy'_eq : G' *ᵥ y' = submatrixCols G T *ᵥ yT := by
      funext i
      simp only [Matrix.mulVec, dotProduct, G', y', submatrixCols, yT]
      refine Finset.sum_bij (fun j _ => ⟨k_star.succAbove j, Finset.mem_erase.mpr
          ⟨k_star.succAbove_ne j, Finset.mem_univ _⟩⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro a _ b _ h
        exact Fin.succAbove_right_injective (congr_arg Subtype.val h)
      · intro j _
        have hjne : j.1 ≠ k_star := (Finset.mem_erase.mp j.2).1
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hjne
        exact ⟨a, Finset.mem_univ a, Subtype.ext ha⟩
      · intro j _; rfl
    have hminT : IsLSMinimizer (submatrixCols G T) (G *ᵥ y) yT := by
      rw [lsMinimizer_iff_normalEq] at hmin_peel ⊢
      have hcol_eq : submatrixCols G T *ᵥ yT = colSubmatrix G k_star *ᵥ peelCoord G y k_star := by
        funext i
        simp only [Matrix.mulVec, dotProduct, submatrixCols, colSubmatrix, yT]
        refine Finset.sum_bij (fun j _ => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)
        · intro j _; exact ⟨⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
            Finset.mem_univ _, Subtype.ext rfl⟩
        · intro _ _; rfl
      rw [hcol_eq]
      funext j
      have := congr_fun hmin_peel ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
      simpa [submatrixCols, colSubmatrix, Matrix.mulVec, dotProduct] using this
    refine ⟨σ, ?_⟩
    intro t ht1 ht2 S
    by_cases ht_top : t = n + 2
    · -- Full prefix t = n + 2: S = univ, g = y
      have hS : S = Finset.univ := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ht_top, (σ.symm j).isLt]
      refine ⟨fun j => y j.1, ?_, fun j => hy j.1, fun hypos j => hypos j.1⟩
      have heq : submatrixCols G S *ᵥ (fun j => y j.1) = G *ᵥ y := by
        rw [← mulVec_extendZero]
        congr 1; funext j
        have hj : j ∈ S := by rw [hS]; exact Finset.mem_univ j
        simp [extendZero, hj]
      rw [← heq]
      exact lsMinimizer_mulVec _ _
    · -- Proper prefix 1 ≤ t ≤ n + 1: pull back from IH on (G', y') via tower lemma
      have ht_le : t ≤ n + 1 := by omega
      obtain ⟨g', hg'_min, hg'_nn, hg'_pos⟩ := hσ' t ht1 ht_le
      let S' : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => (σ'.symm j).val < t)
      have hST : S ⊆ T := by
        intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hjk
        rw [hjk] at hj
        have hsym : σ.symm k_star = Fin.last (n + 1) := by
          rw [Equiv.symm_apply_eq]; exact hσ_last.symm
        rw [hsym] at hj
        simp only [Fin.val_last] at hj
        omega
      have hmap_mem : ∀ j : {j : Fin (n + 2) // j ∈ S},
          ∃ a : {a : Fin (n + 1) // a ∈ S'}, k_star.succAbove a.1 = j.1 := by
        intro j
        have hjS : (σ.symm j.1).val < t := by
          have := j.2; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
        have hlt : (σ.symm j.1).val < n + 1 := by omega
        let idx : Fin (n + 1) := ⟨(σ.symm j.1).val, hlt⟩
        have hcast : idx.castSucc = σ.symm j.1 := Fin.ext rfl
        have hj_eq : j.1 = k_star.succAbove (σ' idx) := by
          have := congr_arg σ hcast
          rw [Equiv.apply_symm_apply, hσ_cast] at this
          exact this.symm
        have haS' : σ' idx ∈ S' := by
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact hjS
        exact ⟨⟨σ' idx, haS'⟩, hj_eq.symm⟩
      -- Equivalence between {a // a ∈ S'} and {j // j ∈ S}
      have hsucc_mem : ∀ a : {a : Fin (n + 1) // a ∈ S'}, k_star.succAbove a.1 ∈ S := by
        intro a
        have haS' : (σ'.symm a.1).val < t := by
          have := a.2; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
        have hσa : σ (σ'.symm a.1).castSucc = k_star.succAbove a.1 := by
          rw [hσ_cast, Equiv.apply_symm_apply]
        have hsym : σ.symm (k_star.succAbove a.1) = (σ'.symm a.1).castSucc := by
          rw [Equiv.symm_apply_eq]; exact hσa.symm
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hsym, Fin.val_castSucc]
        exact haS'
      let eS : {a : Fin (n + 1) // a ∈ S'} ≃ {j : Fin (n + 2) // j ∈ S} :=
        Equiv.ofBijective (fun a => ⟨k_star.succAbove a.1, hsucc_mem a⟩)
          ⟨fun a b h => Subtype.ext (Fin.succAbove_right_injective (Subtype.mk.inj h)),
           fun j => let ⟨a, ha⟩ := hmap_mem j; ⟨a, Subtype.ext ha⟩⟩
      have heS_val : ∀ a : {a : Fin (n + 1) // a ∈ S'}, (eS a).1 = k_star.succAbove a.1 :=
        fun _ => rfl
      let g : {j : Fin (n + 2) // j ∈ S} → ℝ := fun j => g' (eS.symm j)
      have hmul_eq : submatrixCols G S *ᵥ g = submatrixCols G' S' *ᵥ g' := by
        funext i
        simp only [Matrix.mulVec, dotProduct, submatrixCols, g]
        symm
        refine Fintype.sum_equiv eS _ _ (fun a => ?_)
        rw [heS_val a, Equiv.symm_apply_apply]
      have hminS_from_T : IsLSMinimizer (submatrixCols G S) (submatrixCols G T *ᵥ yT) g := by
        rw [lsMinimizer_iff_normalEq] at hg'_min ⊢
        rw [← hGy'_eq, hmul_eq]
        funext j
        have ha := congr_fun hg'_min (eS.symm j)
        have hcol : ∀ i, G i j.1 = G' i (eS.symm j).1 := by
          intro i
          have h1 : (eS (eS.symm j)).1 = j.1 := congr_arg Subtype.val (eS.apply_symm_apply j)
          rw [heS_val] at h1
          rw [← h1]
        simp only [submatrixCols, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Pi.zero_apply] at ha ⊢
        simp_rw [hcol]
        exact ha
      refine ⟨g, lsMinimizer_tower G hST (G *ᵥ y) hminT hminS_from_T,
        fun j => hg'_nn (eS.symm j), fun hypos j => ?_⟩
      apply hg'_pos
      intro a
      exact hpos_peel hypos ⟨k_star.succAbove a, k_star.succAbove_ne a⟩

/-- **Theorem 11(b) (Unconditional peeling chain & positive residual correlations, Appendix H Lemma 3):**
For EVERY `1 ≤ n`, EVERY full-column-rank real matrix `G ∈ ℝ^{m × n}` (no nonnegativity, no
Conjecture 1!), and EVERY `y ∈ ℝ_{\ge 0}^n`, there exists a column permutation `σ : Equiv.Perm (Fin n)`
such that for every prefix length `1 ≤ t ≤ n`:
1. the unconstrained least-squares projection `g^{(t)}` of `G y` onto the first `t` columns
   `S_t = {j | (σ⁻¹ j).val < t}` is entrywise nonnegative;
2. whenever `y > 0` strictly, `g^{(t)} > 0` strictly AND for every `1 ≤ t ≤ n` the newly added
   column `col_t = σ(t - 1)` satisfies Eq. (21):
   `⟨r_{t-1}, g_{col_t}⟩ = (‖r_{t-1}‖₂² - ‖r_t‖₂²) / g^{(t)}(col_t) > 0`. -/
theorem theorem11b_peeling_chain {m n : ℕ} (hn : 1 ≤ n)
    (G : Matrix (Fin m) (Fin n) ℝ) (hG : HasIndepCols G)
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ t : ℕ, (ht1 : 1 ≤ t) → (ht2 : t ≤ n) →
        let S : Finset (Fin n) := Finset.univ.filter (fun j => (σ.symm j).val < t)
        let S_prev : Finset (Fin n) := Finset.univ.filter (fun j => (σ.symm j).val < t - 1)
        let col_t : Fin n := σ ⟨t - 1, by omega⟩
        ∃ g : {j : Fin n // j ∈ S} → ℝ,
          IsLSMinimizer (submatrixCols G S) (G *ᵥ y) g ∧
          (∀ j, 0 ≤ g j) ∧
          ((∀ j, 0 < y j) →
            (∀ j, 0 < g j) ∧
            ∀ (g_prev : {j : Fin n // j ∈ S_prev} → ℝ),
              IsLSMinimizer (submatrixCols G S_prev) (G *ᵥ y) g_prev →
              ∃ hcol : col_t ∈ S,
                let r_prev := G *ᵥ y - submatrixCols G S_prev *ᵥ g_prev
                let r_curr := G *ᵥ y - submatrixCols G S *ᵥ g
                r_prev ⬝ᵥ (fun i => G i col_t) =
                  (sqNorm r_prev - sqNorm r_curr) / g ⟨col_t, hcol⟩ ∧
                0 < r_prev ⬝ᵥ (fun i => G i col_t)) := by
  obtain ⟨σ, hσ⟩ := peeling_chain_core n m hn G hG y hy
  refine ⟨σ, ?_⟩
  intro t ht1 ht2 S S_prev col_t
  obtain ⟨g, hmin, hnn, hpos⟩ := hσ t ht1 ht2
  refine ⟨g, hmin, hnn, fun hypos => ?_⟩
  have hgpos : ∀ j, 0 < g j := hpos hypos
  refine ⟨hgpos, fun g_prev hmin_prev => ?_⟩
  have hcolS : col_t ∈ S := by
    simp only [S, col_t, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    omega
  have hcol_not_prev : col_t ∉ S_prev := by
    simp only [S_prev, col_t, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    omega
  have hS_eq : S = insert col_t S_prev := by
    ext j
    simp only [S, S_prev, col_t, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_cases heq : (σ.symm j).val = t - 1
      · left
        have h1 : σ.symm j = ⟨t - 1, by omega⟩ := Fin.ext heq
        rw [← h1, Equiv.apply_symm_apply]
      · right; omega
    · rintro (rfl | hlt)
      · simp only [Equiv.symm_apply_apply]; omega
      · omega
  refine ⟨hcolS, peeling_step_pos_inner_product G hG hcol_not_prev hS_eq (G *ᵥ y)
    hmin_prev hmin hcolS (hgpos ⟨col_t, hcolS⟩)⟩

/-- **Unconditional Rescue of Theorem 7 (Zhang & Tepedelenlioglu 2014):**
For ANY dictionary `A ∈ ℝ^{m × N}` (even without nonnegativity!), ANY target signal `h = A_S y`
supported on an `s`-element linearly independent subset `S` (`1 ≤ s`) with strictly positive
weights `y > 0`, there exists a column ordering `π : Fin s ≃ {j // j ∈ S}` whose prefix
submatrices `P_t = {π 0, ..., π (t-1)}` yield strictly positive unconstrained LS solutions
`g^{(t)} > 0`, strictly positive residual correlations `⟨r_{t-1}, a_{π(t-1)}⟩ > 0` at every
depth `1 ≤ t ≤ s`, and exact zero residual `r_s = 0` at depth `s`, without Conjecture 1. -/
theorem theorem7_zt14_unconditional_rescue {m N s : ℕ} (hs : 1 ≤ s)
    (A : Matrix (Fin m) (Fin N) ℝ) (S : Finset (Fin N)) (hcard : S.card = s)
    (hS_indep : LinearIndependent ℝ (fun j : {j : Fin N // j ∈ S} => fun i => A i j.1))
    (y : {j : Fin N // j ∈ S} → ℝ) (hy : ∀ j, 0 < y j) :
    let h := submatrixCols A S *ᵥ y
    ∃ e : Fin s ≃ {j : Fin N // j ∈ S},
      (∀ t : ℕ, (ht1 : 1 ≤ t) → (ht2 : t ≤ s) →
        let P_t : Finset (Fin N) := (Finset.univ.filter (fun i : Fin s => i.val < t)).image (fun i => (e i).1)
        let P_prev : Finset (Fin N) := (Finset.univ.filter (fun i : Fin s => i.val < t - 1)).image (fun i => (e i).1)
        ∃ g : {j : Fin N // j ∈ P_t} → ℝ,
          IsLSMinimizer (submatrixCols A P_t) h g ∧
          (∀ j, 0 < g j) ∧
          ∀ g_prev : {j : Fin N // j ∈ P_prev} → ℝ,
            IsLSMinimizer (submatrixCols A P_prev) h g_prev →
            0 < (h - submatrixCols A P_prev *ᵥ g_prev) ⬝ᵥ (fun i => A i (e ⟨t - 1, by omega⟩).1)) ∧
      (∀ g_s : {j : Fin N // j ∈ S} → ℝ,
        IsLSMinimizer (submatrixCols A S) h g_s → h - submatrixCols A S *ᵥ g_s = 0) := by
  intro h
  have hcard_sub : Fintype.card {j : Fin N // j ∈ S} = s := by
    rw [Fintype.card_coe, hcard]
  let e0 : Fin s ≃ {j : Fin N // j ∈ S} := (Fintype.equivFinOfCardEq hcard_sub).symm
  let G : Matrix (Fin m) (Fin s) ℝ := fun i j => A i (e0 j).1
  let yG : Fin s → ℝ := fun j => y (e0 j)
  have hG : HasIndepCols G := hS_indep.comp e0 e0.injective
  have hyG_pos : ∀ j, 0 < yG j := fun j => hy (e0 j)
  have hyG_nn : ∀ j, 0 ≤ yG j := fun j => le_of_lt (hyG_pos j)
  have hGy_eq : G *ᵥ yG = h := by
    funext i
    simp only [Matrix.mulVec, dotProduct, G, yG, h, submatrixCols]
    exact Fintype.sum_equiv e0 _ _ (fun _ => rfl)
  obtain ⟨σ, hσ⟩ := theorem11b_peeling_chain hs G hG yG hyG_nn
  let e : Fin s ≃ {j : Fin N // j ∈ S} := σ.trans e0
  refine ⟨e, ?_, ?_⟩
  · intro t ht1 ht2 P_t P_prev
    obtain ⟨gG, hminG, _, hposG_and_ip⟩ := hσ t ht1 ht2
    obtain ⟨hgG_pos, hipG⟩ := hposG_and_ip hyG_pos
    let Q_t : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => (σ.symm j).val < t)
    let Q_prev : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => (σ.symm j).val < t - 1)
    have hP_eq : ∀ u : ℕ, (Finset.univ.filter (fun i : Fin s => i.val < u)).image (fun i => (e i).1) =
        (Finset.univ.filter (fun j : Fin s => (σ.symm j).val < u)).image (fun j => (e0 j).1) := by
      intro u
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.trans_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨σ i, by simpa using hi, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨σ.symm j, hj, by simp⟩
    have hPt_eq : P_t = Q_t.image (fun j => (e0 j).1) := hP_eq t
    have hPprev_eq : P_prev = Q_prev.image (fun j => (e0 j).1) := hP_eq (t - 1)
    have he0_inj : Function.Injective (fun j : Fin s => (e0 j).1) :=
      Subtype.val_injective.comp e0.injective
    let eQ : {j : Fin s // j ∈ Q_t} ≃ {j : Fin N // j ∈ P_t} :=
      Equiv.ofBijective (fun j => ⟨(e0 j.1).1, hPt_eq ▸ Finset.mem_image_of_mem _ j.2⟩)
        ⟨fun a b hab => Subtype.ext (he0_inj (Subtype.mk.inj hab)),
         fun x => by
           have hx : x.1 ∈ Q_t.image (fun j => (e0 j).1) := hPt_eq ▸ x.2
           obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hx
           exact ⟨⟨j, hj⟩, Subtype.ext hjeq⟩⟩
    let eQp : {j : Fin s // j ∈ Q_prev} ≃ {j : Fin N // j ∈ P_prev} :=
      Equiv.ofBijective (fun j => ⟨(e0 j.1).1, hPprev_eq ▸ Finset.mem_image_of_mem _ j.2⟩)
        ⟨fun a b hab => Subtype.ext (he0_inj (Subtype.mk.inj hab)),
         fun x => by
           have hx : x.1 ∈ Q_prev.image (fun j => (e0 j).1) := hPprev_eq ▸ x.2
           obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hx
           exact ⟨⟨j, hj⟩, Subtype.ext hjeq⟩⟩
    have heQ_val : ∀ a : {j : Fin s // j ∈ Q_t}, (eQ a).1 = (e0 a.1).1 := fun _ => rfl
    have heQp_val : ∀ a : {j : Fin s // j ∈ Q_prev}, (eQp a).1 = (e0 a.1).1 := fun _ => rfl
    let g : {j : Fin N // j ∈ P_t} → ℝ := fun j => gG (eQ.symm j)
    have hmul_t : submatrixCols A P_t *ᵥ g = submatrixCols G Q_t *ᵥ gG := by
      funext i
      simp only [Matrix.mulVec, dotProduct, submatrixCols, g]
      symm
      refine Fintype.sum_equiv eQ _ _ (fun a => ?_)
      rw [heQ_val a, Equiv.symm_apply_apply]
    have hmin_t : IsLSMinimizer (submatrixCols A P_t) h g := by
      rw [lsMinimizer_iff_normalEq] at hminG ⊢
      rw [hmul_t, ← hGy_eq]
      funext x
      have hx := congr_fun hminG (eQ.symm x)
      have hcol : ∀ i, A i x.1 = G i (eQ.symm x).1 := by
        intro i
        have h1 : (eQ (eQ.symm x)).1 = x.1 := congr_arg Subtype.val (eQ.apply_symm_apply x)
        rw [heQ_val] at h1
        rw [← h1]
      simp only [submatrixCols, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply] at hx ⊢
      simp_rw [hcol]
      exact hx
    refine ⟨g, hmin_t, fun j => hgG_pos (eQ.symm j), fun g_prev hmin_prev => ?_⟩
    let gG_prev : {j : Fin s // j ∈ Q_prev} → ℝ := fun j => g_prev (eQp j)
    have hmul_prev : submatrixCols G Q_prev *ᵥ gG_prev = submatrixCols A P_prev *ᵥ g_prev := by
      funext i
      simp only [Matrix.mulVec, dotProduct, submatrixCols, gG_prev]
      refine Fintype.sum_equiv eQp _ _ (fun a => ?_)
      rw [heQp_val a]
    have hminG_prev : IsLSMinimizer (submatrixCols G Q_prev) (G *ᵥ yG) gG_prev := by
      rw [lsMinimizer_iff_normalEq] at hmin_prev ⊢
      rw [hmul_prev, hGy_eq]
      funext a
      have ha := congr_fun hmin_prev (eQp a)
      simp only [submatrixCols, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply, heQp_val] at ha ⊢
      exact ha
    obtain ⟨_, _, hpos_ip⟩ := hipG gG_prev hminG_prev
    rw [hmul_prev, hGy_eq] at hpos_ip
    simpa [G, e, Equiv.trans_apply] using hpos_ip
  · intro g_s hmin_s
    have huniq := lsMinimizer_unique (submatrixCols A S) hS_indep h hmin_s
      (lsMinimizer_mulVec (submatrixCols A S) y)
    rw [huniq]
    simp [h]

/-! ### Remark 3: Algorithm 2 Depth-`s` Boundary Bug Witness and One-Line Repair -/

/-- `3 × 3` nonnegative dictionary matrix `A_bug` witnessing the Algorithm 2 depth-`s` bug
(Remark 3 of the manuscript). -/
def A_bug : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![2, 1, 0],
    ![2, 0, 1],
    ![1, 0, 0]]

/-- Target signal `h_bug = (1, 1, 0)ᵀ = a_2 + a_3` (exact `2`-sparse nonnegative solution). -/
def h_bug : Fin 3 → ℝ := ![1, 1, 0]

/-- `L_∞` residual threshold check `‖v‖_∞ < ε` for `v ∈ ℝ^m`. -/
def linfLt {m : ℕ} (v : Fin m → ℝ) (ε : ℝ) : Prop :=
  ∀ i : Fin m, |v i| < ε

/-- Published Algorithm 2 Line 18 depth update (`t := t + 1` unconditionally when `min g_t ≥ 0`). -/
def nextDepthPublished (t _s : ℕ) (_solved : Bool) : ℕ :=
  t + 1

/-- One-line patched Algorithm 2 Line 18 depth update:
`if t < s ∨ ‖r_t‖_∞ < ε then t := t + 1 else t`. -/
def nextDepthPatched (t s : ℕ) (solved : Bool) : ℕ :=
  if t < s ∨ solved then t + 1 else t

/-- Outer loop continuation predicate of Algorithm 2 (Line 1): `1 ≤ t ∧ t ≤ s ∧ ¬ solved`. -/
def alg2LoopActive (t s : ℕ) (solved : Bool) : Prop :=
  1 ≤ t ∧ t ≤ s ∧ solved = false

/-- **Remark 3 (Part 1: Exact algebraic certification of the `A_bug` trace at `s = 2`):**
Certifies every exact rational vector in Remark 3:
- `A_bug` is entrywise nonnegative and full column rank;
- exact `2`-sparse representation `h_bug = A_bug *ᵥ ![0, 1, 1]`;
- depth `t = 1`: `A_bugᵀ *ᵥ h_bug = ![4, 1, 1]` (column `0` uniquely maximizes correlation),
  LS solution `g_1 = 4/9 > 0`, residual `r_1 = ![1/9, 1/9, -4/9]`;
- depth `t = 2`: `A_bugᵀ *ᵥ r_1 = ![0, 1/9, 1/9]` (symmetric tie between columns `1` and `2`),
  branch `{0, 1}` gives `g_2 = (2/5, 1/5) > 0` with residual `r_2 = ![0, 1/5, -2/5]`,
  branch `{0, 2}` gives `g_2 = (2/5, 1/5) > 0` with residual `r_2 = ![1/5, 0, -2/5]`,
  both having `max_i |r_2 i| = 2/5 > 0`;
- true support `{1, 2}` gives `g_true = (1, 1) > 0` with zero residual `0`. -/
theorem alg2_bug_algebra :
    NonnegMatrix A_bug ∧
    HasIndepCols A_bug ∧
    h_bug = A_bug *ᵥ ![0, 1, 1] ∧
    A_bugᵀ *ᵥ h_bug = ![4, 1, 1] ∧
    (let S0 : Finset (Fin 3) := {0}
     let g1 : {j : Fin 3 // j ∈ S0} → ℝ := fun _ => 4 / 9
     let r1 : Fin 3 → ℝ := ![1 / 9, 1 / 9, -4 / 9]
     IsLSMinimizer (submatrixCols A_bug S0) h_bug g1 ∧
     h_bug - submatrixCols A_bug S0 *ᵥ g1 = r1 ∧
     A_bugᵀ *ᵥ r1 = ![0, 1 / 9, 1 / 9]) ∧
    (let S01 : Finset (Fin 3) := {0, 1}
     let g2a : {j : Fin 3 // j ∈ S01} → ℝ := fun j => if j.1 = 0 then 2 / 5 else 1 / 5
     let r2a : Fin 3 → ℝ := ![0, 1 / 5, -2 / 5]
     IsLSMinimizer (submatrixCols A_bug S01) h_bug g2a ∧
     (∀ j, 0 < g2a j) ∧
     h_bug - submatrixCols A_bug S01 *ᵥ g2a = r2a ∧
     |r2a 2| = 2 / 5) ∧
    (let S02 : Finset (Fin 3) := {0, 2}
     let g2b : {j : Fin 3 // j ∈ S02} → ℝ := fun j => if j.1 = 0 then 2 / 5 else 1 / 5
     let r2b : Fin 3 → ℝ := ![1 / 5, 0, -2 / 5]
     IsLSMinimizer (submatrixCols A_bug S02) h_bug g2b ∧
     (∀ j, 0 < g2b j) ∧
     h_bug - submatrixCols A_bug S02 *ᵥ g2b = r2b ∧
     |r2b 2| = 2 / 5) ∧
    (let S12 : Finset (Fin 3) := {1, 2}
     let gtrue : {j : Fin 3 // j ∈ S12} → ℝ := fun _ => 1
     IsLSMinimizer (submatrixCols A_bug S12) h_bug gtrue ∧
     (∀ j, 0 < gtrue j) ∧
     h_bug - submatrixCols A_bug S12 *ᵥ gtrue = 0) := by
  have hnn : NonnegMatrix A_bug := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A_bug]
  have hG : HasIndepCols A_bug := by
    rw [hasIndepCols_iff_mulVec_eq_zero]
    intro x hx
    have h0 : 2 * x 0 + x 1 = 0 := by
      simpa [A_bug, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hx 0
    have h1 : 2 * x 0 + x 2 = 0 := by
      simpa [A_bug, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hx 1
    have h2 : x 0 = 0 := by
      simpa [A_bug, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hx 2
    funext i; fin_cases i <;> (simp; linarith)
  have hsol : h_bug = A_bug *ᵥ ![0, 1, 1] := by
    funext i; fin_cases i <;> simp [h_bug, A_bug, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcorr0 : A_bugᵀ *ᵥ h_bug = ![4, 1, 1] := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
    fin_cases j <;> simp [A_bug, h_bug]
    norm_num
  -- Depth 1: S0 = {0}
  have hstep1 :
      let S0 : Finset (Fin 3) := {0}
      let g1 : {j : Fin 3 // j ∈ S0} → ℝ := fun _ => 4 / 9
      let r1 : Fin 3 → ℝ := ![1 / 9, 1 / 9, -4 / 9]
      IsLSMinimizer (submatrixCols A_bug S0) h_bug g1 ∧
      h_bug - submatrixCols A_bug S0 *ᵥ g1 = r1 ∧
      A_bugᵀ *ᵥ r1 = ![0, 1 / 9, 1 / 9] := by
    intro S0 g1 r1
    have hr1 : h_bug - submatrixCols A_bug S0 *ᵥ g1 = r1 := by
      rw [← mulVec_extendZero]
      funext i
      fin_cases i <;>
        simp [h_bug, r1, A_bug, extendZero, S0, g1, Matrix.mulVec, dotProduct] <;> norm_num
    have hcorr1 : A_bugᵀ *ᵥ r1 = ![0, 1 / 9, 1 / 9] := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
      fin_cases j <;> simp [A_bug, r1]
      norm_num
    refine ⟨?_, hr1, hcorr1⟩
    rw [lsMinimizer_iff_normalEq, hr1]
    funext ⟨j, hj⟩
    have hj0 : j = 0 := Finset.mem_singleton.mp hj
    subst hj0
    simpa [submatrixCols, Matrix.mulVec, dotProduct] using congr_fun hcorr1 0
  -- Depth 2 branch a: S01 = {0, 1}
  have hstep2a :
      let S01 : Finset (Fin 3) := {0, 1}
      let g2a : {j : Fin 3 // j ∈ S01} → ℝ := fun j => if j.1 = 0 then 2 / 5 else 1 / 5
      let r2a : Fin 3 → ℝ := ![0, 1 / 5, -2 / 5]
      IsLSMinimizer (submatrixCols A_bug S01) h_bug g2a ∧
      (∀ j, 0 < g2a j) ∧
      h_bug - submatrixCols A_bug S01 *ᵥ g2a = r2a ∧
      |r2a 2| = 2 / 5 := by
    intro S01 g2a r2a
    have hr2a : h_bug - submatrixCols A_bug S01 *ᵥ g2a = r2a := by
      rw [← mulVec_extendZero]
      funext i
      fin_cases i <;>
        simp [h_bug, r2a, A_bug, extendZero, S01, g2a, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;> norm_num
    have hmin2a : IsLSMinimizer (submatrixCols A_bug S01) h_bug g2a := by
      rw [lsMinimizer_iff_normalEq, hr2a]
      funext ⟨j, hj⟩
      have hcases : j = 0 ∨ j = 1 := by simpa [S01] using hj
      rcases hcases with rfl | rfl <;>
        simp [submatrixCols, A_bug, r2a, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    have hpos2a : ∀ j, 0 < g2a j := by intro j; dsimp [g2a]; split_ifs <;> norm_num
    have habs2a : |r2a 2| = 2 / 5 := by simp [r2a]; norm_num
    exact ⟨hmin2a, hpos2a, hr2a, habs2a⟩
  -- Depth 2 branch b: S02 = {0, 2}
  have hstep2b :
      let S02 : Finset (Fin 3) := {0, 2}
      let g2b : {j : Fin 3 // j ∈ S02} → ℝ := fun j => if j.1 = 0 then 2 / 5 else 1 / 5
      let r2b : Fin 3 → ℝ := ![1 / 5, 0, -2 / 5]
      IsLSMinimizer (submatrixCols A_bug S02) h_bug g2b ∧
      (∀ j, 0 < g2b j) ∧
      h_bug - submatrixCols A_bug S02 *ᵥ g2b = r2b ∧
      |r2b 2| = 2 / 5 := by
    intro S02 g2b r2b
    have hr2b : h_bug - submatrixCols A_bug S02 *ᵥ g2b = r2b := by
      rw [← mulVec_extendZero]
      funext i
      fin_cases i <;>
        simp [h_bug, r2b, A_bug, extendZero, S02, g2b, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;> norm_num
    have hmin2b : IsLSMinimizer (submatrixCols A_bug S02) h_bug g2b := by
      rw [lsMinimizer_iff_normalEq, hr2b]
      funext ⟨j, hj⟩
      have hcases : j = 0 ∨ j = 2 := by simpa [S02] using hj
      rcases hcases with rfl | rfl <;>
        simp [submatrixCols, A_bug, r2b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    have hpos2b : ∀ j, 0 < g2b j := by intro j; dsimp [g2b]; split_ifs <;> norm_num
    have habs2b : |r2b 2| = 2 / 5 := by simp [r2b]; norm_num
    exact ⟨hmin2b, hpos2b, hr2b, habs2b⟩
  -- True support S12 = {1, 2}
  have htrue :
      let S12 : Finset (Fin 3) := {1, 2}
      let gtrue : {j : Fin 3 // j ∈ S12} → ℝ := fun _ => 1
      IsLSMinimizer (submatrixCols A_bug S12) h_bug gtrue ∧
      (∀ j, 0 < gtrue j) ∧
      h_bug - submatrixCols A_bug S12 *ᵥ gtrue = 0 := by
    intro S12 gtrue
    have hr0 : h_bug - submatrixCols A_bug S12 *ᵥ gtrue = 0 := by
      rw [← mulVec_extendZero]
      funext i
      fin_cases i <;>
        simp [h_bug, A_bug, extendZero, S12, gtrue, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨?_, fun _ => one_pos, hr0⟩
    rw [lsMinimizer_iff_normalEq, hr0, Matrix.mulVec_zero]
  exact ⟨hnn, hG, hsol, hcorr0, hstep1, hstep2a, hstep2b, htrue⟩

/-- **Remark 3 (Part 2: Boundary termination bug vs. one-line repair theorem):**
For any tolerance `0 < ε ≤ 2/5` at sparsity bound `s = 2`:
1. On both depth-2 branches `{0, 1}` and `{0, 2}` of `(A_bug, h_bug)`, `g_2 > 0` while `¬ linfLt r_2 ε`;
   the published Line 18 update sets `t' = nextDepthPublished 2 2 false = 3 > 2`, terminating
   the outer loop (`¬ alg2LoopActive 3 2 false`) with failure `f = false` despite `h_bug = A_bug *ᵥ ![0, 1, 1]`.
2. With the literal one-line patch `nextDepthPatched`, the unsuccessful depth-2 step keeps
   `t' = nextDepthPatched 2 2 false = 2` (`alg2LoopActive 2 2 false`), preventing premature exit
   and allowing backtracking to `{1, 2}`, where `r_1 = ![0, 1, 0]` has `a_2 ⬝ᵥ r_1 = 1 > 0`,
   `g_2 = ![1, 1] > 0`, `r_2 = 0` (`linfLt 0 ε`), and `nextDepthPatched 2 2 true = 3` exits with
   exact recovery `f = true`. -/
theorem alg2_bug_and_one_line_repair {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 2 / 5) :
    -- 1. Published Line 18 prematurely exits with failure at depth s = 2 on both branches
    (¬ linfLt (![0, 1 / 5, -2 / 5] : Fin 3 → ℝ) ε ∧
     ¬ linfLt (![1 / 5, 0, -2 / 5] : Fin 3 → ℝ) ε ∧
     nextDepthPublished 2 2 false = 3 ∧
     ¬ alg2LoopActive (nextDepthPublished 2 2 false) 2 false) ∧
    -- 2. One-line patched Line 18 keeps loop active at t = s = 2 when unsolved, and exits cleanly when solved
    (nextDepthPatched 2 2 false = 2 ∧
     alg2LoopActive (nextDepthPatched 2 2 false) 2 false ∧
     linfLt (0 : Fin 3 → ℝ) ε ∧
     nextDepthPatched 2 2 true = 3 ∧
     ¬ alg2LoopActive (nextDepthPatched 2 2 true) 2 true) ∧
    -- 3. Backtracking path {1} → {1, 2} is strictly positive at every step with positive correlations
    (let S1 : Finset (Fin 3) := {1}
     let g1_ok : {j : Fin 3 // j ∈ S1} → ℝ := fun _ => 1
     let r1_ok : Fin 3 → ℝ := ![0, 1, 0]
     0 < h_bug ⬝ᵥ (fun i => A_bug i 1) ∧
     IsLSMinimizer (submatrixCols A_bug S1) h_bug g1_ok ∧
     (∀ j, 0 < g1_ok j) ∧
     h_bug - submatrixCols A_bug S1 *ᵥ g1_ok = r1_ok ∧
     0 < r1_ok ⬝ᵥ (fun i => A_bug i 2)) := by
  have hnot_a : ¬ linfLt (![0, 1 / 5, -2 / 5] : Fin 3 → ℝ) ε := by
    intro hlt
    have h2 : |(-2 / 5 : ℝ)| < ε := hlt 2
    norm_num at h2
    linarith
  have hnot_b : ¬ linfLt (![1 / 5, 0, -2 / 5] : Fin 3 → ℝ) ε := by
    intro hlt
    have h2 : |(-2 / 5 : ℝ)| < ε := hlt 2
    norm_num at h2
    linarith
  have hzero_lt : linfLt (0 : Fin 3 → ℝ) ε := by
    intro i; simp [hε0]
  refine ⟨⟨hnot_a, hnot_b, rfl, by simp [alg2LoopActive, nextDepthPublished]⟩,
    ⟨by simp [nextDepthPatched], by simp [alg2LoopActive, nextDepthPatched], hzero_lt,
     by simp [nextDepthPatched], by simp [alg2LoopActive, nextDepthPatched]⟩, ?_⟩
  intro S1 g1_ok r1_ok
  have hdot1 : h_bug ⬝ᵥ (fun i => A_bug i 1) = 1 := by
    simp [h_bug, A_bug, dotProduct, Fin.sum_univ_three]
  have hr1 : h_bug - submatrixCols A_bug S1 *ᵥ g1_ok = r1_ok := by
    rw [← mulVec_extendZero]
    funext i
    fin_cases i <;>
      simp [h_bug, r1_ok, A_bug, extendZero, S1, g1_ok, Matrix.mulVec, dotProduct]
  have hmin1 : IsLSMinimizer (submatrixCols A_bug S1) h_bug g1_ok := by
    rw [lsMinimizer_iff_normalEq, hr1]
    funext ⟨j, hj⟩
    have hj1 : j = 1 := Finset.mem_singleton.mp hj
    subst hj1
    simp [submatrixCols, A_bug, r1_ok, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdot2 : r1_ok ⬝ᵥ (fun i => A_bug i 2) = 1 := by
    simp [r1_ok, A_bug, dotProduct, Fin.sum_univ_three]
  exact ⟨by linarith, hmin1, fun _ => one_pos, hr1, by linarith⟩

end NonnegProj
