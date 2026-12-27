module

public import NonnegProj.SchurProjection
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Exact Sharpness for `n ≤ 3` (Theorem 3 and Corollary 4)

Formalizes Section 3 of the manuscript:
- Theorem 3: Conjecture 1 holds unconditionally for every nonnegative full-column-rank matrix
  with `n ∈ {1, 2, 3}` columns, with the constructive minimum normalized pairwise inner product
  witness rule and strict uniqueness criterion for `n = 3`.
- Explicit boundary witness `G3_uniq` (Eq. (3)) where column 3 is the unique valid column.
- Corollary 4: Automatic validity for `2 × 2` DMC channel-inclusion dictionaries (`n ≤ 3` by
  affine-hyperplane dimension) and standalone `BSC(p)` and `BEC(ε)ᵀ` controls.
-/

@[expose] public section

namespace NonnegProj

open scoped Matrix BigOperators

/-! ### Normalized Pairwise Inner Products -/

/-- Normalized pairwise inner product `a_{ij} = (g_iᵀ g_j) / (‖g_i‖₂ ‖g_j‖₂)`. -/
noncomputable def normInner {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  gram G i j / (Real.sqrt (gram G i i) * Real.sqrt (gram G j j))

lemma gram_nonneg_of_nonneg {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hnn : NonnegMatrix G)
    (i j : Fin n) : 0 ≤ gram G i j := by
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hnn r i) (hnn r j)

lemma normInner_symm {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    normInner G i j = normInner G j i := by
  simp only [normInner, gram_symm_entry G i j, mul_comm (Real.sqrt (gram G i i))]

lemma normInner_nonneg {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hnn : NonnegMatrix G)
    (i j : Fin n) : 0 ≤ normInner G i j := by
  unfold normInner
  exact div_nonneg (gram_nonneg_of_nonneg hnn i j) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma normInner_lt_one {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hG : HasIndepCols G)
    {i j : Fin n} (hij : i ≠ j) : normInner G i j < 1 := by
  have hA := gram_posDef hG
  have hii : 0 < gram G i i := hA.diag_pos
  have hjj : 0 < gram G j j := hA.diag_pos
  have hden : 0 < Real.sqrt (gram G i i) * Real.sqrt (gram G j j) :=
    mul_pos (Real.sqrt_pos.mpr hii) (Real.sqrt_pos.mpr hjj)
  rw [normInner, div_lt_one hden]
  have hcs : (gram G i j) ^ 2 < gram G i i * gram G j j := posDef_cauchy_schwarz_strict hA hij
  have hsq : (Real.sqrt (gram G i i) * Real.sqrt (gram G j j)) ^ 2 = gram G i i * gram G j j := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hii), Real.sq_sqrt (le_of_lt hjj)]
  nlinarith [sq_nonneg (gram G i j - Real.sqrt (gram G i i) * Real.sqrt (gram G j j)), hcs, hsq, hden]

/-! ### Explicit 2x2 and 3x3 Symmetric Matrix Inverses -/

lemma inv_symm_fin2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    A⁻¹ = (A.det)⁻¹ • ![![A 1 1, -A 0 1], ![-A 0 1, A 0 0]] := by
  have h10 : A 1 0 = A 0 1 := congr_fun (congr_fun hA 0) 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![A 1 1, -A 0 1], ![-A 0 1, A 0 0]]
  have hAB : A * B = A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [B, Fin.sum_univ_two, Matrix.det_fin_two, h10] <;> ring
  change A⁻¹ = (A.det)⁻¹ • B
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, hAB, smul_smul, inv_mul_cancel₀ hdet, one_smul]

lemma inv_symm_fin3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    A⁻¹ = (A.det)⁻¹ •
      ![![A 1 1 * A 2 2 - A 1 2 ^ 2, A 0 2 * A 1 2 - A 0 1 * A 2 2, A 0 1 * A 1 2 - A 0 2 * A 1 1],
        ![A 0 2 * A 1 2 - A 0 1 * A 2 2, A 0 0 * A 2 2 - A 0 2 ^ 2, A 0 1 * A 0 2 - A 0 0 * A 1 2],
        ![A 0 1 * A 1 2 - A 0 2 * A 1 1, A 0 1 * A 0 2 - A 0 0 * A 1 2, A 0 0 * A 1 1 - A 0 1 ^ 2]] := by
  have h10 : A 1 0 = A 0 1 := congr_fun (congr_fun hA 0) 1
  have h20 : A 2 0 = A 0 2 := congr_fun (congr_fun hA 0) 2
  have h21 : A 2 1 = A 1 2 := congr_fun (congr_fun hA 1) 2
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![A 1 1 * A 2 2 - A 1 2 ^ 2, A 0 2 * A 1 2 - A 0 1 * A 2 2, A 0 1 * A 1 2 - A 0 2 * A 1 1],
      ![A 0 2 * A 1 2 - A 0 1 * A 2 2, A 0 0 * A 2 2 - A 0 2 ^ 2, A 0 1 * A 0 2 - A 0 0 * A 1 2],
      ![A 0 1 * A 1 2 - A 0 2 * A 1 1, A 0 1 * A 0 2 - A 0 0 * A 1 2, A 0 0 * A 1 1 - A 0 1 ^ 2]]
  have hAB : A * B = A.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [B, Fin.sum_univ_three, Matrix.det_fin_three, h10, h20, h21] <;> ring
  change A⁻¹ = (A.det)⁻¹ • B
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, hAB, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-! ### Theorem 3(a) and 3(b): Cases `n = 1` and `n = 2` -/

/-- **Theorem 3(a):** Conjecture 1 holds vacuously for `n = 1`. -/
theorem theorem3_n1 {m : ℕ} (G : Matrix (Fin m) (Fin 1) ℝ) (hG : HasIndepCols G) :
    SatisfiesConj1 G := by
  rw [lemma2_conj1_iff_invGram G hG]
  refine ⟨0, fun j hj => ?_⟩
  exact False.elim (hj (Subsingleton.elim j 0))

/-- **Theorem 3(b):** For `n = 2`, every nonnegative full-column-rank matrix satisfies Conjecture 1
on BOTH columns, with exact projections `A_{01} / A_{11} ≥ 0` and `A_{01} / A_{00} ≥ 0`. -/
theorem theorem3_n2 {m : ℕ} (G : Matrix (Fin m) (Fin 2) ℝ) (hnn : NonnegMatrix G)
    (hG : HasIndepCols G) :
    (∀ k : Fin 2, ∃ xhat : {j : Fin 2 // j ≠ k} → ℝ,
      IsLSMinimizer (colSubmatrix G k) (fun i => G i k) xhat ∧
      (∀ j, xhat j = gram G j.1 k / gram G j.1 j.1) ∧
      (∀ j, 0 ≤ xhat j)) ∧
    SatisfiesConj1 G := by
  have hdet_pos : 0 < (gram G).det := det_gram_pos hG
  have hinv := inv_symm_fin2 (gram_isSymm G) (ne_of_gt hdet_pos)
  have h01 : 0 ≤ gram G 0 1 := gram_nonneg_of_nonneg hnn 0 1
  have h00 : 0 < gram G 0 0 := (gram_posDef hG).diag_pos
  have h11 : 0 < gram G 1 1 := (gram_posDef hG).diag_pos
  have hboth : ∀ k : Fin 2, ∃ xhat : {j : Fin 2 // j ≠ k} → ℝ,
      IsLSMinimizer (colSubmatrix G k) (fun i => G i k) xhat ∧
      (∀ j, xhat j = gram G j.1 k / gram G j.1 j.1) ∧
      (∀ j, 0 ≤ xhat j) := by
    intro k
    obtain ⟨_, hmin, _⟩ := lemma2_schur_projection G hG k
    refine ⟨fun j => -((gram G)⁻¹ j.1 k) / (gram G)⁻¹ k k, hmin, ?_, ?_⟩
    · intro j
      rcases j with ⟨j, hjk⟩
      fin_cases k <;> fin_cases j
      · exact absurd rfl hjk
      · rw [hinv]
        have h10 : gram G 1 0 = gram G 0 1 := gram_symm_entry G 1 0
        simp [h10]
        field_simp [ne_of_gt hdet_pos, ne_of_gt h11]
      · rw [hinv]
        simp
        field_simp [ne_of_gt hdet_pos, ne_of_gt h00]
      · exact absurd rfl hjk
    · intro j
      rcases j with ⟨j, hjk⟩
      fin_cases k <;> fin_cases j
      · exact absurd rfl hjk
      · rw [hinv]
        simp only [Fin.mk_zero, Fin.mk_one]
        have hpos : 0 < (gram G).det⁻¹ * gram G 1 1 := mul_pos (inv_pos.mpr hdet_pos) h11
        have hnum : 0 ≤ -((gram G).det⁻¹ * -gram G 0 1) := by
          have : -((gram G).det⁻¹ * -gram G 0 1) = (gram G).det⁻¹ * gram G 0 1 := by ring
          rw [this]
          exact mul_nonneg (le_of_lt (inv_pos.mpr hdet_pos)) h01
        exact div_nonneg hnum (le_of_lt hpos)
      · rw [hinv]
        simp only [Fin.mk_zero, Fin.mk_one]
        have hpos : 0 < (gram G).det⁻¹ * gram G 0 0 := mul_pos (inv_pos.mpr hdet_pos) h00
        have hnum : 0 ≤ -((gram G).det⁻¹ * -gram G 0 1) := by
          have : -((gram G).det⁻¹ * -gram G 0 1) = (gram G).det⁻¹ * gram G 0 1 := by ring
          rw [this]
          exact mul_nonneg (le_of_lt (inv_pos.mpr hdet_pos)) h01
        exact div_nonneg hnum (le_of_lt hpos)
      · exact absurd rfl hjk
  refine ⟨hboth, ?_⟩
  obtain ⟨xhat, hmin, _, hnnx⟩ := hboth 0
  exact ⟨0, xhat, hmin, hnnx⟩

/-! ### Theorem 3(c): Constructive Minimum Normalized Inner Product Rule for `n = 3` -/

/-- Exact sign formula for an off-diagonal entry of `(gram G)⁻¹` at `n = 3` in terms of
normalized pairwise inner products `normInner`. -/
lemma inv_gram_fin3_offdiag_sign {m : ℕ} (G : Matrix (Fin m) (Fin 3) ℝ) (hG : HasIndepCols G)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (gram G)⁻¹ i j =
      ((Real.sqrt (gram G i i) * Real.sqrt (gram G j j) * gram G k k) / (gram G).det) *
        (normInner G i k * normInner G j k - normInner G i j) := by
  have hA := gram_posDef hG
  have h00 : 0 < gram G 0 0 := hA.diag_pos
  have h11 : 0 < gram G 1 1 := hA.diag_pos
  have h22 : 0 < gram G 2 2 := hA.diag_pos
  have hdet_pos : 0 < (gram G).det := det_gram_pos hG
  have hdet_ne : (gram G).det ≠ 0 := ne_of_gt hdet_pos
  have hs0 : Real.sqrt (gram G 0 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h00)
  have hs1 : Real.sqrt (gram G 1 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h11)
  have hs2 : Real.sqrt (gram G 2 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h22)
  have hq0 : Real.sqrt (gram G 0 0) ^ 2 = gram G 0 0 := Real.sq_sqrt (le_of_lt h00)
  have hq1 : Real.sqrt (gram G 1 1) ^ 2 = gram G 1 1 := Real.sq_sqrt (le_of_lt h11)
  have hq2 : Real.sqrt (gram G 2 2) ^ 2 = gram G 2 2 := Real.sq_sqrt (le_of_lt h22)
  have h10 : gram G 1 0 = gram G 0 1 := gram_symm_entry G 1 0
  have h20 : gram G 2 0 = gram G 0 2 := gram_symm_entry G 2 0
  have h21 : gram G 2 1 = gram G 1 2 := gram_symm_entry G 2 1
  have hinv := inv_symm_fin3 (gram_isSymm G) hdet_ne
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | (rw [hinv]
       simp [normInner, h10, h20, h21]
       field_simp [hdet_ne, hs0, hs1, hs2]
       ring_nf
       simp only [hq0, hq1, hq2])

/-- **Theorem 3(c) (Constructive witness and uniqueness rule for `n = 3`).**
If `{i₀, j₀}` minimizes the normalized pairwise inner product `normInner G` among the three pairs
and `k_*` is the remaining third column, then column `k_*` has all nonnegative projection
coordinates. Moreover, if `normInner G i₀ j₀ < normInner G i₀ k_* * normInner G j₀ k_*`, then
`k_*` is the UNIQUE column of `G` with nonnegative projection coordinates. -/
theorem theorem3_n3_constructive {m : ℕ} (G : Matrix (Fin m) (Fin 3) ℝ)
    (hnn : NonnegMatrix G) (hG : HasIndepCols G)
    {i₀ j₀ k_star : Fin 3} (hij : i₀ ≠ j₀) (hik : i₀ ≠ k_star) (hjk : j₀ ≠ k_star)
    (hmin1 : normInner G i₀ j₀ ≤ normInner G i₀ k_star)
    (hmin2 : normInner G i₀ j₀ ≤ normInner G j₀ k_star) :
    (∀ j : Fin 3, j ≠ k_star → (gram G)⁻¹ j k_star ≤ 0) ∧
    (∃ xhat : {j : Fin 3 // j ≠ k_star} → ℝ,
      IsLSMinimizer (colSubmatrix G k_star) (fun i => G i k_star) xhat ∧ ∀ j, 0 ≤ xhat j) ∧
    (normInner G i₀ j₀ < normInner G i₀ k_star * normInner G j₀ k_star →
      ∀ k : Fin 3,
        (∃ xhat : {j : Fin 3 // j ≠ k} → ℝ,
          IsLSMinimizer (colSubmatrix G k) (fun i => G i k) xhat ∧ ∀ j, 0 ≤ xhat j) →
        k = k_star) := by
  have hA := gram_posDef hG
  have hdet_pos : 0 < (gram G).det := det_gram_pos hG
  have hfactor_pos : ∀ a b c : Fin 3,
      0 < Real.sqrt (gram G a a) * Real.sqrt (gram G b b) * gram G c c / (gram G).det := by
    intro a b c
    exact div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr hA.diag_pos) (Real.sqrt_pos.mpr hA.diag_pos))
      hA.diag_pos) hdet_pos
  have ha_ij_nn : 0 ≤ normInner G i₀ j₀ := normInner_nonneg hnn i₀ j₀
  have ha_ik_nn : 0 ≤ normInner G i₀ k_star := normInner_nonneg hnn i₀ k_star
  have ha_jk_nn : 0 ≤ normInner G j₀ k_star := normInner_nonneg hnn j₀ k_star
  have ha_ij_lt : normInner G i₀ j₀ < 1 := normInner_lt_one hG hij
  have ha_ik_lt : normInner G i₀ k_star < 1 := normInner_lt_one hG hik
  have ha_jk_lt : normInner G j₀ k_star < 1 := normInner_lt_one hG hjk
  have hPik : (gram G)⁻¹ i₀ k_star ≤ 0 := by
    rw [inv_gram_fin3_offdiag_sign G hG hik hij hjk.symm]
    have hfac := hfactor_pos i₀ k_star j₀
    have hdiff : normInner G i₀ j₀ * normInner G k_star j₀ - normInner G i₀ k_star ≤ 0 := by
      rw [normInner_symm G k_star j₀]
      nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) hdiff
  have hPjk : (gram G)⁻¹ j₀ k_star ≤ 0 := by
    rw [inv_gram_fin3_offdiag_sign G hG hjk hij.symm hik.symm]
    have hfac := hfactor_pos j₀ k_star i₀
    have hdiff : normInner G j₀ i₀ * normInner G k_star i₀ - normInner G j₀ k_star ≤ 0 := by
      rw [normInner_symm G j₀ i₀, normInner_symm G k_star i₀]
      nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) hdiff
  have hall_le : ∀ j : Fin 3, j ≠ k_star → (gram G)⁻¹ j k_star ≤ 0 := by
    intro j hj
    have hj_cases : j = i₀ ∨ j = j₀ := by
      have hi1 := i₀.isLt; have hj1 := j₀.isLt; have hk1 := k_star.isLt; have hj2 := j.isLt
      have h1 : i₀.val ≠ j₀.val := fun h => hij (Fin.ext h)
      have h2 : i₀.val ≠ k_star.val := fun h => hik (Fin.ext h)
      have h3 : j₀.val ≠ k_star.val := fun h => hjk (Fin.ext h)
      have h4 : j.val ≠ k_star.val := fun h => hj (Fin.ext h)
      have hdisj : j.val = i₀.val ∨ j.val = j₀.val := by omega
      rcases hdisj with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    rcases hj_cases with rfl | rfl
    · exact hPik
    · exact hPjk
  obtain ⟨hPkk, hmin, _⟩ := lemma2_schur_projection G hG k_star
  refine ⟨hall_le, ⟨fun j => -((gram G)⁻¹ j.1 k_star) / (gram G)⁻¹ k_star k_star, hmin, fun j =>
    div_nonneg (neg_nonneg.mpr (hall_le j.1 j.2)) (le_of_lt hPkk)⟩, ?_⟩
  intro hstrict k ⟨xhat, hmink, hnnk⟩
  have hPij_pos : 0 < (gram G)⁻¹ i₀ j₀ := by
    rw [inv_gram_fin3_offdiag_sign G hG hij hik hjk]
    exact mul_pos (hfactor_pos i₀ j₀ k_star) (by linarith)
  have hPji_pos : 0 < (gram G)⁻¹ j₀ i₀ := by
    rwa [inv_gram_symm_entry hG j₀ i₀]
  have hk_le : ∀ j : Fin 3, j ≠ k → (gram G)⁻¹ j k ≤ 0 := by
    intro j hjk'
    obtain ⟨hPkk', hmink', _⟩ := lemma2_schur_projection G hG k
    have huniq := lsMinimizer_unique (colSubmatrix G k) (hasIndepCols_colSubmatrix hG k)
      (fun i => G i k) hmink hmink'
    have h0 := hnnk ⟨j, hjk'⟩
    rw [huniq] at h0
    have hmul := mul_nonneg h0 (le_of_lt hPkk')
    rw [div_mul_cancel₀ _ (ne_of_gt hPkk')] at hmul
    linarith
  have hk_cases : k = i₀ ∨ k = j₀ ∨ k = k_star := by
    have hi1 := i₀.isLt; have hj1 := j₀.isLt; have hk1 := k_star.isLt; have hk2 := k.isLt
    have h1 : i₀.val ≠ j₀.val := fun h => hij (Fin.ext h)
    have h2 : i₀.val ≠ k_star.val := fun h => hik (Fin.ext h)
    have h3 : j₀.val ≠ k_star.val := fun h => hjk (Fin.ext h)
    have hdisj : k.val = i₀.val ∨ k.val = j₀.val ∨ k.val = k_star.val := by omega
    rcases hdisj with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  rcases hk_cases with rfl | rfl | rfl
  · linarith [hk_le j₀ hij.symm, hPji_pos]
  · linarith [hk_le i₀ hij, hPij_pos]
  · rfl

/-- **Theorem 3 (Unconditional sharpness for `n = 3`).** -/
theorem theorem3_n3 {m : ℕ} (G : Matrix (Fin m) (Fin 3) ℝ) (hnn : NonnegMatrix G)
    (hG : HasIndepCols G) : SatisfiesConj1 G := by
  by_cases h1 : normInner G 0 1 ≤ normInner G 0 2 ∧ normInner G 0 1 ≤ normInner G 1 2
  · obtain ⟨_, hwit, _⟩ := theorem3_n3_constructive G hnn hG
      (i₀ := 0) (j₀ := 1) (k_star := 2) (by decide) (by decide) (by decide) h1.1 h1.2
    exact ⟨2, hwit⟩
  · by_cases h2 : normInner G 0 2 ≤ normInner G 0 1 ∧ normInner G 0 2 ≤ normInner G 1 2
    · obtain ⟨_, hwit, _⟩ := theorem3_n3_constructive G hnn hG
        (i₀ := 0) (j₀ := 2) (k_star := 1) (by decide) (by decide) (by decide)
        h2.1 (by rw [normInner_symm G 2 1]; exact h2.2)
      exact ⟨1, hwit⟩
    · have h31 : normInner G 1 2 ≤ normInner G 1 0 := by
        rw [normInner_symm G 1 0]
        by_contra hlt
        push Not at hlt
        by_cases h0102 : normInner G 0 1 ≤ normInner G 0 2
        · exact h1 ⟨h0102, le_of_lt hlt⟩
        · push Not at h0102
          exact h2 ⟨le_of_lt h0102, le_trans (le_of_lt h0102) (le_of_lt hlt)⟩
      have h32 : normInner G 1 2 ≤ normInner G 2 0 := by
        rw [normInner_symm G 2 0]
        by_contra hlt
        push Not at hlt
        by_cases h0102 : normInner G 0 1 ≤ normInner G 0 2
        · exact h1 ⟨h0102, le_trans h0102 (le_of_lt hlt)⟩
        · push Not at h0102
          exact h2 ⟨le_of_lt h0102, le_of_lt hlt⟩
      obtain ⟨_, hwit, _⟩ := theorem3_n3_constructive G hnn hG
        (i₀ := 1) (j₀ := 2) (k_star := 0) (by decide) (by decide) (by decide) h31 h32
      exact ⟨0, hwit⟩

/-- **Theorem 3 (Exact sharpness for all `1 ≤ n ≤ 3`).**
Conjecture 1 holds unconditionally for every entrywise nonnegative real matrix with `1 ≤ n ≤ 3`
linearly independent columns. -/
theorem theorem3_sharp_le_three {m n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (G : Matrix (Fin m) (Fin n) ℝ) (hnn : NonnegMatrix G) (hG : HasIndepCols G) :
    SatisfiesConj1 G := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact theorem3_n1 G hG
  · exact (theorem3_n2 G hnn hG).2
  · exact theorem3_n3 G hnn hG

/-! ### Explicit Boundary Witness `G_{3, uniq}` (Eq. (3)) -/

/-- Boundary witness `G_{3, uniq}` (Eq. (3) of the manuscript) where column `2` (1-indexed column 3)
is the unique valid Conjecture 1 column. -/
def G3Uniq : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 1],
    ![0, 1, 1],
    ![0, 0, 1]]

/-- Exact Gram inverse `P = (G_{3, uniq}ᵀ G_{3, uniq})⁻¹` from Eq. (3). -/
def P3Uniq : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![2, 1, -1],
    ![1, 2, -1],
    ![-1, -1, 1]]

theorem G3Uniq_properties :
    NonnegMatrix G3Uniq ∧
    HasIndepCols G3Uniq ∧
    gram G3Uniq = ![![1, 0, 1], ![0, 1, 1], ![1, 1, 3]] ∧
    (gram G3Uniq)⁻¹ = P3Uniq ∧
    SatisfiesConj1 G3Uniq ∧
    (∀ k : Fin 3,
      (∃ xhat : {j : Fin 3 // j ≠ k} → ℝ,
        IsLSMinimizer (colSubmatrix G3Uniq k) (fun i => G3Uniq i k) xhat ∧ ∀ j, 0 ≤ xhat j) ↔
      k = 2) ∧
    sqNorm ((fun i => G3Uniq i 2) - colSubmatrix G3Uniq 2 *ᵥ (fun _ => (1 : ℝ))) = 1 := by
  have hnn : NonnegMatrix G3Uniq := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [G3Uniq]
  have hgram : gram G3Uniq = ![![1, 0, 1], ![0, 1, 1], ![1, 1, 3]] := by
    ext i j
    simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> norm_num [G3Uniq, Fin.sum_univ_three]
  have hmul : gram G3Uniq * P3Uniq = 1 := by
    ext i j
    rw [Matrix.mul_apply, hgram]
    fin_cases i <;> fin_cases j <;> norm_num [P3Uniq, Fin.sum_univ_three]
  have hinv : (gram G3Uniq)⁻¹ = P3Uniq := Matrix.inv_eq_right_inv hmul
  have hG : HasIndepCols G3Uniq := by
    rw [hasIndepCols_iff_det_gram_ne_zero]
    intro h0
    have h1 : (gram G3Uniq * P3Uniq).det = 1 := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    norm_num at h1
  have hsat : SatisfiesConj1 G3Uniq := theorem3_n3 G3Uniq hnn hG
  have huniq : ∀ k : Fin 3,
      (∃ xhat : {j : Fin 3 // j ≠ k} → ℝ,
        IsLSMinimizer (colSubmatrix G3Uniq k) (fun i => G3Uniq i k) xhat ∧ ∀ j, 0 ≤ xhat j) ↔
      k = 2 := by
    intro k
    constructor
    · rintro ⟨xhat, hmin, hnnx⟩
      obtain ⟨hPkk, hmin', _⟩ := lemma2_schur_projection G3Uniq hG k
      have heq := lsMinimizer_unique (colSubmatrix G3Uniq k) (hasIndepCols_colSubmatrix hG k)
        (fun i => G3Uniq i k) hmin hmin'
      fin_cases k
      · have h0 := hnnx ⟨1, by decide⟩
        rw [heq, hinv] at h0
        simp [P3Uniq] at h0
        linarith
      · have h0 := hnnx ⟨0, by decide⟩
        rw [heq, hinv] at h0
        simp [P3Uniq] at h0
        linarith
      · rfl
    · rintro rfl
      obtain ⟨_, hmin, _⟩ := lemma2_schur_projection G3Uniq hG 2
      refine ⟨fun j => -((gram G3Uniq)⁻¹ j.1 2) / (gram G3Uniq)⁻¹ 2 2, hmin, ?_⟩
      intro ⟨j, hj⟩
      rw [hinv]
      fin_cases j
      · simp [P3Uniq]
      · simp [P3Uniq]
      · exact absurd rfl hj
  have hres : sqNorm ((fun i => G3Uniq i 2) - colSubmatrix G3Uniq 2 *ᵥ (fun _ => (1 : ℝ))) = 1 := by
    obtain ⟨_, _, hres'⟩ := lemma2_schur_projection G3Uniq hG 2
    have hones : (fun j : {j : Fin 3 // j ≠ 2} =>
        -((gram G3Uniq)⁻¹ j.1 2) / (gram G3Uniq)⁻¹ 2 2) = fun _ => (1 : ℝ) := by
      funext ⟨j, hj⟩
      rw [hinv]
      fin_cases j <;> simp [P3Uniq] at hj ⊢
    rw [hones, hinv] at hres'
    simpa [P3Uniq] using hres'
  exact ⟨hnn, hG, hgram, hinv, hsat, huniq, hres⟩

/-! ### Corollary 4: `2 × 2` DMC Dictionaries and Standalone BSC/BEC Controls -/

/-- **Corollary 4(a):** Every linearly independent submatrix `G` of a `2 × 2` DMC channel-inclusion
dictionary (whose columns are vectorized `2 × 2` row-stochastic matrices in `ℝ^4`) has at most
`n ≤ 3` columns and therefore satisfies Conjecture 1 unconditionally whenever `n ≥ 1`. -/
theorem cor4_two_by_two_dmc_dict {n : ℕ} (G : Matrix (Fin 4) (Fin n) ℝ)
    (hnn : NonnegMatrix G) (hG : HasIndepCols G)
    (hrow : ∀ j : Fin n, G 0 j + G 1 j = 1 ∧ G 2 j + G 3 j = 1) :
    n ≤ 3 ∧ (1 ≤ n → SatisfiesConj1 G) := by
  -- Project each column to its first 3 coordinates; on the hyperplane v₀ + v₁ = v₂ + v₃ this is injective.
  let proj : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v i => v i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hli3 : LinearIndependent ℝ (fun j : Fin n => proj (fun i : Fin 4 => G i j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hfull : ∑ j : Fin n, c j • (fun i : Fin 4 => G i j) = 0 := by
      funext i
      have h0 : ∑ j : Fin n, c j * G 0 j = 0 := by
        simpa [proj, Finset.sum_apply] using congr_fun hc 0
      have h1 : ∑ j : Fin n, c j * G 1 j = 0 := by
        simpa [proj, Finset.sum_apply] using congr_fun hc 1
      have h2 : ∑ j : Fin n, c j * G 2 j = 0 := by
        simpa [proj, Finset.sum_apply] using congr_fun hc 2
      fin_cases i
      · simpa [Finset.sum_apply] using h0
      · simpa [Finset.sum_apply] using h1
      · simpa [Finset.sum_apply] using h2
      · have h3eq : ∀ j : Fin n, G 3 j = G 0 j + G 1 j - G 2 j := by
          intro j; linarith [(hrow j).1, (hrow j).2]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change ∑ j : Fin n, c j * G 3 j = 0
        simp only [h3eq, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          h0, h1, h2, add_zero, sub_zero]
    exact Fintype.linearIndependent_iff.mp hG c hfull
  have hn3 : n ≤ 3 := by
    have hcard := hli3.fintype_card_le_finrank
    simpa using hcard
  exact ⟨hn3, fun hn1 => theorem3_sharp_le_three hn1 hn3 G hnn hG⟩

/-- Binary symmetric channel transition matrix `BSC(p)`. -/
def bscMat (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 - p, p], ![p, 1 - p]]

/-- Column-stochastic transpose of the binary erasure channel `BEC(ε)ᵀ`. -/
def becTransposeMat (ε : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  ![![1 - ε, 0], ![ε, ε], ![0, 1 - ε]]

/-- **Corollary 4(b) (BSC control):** For `p ∈ (0, 1/2)`, `BSC(p)` is doubly stochastic, has
linearly independent columns, satisfies Conjecture 1, and has exact positive two-column projection
`2 p (1 - p) / (p^2 + (1 - p)^2)`. -/
theorem cor4_bsc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    DoublyStochastic (bscMat p) ∧
    HasIndepCols (bscMat p) ∧
    SatisfiesConj1 (bscMat p) ∧
    (∀ k : Fin 2, ∃ xhat : {j : Fin 2 // j ≠ k} → ℝ,
      IsLSMinimizer (colSubmatrix (bscMat p) k) (fun i => bscMat p i k) xhat ∧
      ∀ j, xhat j = (2 * p * (1 - p)) / (p ^ 2 + (1 - p) ^ 2) ∧ 0 < xhat j) := by
  have hnn : NonnegMatrix (bscMat p) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [bscMat] <;> linarith
  have hds : DoublyStochastic (bscMat p) := by
    refine ⟨hnn, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [bscMat, Fin.sum_univ_two]
    · intro j; fin_cases j <;> simp [bscMat, Fin.sum_univ_two]
  have hG : HasIndepCols (bscMat p) := by
    rw [hasIndepCols_iff_mulVec_eq_zero]
    intro x hx
    have h0 : (1 - p) * x 0 + p * x 1 = 0 := by
      simpa [bscMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hx 0
    have h1 : p * x 0 + (1 - p) * x 1 = 0 := by
      simpa [bscMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hx 1
    funext i
    fin_cases i
    · have : (1 - 2 * p) * x 0 = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    · have : (1 - 2 * p) * x 1 = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
  obtain ⟨hboth, hsat⟩ := theorem3_n2 (bscMat p) hnn hG
  refine ⟨hds, hG, hsat, ?_⟩
  intro k
  obtain ⟨xhat, hmin, hform, _⟩ := hboth k
  refine ⟨xhat, hmin, fun j => ?_⟩
  have hval : xhat j = (2 * p * (1 - p)) / (p ^ 2 + (1 - p) ^ 2) := by
    rw [hform j]
    rcases j with ⟨j, hjk⟩
    simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases k <;> fin_cases j
    · exact absurd rfl hjk
    · simp [bscMat, Fin.sum_univ_two]; ring
    · simp [bscMat, Fin.sum_univ_two]; ring
    · exact absurd rfl hjk
  refine ⟨hval, ?_⟩
  rw [hval]
  exact div_pos (by nlinarith) (by nlinarith)

/-- **Corollary 4(b) (BEC transpose control):** For `ε ∈ (0, 1)`, `BEC(ε)ᵀ` is column-stochastic,
has linearly independent columns, satisfies Conjecture 1, and has exact positive two-column
projection `ε^2 / ((1 - ε)^2 + ε^2)`. -/
theorem cor4_bec_transpose {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ColStochastic (becTransposeMat ε) ∧
    HasIndepCols (becTransposeMat ε) ∧
    SatisfiesConj1 (becTransposeMat ε) ∧
    (∀ k : Fin 2, ∃ xhat : {j : Fin 2 // j ≠ k} → ℝ,
      IsLSMinimizer (colSubmatrix (becTransposeMat ε) k) (fun i => becTransposeMat ε i k) xhat ∧
      ∀ j, xhat j = ε ^ 2 / ((1 - ε) ^ 2 + ε ^ 2) ∧ 0 < xhat j) := by
  have hnn : NonnegMatrix (becTransposeMat ε) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [becTransposeMat] <;> linarith
  have hcs : ColStochastic (becTransposeMat ε) := by
    refine ⟨hnn, ?_⟩
    intro j; fin_cases j <;> simp [becTransposeMat, Fin.sum_univ_three]
  have hG : HasIndepCols (becTransposeMat ε) := by
    rw [hasIndepCols_iff_mulVec_eq_zero]
    intro x hx
    have h0 : (1 - ε) * x 0 = 0 := by
      simpa [becTransposeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hx 0
    have h2 : (1 - ε) * x 1 = 0 := by
      simpa [becTransposeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hx 2
    funext i
    fin_cases i
    · rcases mul_eq_zero.mp h0 with h | h <;> [linarith; exact h]
    · rcases mul_eq_zero.mp h2 with h | h <;> [linarith; exact h]
  obtain ⟨hboth, hsat⟩ := theorem3_n2 (becTransposeMat ε) hnn hG
  refine ⟨hcs, hG, hsat, ?_⟩
  intro k
  obtain ⟨xhat, hmin, hform, _⟩ := hboth k
  refine ⟨xhat, hmin, fun j => ?_⟩
  have hval : xhat j = ε ^ 2 / ((1 - ε) ^ 2 + ε ^ 2) := by
    rw [hform j]
    rcases j with ⟨j, hjk⟩
    simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases k <;> fin_cases j
    · exact absurd rfl hjk
    · simp [becTransposeMat, Fin.sum_univ_three]; ring
    · simp [becTransposeMat, Fin.sum_univ_three]; ring
    · exact absurd rfl hjk
  refine ⟨hval, ?_⟩
  rw [hval]
  exact div_pos (by nlinarith) (by nlinarith)

end NonnegProj
