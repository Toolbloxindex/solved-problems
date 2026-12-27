module

public import NonnegProj.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

/-!
# Schur-Complement Projection Criterion and Dual-Cone Geometry (Lemma 2)

Formalizes Lemma 2 of the manuscript (the block-inverse Schur-complement criterion for
Zhang-Tepedelenlioglu Conjecture 1), including:
- positive definiteness and invertibility of the Gram matrix `A = Gᵀ * G` and `P = A⁻¹`;
- strict 2x2 Cauchy-Schwarz inequality `P_{jk}² < P_{jj} P_{kk}` for `j ≠ k`;
- exact projection coordinates `xhat_j = -P_{jk} / P_{kk}` and residual `1 / P_{kk}`;
- equivalence with `orthProj` (`G * (Gᵀ * G)⁻¹ * Gᵀ`);
- dual-cone characterization via `U = G * P` and red-graph isolated vertex criterion;
- positive column-scaling invariance and positive Gram-scaling invariance;
- openness of Conjecture 1 failure and strictly positive perturbations (including
  doubly stochastic circulant perturbations);
- square invertible shortcut (`G * B = 1, B * G = 1 → (gram G)⁻¹ = B * Bᵀ`).
-/

@[expose] public section

namespace NonnegProj

open scoped Matrix BigOperators

/-! ### Gram Matrix Positive Definiteness and Inverse -/

lemma gram_isSymm {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : (gram G).IsSymm := by
  ext i j
  simp [gram, Matrix.mul_apply, mul_comm]

lemma gram_isHermitian {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : (gram G).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact gram_isSymm G

lemma dotProduct_gram_mulVec {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (gram G *ᵥ x) = sqNorm (G *ᵥ x) := by
  rw [gram, ← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_transpose_mulVec,
    dotProduct_comm, sqNorm_eq_dotProduct]

/-- For full-column-rank `G`, the Gram matrix `Gᵀ * G` is positive definite. -/
theorem gram_posDef {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hG : HasIndepCols G) :
    (gram G).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian G) ?_
  intro x hx
  simp only [star_trivial, dotProduct_gram_mulVec]
  apply sqNorm_pos_of_ne_zero
  intro h0
  exact hx ((hasIndepCols_iff_mulVec_eq_zero G).mp hG x h0)

/-- Full column rank is equivalent to nonsingularity of the Gram matrix. -/
theorem hasIndepCols_iff_det_gram_ne_zero {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    HasIndepCols G ↔ (gram G).det ≠ 0 := by
  constructor
  · intro hG
    exact ne_of_gt (gram_posDef hG).det_pos
  · intro hdet
    rw [hasIndepCols_iff_mulVec_eq_zero]
    intro x hx
    have hunit : IsUnit (gram G).det := isUnit_iff_ne_zero.mpr hdet
    have hgx : gram G *ᵥ x = 0 := by
      rw [gram, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    calc
      x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((gram G)⁻¹ * gram G) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (gram G)⁻¹ *ᵥ (gram G *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hgx, Matrix.mulVec_zero]

lemma det_gram_pos {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hG : HasIndepCols G) :
    0 < (gram G).det :=
  (gram_posDef hG).det_pos

lemma gram_mul_inv {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hG : HasIndepCols G) :
    gram G * (gram G)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt (det_gram_pos hG)))

lemma inv_mul_gram {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hG : HasIndepCols G) :
    (gram G)⁻¹ * gram G = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ne_of_gt (det_gram_pos hG)))

lemma inv_gram_posDef {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hG : HasIndepCols G) :
    (gram G)⁻¹.PosDef :=
  (gram_posDef hG).inv

lemma inv_gram_isSymm {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hG : HasIndepCols G) :
    (gram G)⁻¹.IsSymm := by
  have hH := (inv_gram_posDef hG).isHermitian
  rwa [Matrix.isHermitian_iff_isSymm] at hH

lemma inv_gram_symm_entry {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hG : HasIndepCols G)
    (i j : Fin n) : (gram G)⁻¹ i j = (gram G)⁻¹ j i := by
  have h := inv_gram_isSymm hG
  exact congr_fun (congr_fun h j) i

lemma gram_symm_entry {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    gram G i j = gram G j i := by
  have h := gram_isSymm G
  exact congr_fun (congr_fun h j) i

/-! ### 2x2 Cauchy-Schwarz for Real Positive Definite Matrices -/

lemma posDef_symm_entry {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (i j : Fin n) :
    M i j = M j i := by
  have h := (Matrix.isHermitian_iff_isSymm).mp hM.isHermitian
  exact congr_fun (congr_fun h j) i

/-- Strict 2x2 Cauchy-Schwarz (positive 2x2 principal minor) for any positive definite matrix. -/
theorem posDef_cauchy_schwarz_strict {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {j k : Fin n} (hjk : j ≠ k) :
    (M j k) ^ 2 < M j j * M k k := by
  have hjj : 0 < M j j := hM.diag_pos
  set t : ℝ := -(M j k) / (M j j)
  let v : Fin n → ℝ := t • Pi.single j (1 : ℝ) + Pi.single k (1 : ℝ)
  have hv : v ≠ 0 := by
    intro h0
    have hk : v k = 0 := by rw [h0]; rfl
    simp [v, Pi.single_eq_of_ne hjk.symm] at hk
  have hpos : 0 < v ⬝ᵥ (M *ᵥ v) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_pos hv
  have hsym : M k j = M j k := posDef_symm_entry hM k j
  have hexp : v ⬝ᵥ (M *ᵥ v) = t ^ 2 * M j j + 2 * t * M j k + M k k := by
    have h1 : M *ᵥ (Pi.single j (1 : ℝ)) = fun i => M i j := by
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : M *ᵥ (Pi.single k (1 : ℝ)) = fun i => M i k := by
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hsingle : ∀ (a : Fin n) (u : Fin n → ℝ), Pi.single a (1 : ℝ) ⬝ᵥ u = u a := by
      intro a u
      simp [dotProduct, Pi.single_apply]
    have hMv : M *ᵥ v = t • (fun i => M i j) + (fun i => M i k) := by
      simp [v, Matrix.mulVec_add, Matrix.mulVec_smul, h1, h2]
    rw [hMv]
    simp only [v, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hsingle, hsym]
    ring
  rw [hexp] at hpos
  have hcalc : t ^ 2 * M j j + 2 * t * M j k + M k k = (M j j * M k k - (M j k) ^ 2) / M j j := by
    dsimp [t]
    field_simp [ne_of_gt hjj]
    ring
  rw [hcalc] at hpos
  have hnum : 0 < M j j * M k k - (M j k) ^ 2 := by
    have := mul_pos hpos hjj
    rwa [div_mul_cancel₀ _ (ne_of_gt hjj)] at this
  linarith

lemma posDef_cauchy_schwarz {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (j k : Fin n) :
    (M j k) ^ 2 ≤ M j j * M k k := by
  by_cases hjk : j = k
  · subst hjk
    linarith [sq_nonneg (M j j)]
  · exact le_of_lt (posDef_cauchy_schwarz_strict hM hjk)

/-! ### Orthogonal Projection Matrix Bridge -/

/-- For full-column-rank `G`, `xhat = (Gᵀ G)⁻¹ Gᵀ b` is the unique unconstrained least-squares
minimizer and `orthProj G *ᵥ b = G *ᵥ xhat`. -/
theorem orthProj_mulVec_ls {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hG : HasIndepCols G)
    (b : Fin m → ℝ) :
    let xhat : Fin n → ℝ := (gram G)⁻¹ *ᵥ (Gᵀ *ᵥ b)
    IsLSMinimizer G b xhat ∧ orthProj G *ᵥ b = G *ᵥ xhat := by
  intro xhat
  constructor
  · rw [lsMinimizer_iff_normalEq]
    have h1 : Gᵀ *ᵥ (G *ᵥ xhat) = Gᵀ *ᵥ b := by
      calc
        Gᵀ *ᵥ (G *ᵥ xhat) = (Gᵀ * G) *ᵥ xhat := by rw [Matrix.mulVec_mulVec]
        _ = (gram G * (gram G)⁻¹) *ᵥ (Gᵀ *ᵥ b) := by
          dsimp [xhat, gram]
          rw [Matrix.mulVec_mulVec]
        _ = Gᵀ *ᵥ b := by rw [gram_mul_inv hG, Matrix.one_mulVec]
    rw [Matrix.mulVec_sub, h1, sub_self]
  · simp [orthProj, xhat, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-! ### Lemma 2(a): Exact Schur-Complement Projection Formula -/

/-- Helper splitting `G *ᵥ z` into column `k` and the remaining columns `colSubmatrix G k`. -/
lemma mulVec_split_col {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (k : Fin n)
    (z : Fin n → ℝ) :
    G *ᵥ z = z k • (fun i => G i k) + colSubmatrix G k *ᵥ (fun j : {j : Fin n // j ≠ k} => z j.1) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, colSubmatrix]
  have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin n => G i j * z j) (Finset.mem_univ k)
  rw [← hsplit, mul_comm (z k) (G i k)]
  congr 1
  symm
  refine Finset.sum_nbij (fun j : {j : Fin n // j ≠ k} => j.1) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩
  · intro j₁ _ j₂ _ h
    exact Subtype.ext h
  · intro j hj
    exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    rfl

/-- **Lemma 2(a) (Schur-complement projection criterion).**
For any full-column-rank matrix `G` and any column `k`, letting `P = (Gᵀ G)⁻¹`, we have `P_{kk} > 0`,
the unique unconstrained least-squares projection of column `g_k` onto `G_{-k}` is
`xhat_j = -P_{jk} / P_{kk}`, and its squared residual equals `1 / P_{kk}`. -/
theorem lemma2_schur_projection {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) (k : Fin n) :
    let P := (gram G)⁻¹
    let xhat : {j : Fin n // j ≠ k} → ℝ := fun j => -(P j.1 k) / (P k k)
    0 < P k k ∧
    IsLSMinimizer (colSubmatrix G k) (fun i => G i k) xhat ∧
    sqNorm ((fun i => G i k) - colSubmatrix G k *ᵥ xhat) = 1 / P k k := by
  intro P xhat
  have hPpos : P.PosDef := inv_gram_posDef hG
  have hPkk : 0 < P k k := hPpos.diag_pos
  let z : Fin n → ℝ := (1 / P k k) • (P *ᵥ Pi.single k (1 : ℝ))
  have hz_apply : ∀ j : Fin n, z j = P j k / P k k := by
    intro j
    simp [z, div_eq_inv_mul]
  have hzk : z k = 1 := by
    rw [hz_apply k, div_self (ne_of_gt hPkk)]
  have hGz_eq : G *ᵥ z = (fun i => G i k) - colSubmatrix G k *ᵥ xhat := by
    rw [mulVec_split_col G k z, hzk, one_smul]
    have hneg : (fun j : {j : Fin n // j ≠ k} => z j.1) = -xhat := by
      funext j
      simp [xhat, hz_apply j.1, neg_div]
    rw [hneg, Matrix.mulVec_neg, sub_eq_add_neg]
  have hgram_z : gram G *ᵥ z = (1 / P k k) • Pi.single k (1 : ℝ) := by
    calc
      gram G *ᵥ z = (1 / P k k) • (gram G *ᵥ (P *ᵥ Pi.single k (1 : ℝ))) := by
        simp [z, Matrix.mulVec_smul]
      _ = (1 / P k k) • ((gram G * P) *ᵥ Pi.single k (1 : ℝ)) := by
        rw [Matrix.mulVec_mulVec]
      _ = (1 / P k k) • Pi.single k (1 : ℝ) := by
        rw [gram_mul_inv hG, Matrix.one_mulVec]
  refine ⟨hPkk, ?_, ?_⟩
  · rw [lsMinimizer_iff_normalEq, ← hGz_eq]
    funext j
    have hcol : ((colSubmatrix G k)ᵀ *ᵥ (G *ᵥ z)) j = (gram G *ᵥ z) j.1 := by
      simp [colSubmatrix, gram, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [hcol, hgram_z]
    simp [Pi.single_eq_of_ne j.2]
  · rw [← hGz_eq, ← dotProduct_gram_mulVec, hgram_z]
    simp [dotProduct_smul, smul_eq_mul, hzk]

/-- Exact characterization of Conjecture 1 via the inverse Gram matrix `P = (Gᵀ G)⁻¹`:
`G` satisfies Conjecture 1 if and only if some column `k` of `P` has all off-diagonal entries `≤ 0`. -/
theorem lemma2_conj1_iff_invGram {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) :
    SatisfiesConj1 G ↔ ∃ k : Fin n, ∀ j : Fin n, j ≠ k → (gram G)⁻¹ j k ≤ 0 := by
  constructor
  · rintro ⟨k, xhat, hmin, hnn⟩
    refine ⟨k, fun j hjk => ?_⟩
    obtain ⟨hPkk, hmin', _⟩ := lemma2_schur_projection G hG k
    have huniq := lsMinimizer_unique (colSubmatrix G k) (hasIndepCols_colSubmatrix hG k)
      (fun i => G i k) hmin hmin'
    have hj : 0 ≤ -(gram G)⁻¹ j k / (gram G)⁻¹ k k := by
      have := hnn ⟨j, hjk⟩
      rw [huniq] at this
      exact this
    have hmul : 0 ≤ -(gram G)⁻¹ j k := by
      have := mul_nonneg hj (le_of_lt hPkk)
      rwa [div_mul_cancel₀ _ (ne_of_gt hPkk)] at this
    linarith
  · rintro ⟨k, hle⟩
    obtain ⟨hPkk, hmin, _⟩ := lemma2_schur_projection G hG k
    refine ⟨k, fun j => -((gram G)⁻¹ j.1 k) / (gram G)⁻¹ k k, hmin, fun j => ?_⟩
    exact div_nonneg (neg_nonneg.mpr (hle j.1 j.2)) (le_of_lt hPkk)

/-- Negated form of Lemma 2(a): `G` violates Conjecture 1 iff every column `k` of `P = (Gᵀ G)⁻¹`
contains at least one strictly positive off-diagonal entry `P_{jk} > 0`. -/
theorem lemma2_not_conj1_iff_invGram {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) :
    ¬ SatisfiesConj1 G ↔ ∀ k : Fin n, ∃ j : Fin n, j ≠ k ∧ 0 < (gram G)⁻¹ j k := by
  rw [lemma2_conj1_iff_invGram G hG]
  push Not
  rfl

/-! ### Lemma 2(b): Dual-Cone and Red-Graph Characterization -/

/-- **Lemma 2(b) (Dual-cone and red-graph characterization).**
For `U = G * (Gᵀ G)⁻¹`, we have `Uᵀ G = 1`, `Uᵀ U = P`, dual cone membership on `col(G)` is
characterized by `v = U *ᵥ w` with `w ≥ 0`, and Conjecture 1 holds iff the red graph
`{(j, k) | P_{jk} > 0}` has an isolated vertex. -/
theorem lemma2_dual_cone {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (hG : HasIndepCols G) :
    let P := (gram G)⁻¹
    let U := G * P
    Uᵀ * G = 1 ∧
    Uᵀ * U = P ∧
    (∀ c : Fin n → ℝ, let v := G *ᵥ c
      v = U *ᵥ (Gᵀ *ᵥ v) ∧
      ((∀ j, 0 ≤ (Gᵀ *ᵥ v) j) ↔ ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧ v = U *ᵥ w)) ∧
    (SatisfiesConj1 G ↔ ∃ k : Fin n, ∀ j : Fin n, j ≠ k → ¬ (0 < P j k)) := by
  intro P U
  have hPsym : Pᵀ = P := inv_gram_isSymm hG
  have hUG : Uᵀ * G = 1 := by
    calc
      Uᵀ * G = (Pᵀ * Gᵀ) * G := by simp [U, Matrix.transpose_mul]
      _ = P * (Gᵀ * G) := by rw [hPsym, Matrix.mul_assoc]
      _ = 1 := inv_mul_gram hG
  have hUU : Uᵀ * U = P := by
    calc
      Uᵀ * U = (Uᵀ * G) * P := by simp [U, Matrix.mul_assoc]
      _ = P := by rw [hUG, Matrix.one_mul]
  refine ⟨hUG, hUU, ?_, ?_⟩
  · intro c v
    have hv : v = U *ᵥ (Gᵀ *ᵥ v) := by
      calc
        v = G *ᵥ (1 *ᵥ c) := by rw [Matrix.one_mulVec]
        _ = G *ᵥ ((P * gram G) *ᵥ c) := by rw [inv_mul_gram hG]
        _ = (G * P) *ᵥ (Gᵀ *ᵥ (G *ᵥ c)) := by
          simp [gram, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U *ᵥ (Gᵀ *ᵥ v) := rfl
    refine ⟨hv, ?_⟩
    constructor
    · intro hnn
      exact ⟨Gᵀ *ᵥ v, hnn, hv⟩
    · rintro ⟨w, hw, hvw⟩ j
      have hGw : Gᵀ *ᵥ (U *ᵥ w) = w := by
        calc
          Gᵀ *ᵥ (U *ᵥ w) = (Gᵀ * U) *ᵥ w := by rw [Matrix.mulVec_mulVec]
          _ = (Uᵀ * G)ᵀ *ᵥ w := by simp [Matrix.transpose_mul]
          _ = 1 *ᵥ w := by rw [hUG, Matrix.transpose_one]
          _ = w := Matrix.one_mulVec w
      rw [hvw, hGw]
      exact hw j
  · rw [lemma2_conj1_iff_invGram G hG]
    simp only [not_lt]
    rfl

/-! ### Lemma 2(c): Positive Column-Scaling and Positive Gram-Scaling Invariance -/

/-- **Lemma 2(c) (Positive column-scaling invariance).**
Scaling columns of `G` by positive entries `d_j > 0` scales `(gram G)⁻¹` by `D⁻¹ P D⁻¹`,
scales each projection coordinate by `d_k / d_j > 0`, and preserves `HasIndepCols` and
`SatisfiesConj1`. -/
theorem lemma2_col_scaling_invariance {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) (d : Fin n → ℝ) (hd : ∀ j, 0 < d j) :
    let D := Matrix.diagonal d
    let Dinv := Matrix.diagonal (fun j => (d j)⁻¹)
    let G' := G * D
    HasIndepCols G' ∧
    (gram G')⁻¹ = Dinv * (gram G)⁻¹ * Dinv ∧
    (∀ (k : Fin n) (j : {j : Fin n // j ≠ k}),
      -((gram G')⁻¹ j.1 k) / (gram G')⁻¹ k k =
        (d k / d j.1) * (-((gram G)⁻¹ j.1 k) / (gram G)⁻¹ k k)) ∧
    (SatisfiesConj1 G' ↔ SatisfiesConj1 G) := by
  intro D Dinv G'
  have hd_ne : ∀ j, d j ≠ 0 := fun j => ne_of_gt (hd j)
  have hDDinv : D * Dinv = 1 := by
    dsimp [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hd_ne i]
    · simp [Matrix.diagonal, hij]
  have hDinvD : Dinv * D = 1 := by
    dsimp [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hd_ne i]
    · simp [Matrix.diagonal, hij]
  have hG' : HasIndepCols G' := by
    rw [hasIndepCols_iff_mulVec_eq_zero]
    intro x hx
    have hDx : D *ᵥ x = 0 := by
      apply (hasIndepCols_iff_mulVec_eq_zero G).mp hG
      rw [Matrix.mulVec_mulVec]
      exact hx
    calc
      x = (Dinv * D) *ᵥ x := by rw [hDinvD, Matrix.one_mulVec]
      _ = Dinv *ᵥ (D *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hDx, Matrix.mulVec_zero]
  have hgram' : gram G' = D * gram G * D := by
    simp [gram, G', D, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hmul : gram G' * (Dinv * (gram G)⁻¹ * Dinv) = 1 := by
    calc
      gram G' * (Dinv * (gram G)⁻¹ * Dinv)
          = D * gram G * (D * Dinv) * (gram G)⁻¹ * Dinv := by
            rw [hgram']; simp only [Matrix.mul_assoc]
      _ = D * (gram G * (gram G)⁻¹) * Dinv := by
            rw [hDDinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D * Dinv := by rw [gram_mul_inv hG, Matrix.mul_one]
      _ = 1 := hDDinv
  have hinv : (gram G')⁻¹ = Dinv * (gram G)⁻¹ * Dinv :=
    Matrix.inv_eq_right_inv hmul
  have hentry : ∀ i j : Fin n, (gram G')⁻¹ i j = (d i)⁻¹ * (gram G)⁻¹ i j * (d j)⁻¹ := by
    intro i j
    rw [hinv]
    simp [Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine ⟨hG', hinv, ?_, ?_⟩
  · intro k j
    rw [hentry j.1 k, hentry k k]
    have hPkk : (gram G)⁻¹ k k ≠ 0 := ne_of_gt (inv_gram_posDef hG).diag_pos
    field_simp [hd_ne j.1, hd_ne k, hPkk]
  · rw [lemma2_conj1_iff_invGram G' hG', lemma2_conj1_iff_invGram G hG]
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, fun j hjk => ?_⟩
    · have hle := hk j hjk
      rw [hentry j k] at hle
      have hpos : 0 < (d j)⁻¹ * (d k)⁻¹ := mul_pos (inv_pos.mpr (hd j)) (inv_pos.mpr (hd k))
      have hre : (d j)⁻¹ * (gram G)⁻¹ j k * (d k)⁻¹ = ((d j)⁻¹ * (d k)⁻¹) * (gram G)⁻¹ j k := by ring
      rw [hre] at hle
      exact nonpos_of_mul_nonpos_right hle hpos
    · rw [hentry j k]
      have hpos : 0 < (d j)⁻¹ * (d k)⁻¹ := mul_pos (inv_pos.mpr (hd j)) (inv_pos.mpr (hd k))
      have hre : (d j)⁻¹ * (gram G)⁻¹ j k * (d k)⁻¹ = ((d j)⁻¹ * (d k)⁻¹) * (gram G)⁻¹ j k := by ring
      rw [hre]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (hk j hjk)

/-- Scaling the Gram matrix by a positive constant `c > 0` preserves `HasIndepCols`, scales `P` by
`c⁻¹`, preserves every exact least-squares projection vector, and preserves `SatisfiesConj1`. -/
theorem gram_smul_invariance {m₁ m₂ n : ℕ}
    (G₁ : Matrix (Fin m₁) (Fin n) ℝ) (G₂ : Matrix (Fin m₂) (Fin n) ℝ)
    {c : ℝ} (hc : 0 < c) (hgram : gram G₁ = c • gram G₂) (hG₂ : HasIndepCols G₂) :
    HasIndepCols G₁ ∧
    (gram G₁)⁻¹ = c⁻¹ • (gram G₂)⁻¹ ∧
    (∀ (k : Fin n) (j : {j : Fin n // j ≠ k}),
      -((gram G₁)⁻¹ j.1 k) / (gram G₁)⁻¹ k k = -((gram G₂)⁻¹ j.1 k) / (gram G₂)⁻¹ k k) ∧
    (SatisfiesConj1 G₁ ↔ SatisfiesConj1 G₂) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hG₁ : HasIndepCols G₁ := by
    rw [hasIndepCols_iff_det_gram_ne_zero, hgram, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc_ne) ((hasIndepCols_iff_det_gram_ne_zero G₂).mp hG₂)
  have hmul : gram G₁ * (c⁻¹ • (gram G₂)⁻¹) = 1 := by
    rw [hgram, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul,
      gram_mul_inv hG₂]
  have hinv : (gram G₁)⁻¹ = c⁻¹ • (gram G₂)⁻¹ := Matrix.inv_eq_right_inv hmul
  refine ⟨hG₁, hinv, ?_, ?_⟩
  · intro k j
    rw [hinv]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hPkk : (gram G₂)⁻¹ k k ≠ 0 := ne_of_gt (inv_gram_posDef hG₂).diag_pos
    field_simp [hc_ne, hPkk]
  · rw [lemma2_conj1_iff_invGram G₁ hG₁, lemma2_conj1_iff_invGram G₂ hG₂, hinv]
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, fun j hjk => ?_⟩
    · have hle := hk j hjk
      simp only [Matrix.smul_apply, smul_eq_mul] at hle
      exact nonpos_of_mul_nonpos_right hle (inv_pos.mpr hc)
    · simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (inv_pos.mpr hc)) (hk j hjk)

/-! ### Square Invertible Counterexample Shortcut -/

/-- If `G` has a left inverse `B`, then `G` has linearly independent columns. -/
lemma hasIndepCols_of_left_inv {n : ℕ} {G B : Matrix (Fin n) (Fin n) ℝ} (hBG : B * G = 1) :
    HasIndepCols G := by
  rw [hasIndepCols_iff_mulVec_eq_zero]
  intro x hx
  calc
    x = (B * G) *ᵥ x := by rw [hBG, Matrix.one_mulVec]
    _ = B *ᵥ (G *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hx, Matrix.mulVec_zero]

/-- For a square invertible matrix `G` with inverse `B`, `(Gᵀ G)⁻¹ = B * Bᵀ`. -/
lemma inv_gram_eq_mul_transpose_of_inv {n : ℕ} {G B : Matrix (Fin n) (Fin n) ℝ}
    (hGB : G * B = 1) (hBG : B * G = 1) :
    (gram G)⁻¹ = B * Bᵀ := by
  apply Matrix.inv_eq_right_inv
  calc
    gram G * (B * Bᵀ) = Gᵀ * ((G * B) * Bᵀ) := by simp [gram, Matrix.mul_assoc]
    _ = Gᵀ * Bᵀ := by rw [hGB, Matrix.one_mul]
    _ = (B * G)ᵀ := by rw [Matrix.transpose_mul]
    _ = 1 := by rw [hBG, Matrix.transpose_one]

/-! ### Lemma 2(d): Openness of Conjecture 1 Failure and Strictly Positive Perturbations -/

lemma continuous_gram {m n : ℕ} :
    Continuous (fun G : Matrix (Fin m) (Fin n) ℝ => gram G) :=
  continuous_id.matrix_transpose.matrix_mul continuous_id

lemma continuousAt_inv_gram {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (hG : HasIndepCols G) :
    ContinuousAt (fun M : Matrix (Fin m) (Fin n) ℝ => (gram M)⁻¹) G := by
  have hdet : (gram G).det ≠ 0 := (hasIndepCols_iff_det_gram_ne_zero G).mp hG
  have hring : ContinuousAt (Ring.inverse : ℝ → ℝ) (gram G).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  exact (continuousAt_matrix_inv (gram G) hring).comp continuous_gram.continuousAt

/-- **Lemma 2(d) (Openness of Conjecture 1 failure).**
If `G` has full column rank and violates Conjecture 1, then every matrix `G'` in a sufficiently
small entrywise neighborhood of `G` also has full column rank and violates Conjecture 1. -/
theorem lemma2_openness_of_failure {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    (hG : HasIndepCols G) (hfail : ¬ SatisfiesConj1 G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G' : Matrix (Fin m) (Fin n) ℝ,
      (∀ i j, |G' i j - G i j| < δ) → HasIndepCols G' ∧ ¬ SatisfiesConj1 G' := by
  classical
  have hcond := (lemma2_not_conj1_iff_invGram G hG).mp hfail
  choose j_of hj_ne hj_pos using hcond
  -- Parametrize matrices by the metric space `(Fin m × Fin n → ℝ)`.
  let toMat : (Fin m × Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ :=
    fun x => Matrix.of fun i j => x (i, j)
  let xG : Fin m × Fin n → ℝ := fun p => G p.1 p.2
  have htoMat_G : toMat xG = G := by
    ext i j; rfl
  have htoMat_cont : Continuous toMat :=
    continuous_matrix fun i j => continuous_apply (i, j)
  have hdet_open : ∀ᶠ x in nhds xG, 0 < (gram (toMat x)).det := by
    have hcont : ContinuousAt (fun x => (gram (toMat x)).det) xG :=
      (continuous_gram.matrix_det.comp htoMat_cont).continuousAt
    exact hcont.eventually (lt_mem_nhds (by dsimp only; rw [htoMat_G]; exact det_gram_pos hG))
  have hpos_open : ∀ k : Fin n, ∀ᶠ x in nhds xG, 0 < (gram (toMat x))⁻¹ (j_of k) k := by
    intro k
    have hinv_cont : ContinuousAt (fun x => (gram (toMat x))⁻¹) xG := by
      have h1 : ContinuousAt (fun M : Matrix (Fin m) (Fin n) ℝ => (gram M)⁻¹) (toMat xG) := by
        rw [htoMat_G]; exact continuousAt_inv_gram hG
      exact h1.comp htoMat_cont.continuousAt
    have helem : ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℝ => M (j_of k) k)
        (gram (toMat xG))⁻¹ :=
      (continuous_id.matrix_elem (j_of k) k).continuousAt
    have hcont : ContinuousAt (fun x : Fin m × Fin n → ℝ => (gram (toMat x))⁻¹ (j_of k) k) xG :=
      ContinuousAt.comp (g := fun M : Matrix (Fin n) (Fin n) ℝ => M (j_of k) k)
        (f := fun x : Fin m × Fin n → ℝ => (gram (toMat x))⁻¹) helem hinv_cont
    exact hcont.eventually (lt_mem_nhds (by dsimp only; rw [htoMat_G]; exact hj_pos k))
  have hall_open : ∀ᶠ x in nhds xG,
      0 < (gram (toMat x)).det ∧ ∀ k : Fin n, 0 < (gram (toMat x))⁻¹ (j_of k) k :=
    hdet_open.and (Filter.eventually_all.mpr hpos_open)
  rw [Metric.eventually_nhds_iff] at hall_open
  obtain ⟨δ, hδ, hball⟩ := hall_open
  refine ⟨δ, hδ, fun G' hG' => ?_⟩
  let xG' : Fin m × Fin n → ℝ := fun p => G' p.1 p.2
  have hdist : dist xG' xG < δ := by
    rw [dist_pi_lt_iff hδ]
    intro p
    simpa [xG', xG, Real.dist_eq] using hG' p.1 p.2
  have h1 := hball hdist
  have htoMat_G' : toMat xG' = G' := by ext i j; rfl
  rw [htoMat_G'] at h1
  have hG'ind : HasIndepCols G' := (hasIndepCols_iff_det_gram_ne_zero G').mpr (ne_of_gt h1.1)
  exact ⟨hG'ind, (lemma2_not_conj1_iff_invGram G' hG'ind).mpr fun k => ⟨j_of k, hj_ne k, h1.2 k⟩⟩

/-- Strictly positive perturbation corollary of Lemma 2(d): `G + ε J_{m, n}` is strictly positive,
has full column rank, and violates Conjecture 1 for all sufficiently small `ε > 0`. -/
theorem lemma2_strictly_positive_perturbation {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    (hnn : NonnegMatrix G) (hG : HasIndepCols G) (hfail : ¬ SatisfiesConj1 G) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      PosMatrix (G + ε • allOnes m n) ∧
      HasIndepCols (G + ε • allOnes m n) ∧
      ¬ SatisfiesConj1 (G + ε • allOnes m n) := by
  obtain ⟨δ, hδ, hopen⟩ := lemma2_openness_of_failure hG hfail
  refine ⟨δ, hδ, fun ε hε hεδ => ?_⟩
  have hclose : ∀ i j, |(G + ε • allOnes m n) i j - G i j| < δ := by
    intro i j
    simp [allOnes, abs_of_pos hε, hεδ]
  obtain ⟨hG', hfail'⟩ := hopen _ hclose
  refine ⟨fun i j => ?_, hG', hfail'⟩
  have h1 := hnn i j
  simp only [Matrix.add_apply, Matrix.smul_apply, allOnes, smul_eq_mul, mul_one]
  linarith

/-- Strictly positive doubly stochastic circulant perturbation corollary of Lemma 2(d):
for any full-rank doubly stochastic circulant counterexample `W`, `(1 - ε) W + (ε / n) J_n`
is strictly positive, doubly stochastic, circulant, full rank, and violates Conjecture 1 for all
sufficiently small `ε > 0`. -/
theorem lemma2_pos_doubly_stochastic_circulant_perturbation {n : ℕ} (hn : 0 < n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hds : DoublyStochastic W) (hcirc : IsCirculant hn W)
    (hW : HasIndepCols W) (hfail : ¬ SatisfiesConj1 W) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let W' := (1 - ε) • W + (ε / (n : ℝ)) • allOnes n n
      PosMatrix W' ∧ DoublyStochastic W' ∧ IsCirculant hn W' ∧
      HasIndepCols W' ∧ ¬ SatisfiesConj1 W' := by
  obtain ⟨δ, hδ, hopen⟩ := lemma2_openness_of_failure hW hfail
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  -- Bound |W i j - 1 / n| <= 2 since 0 <= W i j <= 1 and 0 < 1/n <= 1
  have hWle1 : ∀ i j, W i j ≤ 1 := by
    intro i j
    have hsum := hds.2.1 i
    have hle : W i j ≤ ∑ t : Fin n, W i t :=
      Finset.single_le_sum (fun t _ => hds.1 i t) (Finset.mem_univ j)
    linarith
  refine ⟨min (δ / 2) (1 / 2), by positivity, le_trans (min_le_right _ _) (by norm_num), ?_⟩
  intro ε hε hεlt W'
  have hε_half : ε < 1 / 2 := lt_of_lt_of_le hεlt (min_le_right _ _)
  have hε_δ : ε < δ / 2 := lt_of_lt_of_le hεlt (min_le_left _ _)
  have h1mε : 0 < 1 - ε := by linarith
  have hclose : ∀ i j, |W' i j - W i j| < δ := by
    intro i j
    have hdiff : W' i j - W i j = ε * ((1 / (n : ℝ)) - W i j) := by
      simp only [W', Matrix.add_apply, Matrix.smul_apply, allOnes, smul_eq_mul, mul_one]
      ring
    rw [hdiff, abs_mul, abs_of_pos hε]
    have hinv_le : (1 : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast hn
    have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
    have hWnn : 0 ≤ W i j := hds.1 i j
    have hW1 : W i j ≤ 1 := hWle1 i j
    have habs : |(1 : ℝ) / (n : ℝ) - W i j| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  obtain ⟨hW'ind, hW'fail⟩ := hopen W' hclose
  have hpos : PosMatrix W' := by
    intro i j
    simp only [W', Matrix.add_apply, Matrix.smul_apply, allOnes, smul_eq_mul, mul_one]
    have h1 : 0 ≤ (1 - ε) * W i j := mul_nonneg (le_of_lt h1mε) (hds.1 i j)
    have h2 : 0 < ε / (n : ℝ) := div_pos hε hn_pos
    linarith
  have hds' : DoublyStochastic W' := by
    refine ⟨hpos.toNonneg, ?_, ?_⟩
    · intro i
      simp only [W', Matrix.add_apply, Matrix.smul_apply, allOnes, smul_eq_mul, mul_one,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hds.2.1 i]
      field_simp [hn_ne]
      ring
    · intro j
      simp only [W', Matrix.add_apply, Matrix.smul_apply, allOnes, smul_eq_mul, mul_one,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hds.2.2 j]
      field_simp [hn_ne]
      ring
  have hcirc' : IsCirculant hn W' := by
    intro i j
    simp only [W', Matrix.add_apply, Matrix.smul_apply, allOnes, smul_eq_mul, mul_one]
    rw [hcirc i j]
  exact ⟨hpos, hds', hcirc', hW'ind, hW'fail⟩

end NonnegProj
