module

public import NonnegProj.SchurProjection

/-!
# Minimal `4 × 4` Counterexamples Across All Nonnegative Classes (Theorem 5)

Formalizes Theorem 5 and Table 1 of the manuscript at the sharp dimensional threshold `n = 4`:
1. `G4`: unimodular (`det = 1`) nonnegative integer matrix (Eq. (4)) with exact `A4`, `P4`, and
   all four exact projection vectors.
2. `G4Pos`: strictly positive integer matrix `100 G4 + J_4` (`det = 102,000,000`) with exact
   inverse and exact negative coordinates `-46462/36109`, `-3/5`, `-46462/67219`, `-3/2`.
3. `W4ColStoch`: column-stochastic scaling of `G4` with exact negative coordinates
   `-9/7`, `-9/10`, `-9/13`, `-1`.
4. `W4PosColStoch`: strictly positive column-stochastic scaling of `G4Pos` with exact negative
   coordinates `-46462/36109`, `-76/85`, `-46462/67219`, `-153/152`.
5. `W4Circ`: doubly stochastic circulant matrix `W_4^{(2/3)} = (2/3) I_4 + (1/3) C_4` (Eq. (6))
   with exact Gram inverse `(1/5) circ(17, -10, 8, -10)` and exact projection `(10/17, -8/17, 10/17)`.
6. `W4CircPos`: strictly positive doubly stochastic circulant perturbation
   `(99/100) W_4^{(2/3)} + (1/400) J_4` with exact Gram inverse
   `(1/4356) circ(15089, -8911, 7089, -8911)` and exact minimal coordinate `-7089/15089`.
-/

@[expose] public section

namespace NonnegProj

open scoped Matrix BigOperators

/-! ### 1. Unimodular `4 × 4` Matrix `G4` (Theorem 5(a), Eq. (4)) -/

/-- Minimal unimodular nonnegative integer counterexample `G_4` (Eq. (4)). -/
def G4Int : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 1],
    ![1, 1, 0, 0],
    ![0, 1, 1, 0],
    ![0, 0, 1, 2]]

/-- Real cast of `G4Int`. -/
def G4 : Matrix (Fin 4) (Fin 4) ℝ :=
  G4Int.map Int.cast

/-- Exact integer inverse of `G4`. -/
def G4Inv : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![2, -1, 1, -1],
    ![-2, 2, -1, 1],
    ![2, -2, 2, -1],
    ![-1, 1, -1, 1]]

/-- Exact Gram matrix `A_4 = G_4ᵀ G_4` (Eq. (5)). -/
def A4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![2, 1, 0, 1],
    ![1, 2, 1, 0],
    ![0, 1, 2, 2],
    ![1, 0, 2, 5]]

/-- Exact integer Gram inverse `P_4 = A_4⁻¹` (Eq. (5)). -/
def P4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![7, -8, 9, -5],
    ![-8, 10, -11, 6],
    ![9, -11, 13, -7],
    ![-5, 6, -7, 4]]

lemma G4_apply (i j : Fin 4) : G4 i j = (G4Int i j : ℝ) := rfl

lemma G4Int_det : G4Int.det = 1 := by
  decide

lemma G4_mul_G4Inv : G4 * G4Inv = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [G4_apply, G4Int, G4Inv, Fin.sum_univ_four] <;> norm_num

lemma G4Inv_mul_G4 : G4Inv * G4 = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [G4_apply, G4Int, G4Inv, Fin.sum_univ_four] <;> norm_num

lemma gram_G4 : gram G4 = A4 := by
  ext i j
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [G4_apply, G4Int, A4, Fin.sum_univ_four] <;> norm_num

lemma inv_gram_G4 : (gram G4)⁻¹ = P4 := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply, gram_G4]
  fin_cases i <;> fin_cases j <;>
    simp [A4, P4, Fin.sum_univ_four] <;> norm_num

/-- **Theorem 5(a):** `G_4` is unimodular (`det = 1`), nonnegative, full-column-rank, has exact
Gram matrix `A_4` and Gram inverse `P_4`, exact negative projection coordinates
`-9/7, -3/5, -9/13, -3/2` on columns `0, 1, 2, 3`, and violates Conjecture 1. -/
theorem theorem5a_G4 :
    IsUnimodularInt G4Int ∧
    NonnegMatrix G4 ∧
    HasIndepCols G4 ∧
    gram G4 = A4 ∧
    (gram G4)⁻¹ = P4 ∧
    -((gram G4)⁻¹ 2 0) / (gram G4)⁻¹ 0 0 = -9 / 7 ∧
    -((gram G4)⁻¹ 3 1) / (gram G4)⁻¹ 1 1 = -3 / 5 ∧
    -((gram G4)⁻¹ 0 2) / (gram G4)⁻¹ 2 2 = -9 / 13 ∧
    -((gram G4)⁻¹ 1 3) / (gram G4)⁻¹ 3 3 = -3 / 2 ∧
    ¬ SatisfiesConj1 G4 := by
  have hnn : NonnegMatrix G4 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [G4_apply, G4Int]
  have hG : HasIndepCols G4 := hasIndepCols_of_left_inv G4Inv_mul_G4
  have hfail : ¬ SatisfiesConj1 G4 := by
    rw [lemma2_not_conj1_iff_invGram G4 hG, inv_gram_G4]
    intro k
    fin_cases k
    · exact ⟨2, by decide, by simp [P4]⟩
    · exact ⟨3, by decide, by simp [P4]⟩
    · exact ⟨0, by decide, by simp [P4]⟩
    · exact ⟨1, by decide, by simp [P4]⟩
  refine ⟨G4Int_det, hnn, hG, gram_G4, inv_gram_G4, ?_, ?_, ?_, ?_, hfail⟩
  · rw [inv_gram_G4]; simp [P4]
  · rw [inv_gram_G4]; simp [P4]; norm_num
  · rw [inv_gram_G4]; simp [P4]
  · rw [inv_gram_G4]; simp [P4]; norm_num

/-! ### 2. Strictly Positive Integer Matrix `G4^+ = 100 G4 + J_4` (Theorem 5(b)) -/

/-- Strictly positive integer counterexample `G_4^+ = 100 G_4 + J_4` (Theorem 5(b)). -/
def G4PosInt : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![101, 1, 1, 101],
    ![101, 101, 1, 1],
    ![1, 101, 101, 1],
    ![1, 1, 101, 201]]

/-- Real cast of `G4PosInt`, equal to `100 • G4 + allOnes 4 4`. -/
def G4Pos : Matrix (Fin 4) (Fin 4) ℝ :=
  G4PosInt.map Int.cast

/-- Scaled exact integer numerator `10200 * (G_4^+)⁻¹` from Sherman-Morrison. -/
def G4PosInvNum : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![203, -102, 101, -102],
    ![-204, 204, -102, 102],
    ![203, -204, 203, -102],
    ![-102, 102, -102, 102]]

/-- Exact inverse `(G_4^+)⁻¹`. -/
noncomputable def G4PosInv : Matrix (Fin 4) (Fin 4) ℝ :=
  ((1 : ℝ) / 10200) • G4PosInvNum

lemma G4PosInv_apply (i j : Fin 4) : G4PosInv i j = ((1 : ℝ) / 10200) * G4PosInvNum i j := rfl

lemma G4Pos_apply (i j : Fin 4) : G4Pos i j = (G4PosInt i j : ℝ) := rfl

lemma G4Pos_eq : G4Pos = (100 : ℝ) • G4 + allOnes 4 4 := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [G4Pos_apply, G4PosInt, G4_apply, G4Int, allOnes] <;> norm_num

lemma G4PosInt_det : G4PosInt.det = 102000000 := by
  decide

lemma G4Pos_mul_inv : G4Pos * G4PosInv = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [G4Pos_apply, G4PosInt, G4PosInv_apply, G4PosInvNum, Fin.sum_univ_four] <;> norm_num

lemma inv_mul_G4Pos : G4PosInv * G4Pos = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [G4Pos_apply, G4PosInt, G4PosInv_apply, G4PosInvNum, Fin.sum_univ_four] <;> norm_num

lemma inv_gram_G4Pos : (gram G4Pos)⁻¹ = G4PosInv * G4PosInvᵀ :=
  inv_gram_eq_mul_transpose_of_inv G4Pos_mul_inv inv_mul_G4Pos

/-- **Theorem 5(b) (part 1):** `G_4^+ = 100 G_4 + J_4` is strictly positive, has integer
determinant `102,000,000`, full column rank, exact negative coordinates
`-46462/36109, -3/5, -46462/67219, -3/2`, and violates Conjecture 1. -/
theorem theorem5b_G4Pos :
    G4Pos = (100 : ℝ) • G4 + allOnes 4 4 ∧
    G4PosInt.det = 102000000 ∧
    PosMatrix G4Pos ∧
    HasIndepCols G4Pos ∧
    -((gram G4Pos)⁻¹ 2 0) / (gram G4Pos)⁻¹ 0 0 = -46462 / 36109 ∧
    -((gram G4Pos)⁻¹ 3 1) / (gram G4Pos)⁻¹ 1 1 = -3 / 5 ∧
    -((gram G4Pos)⁻¹ 0 2) / (gram G4Pos)⁻¹ 2 2 = -46462 / 67219 ∧
    -((gram G4Pos)⁻¹ 1 3) / (gram G4Pos)⁻¹ 3 3 = -3 / 2 ∧
    ¬ SatisfiesConj1 G4Pos := by
  have hpos : PosMatrix G4Pos := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [G4Pos_apply, G4PosInt]
  have hG : HasIndepCols G4Pos := hasIndepCols_of_left_inv inv_mul_G4Pos
  have hP_entry : ∀ i j : Fin 4, (gram G4Pos)⁻¹ i j =
      ∑ k : Fin 4, G4PosInv i k * G4PosInv j k := by
    intro i j
    rw [inv_gram_G4Pos, Matrix.mul_apply]
    rfl
  have hfail : ¬ SatisfiesConj1 G4Pos := by
    rw [lemma2_not_conj1_iff_invGram G4Pos hG]
    intro k
    fin_cases k
    · exact ⟨2, by decide, by rw [hP_entry]; simp [G4PosInv_apply, G4PosInvNum, Fin.sum_univ_four]; norm_num⟩
    · exact ⟨3, by decide, by rw [hP_entry]; simp [G4PosInv_apply, G4PosInvNum, Fin.sum_univ_four]; norm_num⟩
    · exact ⟨0, by decide, by rw [hP_entry]; simp [G4PosInv_apply, G4PosInvNum, Fin.sum_univ_four]; norm_num⟩
    · exact ⟨1, by decide, by rw [hP_entry]; simp [G4PosInv_apply, G4PosInvNum, Fin.sum_univ_four]; norm_num⟩
  refine ⟨G4Pos_eq, G4PosInt_det, hpos, hG, ?_, ?_, ?_, ?_, hfail⟩ <;>
    (rw [hP_entry, hP_entry]
     simp [G4PosInv_apply, G4PosInvNum, Fin.sum_univ_four]
     norm_num)

/-! ### 3. Column-Stochastic & Strictly Positive Column-Stochastic Witnesses (Theorem 5(b)) -/

/-- Column-stochastic scaling `W_4 = G_4 diag(1/2, 1/2, 1/2, 1/3)`. -/
noncomputable def W4ColStoch : Matrix (Fin 4) (Fin 4) ℝ :=
  G4 * Matrix.diagonal ![(1 : ℝ) / 2, 1 / 2, 1 / 2, 1 / 3]

/-- Strictly positive column-stochastic scaling `W_4^+ = G_4^+ diag(1/204, 1/204, 1/204, 1/304)`. -/
noncomputable def W4PosColStoch : Matrix (Fin 4) (Fin 4) ℝ :=
  G4Pos * Matrix.diagonal ![(1 : ℝ) / 204, 1 / 204, 1 / 204, 1 / 304]

/-- **Theorem 5(b) (part 2):** `W_4` is column-stochastic, full rank, violates Conjecture 1,
and achieves exact negative coordinates `-9/7, -9/10, -9/13, -1`. -/
theorem theorem5b_W4ColStoch :
    ColStochastic W4ColStoch ∧
    HasIndepCols W4ColStoch ∧
    -((gram W4ColStoch)⁻¹ 2 0) / (gram W4ColStoch)⁻¹ 0 0 = -9 / 7 ∧
    -((gram W4ColStoch)⁻¹ 3 1) / (gram W4ColStoch)⁻¹ 1 1 = -9 / 10 ∧
    -((gram W4ColStoch)⁻¹ 0 2) / (gram W4ColStoch)⁻¹ 2 2 = -9 / 13 ∧
    -((gram W4ColStoch)⁻¹ 1 3) / (gram W4ColStoch)⁻¹ 3 3 = -1 ∧
    ¬ SatisfiesConj1 W4ColStoch := by
  let d : Fin 4 → ℝ := ![(1 : ℝ) / 2, 1 / 2, 1 / 2, 1 / 3]
  have hd : ∀ j, 0 < d j := by intro j; fin_cases j <;> simp [d]
  obtain ⟨_, _, hG4, _, _, h0, h1, h2, h3, hfail4⟩ := theorem5a_G4
  obtain ⟨hW, _, hscale, hiff⟩ := lemma2_col_scaling_invariance G4 hG4 d hd
  have hW_eq : W4ColStoch = G4 * Matrix.diagonal d := rfl
  have hcs : ColStochastic W4ColStoch := by
    refine ⟨fun i j => ?_, fun j => ?_⟩
    · rw [hW_eq, Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp [G4_apply, G4Int, d]
    · simp only [hW_eq, Matrix.mul_diagonal]
      fin_cases j <;> simp [G4_apply, G4Int, d, Fin.sum_univ_four] <;> norm_num
  have hfail : ¬ SatisfiesConj1 W4ColStoch := fun hsat => hfail4 (hiff.mp hsat)
  refine ⟨hcs, hW, ?_, ?_, ?_, ?_, hfail⟩
  · rw [hW_eq, hscale 0 ⟨2, by decide⟩, h0]; simp [d]
  · rw [hW_eq, hscale 1 ⟨3, by decide⟩, h1]; simp [d]; norm_num
  · rw [hW_eq, hscale 2 ⟨0, by decide⟩, h2]; simp [d]
  · rw [hW_eq, hscale 3 ⟨1, by decide⟩, h3]; simp [d]; norm_num

/-- **Theorem 5(b) (part 3):** `W_4^+` is strictly positive, column-stochastic, full rank,
violates Conjecture 1, and achieves exact negative coordinates
`-46462/36109, -76/85, -46462/67219, -153/152`. -/
theorem theorem5b_W4PosColStoch :
    PosMatrix W4PosColStoch ∧
    ColStochastic W4PosColStoch ∧
    HasIndepCols W4PosColStoch ∧
    -((gram W4PosColStoch)⁻¹ 2 0) / (gram W4PosColStoch)⁻¹ 0 0 = -46462 / 36109 ∧
    -((gram W4PosColStoch)⁻¹ 3 1) / (gram W4PosColStoch)⁻¹ 1 1 = -76 / 85 ∧
    -((gram W4PosColStoch)⁻¹ 0 2) / (gram W4PosColStoch)⁻¹ 2 2 = -46462 / 67219 ∧
    -((gram W4PosColStoch)⁻¹ 1 3) / (gram W4PosColStoch)⁻¹ 3 3 = -153 / 152 ∧
    ¬ SatisfiesConj1 W4PosColStoch := by
  let d : Fin 4 → ℝ := ![(1 : ℝ) / 204, 1 / 204, 1 / 204, 1 / 304]
  have hd : ∀ j, 0 < d j := by intro j; fin_cases j <;> simp [d]
  obtain ⟨_, _, hpos4, hG4, h0, h1, h2, h3, hfail4⟩ := theorem5b_G4Pos
  obtain ⟨hW, _, hscale, hiff⟩ := lemma2_col_scaling_invariance G4Pos hG4 d hd
  have hW_eq : W4PosColStoch = G4Pos * Matrix.diagonal d := rfl
  have hpos : PosMatrix W4PosColStoch := by
    intro i j
    rw [hW_eq, Matrix.mul_diagonal]
    exact mul_pos (hpos4 i j) (hd j)
  have hcs : ColStochastic W4PosColStoch := by
    refine ⟨hpos.toNonneg, fun j => ?_⟩
    simp only [hW_eq, Matrix.mul_diagonal]
    fin_cases j <;> simp [G4Pos_apply, G4PosInt, d, Fin.sum_univ_four] <;> norm_num
  have hfail : ¬ SatisfiesConj1 W4PosColStoch := fun h => hfail4 (hiff.mp h)
  refine ⟨hpos, hcs, hW, ?_, ?_, ?_, ?_, hfail⟩
  · rw [hW_eq, hscale 0 ⟨2, by decide⟩, h0]; simp [d]
  · rw [hW_eq, hscale 1 ⟨3, by decide⟩, h1]; simp [d]; norm_num
  · rw [hW_eq, hscale 2 ⟨0, by decide⟩, h2]; simp [d]
  · rw [hW_eq, hscale 3 ⟨1, by decide⟩, h3]; simp [d]; norm_num

/-! ### 4. Doubly Stochastic Circulant `W_4^{(2/3)}` and Strictly Positive Perturbation `W̃_4` -/

/-- Doubly stochastic circulant witness `W_4^{(2/3)} = (2/3) I_4 + (1/3) C_4` (Eq. (6)). -/
noncomputable def W4Circ : Matrix (Fin 4) (Fin 4) ℝ :=
  ((2 : ℝ) / 3) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + ((1 : ℝ) / 3) • shiftMat 4

/-- Exact Gram inverse `P = (1/5) circ(17, -10, 8, -10)` of `W_4^{(2/3)}`. -/
noncomputable def P4Circ : Matrix (Fin 4) (Fin 4) ℝ :=
  ((1 : ℝ) / 5) • circulantMat ![17, -10, 8, -10]

/-- Strictly positive doubly stochastic circulant perturbation
`W̃_4 = (99/100) W_4^{(2/3)} + (1/400) J_4` (Theorem 5(c)). -/
noncomputable def W4CircPos : Matrix (Fin 4) (Fin 4) ℝ :=
  ((99 : ℝ) / 100) • W4Circ + ((1 : ℝ) / 400) • allOnes 4 4

/-- Exact Gram inverse of `W4CircPos`. -/
noncomputable def P4CircPos : Matrix (Fin 4) (Fin 4) ℝ :=
  ((1 : ℝ) / 4356) • circulantMat ![15089, -8911, 7089, -8911]

lemma gram_W4Circ : gram W4Circ = ((1 : ℝ) / 9) • circulantMat ![5, 2, 0, 2] := by
  ext i j
  rw [gram, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [W4Circ, shiftMat, circulantMat, cyclicDist, Fin.sum_univ_four] <;> norm_num

lemma inv_gram_W4Circ : (gram W4Circ)⁻¹ = P4Circ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply, gram_W4Circ]
  fin_cases i <;> fin_cases j <;>
    simp [P4Circ, circulantMat, cyclicDist, Fin.sum_univ_four] <;> norm_num

/-- **Theorem 5(c) (part 1):** `W_4^{(2/3)}` is doubly stochastic, circulant, full rank, has exact
Gram inverse `(1/5) circ(17, -10, 8, -10)`, has negative projection coordinate `-8/17` at cyclic
offset `2` on every column `k`, and violates Conjecture 1. -/
theorem theorem5c_W4Circ :
    DoublyStochastic W4Circ ∧
    IsCirculant (by decide : 0 < 4) W4Circ ∧
    HasIndepCols W4Circ ∧
    (gram W4Circ)⁻¹ = P4Circ ∧
    (∀ k : Fin 4,
      let j : Fin 4 := ⟨(k.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
      j ≠ k ∧ -((gram W4Circ)⁻¹ j k) / (gram W4Circ)⁻¹ k k = -8 / 17) ∧
    ¬ SatisfiesConj1 W4Circ := by
  have hnn : NonnegMatrix W4Circ := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [W4Circ, shiftMat] <;> norm_num
  have hds : DoublyStochastic W4Circ := by
    refine ⟨hnn, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [W4Circ, shiftMat, Fin.sum_univ_four] <;> norm_num
    · intro j; fin_cases j <;> simp [W4Circ, shiftMat, Fin.sum_univ_four] <;> norm_num
  have hcirc : IsCirculant (by decide : 0 < 4) W4Circ := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [W4Circ, shiftMat, cyclicDist]
  have hmul : gram W4Circ * P4Circ = 1 := by
    ext i j
    rw [Matrix.mul_apply, gram_W4Circ]
    fin_cases i <;> fin_cases j <;>
      simp [P4Circ, circulantMat, cyclicDist, Fin.sum_univ_four] <;> norm_num
  have hG : HasIndepCols W4Circ := by
    rw [hasIndepCols_iff_det_gram_ne_zero]
    intro h0
    have h1 : (gram W4Circ * P4Circ).det = 1 := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    norm_num at h1
  have hcoord : ∀ k : Fin 4,
      let j : Fin 4 := ⟨(k.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
      j ≠ k ∧ -((gram W4Circ)⁻¹ j k) / (gram W4Circ)⁻¹ k k = -8 / 17 := by
    intro k
    rw [inv_gram_W4Circ]
    fin_cases k <;> simp [P4Circ, circulantMat, cyclicDist] <;> norm_num
  have hfail : ¬ SatisfiesConj1 W4Circ := by
    rw [lemma2_not_conj1_iff_invGram W4Circ hG, inv_gram_W4Circ]
    intro k
    fin_cases k
    · exact ⟨2, by decide, by simp [P4Circ, circulantMat, cyclicDist]⟩
    · exact ⟨3, by decide, by simp [P4Circ, circulantMat, cyclicDist]⟩
    · exact ⟨0, by decide, by simp [P4Circ, circulantMat, cyclicDist]⟩
    · exact ⟨1, by decide, by simp [P4Circ, circulantMat, cyclicDist]⟩
  exact ⟨hds, hcirc, hG, inv_gram_W4Circ, hcoord, hfail⟩

lemma gram_W4CircPos :
    gram W4CircPos = ((1 : ℝ) / 40000) • circulantMat ![21979, 8911, 199, 8911] := by
  ext i j
  rw [gram, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [W4CircPos, W4Circ, shiftMat, allOnes, circulantMat, cyclicDist,
      Fin.sum_univ_four] <;> norm_num

lemma inv_gram_W4CircPos : (gram W4CircPos)⁻¹ = P4CircPos := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply, gram_W4CircPos]
  fin_cases i <;> fin_cases j <;>
    simp [P4CircPos, circulantMat, cyclicDist, Fin.sum_univ_four] <;> norm_num

/-- **Theorem 5(c) (part 2):** `W̃_4 = (99/100) W_4^{(2/3)} + (1/400) J_4` is strictly positive,
doubly stochastic, circulant, full rank, has exact negative projection coordinate `-7089/15089`
on every column `k`, and violates Conjecture 1. -/
theorem theorem5c_W4CircPos :
    PosMatrix W4CircPos ∧
    DoublyStochastic W4CircPos ∧
    IsCirculant (by decide : 0 < 4) W4CircPos ∧
    HasIndepCols W4CircPos ∧
    (gram W4CircPos)⁻¹ = P4CircPos ∧
    (∀ k : Fin 4,
      let j : Fin 4 := ⟨(k.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
      j ≠ k ∧ -((gram W4CircPos)⁻¹ j k) / (gram W4CircPos)⁻¹ k k = -7089 / 15089) ∧
    ¬ SatisfiesConj1 W4CircPos := by
  have hpos : PosMatrix W4CircPos := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [W4CircPos, W4Circ, shiftMat, allOnes] <;> norm_num
  have hds : DoublyStochastic W4CircPos := by
    refine ⟨hpos.toNonneg, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [W4CircPos, W4Circ, shiftMat, allOnes, Fin.sum_univ_four] <;> norm_num
    · intro j
      fin_cases j <;> simp [W4CircPos, W4Circ, shiftMat, allOnes, Fin.sum_univ_four] <;> norm_num
  have hcirc : IsCirculant (by decide : 0 < 4) W4CircPos := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [W4CircPos, W4Circ, shiftMat, allOnes, cyclicDist]
  have hmul : gram W4CircPos * P4CircPos = 1 := by
    ext i j
    rw [Matrix.mul_apply, gram_W4CircPos]
    fin_cases i <;> fin_cases j <;>
      simp [P4CircPos, circulantMat, cyclicDist, Fin.sum_univ_four] <;> norm_num
  have hG : HasIndepCols W4CircPos := by
    rw [hasIndepCols_iff_det_gram_ne_zero]
    intro h0
    have h1 : (gram W4CircPos * P4CircPos).det = 1 := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    norm_num at h1
  have hcoord : ∀ k : Fin 4,
      let j : Fin 4 := ⟨(k.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
      j ≠ k ∧ -((gram W4CircPos)⁻¹ j k) / (gram W4CircPos)⁻¹ k k = -7089 / 15089 := by
    intro k
    rw [inv_gram_W4CircPos]
    fin_cases k <;> simp [P4CircPos, circulantMat, cyclicDist] <;> norm_num
  have hfail : ¬ SatisfiesConj1 W4CircPos := by
    rw [lemma2_not_conj1_iff_invGram W4CircPos hG, inv_gram_W4CircPos]
    intro k
    fin_cases k
    · exact ⟨2, by decide, by simp [P4CircPos, circulantMat, cyclicDist]⟩
    · exact ⟨3, by decide, by simp [P4CircPos, circulantMat, cyclicDist]⟩
    · exact ⟨0, by decide, by simp [P4CircPos, circulantMat, cyclicDist]⟩
    · exact ⟨1, by decide, by simp [P4CircPos, circulantMat, cyclicDist]⟩
  exact ⟨hpos, hds, hcirc, hG, inv_gram_W4CircPos, hcoord, hfail⟩

end NonnegProj
