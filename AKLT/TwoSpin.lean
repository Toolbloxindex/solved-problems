module

public import AKLT.Combinatorics
public import AKLT.SpinSpace

/-!
# Two-Spin Hilbert Space, Coupled `su(2)` Algebra, and Explicit Clebsch-Gordan Basis

This module defines:
* Left and right single-site lifts `liftLeft`, `liftRight` on `TwoSpinSpace m n`
* Coupled total spin operators `twoSpinSz, twoSpinSp, twoSpinSm, twoSpinCasimir` and
  `twoSpinSu2Rep`
* Explicit highest-weight vectors `hwVec m n k` with `twoSpinSp (hwVec) = 0` and exact
  dual Chu-Vandermonde squared norm `‖hwVec m n k‖^2 = (m+n-k+1).choose k / (m.choose k * n.choose k)`
* Complete Clebsch-Gordan `OrthonormalBasis` `cgBasis m n` of `TwoSpinSpace m n` diagonalizing
  `twoSpinCasimir m n` and `twoSpinSz m n`.
-/

@[expose] public section

namespace AKLT

open scoped InnerProductSpace

/-! ### Left and Right Operator Lifts on `TwoSpinSpace m n` -/

/-- Lift an operator on `SpinSpace m` to the left tensor factor of `TwoSpinSpace m n`. -/
noncomputable def liftLeft (m n : ℕ) (A : Module.End ℂ (SpinSpace m)) :
    Module.End ℂ (TwoSpinSpace m n) :=
  (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.constr ℂ fun ij =>
    ∑ r : Fin (m + 1), (A (EuclideanSpace.single ij.1 (1 : ℂ))) r •
      EuclideanSpace.single (r, ij.2) (1 : ℂ)

/-- Lift an operator on `SpinSpace n` to the right tensor factor of `TwoSpinSpace m n`. -/
noncomputable def liftRight (m n : ℕ) (B : Module.End ℂ (SpinSpace n)) :
    Module.End ℂ (TwoSpinSpace m n) :=
  (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.constr ℂ fun ij =>
    ∑ s : Fin (n + 1), (B (EuclideanSpace.single ij.2 (1 : ℂ))) s •
      EuclideanSpace.single (ij.1, s) (1 : ℂ)

@[simp]
lemma liftLeft_apply_single (m n : ℕ) (A : Module.End ℂ (SpinSpace m))
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    liftLeft m n A (EuclideanSpace.single (i, j) (1 : ℂ)) =
      ∑ r : Fin (m + 1), (A (EuclideanSpace.single i (1 : ℂ))) r •
        EuclideanSpace.single (r, j) (1 : ℂ) := by
  have h := (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.constr_basis ℂ
    (fun ij : Fin (m + 1) × Fin (n + 1) =>
      ∑ r : Fin (m + 1), (A (EuclideanSpace.single ij.1 (1 : ℂ))) r •
        EuclideanSpace.single (r, ij.2) (1 : ℂ)) (i, j)
  simpa only [liftLeft, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using h

@[simp]
lemma liftRight_apply_single (m n : ℕ) (B : Module.End ℂ (SpinSpace n))
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    liftRight m n B (EuclideanSpace.single (i, j) (1 : ℂ)) =
      ∑ s : Fin (n + 1), (B (EuclideanSpace.single j (1 : ℂ))) s •
        EuclideanSpace.single (i, s) (1 : ℂ) := by
  have h := (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.constr_basis ℂ
    (fun ij : Fin (m + 1) × Fin (n + 1) =>
      ∑ s : Fin (n + 1), (B (EuclideanSpace.single ij.2 (1 : ℂ))) s •
        EuclideanSpace.single (ij.1, s) (1 : ℂ)) (i, j)
  simpa only [liftRight, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using h

lemma liftLeft_add (m n : ℕ) (A B : Module.End ℂ (SpinSpace m)) :
    liftLeft m n (A + B) = liftLeft m n A + liftLeft m n B := by
  apply (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.ext
  rintro ⟨i, j⟩
  simp [add_smul, Finset.sum_add_distrib]

lemma liftLeft_sub (m n : ℕ) (A B : Module.End ℂ (SpinSpace m)) :
    liftLeft m n (A - B) = liftLeft m n A - liftLeft m n B := by
  apply (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.ext
  rintro ⟨i, j⟩
  simp [sub_smul, Finset.sum_sub_distrib]

lemma liftLeft_neg (m n : ℕ) (A : Module.End ℂ (SpinSpace m)) :
    liftLeft m n (-A) = -liftLeft m n A := by
  apply (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.ext
  rintro ⟨i, j⟩
  simp

lemma liftLeft_smul (m n : ℕ) (c : ℂ) (A : Module.End ℂ (SpinSpace m)) :
    liftLeft m n (c • A) = c • liftLeft m n A := by
  apply (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.ext
  rintro ⟨i, j⟩
  simp [Finset.smul_sum, smul_smul]

lemma liftLeft_mul (m n : ℕ) (A B : Module.End ℂ (SpinSpace m)) :
    liftLeft m n (A * B) = liftLeft m n A * liftLeft m n B := by
  apply (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.ext
  rintro ⟨i, j⟩
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    mul_apply_eq_comp, liftLeft_apply_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hexp : B (EuclideanSpace.single i (1 : ℂ)) =
      ∑ r : Fin (m + 1), (B (EuclideanSpace.single i (1 : ℂ))) r •
        EuclideanSpace.single r (1 : ℂ) := by
    have h := (EuclideanSpace.basisFun (Fin (m + 1)) ℂ).sum_repr (B (EuclideanSpace.single i (1 : ℂ)))
    simpa [EuclideanSpace.basisFun_apply] using h.symm
  conv_lhs => rw [hexp, map_sum]
  simp [mul_comm]

lemma liftRight_add (m n : ℕ) (A B : Module.End ℂ (SpinSpace n)) :
    liftRight m n (A + B) = liftRight m n A + liftRight m n B := by
  apply (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.ext
  rintro ⟨i, j⟩
  simp [add_smul, Finset.sum_add_distrib]

lemma liftRight_sub (m n : ℕ) (A B : Module.End ℂ (SpinSpace n)) :
    liftRight m n (A - B) = liftRight m n A - liftRight m n B := by
  apply (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.ext
  rintro ⟨i, j⟩
  simp [sub_smul, Finset.sum_sub_distrib]

lemma liftRight_neg (m n : ℕ) (A : Module.End ℂ (SpinSpace n)) :
    liftRight m n (-A) = -liftRight m n A := by
  apply (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.ext
  rintro ⟨i, j⟩
  simp

lemma liftRight_smul (m n : ℕ) (c : ℂ) (A : Module.End ℂ (SpinSpace n)) :
    liftRight m n (c • A) = c • liftRight m n A := by
  apply (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.ext
  rintro ⟨i, j⟩
  simp [Finset.smul_sum, smul_smul]

lemma liftRight_mul (m n : ℕ) (A B : Module.End ℂ (SpinSpace n)) :
    liftRight m n (A * B) = liftRight m n A * liftRight m n B := by
  apply (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.ext
  rintro ⟨i, j⟩
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    mul_apply_eq_comp, liftRight_apply_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hexp : B (EuclideanSpace.single j (1 : ℂ)) =
      ∑ s : Fin (n + 1), (B (EuclideanSpace.single j (1 : ℂ))) s •
        EuclideanSpace.single s (1 : ℂ) := by
    have h := (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).sum_repr (B (EuclideanSpace.single j (1 : ℂ)))
    simpa [EuclideanSpace.basisFun_apply] using h.symm
  conv_lhs => rw [hexp, map_sum]
  simp [mul_comm]

lemma liftLeft_comm_liftRight (m n : ℕ) (A : Module.End ℂ (SpinSpace m))
    (B : Module.End ℂ (SpinSpace n)) :
    liftLeft m n A * liftRight m n B = liftRight m n B * liftLeft m n A := by
  apply (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.ext
  rintro ⟨i, j⟩
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    mul_apply_eq_comp, liftLeft_apply_single, liftRight_apply_single,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm]

lemma liftLeft_adj (m n : ℕ) {A A' : Module.End ℂ (SpinSpace m)}
    (hadj : ∀ x y : SpinSpace m, ⟪A x, y⟫_ℂ = ⟪x, A' y⟫_ℂ) :
    ∀ x y : TwoSpinSpace m n, ⟪liftLeft m n A x, y⟫_ℂ = ⟪x, liftLeft m n A' y⟫_ℂ := by
  refine isAdjointPair_of_basis (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ)
    (liftLeft m n A) (liftLeft m n A') ?_
  rintro ⟨i, j⟩ ⟨i', j'⟩
  simp only [EuclideanSpace.basisFun_apply, liftLeft_apply_single, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right]
  have hL : ∀ r : Fin (m + 1),
      ⟪EuclideanSpace.single (r, j) (1 : ℂ), EuclideanSpace.single (i', j') (1 : ℂ)⟫_ℂ =
        if (r, j) = (i', j') then 1 else 0 := fun r => by
    rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply,
      (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).inner_eq_ite]
  have hR : ∀ r : Fin (m + 1),
      ⟪EuclideanSpace.single (i, j) (1 : ℂ), EuclideanSpace.single (r, j') (1 : ℂ)⟫_ℂ =
        if (i, j) = (r, j') then 1 else 0 := fun r => by
    rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply,
      (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).inner_eq_ite]
  simp only [hL, hR]
  by_cases hj : j = j'
  · subst hj
    rw [Finset.sum_eq_single i', Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
      have h1 : starRingEnd ℂ ((A (EuclideanSpace.single i (1 : ℂ))) i') =
          ⟪A (EuclideanSpace.single i (1 : ℂ)), EuclideanSpace.single i' (1 : ℂ)⟫_ℂ := by
        rw [← inner_conj_symm]
        congr 1
        rw [← EuclideanSpace.basisFun_apply (Fin (m + 1)) ℂ i', EuclideanSpace.basisFun_inner]
      have h2 : (A' (EuclideanSpace.single i' (1 : ℂ))) i =
          ⟪EuclideanSpace.single i (1 : ℂ), A' (EuclideanSpace.single i' (1 : ℂ))⟫_ℂ := by
        rw [← EuclideanSpace.basisFun_apply (Fin (m + 1)) ℂ i, EuclideanSpace.basisFun_inner]
      rw [h1, h2]
      exact hadj _ _
    · intro r _ hr
      have hne : (i, j) ≠ (r, j) := by intro h; exact hr (congrArg Prod.fst h).symm
      rw [ite_eq_right hne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro r _ hr
      have hne : (r, j) ≠ (i', j) := by intro h; exact hr (congrArg Prod.fst h)
      rw [ite_eq_right hne, mul_zero]
    · intro hi'; exact absurd (Finset.mem_univ i') hi'
  · have h1 : ∀ r : Fin (m + 1), (r, j) ≠ (i', j') := fun r h => hj (congrArg Prod.snd h)
    have h2 : ∀ r : Fin (m + 1), (i, j) ≠ (r, j') := fun r h => hj (congrArg Prod.snd h)
    simp [h1, h2]

lemma liftRight_adj (m n : ℕ) {B B' : Module.End ℂ (SpinSpace n)}
    (hadj : ∀ x y : SpinSpace n, ⟪B x, y⟫_ℂ = ⟪x, B' y⟫_ℂ) :
    ∀ x y : TwoSpinSpace m n, ⟪liftRight m n B x, y⟫_ℂ = ⟪x, liftRight m n B' y⟫_ℂ := by
  refine isAdjointPair_of_basis (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ)
    (liftRight m n B) (liftRight m n B') ?_
  rintro ⟨i, j⟩ ⟨i', j'⟩
  simp only [EuclideanSpace.basisFun_apply, liftRight_apply_single, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right]
  have hL : ∀ s : Fin (n + 1),
      ⟪EuclideanSpace.single (i, s) (1 : ℂ), EuclideanSpace.single (i', j') (1 : ℂ)⟫_ℂ =
        if (i, s) = (i', j') then 1 else 0 := fun s => by
    rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply,
      (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).inner_eq_ite]
  have hR : ∀ s : Fin (n + 1),
      ⟪EuclideanSpace.single (i, j) (1 : ℂ), EuclideanSpace.single (i', s) (1 : ℂ)⟫_ℂ =
        if (i, j) = (i', s) then 1 else 0 := fun s => by
    rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply,
      (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).inner_eq_ite]
  simp only [hL, hR]
  by_cases hi : i = i'
  · subst hi
    rw [Finset.sum_eq_single j', Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      have h1 : starRingEnd ℂ ((B (EuclideanSpace.single j (1 : ℂ))) j') =
          ⟪B (EuclideanSpace.single j (1 : ℂ)), EuclideanSpace.single j' (1 : ℂ)⟫_ℂ := by
        rw [← inner_conj_symm]
        congr 1
        rw [← EuclideanSpace.basisFun_apply (Fin (n + 1)) ℂ j', EuclideanSpace.basisFun_inner]
      have h2 : (B' (EuclideanSpace.single j' (1 : ℂ))) j =
          ⟪EuclideanSpace.single j (1 : ℂ), B' (EuclideanSpace.single j' (1 : ℂ))⟫_ℂ := by
        rw [← EuclideanSpace.basisFun_apply (Fin (n + 1)) ℂ j, EuclideanSpace.basisFun_inner]
      rw [h1, h2]
      exact hadj _ _
    · intro s _ hs
      have hne : (i, j) ≠ (i, s) := by intro h; exact hs (congrArg Prod.snd h).symm
      rw [ite_eq_right hne, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro s _ hs
      have hne : (i, s) ≠ (i, j') := by intro h; exact hs (congrArg Prod.snd h)
      rw [ite_eq_right hne, mul_zero]
    · intro hj'; exact absurd (Finset.mem_univ j') hj'
  · have h1 : ∀ s : Fin (n + 1), (i, s) ≠ (i', j') := fun s h => hi (congrArg Prod.fst h)
    have h2 : ∀ s : Fin (n + 1), (i, j) ≠ (i', s) := fun s h => hi (congrArg Prod.fst h)
    simp [h1, h2]

/-! ### Explicit Basis Actions of Lifted Spin Operators -/

lemma liftLeft_spinSz_single (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    liftLeft m n (spinSz m) (EuclideanSpace.single (i, j) (1 : ℂ)) =
      (((m : ℂ) / 2 - (i : ℂ)) • EuclideanSpace.single (i, j) (1 : ℂ)) := by
  rw [liftLeft_apply_single, spinSz_apply_single]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr
    simp [hr]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma liftRight_spinSz_single (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    liftRight m n (spinSz n) (EuclideanSpace.single (i, j) (1 : ℂ)) =
      (((n : ℂ) / 2 - (j : ℂ)) • EuclideanSpace.single (i, j) (1 : ℂ)) := by
  rw [liftRight_apply_single, spinSz_apply_single]
  rw [Finset.sum_eq_single j]
  · simp
  · intro s _ hs
    simp [hs]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma liftLeft_spinSp_single (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    liftLeft m n (spinSp m) (EuclideanSpace.single (i, j) (1 : ℂ)) =
      if h : 0 < (i : ℕ) then
        ((Real.sqrt ((i : ℝ) * (m - i + 1 : ℝ)) : ℂ) •
          EuclideanSpace.single ((⟨i - 1, by omega⟩ : Fin (m + 1)), j) (1 : ℂ))
      else 0 := by
  rw [liftLeft_apply_single, spinSp_apply_single]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin (m + 1))]
    · simp
    · intro r _ hr
      simp [hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp

lemma liftRight_spinSp_single (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    liftRight m n (spinSp n) (EuclideanSpace.single (i, j) (1 : ℂ)) =
      if h : 0 < (j : ℕ) then
        ((Real.sqrt ((j : ℝ) * (n - j + 1 : ℝ)) : ℂ) •
          EuclideanSpace.single (i, (⟨j - 1, by omega⟩ : Fin (n + 1))) (1 : ℂ))
      else 0 := by
  rw [liftRight_apply_single, spinSp_apply_single]
  split_ifs with hj
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin (n + 1))]
    · simp
    · intro s _ hs
      simp [hs]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · simp

lemma liftLeft_spinSm_single (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    liftLeft m n (spinSm m) (EuclideanSpace.single (i, j) (1 : ℂ)) =
      if h : (i : ℕ) < m then
        ((Real.sqrt (((i : ℝ) + 1) * (m - i : ℝ)) : ℂ) •
          EuclideanSpace.single ((⟨i + 1, by omega⟩ : Fin (m + 1)), j) (1 : ℂ))
      else 0 := by
  rw [liftLeft_apply_single, spinSm_apply_single]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin (m + 1))]
    · simp
    · intro r _ hr
      simp [hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp

lemma liftRight_spinSm_single (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    liftRight m n (spinSm n) (EuclideanSpace.single (i, j) (1 : ℂ)) =
      if h : (j : ℕ) < n then
        ((Real.sqrt (((j : ℝ) + 1) * (n - j : ℝ)) : ℂ) •
          EuclideanSpace.single (i, (⟨j + 1, by omega⟩ : Fin (n + 1))) (1 : ℂ))
      else 0 := by
  rw [liftRight_apply_single, spinSm_apply_single]
  split_ifs with hj
  · rw [Finset.sum_eq_single (⟨j + 1, by omega⟩ : Fin (n + 1))]
    · simp
    · intro s _ hs
      simp [hs]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · simp

/-! ### Coupled Two-Spin `su(2)` Representation -/

noncomputable def twoSpinSz (a b : ℕ) : Module.End ℂ (TwoSpinSpace a b) :=
  liftLeft a b (spinSz a) + liftRight a b (spinSz b)

noncomputable def twoSpinSp (a b : ℕ) : Module.End ℂ (TwoSpinSpace a b) :=
  liftLeft a b (spinSp a) + liftRight a b (spinSp b)

noncomputable def twoSpinSm (a b : ℕ) : Module.End ℂ (TwoSpinSpace a b) :=
  liftLeft a b (spinSm a) + liftRight a b (spinSm b)

/-- Two-site total spin Casimir `(S_1 + S_2)^2` on `TwoSpinSpace a b`. -/
noncomputable def twoSpinCasimir (a b : ℕ) : Module.End ℂ (TwoSpinSpace a b) :=
  let sx := liftLeft a b (spinSx a) + liftRight a b (spinSx b)
  let sy := liftLeft a b (spinSy a) + liftRight a b (spinSy b)
  let sz := liftLeft a b (spinSz a) + liftRight a b (spinSz b)
  sx * sx + sy * sy + sz * sz

noncomputable def twoSpinSu2Rep (a b : ℕ) : Su2Rep (TwoSpinSpace a b) where
  Sz := twoSpinSz a b
  Sp := twoSpinSp a b
  Sm := twoSpinSm a b
  comm_Sp_Sm := by
    unfold twoSpinSp twoSpinSm twoSpinSz
    have h1 := liftLeft_comm_liftRight a b (spinSp a) (spinSm b)
    have h2 := liftLeft_comm_liftRight a b (spinSm a) (spinSp b)
    have hL : liftLeft a b (spinSp a) * liftLeft a b (spinSm a) -
        liftLeft a b (spinSm a) * liftLeft a b (spinSp a) = (2 : ℂ) • liftLeft a b (spinSz a) := by
      rw [← liftLeft_mul, ← liftLeft_mul, ← liftLeft_sub, spinSp_comm_spinSm, liftLeft_smul]
    have hR : liftRight a b (spinSp b) * liftRight a b (spinSm b) -
        liftRight a b (spinSm b) * liftRight a b (spinSp b) = (2 : ℂ) • liftRight a b (spinSz b) := by
      rw [← liftRight_mul, ← liftRight_mul, ← liftRight_sub, spinSp_comm_spinSm, liftRight_smul]
    calc
      (liftLeft a b (spinSp a) + liftRight a b (spinSp b)) *
          (liftLeft a b (spinSm a) + liftRight a b (spinSm b)) -
        (liftLeft a b (spinSm a) + liftRight a b (spinSm b)) *
          (liftLeft a b (spinSp a) + liftRight a b (spinSp b))
        = (liftLeft a b (spinSp a) * liftLeft a b (spinSm a) -
            liftLeft a b (spinSm a) * liftLeft a b (spinSp a)) +
          (liftRight a b (spinSp b) * liftRight a b (spinSm b) -
            liftRight a b (spinSm b) * liftRight a b (spinSp b)) := by
          simp only [add_mul, mul_add, h1, h2]
          abel
      _ = (2 : ℂ) • (liftLeft a b (spinSz a) + liftRight a b (spinSz b)) := by
          rw [hL, hR, smul_add]
  comm_Sz_Sp := by
    unfold twoSpinSz twoSpinSp
    have h1 := liftLeft_comm_liftRight a b (spinSz a) (spinSp b)
    have h2 := liftLeft_comm_liftRight a b (spinSp a) (spinSz b)
    have hL : liftLeft a b (spinSz a) * liftLeft a b (spinSp a) -
        liftLeft a b (spinSp a) * liftLeft a b (spinSz a) = liftLeft a b (spinSp a) := by
      rw [← liftLeft_mul, ← liftLeft_mul, ← liftLeft_sub, spinSz_comm_spinSp]
    have hR : liftRight a b (spinSz b) * liftRight a b (spinSp b) -
        liftRight a b (spinSp b) * liftRight a b (spinSz b) = liftRight a b (spinSp b) := by
      rw [← liftRight_mul, ← liftRight_mul, ← liftRight_sub, spinSz_comm_spinSp]
    calc
      (liftLeft a b (spinSz a) + liftRight a b (spinSz b)) *
          (liftLeft a b (spinSp a) + liftRight a b (spinSp b)) -
        (liftLeft a b (spinSp a) + liftRight a b (spinSp b)) *
          (liftLeft a b (spinSz a) + liftRight a b (spinSz b))
        = (liftLeft a b (spinSz a) * liftLeft a b (spinSp a) -
            liftLeft a b (spinSp a) * liftLeft a b (spinSz a)) +
          (liftRight a b (spinSz b) * liftRight a b (spinSp b) -
            liftRight a b (spinSp b) * liftRight a b (spinSz b)) := by
          simp only [add_mul, mul_add, h1, h2]
          abel
      _ = liftLeft a b (spinSp a) + liftRight a b (spinSp b) := by rw [hL, hR]
  comm_Sz_Sm := by
    unfold twoSpinSz twoSpinSm
    have h1 := liftLeft_comm_liftRight a b (spinSz a) (spinSm b)
    have h2 := liftLeft_comm_liftRight a b (spinSm a) (spinSz b)
    have hL : liftLeft a b (spinSz a) * liftLeft a b (spinSm a) -
        liftLeft a b (spinSm a) * liftLeft a b (spinSz a) = -liftLeft a b (spinSm a) := by
      rw [← liftLeft_mul, ← liftLeft_mul, ← liftLeft_sub, spinSz_comm_spinSm, liftLeft_neg]
    have hR : liftRight a b (spinSz b) * liftRight a b (spinSm b) -
        liftRight a b (spinSm b) * liftRight a b (spinSz b) = -liftRight a b (spinSm b) := by
      rw [← liftRight_mul, ← liftRight_mul, ← liftRight_sub, spinSz_comm_spinSm, liftRight_neg]
    calc
      (liftLeft a b (spinSz a) + liftRight a b (spinSz b)) *
          (liftLeft a b (spinSm a) + liftRight a b (spinSm b)) -
        (liftLeft a b (spinSm a) + liftRight a b (spinSm b)) *
          (liftLeft a b (spinSz a) + liftRight a b (spinSz b))
        = (liftLeft a b (spinSz a) * liftLeft a b (spinSm a) -
            liftLeft a b (spinSm a) * liftLeft a b (spinSz a)) +
          (liftRight a b (spinSz b) * liftRight a b (spinSm b) -
            liftRight a b (spinSm b) * liftRight a b (spinSz b)) := by
          simp only [add_mul, mul_add, h1, h2]
          abel
      _ = -(liftLeft a b (spinSm a) + liftRight a b (spinSm b)) := by rw [hL, hR]; abel
  Sp_adj_Sm := fun x y => by
    unfold twoSpinSp twoSpinSm
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
    rw [liftLeft_adj a b (spinSp_adj_spinSm a), liftRight_adj a b (spinSp_adj_spinSm b)]
  Sz_symm := fun x y => by
    unfold twoSpinSz
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
    rw [liftLeft_adj a b (spinSz_isSymmetric a), liftRight_adj a b (spinSz_isSymmetric b)]

lemma twoSpinCasimir_eq_rep (a b : ℕ) :
    twoSpinCasimir a b = (twoSpinSu2Rep a b).casimir := by
  unfold twoSpinCasimir Su2Rep.casimir Su2Rep.Sx Su2Rep.Sy
  simp only [twoSpinSu2Rep, twoSpinSp, twoSpinSm, twoSpinSz]
  have hsx : liftLeft a b (spinSx a) + liftRight a b (spinSx b) =
      (2 : ℂ)⁻¹ • (liftLeft a b (spinSp a) + liftRight a b (spinSp b) +
        (liftLeft a b (spinSm a) + liftRight a b (spinSm b))) := by
    unfold spinSx
    simp only [Nat.cast_ofNat]
    rw [liftLeft_smul, liftRight_smul, liftLeft_add, liftRight_add, ← smul_add]
    congr 1
    abel
  have hsy : liftLeft a b (spinSy a) + liftRight a b (spinSy b) =
      (2 * Complex.I)⁻¹ • (liftLeft a b (spinSp a) + liftRight a b (spinSp b) -
        (liftLeft a b (spinSm a) + liftRight a b (spinSm b))) := by
    unfold spinSy
    simp only [Nat.cast_ofNat]
    rw [liftLeft_smul, liftRight_smul, liftLeft_sub, liftRight_sub, ← smul_add]
    congr 1
    abel
  rw [hsx, hsy]
  simp only [Nat.cast_ofNat]

lemma twoSpinCasimir_isSymmetric (a b : ℕ) : (twoSpinCasimir a b).IsSymmetric := by
  rw [twoSpinCasimir_eq_rep]
  exact (twoSpinSu2Rep a b).casimir_symm

/-! ### Explicit Highest-Weight Vectors `hwVec m n k` -/

/-- Real coefficient `(-1)^j * C(k, j) / √(C(m, j) C(n, k - j))` of `hwVec m n k`. -/
noncomputable def hwCoeff (m n k j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * ((k.choose j : ℝ) / Real.sqrt ((m.choose j * n.choose (k - j) : ℕ) : ℝ))

/-- Explicit unnormalized highest-weight vector of total spin `(m + n)/2 - k` in `TwoSpinSpace m n`. -/
noncomputable def hwVec (m n k : ℕ) (hk : k ≤ min m n) : TwoSpinSpace m n :=
  ∑ j : Fin (k + 1),
    (hwCoeff m n k j.1 : ℂ) •
      EuclideanSpace.single
        ((⟨j.1, by omega⟩ : Fin (m + 1)), (⟨k - j.1, by omega⟩ : Fin (n + 1))) (1 : ℂ)

lemma hwVec_apply (m n k : ℕ) (hk : k ≤ min m n) (r : Fin (m + 1)) (s : Fin (n + 1)) :
    (hwVec m n k hk) (r, s) =
      if r.1 + s.1 = k then (hwCoeff m n k r.1 : ℂ) else 0 := by
  rw [← EuclideanSpace.basisFun_inner (Fin (m + 1) × Fin (n + 1)) ℂ (hwVec m n k hk) (r, s)]
  unfold hwVec
  rw [inner_sum]
  by_cases hrs : r.1 + s.1 = k
  · rw [ite_eq_left hrs]
    have hrk : r.1 < k + 1 := by omega
    rw [Finset.sum_eq_single (⟨r.1, hrk⟩ : Fin (k + 1))]
    · rw [inner_smul_right, ← EuclideanSpace.basisFun_apply,
        (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).inner_eq_ite]
      have hpair : (r, s) = ((⟨r.1, by omega⟩ : Fin (m + 1)), (⟨k - r.1, by omega⟩ : Fin (n + 1))) := by
        ext
        · rfl
        · dsimp; omega
      rw [ite_eq_left hpair, mul_one]
    · intro j _ hj
      rw [inner_smul_right, ← EuclideanSpace.basisFun_apply,
        (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).inner_eq_ite]
      have hne : (r, s) ≠ ((⟨j.1, by omega⟩ : Fin (m + 1)), (⟨k - j.1, by omega⟩ : Fin (n + 1))) := by
        intro h
        apply hj
        ext
        exact (congrArg (fun p : Fin (m + 1) × Fin (n + 1) => p.1.1) h).symm
      rw [ite_eq_right hne, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hrs]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inner_smul_right, ← EuclideanSpace.basisFun_apply,
      (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).inner_eq_ite]
    have hne : (r, s) ≠ ((⟨j.1, by omega⟩ : Fin (m + 1)), (⟨k - j.1, by omega⟩ : Fin (n + 1))) := by
      intro h
      apply hrs
      have h1 : r.1 = j.1 := congrArg (fun p : Fin (m + 1) × Fin (n + 1) => p.1.1) h
      have h2 : s.1 = k - j.1 := congrArg (fun p : Fin (m + 1) × Fin (n + 1) => p.2.1) h
      omega
    rw [ite_eq_right hne, mul_zero]

lemma hwVec_zero (m n : ℕ) :
    hwVec m n 0 (Nat.zero_le _) =
      EuclideanSpace.single ((⟨0, Nat.succ_pos m⟩ : Fin (m + 1)),
        (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))) (1 : ℂ) := by
  unfold hwVec hwCoeff
  simp

lemma twoSpinSz_hwVec (m n k : ℕ) (hk : k ≤ min m n) :
    twoSpinSz m n (hwVec m n k hk) =
      ((((m + n - 2 * k : ℕ) : ℂ) / 2) • hwVec m n k hk) := by
  unfold hwVec
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  unfold twoSpinSz
  rw [LinearMap.add_apply, liftLeft_spinSz_single, liftRight_spinSz_single, ← add_smul,
    smul_smul, smul_smul, mul_comm (hwCoeff m n k j.1 : ℂ)]
  congr 2
  have h2k : 2 * k ≤ m + n := by omega
  have hsub1 : ((m + n - 2 * k : ℕ) : ℂ) = (m : ℂ) + (n : ℂ) - 2 * (k : ℂ) := by
    have h := Nat.cast_sub (R := ℂ) h2k
    push_cast at h ⊢
    exact h
  have hsub2 : ((k - j.1 : ℕ) : ℂ) = (k : ℂ) - (j.1 : ℂ) := by
    exact Nat.cast_sub (by omega : j.1 ≤ k)
  dsimp only
  rw [hsub1, hsub2]
  ring

lemma hwCoeff_cancel (m n k i : ℕ) (hk : k ≤ min m n) (hi : i < k) :
    hwCoeff m n k (i + 1) * Real.sqrt (((i + 1 : ℕ) : ℝ) * ((m : ℝ) - ((i + 1 : ℕ) : ℝ) + 1)) +
      hwCoeff m n k i * Real.sqrt (((k - i : ℕ) : ℝ) * ((n : ℝ) - ((k - i : ℕ) : ℝ) + 1)) = 0 := by
  unfold hwCoeff
  have him : i < m := by omega
  have hki_n : k - i ≤ n := by omega
  have hki1_n : k - (i + 1) ≤ n := by omega
  have hmi1 : i + 1 ≤ m := by omega
  have hA_nonneg : 0 ≤ ((k.choose (i + 1) : ℝ) /
      Real.sqrt ((m.choose (i + 1) * n.choose (k - (i + 1)) : ℕ) : ℝ)) *
      Real.sqrt (((i + 1 : ℕ) : ℝ) * ((m : ℝ) - ((i + 1 : ℕ) : ℝ) + 1)) := by positivity
  have hB_nonneg : 0 ≤ ((k.choose i : ℝ) /
      Real.sqrt ((m.choose i * n.choose (k - i) : ℕ) : ℝ)) *
      Real.sqrt (((k - i : ℕ) : ℝ) * ((n : ℝ) - ((k - i : ℕ) : ℝ) + 1)) := by positivity
  have hA_eq_B :
      ((k.choose (i + 1) : ℝ) /
        Real.sqrt ((m.choose (i + 1) * n.choose (k - (i + 1)) : ℕ) : ℝ)) *
        Real.sqrt (((i + 1 : ℕ) : ℝ) * ((m : ℝ) - ((i + 1 : ℕ) : ℝ) + 1)) =
      ((k.choose i : ℝ) /
        Real.sqrt ((m.choose i * n.choose (k - i) : ℕ) : ℝ)) *
        Real.sqrt (((k - i : ℕ) : ℝ) * ((n : ℝ) - ((k - i : ℕ) : ℝ) + 1)) := by
    apply (sq_eq_sq₀ hA_nonneg hB_nonneg).mp
    have h1 : (0 : ℝ) ≤ ((m.choose (i + 1) * n.choose (k - (i + 1)) : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ((m.choose i * n.choose (k - i) : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * ((m : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) := by
      have : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmi1
      have : (0 : ℝ) ≤ (m : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 := by linarith
      positivity
    have h4 : (0 : ℝ) ≤ ((k - i : ℕ) : ℝ) * ((n : ℝ) - ((k - i : ℕ) : ℝ) + 1) := by
      have : ((k - i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hki_n
      have : (0 : ℝ) ≤ (n : ℝ) - ((k - i : ℕ) : ℝ) + 1 := by linarith
      positivity
    rw [mul_pow, div_pow, mul_pow, div_pow, Real.sq_sqrt h1, Real.sq_sqrt h2,
      Real.sq_sqrt h3, Real.sq_sqrt h4]
    have hden1 : (0 : ℝ) < ((m.choose (i + 1) * n.choose (k - (i + 1)) : ℕ) : ℝ) := by
      have : 0 < m.choose (i + 1) := Nat.choose_pos hmi1
      have : 0 < n.choose (k - (i + 1)) := Nat.choose_pos hki1_n
      positivity
    have hden2 : (0 : ℝ) < ((m.choose i * n.choose (k - i) : ℕ) : ℝ) := by
      have : 0 < m.choose i := Nat.choose_pos (le_of_lt him)
      have : 0 < n.choose (k - i) := Nat.choose_pos hki_n
      positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (ne_of_gt hden1) (ne_of_gt hden2)]
    have hc1 : (k.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
        (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq k i
    have hc2 : (m.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
        (m.choose i : ℝ) * ((m - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m i
    have hki_eq : k - i = (k - (i + 1)) + 1 := by omega
    have hc3 : (n.choose (k - i) : ℝ) * ((k - i : ℕ) : ℝ) =
        (n.choose (k - (i + 1)) : ℝ) * ((n - (k - (i + 1)) : ℕ) : ℝ) := by
      have h := Nat.choose_succ_right_eq n (k - (i + 1))
      rw [← hki_eq] at h
      exact_mod_cast h
    have hm_sub : ((m - i : ℕ) : ℝ) = (m : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (le_of_lt him)]
      push_cast
      ring
    have hn_sub : ((n - (k - (i + 1)) : ℕ) : ℝ) = (n : ℝ) - ((k - i : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hki1_n, hki_eq]
      push_cast
      ring
    rw [hm_sub] at hc2
    rw [hn_sub] at hc3
    have hmul_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) ^ 2 * ((k - i : ℕ) : ℝ) := by
      have : 0 < k - i := by omega
      positivity
    apply mul_right_cancel₀ (ne_of_gt hmul_pos)
    push_cast
    calc
      (k.choose (i + 1) : ℝ) ^ 2 * (((i : ℝ) + 1) * ((m : ℝ) - ((i : ℝ) + 1) + 1)) *
          ((m.choose i : ℝ) * (n.choose (k - i) : ℝ)) * (((i : ℝ) + 1) ^ 2 * ((k - i : ℕ) : ℝ))
        = ((k.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) ^ 2 *
          ((m.choose i : ℝ) * ((m : ℝ) - ((i + 1 : ℕ) : ℝ) + 1)) *
          ((n.choose (k - i) : ℝ) * ((k - i : ℕ) : ℝ)) * ((i + 1 : ℕ) : ℝ) := by
          push_cast; ring
      _ = ((k.choose i : ℝ) * ((k - i : ℕ) : ℝ)) ^ 2 *
          ((m.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) *
          ((n.choose (k - (i + 1)) : ℝ) * ((n : ℝ) - ((k - i : ℕ) : ℝ) + 1)) * ((i + 1 : ℕ) : ℝ) := by
          rw [hc1, ← hc2, hc3]
      _ = (k.choose i : ℝ) ^ 2 * (((k - i : ℕ) : ℝ) * ((n : ℝ) - ((k - i : ℕ) : ℝ) + 1)) *
          ((m.choose (i + 1) : ℝ) * (n.choose (k - (i + 1)) : ℝ)) *
          (((i : ℝ) + 1) ^ 2 * ((k - i : ℕ) : ℝ)) := by
          push_cast; ring
  calc
    (-1 : ℝ) ^ (i + 1) * ((k.choose (i + 1) : ℝ) /
        Real.sqrt ((m.choose (i + 1) * n.choose (k - (i + 1)) : ℕ) : ℝ)) *
        Real.sqrt (((i + 1 : ℕ) : ℝ) * ((m : ℝ) - ((i + 1 : ℕ) : ℝ) + 1)) +
      (-1 : ℝ) ^ i * ((k.choose i : ℝ) /
        Real.sqrt ((m.choose i * n.choose (k - i) : ℕ) : ℝ)) *
        Real.sqrt (((k - i : ℕ) : ℝ) * ((n : ℝ) - ((k - i : ℕ) : ℝ) + 1))
      = (-1 : ℝ) ^ (i + 1) * (((k.choose (i + 1) : ℝ) /
          Real.sqrt ((m.choose (i + 1) * n.choose (k - (i + 1)) : ℕ) : ℝ)) *
          Real.sqrt (((i + 1 : ℕ) : ℝ) * ((m : ℝ) - ((i + 1 : ℕ) : ℝ) + 1))) +
        (-1 : ℝ) ^ i * (((k.choose i : ℝ) /
          Real.sqrt ((m.choose i * n.choose (k - i) : ℕ) : ℝ)) *
          Real.sqrt (((k - i : ℕ) : ℝ) * ((n : ℝ) - ((k - i : ℕ) : ℝ) + 1))) := by ring
    _ = (-1 : ℝ) ^ (i + 1) * (((k.choose i : ℝ) /
          Real.sqrt ((m.choose i * n.choose (k - i) : ℕ) : ℝ)) *
          Real.sqrt (((k - i : ℕ) : ℝ) * ((n : ℝ) - ((k - i : ℕ) : ℝ) + 1))) +
        (-1 : ℝ) ^ i * (((k.choose i : ℝ) /
          Real.sqrt ((m.choose i * n.choose (k - i) : ℕ) : ℝ)) *
          Real.sqrt (((k - i : ℕ) : ℝ) * ((n : ℝ) - ((k - i : ℕ) : ℝ) + 1))) := by rw [hA_eq_B]
    _ = 0 := by rw [pow_succ]; ring

lemma twoSpinSp_hwVec (m n k : ℕ) (hk : k ≤ min m n) :
    twoSpinSp m n (hwVec m n k hk) = 0 := by
  unfold twoSpinSp hwVec
  rw [LinearMap.add_apply, map_sum, map_sum]
  have hL :
      ∑ j : Fin (k + 1), liftLeft m n (spinSp m) ((hwCoeff m n k j.1 : ℂ) •
        EuclideanSpace.single
          ((⟨j.1, by omega⟩ : Fin (m + 1)), (⟨k - j.1, by omega⟩ : Fin (n + 1))) (1 : ℂ)) =
      ∑ i : Fin k,
        ((hwCoeff m n k (i.1 + 1) *
            Real.sqrt (((i.1 + 1 : ℕ) : ℝ) * ((m : ℝ) - ((i.1 + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ) •
          EuclideanSpace.single
            ((⟨i.1, by omega⟩ : Fin (m + 1)), (⟨k - (i.1 + 1), by omega⟩ : Fin (n + 1))) (1 : ℂ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, map_smul, liftLeft_spinSp_single, lt_self_iff_false, ↓reduceDIte,
      smul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, smul_smul]
    congr 1
    push_cast; rfl
  have hR :
      ∑ j : Fin (k + 1), liftRight m n (spinSp n) ((hwCoeff m n k j.1 : ℂ) •
        EuclideanSpace.single
          ((⟨j.1, by omega⟩ : Fin (m + 1)), (⟨k - j.1, by omega⟩ : Fin (n + 1))) (1 : ℂ)) =
      ∑ i : Fin k,
        ((hwCoeff m n k i.1 *
            Real.sqrt (((k - i.1 : ℕ) : ℝ) * ((n : ℝ) - ((k - i.1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ) •
          EuclideanSpace.single
            ((⟨i.1, by omega⟩ : Fin (m + 1)), (⟨k - (i.1 + 1), by omega⟩ : Fin (n + 1))) (1 : ℂ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.sub_self, map_smul, liftRight_spinSp_single, lt_self_iff_false,
      ↓reduceDIte, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos : 0 < k - i.1 := by omega
    simp only [Fin.val_castSucc, hpos, ↓reduceDIte, smul_smul]
    congr 1
    push_cast; rfl
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← add_smul]
  have hzero :
      ((hwCoeff m n k (i.1 + 1) *
          Real.sqrt (((i.1 + 1 : ℕ) : ℝ) * ((m : ℝ) - ((i.1 + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ) +
      ((hwCoeff m n k i.1 *
          Real.sqrt (((k - i.1 : ℕ) : ℝ) * ((n : ℝ) - ((k - i.1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_add, hwCoeff_cancel m n k i.1 hk i.2, Complex.ofReal_zero]
  rw [hzero, zero_smul]

/-- Exact squared norm of `hwVec m n k` via dual Chu-Vandermonde. -/
theorem norm_sq_hwVec (m n k : ℕ) (hk : k ≤ min m n) :
    ‖hwVec m n k hk‖ ^ 2 =
      ((m + n - k + 1).choose k : ℝ) / ((m.choose k * n.choose k : ℕ) : ℝ) := by
  have hm : k ≤ m := le_trans hk (min_le_left m n)
  have hn : k ≤ n := le_trans hk (min_le_right m n)
  have hnorm : ‖hwVec m n k hk‖ ^ 2 =
      ∑ j : Fin (k + 1), (hwCoeff m n k j.1) ^ 2 := by
    have hin : (‖hwVec m n k hk‖ ^ 2 : ℂ) = ⟪hwVec m n k hk, hwVec m n k hk⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (hwVec m n k hk)).symm
    have hcalc : ⟪hwVec m n k hk, hwVec m n k hk⟫_ℂ =
        ∑ j : Fin (k + 1), ((hwCoeff m n k j.1) ^ 2 : ℂ) := by
      unfold hwVec
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        rw [← EuclideanSpace.basisFun_apply,
          (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).inner_eq_ite, ite_eq_left rfl,
          mul_one, sq]
      · intro j' _ hj'
        rw [inner_smul_left, inner_smul_right]
        rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply,
          (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).inner_eq_ite]
        have hne : ((⟨j.1, by omega⟩ : Fin (m + 1)), (⟨k - j.1, by omega⟩ : Fin (n + 1))) ≠
            ((⟨j'.1, by omega⟩ : Fin (m + 1)), (⟨k - j'.1, by omega⟩ : Fin (n + 1))) := by
          intro h
          apply hj'
          ext
          exact (congrArg (fun p : Fin (m + 1) × Fin (n + 1) => p.1.1) h).symm
        rw [ite_eq_right hne, mul_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    apply Complex.ofReal_injective
    push_cast
    exact hin.trans hcalc
  rw [hnorm, Fin.sum_univ_eq_sum_range (fun j => (hwCoeff m n k j) ^ 2) (k + 1)]
  have hsq : ∀ j ∈ Finset.range (k + 1),
      (hwCoeff m n k j) ^ 2 =
        ((k.choose j : ℝ) ^ 2) / ((m.choose j * n.choose (k - j) : ℕ) : ℝ) := by
    intro j _
    unfold hwCoeff
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul, div_pow,
      Real.sq_sqrt (by positivity)]
  rw [Finset.sum_congr rfl hsq]
  exact norm_sum_eq m n k hm hn

lemma hwVec_norm_pos (m n k : ℕ) (hk : k ≤ min m n) : 0 < ‖hwVec m n k hk‖ := by
  have hsq : 0 < ‖hwVec m n k hk‖ ^ 2 := by
    rw [norm_sq_hwVec m n k hk]
    have hm : k ≤ m := le_trans hk (min_le_left m n)
    have hn : k ≤ n := le_trans hk (min_le_right m n)
    have h1 : 0 < (m + n - k + 1).choose k := Nat.choose_pos (by omega)
    have h2 : 0 < m.choose k := Nat.choose_pos hm
    have h3 : 0 < n.choose k := Nat.choose_pos hn
    positivity
  nlinarith [norm_nonneg (hwVec m n k hk)]

lemma hwVec_ne_zero (m n k : ℕ) (hk : k ≤ min m n) : hwVec m n k hk ≠ 0 :=
  norm_pos_iff.mp (hwVec_norm_pos m n k hk)

/-! ### Complete Clebsch-Gordan `OrthonormalBasis` of `TwoSpinSpace m n` -/

/-- Index set `{(k, t) | 0 ≤ k ≤ min m n, 0 ≤ t ≤ m + n - 2k}` for Clebsch-Gordan basis. -/
abbrev CGIdx (m n : ℕ) := Σ k : Fin (min m n + 1), Fin (m + n - 2 * k.1 + 1)

/-- Normalized Clebsch-Gordan basis vector `u_{k, t}` in `TwoSpinSpace m n`. -/
noncomputable def cgVec (m n : ℕ) (idx : CGIdx m n) : TwoSpinSpace m n :=
  let k := idx.1.1
  let hk : k ≤ min m n := Nat.lt_succ_iff.mp idx.1.2
  let M := m + n - 2 * k
  let t := idx.2.1
  (((Real.sqrt (Su2Rep.ladderFactor M t) * ‖hwVec m n k hk‖)⁻¹ : ℝ) : ℂ) •
    ((twoSpinSm m n ^ t) (hwVec m n k hk))

lemma twoSpinCasimir_cgVec (m n : ℕ) (idx : CGIdx m n) :
    twoSpinCasimir m n (cgVec m n idx) =
      ((((m + n - 2 * idx.1.1 : ℕ) : ℂ) / 2) *
        (((m + n - 2 * idx.1.1 : ℕ) : ℂ) / 2 + 1)) • cgVec m n idx := by
  unfold cgVec
  rw [map_smul, twoSpinCasimir_eq_rep]
  have hk : idx.1.1 ≤ min m n := Nat.lt_succ_iff.mp idx.1.2
  have hcas := (twoSpinSu2Rep m n).casimir_pow_Sm
    (twoSpinSp_hwVec m n idx.1.1 hk) (twoSpinSz_hwVec m n idx.1.1 hk) idx.2.1
  change (twoSpinSu2Rep m n).casimir ((twoSpinSm m n ^ idx.2.1) (hwVec m n idx.1.1 hk)) =
    ((((m + n - 2 * idx.1.1 : ℕ) : ℂ) / 2) *
      (((m + n - 2 * idx.1.1 : ℕ) : ℂ) / 2 + 1)) •
      ((twoSpinSm m n ^ idx.2.1) (hwVec m n idx.1.1 hk)) at hcas
  rw [hcas, smul_comm]

lemma twoSpinSz_cgVec (m n : ℕ) (idx : CGIdx m n) :
    twoSpinSz m n (cgVec m n idx) =
      ((((m + n - 2 * idx.1.1 : ℕ) : ℂ) / 2) - (idx.2.1 : ℂ)) • cgVec m n idx := by
  unfold cgVec
  rw [map_smul]
  have hk : idx.1.1 ≤ min m n := Nat.lt_succ_iff.mp idx.1.2
  have hsz := (twoSpinSu2Rep m n).Sz_pow_Sm (twoSpinSz_hwVec m n idx.1.1 hk) idx.2.1
  dsimp only [twoSpinSu2Rep] at hsz
  rw [hsz, smul_comm]

lemma norm_cgVec (m n : ℕ) (idx : CGIdx m n) : ‖cgVec m n idx‖ = 1 := by
  unfold cgVec
  have hk : idx.1.1 ≤ min m n := Nat.lt_succ_iff.mp idx.1.2
  have ht : idx.2.1 ≤ m + n - 2 * idx.1.1 := Nat.lt_succ_iff.mp idx.2.2
  have hfac_pos : 0 < Su2Rep.ladderFactor (m + n - 2 * idx.1.1) idx.2.1 :=
    Su2Rep.ladderFactor_pos ht
  have hhw_pos : 0 < ‖hwVec m n idx.1.1 hk‖ := hwVec_norm_pos m n idx.1.1 hk
  have hsq := (twoSpinSu2Rep m n).norm_sq_pow_Sm
    (twoSpinSp_hwVec m n idx.1.1 hk) (twoSpinSz_hwVec m n idx.1.1 hk) ht
  dsimp only [twoSpinSu2Rep] at hsq
  have hnorm_pow : ‖(twoSpinSm m n ^ idx.2.1) (hwVec m n idx.1.1 hk)‖ =
      Real.sqrt (Su2Rep.ladderFactor (m + n - 2 * idx.1.1) idx.2.1) * ‖hwVec m n idx.1.1 hk‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hsq, mul_pow, Real.sq_sqrt (le_of_lt hfac_pos)]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnorm_pow]
  exact inv_mul_cancel₀ (by positivity)

lemma cgVec_orthonormal (m n : ℕ) : Orthonormal ℂ (cgVec m n) := by
  rw [orthonormal_iff_ite]
  intro idx₁ idx₂
  by_cases h : idx₁ = idx₂
  · subst h
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, norm_cgVec]
    simp
  · rw [ite_eq_right h]
    by_cases hk : idx₁.1 = idx₂.1
    · rcases idx₁ with ⟨k₁, t₁⟩
      rcases idx₂ with ⟨k₂, t₂⟩
      dsimp at hk
      subst hk
      have ht_ne : t₁.1 ≠ t₂.1 := fun ht => h (by congr 1; exact Fin.ext ht)
      have heig_ne :
          ((((m + n - 2 * k₁.1 : ℕ) : ℂ) / 2) - (t₁.1 : ℂ)) ≠
          ((((m + n - 2 * k₁.1 : ℕ) : ℂ) / 2) - (t₂.1 : ℂ)) := by
        intro heq
        have hsub : (t₁.1 : ℂ) = (t₂.1 : ℂ) := by linear_combination -heq
        exact ht_ne (Nat.cast_injective hsub)
      exact orthogonal_of_isSymmetric_eigenvectors (twoSpinSu2Rep m n).Sz_symm
        (twoSpinSz_cgVec m n ⟨k₁, t₁⟩) (twoSpinSz_cgVec m n ⟨k₁, t₂⟩) heig_ne
    · have hM_ne : m + n - 2 * idx₁.1.1 ≠ m + n - 2 * idx₂.1.1 := by
        have h1 : idx₁.1.1 ≤ min m n := Nat.lt_succ_iff.mp idx₁.1.2
        have h2 : idx₂.1.1 ≤ min m n := Nat.lt_succ_iff.mp idx₂.1.2
        intro hM
        apply hk
        exact Fin.ext (by omega)
      have heig_ne :
          ((((m + n - 2 * idx₁.1.1 : ℕ) : ℂ) / 2) * (((m + n - 2 * idx₁.1.1 : ℕ) : ℂ) / 2 + 1)) ≠
          ((((m + n - 2 * idx₂.1.1 : ℕ) : ℂ) / 2) * (((m + n - 2 * idx₂.1.1 : ℕ) : ℂ) / 2 + 1)) :=
        fun heq => hM_ne (Su2Rep.casimir_eigval_inj heq)
      exact orthogonal_of_isSymmetric_eigenvectors (twoSpinCasimir_isSymmetric m n)
        (twoSpinCasimir_cgVec m n idx₁) (twoSpinCasimir_cgVec m n idx₂) heig_ne

lemma card_CGIdx (m n : ℕ) :
    Fintype.card (CGIdx m n) = Module.finrank ℂ (TwoSpinSpace m n) := by
  rw [Fintype.card_sigma, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => m + n - 2 * k + 1) (min m n + 1)]
  exact sum_sector_dims m n

/-- Complete Clebsch-Gordan `OrthonormalBasis` of `TwoSpinSpace m n`. -/
noncomputable def cgBasis (m n : ℕ) : OrthonormalBasis (CGIdx m n) ℂ (TwoSpinSpace m n) :=
  mkOrthonormalBasisOfCard (cgVec m n) (cgVec_orthonormal m n) (card_CGIdx m n)

@[simp]
lemma cgBasis_apply (m n : ℕ) (idx : CGIdx m n) : cgBasis m n idx = cgVec m n idx := by
  simp [cgBasis]

end AKLT
