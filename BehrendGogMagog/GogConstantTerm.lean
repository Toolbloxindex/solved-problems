module

public import BehrendGogMagog.WeightedAveraging
public import BehrendGogMagog.Theorem12

@[expose] public section

namespace BehrendGogMagog

open MvPolynomial

/-!
# Gog-Side Constant-Term Identity (Section 2.1 of `paper.tex`)

This module proves equation (2.4) of `paper.tex` from first principles:
1. Leading-zero stability of `polyHf`: `polyHf k (cutoffVec k l) = polyHf k (max (cutoffVec k l ·) 1)`.
2. Formal power series `gogSeries k m` and coefficient function `gogCoeff k m α` for `m : ℤ`.
3. Adjacent-pair antisymmetry (`gogCoeff_sum_adj`) and peeling recurrence (`gogCoeff_add_one_eq_sum`).
4. Staircase vanishing (`gogCoeff_eq_zero_of_lt_staircase`) and staircase evaluation (`gogCoeff_staircase_eq_one`).
5. Combinatorial recurrence bijections (`boundedGog_base_equiv`, `boundedGog_step_equiv`) and
   top-boundary equality (`gogCoeff_top_eq` via `gog_boundary_iterRes_zero`).
6. End-to-end Gog constant-term theorem (`gog_pentagon_eq_iterRes`): for every `(n, k, l)` in
   `WidthDomain n k l`, `(Fintype.card (GogPentagon n k (l + 1)) : ℚ)` equals
   `iterRes (toRat (∏ i, X i ^ cutoffVec k l i) * gogIntegrand0 n k)`.
-/

/-! ## Part 1: Leading-Zero Stability of `polyHf` -/

/-- General last-variable expansion of `((-1)^(k+1)) • polyHf (k + 1) f` for arbitrary `f`. -/
lemma polyHf_succ_expansion (k : ℕ) (f : Fin (k + 1) → ℕ) :
    ((-1 : ℤ) ^ (k + 1)) • polyHf (k + 1) f =
      ∑ j : Fin (k + 1),
        ((-1 : ℤ) ^ (k + j.val) : MvPolynomial (Fin (k + 1)) ℤ) *
        (MvPolynomial.rename j.succAbove (((-1 : ℤ) ^ k) • polyHf k (fun i => f i.castSucc))) *
        (∏ i : Fin k, zVar (j.succAbove i)) *
        ((1 - X j) ^ (k + 1 + f (Fin.last k)) *
            (∏ i : Fin k, (1 - X (j.succAbove i) * X j) * (1 - (1 - X (j.succAbove i)) * X j)) -
         X j ^ (k + 1 + f (Fin.last k)) *
            (∏ i : Fin k, (1 - X (j.succAbove i) * (1 - X j)) * (1 - (1 - X (j.succAbove i)) * (1 - X j)))) := by
  let f' : Fin k → ℕ := fun i => f i.castSucc
  let liftWB : (Fin (k + 1) × Bool) × WB k → WB (k + 1) :=
    fun ⟨⟨j, b⟩, h⟩ => (permLiftLast j h.1, Fin.snoc (α := fun _ => Bool) h.2 b)
  let eWB : (Fin (k + 1) × Bool) × WB k ≃ WB (k + 1) :=
    { toFun := liftWB
      invFun := fun g =>
        let j := g.1 (Fin.last k)
        let b := g.2 (Fin.last k)
        let π : Equiv.Perm (Fin k) :=
          { toFun := fun i => finRemove j (g.1 i.castSucc) (fun heq =>
              Fin.castSucc_ne_last i (g.1.injective heq))
            invFun := fun r => (g.1.symm (j.succAbove r)).castPred (by
              intro heq
              have h1 : g.1 (Fin.last k) = j.succAbove r := by rw [← heq, Equiv.apply_symm_apply]
              exact Fin.succAbove_ne j r h1.symm)
            left_inv := fun i => by
              have hne : g.1 i.castSucc ≠ j := fun heq =>
                Fin.castSucc_ne_last i (g.1.injective heq)
              have hs : j.succAbove (finRemove j (g.1 i.castSucc) hne) = g.1 i.castSucc :=
                succAbove_finRemove j (g.1 i.castSucc) hne
              apply Fin.castSucc_injective
              rw [Fin.castSucc_castPred, hs, Equiv.symm_apply_apply]
            right_inv := fun r => by
              simp only [Fin.castSucc_castPred, Equiv.apply_symm_apply, finRemove_succAbove] }
        ((j, b), (π, fun i => g.2 i.castSucc))
      left_inv := by
        rintro ⟨⟨j, b⟩, ⟨π, ε⟩⟩
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · simp [liftWB, permLiftLast]
        · simp [liftWB]
        · ext i; simp [liftWB, permLiftLast, finRemove_succAbove]
        · ext i; simp [liftWB]
      right_inv := by
        intro g
        refine Prod.ext ?_ ?_
        · ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [liftWB, permLiftLast]
          · simp only [liftWB, permLiftLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
            exact congrArg Fin.val (succAbove_finRemove (g.1 (Fin.last k)) (g.1 i.castSucc) _)
        · ext x
          refine Fin.lastCases ?_ (fun i => ?_) x <;> simp [liftWB] }
  have hsign : ∀ (j : Fin (k + 1)) (b : Bool) (h : WB k),
      ((-1 : ℤ) ^ (k + 1)) * wbSign (liftWB ((j, b), h)) =
        (-1 : ℤ) ^ (k + j.val) * (if b then 1 else -1) * (((-1 : ℤ) ^ k) * wbSign h) := by
    intro j b h
    unfold wbSign liftWB flipCount
    rw [sign_permLiftLast]
    have hcard : (Finset.univ.filter (fun i : Fin (k + 1) =>
        Fin.snoc (α := fun _ => Bool) h.2 b i = true)).card =
        (Finset.univ.filter (fun i : Fin k => h.2 i = true)).card + (if b then 1 else 0) := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        refine Finset.card_bij (fun i hi => i.castPred (by intro heq; subst heq; simp at hi)) ?_ ?_ ?_
        · intro i hi
          have hne : i ≠ Fin.last k := fun heq => by subst heq; simp at hi
          have htr := (Finset.mem_filter.mp hi).2
          have hi_eq : i = (i.castPred hne).castSucc := (Fin.castSucc_castPred i hne).symm
          rw [hi_eq, Fin.snoc_castSucc] at htr; simp [htr]
        · intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨r.castSucc, by simp [hr], by simp⟩
      · have hmem : Fin.last k ∈ Finset.univ.filter (fun i : Fin (k + 1) =>
            Fin.snoc (α := fun _ => Bool) h.2 true i = true) := by simp
        rw [← Finset.card_erase_add_one hmem]; simp only [↓reduceIte]; congr 1
        refine Finset.card_bij (fun i hi => i.castPred (Finset.mem_erase.mp hi).1) ?_ ?_ ?_
        · intro i hi
          have hne := (Finset.mem_erase.mp hi).1
          have htr := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          have hi_eq : i = (i.castPred hne).castSucc := (Fin.castSucc_castPred i hne).symm
          rw [hi_eq, Fin.snoc_castSucc] at htr; simp [htr]
        · intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨r.castSucc, by simp [Fin.castSucc_ne_last, hr], by simp⟩
    rw [hcard]
    cases b <;> simp [pow_succ] <;> ring
  have hterm : ∀ (j : Fin (k + 1)) (b : Bool) (h : WB k),
      wbAction (liftWB ((j, b), h)) (polyU (k + 1) * ∏ i : Fin (k + 1), X i ^ f i) =
        (MvPolynomial.rename j.succAbove (wbAction h (polyU k * ∏ i : Fin k, X i ^ f' i))) *
        (∏ i : Fin k, zVar (j.succAbove i)) *
        ((flipExpr b (X j)) ^ (k + 1 + f (Fin.last k)) *
          ∏ i : Fin k, (1 - X (j.succAbove i) * (1 - flipExpr b (X j))) *
            (1 - (1 - X (j.succAbove i)) * (1 - flipExpr b (X j)))) := by
    intro j b h
    have hX_cast : ∀ i : Fin k,
        wbAction (liftWB ((j, b), h)) (X i.castSucc : MvPolynomial (Fin (k + 1)) ℤ) =
          MvPolynomial.rename j.succAbove (wbAction h (X i)) := by
      intro i
      simp only [wbAction_X, liftWB, permLiftLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc,
        Fin.snoc_castSucc]
      cases h.2 i <;> simp [flipExpr]
    have hX_last :
        wbAction (liftWB ((j, b), h)) (X (Fin.last k) : MvPolynomial (Fin (k + 1)) ℤ) =
          flipExpr b (X j) := by
      simp [wbAction_X, liftWB, permLiftLast]
    unfold polyU
    simp only [map_mul, map_prod, Fin.prod_univ_castSucc]
    have hlast_single :
        wbAction (liftWB ((j, b), h)) (X (Fin.last k) ^ (k + 1) * (1 - X (Fin.last k)) ^ (k + 1 - 1 - (Fin.last k).val)) *
        wbAction (liftWB ((j, b), h)) (X (Fin.last k) ^ f (Fin.last k)) =
        (flipExpr b (X j : MvPolynomial (Fin (k + 1)) ℤ)) ^ (k + 1 + f (Fin.last k)) := by
      simp only [map_pow, hX_last, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        mul_one, ← pow_add]
    have hlast_pair :
        wbAction (liftWB ((j, b), h))
          (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => Fin.last k < r),
            (1 - (X (Fin.last k) : MvPolynomial (Fin (k + 1)) ℤ) * (1 - X r)) *
              (1 - (1 - X (Fin.last k)) * (1 - X r))) = 1 := by
      have hfilt : Finset.univ.filter (fun r : Fin (k + 1) => Fin.last k < r) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact not_lt.mpr (Fin.le_last r)
      rw [hfilt, Finset.prod_empty, map_one]
    have hpref_single :
        (∏ i : Fin k, wbAction (liftWB ((j, b), h))
          (X i.castSucc ^ (k + 1) * (1 - X i.castSucc) ^ (k + 1 - 1 - i.castSucc.val))) *
        (∏ i : Fin k, wbAction (liftWB ((j, b), h)) (X i.castSucc ^ f i.castSucc)) =
        (∏ i : Fin k, zVar (j.succAbove i)) *
        ((∏ i : Fin k, MvPolynomial.rename j.succAbove
            (wbAction h ((X i : MvPolynomial (Fin k) ℤ) ^ k * (1 - X i) ^ (k - 1 - i.val)))) *
         (∏ i : Fin k, MvPolynomial.rename j.succAbove
            (wbAction h ((X i : MvPolynomial (Fin k) ℤ) ^ f' i)))) := by
      have hz_perm : (∏ i : Fin k, (zVar (j.succAbove i) : MvPolynomial (Fin (k + 1)) ℤ)) =
          ∏ i : Fin k, MvPolynomial.rename j.succAbove (wbAction h (zVar i : MvPolynomial (Fin k) ℤ)) := by
        have h1 : ∀ i : Fin k,
            MvPolynomial.rename j.succAbove (wbAction h (zVar i : MvPolynomial (Fin k) ℤ)) =
              zVar (j.succAbove (h.1 i)) := fun i => by rw [wbAction_zVar]; simp [zVar]
        simp_rw [h1]
        exact (Fintype.prod_equiv h.1 _ _ fun _ => rfl).symm
      rw [hz_perm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [map_mul, map_pow, map_sub, map_one, hX_cast i, f', zVar, Fin.val_castSucc]
      have hexp : k + 1 - 1 - i.val = (k - 1 - i.val) + 1 := by have := i.isLt; omega
      rw [hexp, pow_succ, pow_succ]; ring
    have hpref_pair :
        (∏ i : Fin k, wbAction (liftWB ((j, b), h))
          (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => i.castSucc < r),
            (1 - (X i.castSucc : MvPolynomial (Fin (k + 1)) ℤ) * (1 - X r)) *
              (1 - (1 - X i.castSucc) * (1 - X r)))) =
        (∏ i : Fin k, (1 - (X (j.succAbove i) : MvPolynomial (Fin (k + 1)) ℤ) * (1 - flipExpr b (X j))) *
          (1 - (1 - X (j.succAbove i)) * (1 - flipExpr b (X j)))) *
        (∏ i : Fin k, MvPolynomial.rename j.succAbove (wbAction h
          (∏ s ∈ Finset.univ.filter (fun s : Fin k => i < s),
            (1 - (X i : MvPolynomial (Fin k) ℤ) * (1 - X s)) *
              (1 - (1 - X i) * (1 - X s))))) := by
      have hsplit : ∀ i : Fin k,
          wbAction (liftWB ((j, b), h))
            (∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) => i.castSucc < r),
              (1 - (X i.castSucc : MvPolynomial (Fin (k + 1)) ℤ) * (1 - X r)) *
                (1 - (1 - X i.castSucc) * (1 - X r))) =
          ((1 - (X (j.succAbove (h.1 i)) : MvPolynomial (Fin (k + 1)) ℤ) * (1 - flipExpr b (X j))) *
            (1 - (1 - X (j.succAbove (h.1 i))) * (1 - flipExpr b (X j)))) *
          MvPolynomial.rename j.succAbove (wbAction h
            (∏ s ∈ Finset.univ.filter (fun s : Fin k => i < s),
              (1 - (X i : MvPolynomial (Fin k) ℤ) * (1 - X s)) *
                (1 - (1 - X i) * (1 - X s)))) := by
        intro i
        have hmem : Fin.last k ∈ Finset.univ.filter (fun r : Fin (k + 1) => i.castSucc < r) := by
          simp [Fin.castSucc_lt_last]
        rw [← Finset.mul_prod_erase _ _ hmem, map_mul]
        refine congrArg₂ (· * ·) ?_ ?_
        · simp only [map_mul, map_sub, map_one, hX_cast i, hX_last, wbAction_X]
          cases h.2 i
          · simp [flipExpr]
          · simp [flipExpr]; ring
        · rw [map_prod, map_prod, map_prod]
          refine Finset.prod_bij (fun r hr => r.castPred (Finset.mem_erase.mp hr).1) ?_ ?_ ?_ ?_
          · intro r hr
            have hlt : i.castSucc < r := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact hlt
          · intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            exact ⟨s.castSucc, by simp [Fin.castSucc_ne_last, hs], by simp⟩
          · intro r hr
            have hne := (Finset.mem_erase.mp hr).1
            have hr_eq : r = (r.castPred hne).castSucc := (Fin.castSucc_castPred r hne).symm
            conv_lhs => rw [hr_eq]
            simp only [map_mul, map_sub, map_one, hX_cast]
      rw [Finset.prod_congr rfl fun i _ => hsplit i, Finset.prod_mul_distrib]
      exact congrArg₂ (· * ·) (Fintype.prod_equiv h.1 _ _ fun _ => rfl) rfl
    simp only [map_mul, map_prod] at hlast_single hlast_pair hpref_single hpref_pair
    rw [hlast_pair, mul_one]
    have hmul_rearr : ∀ a b c d e : MvPolynomial (Fin (k + 1)) ℤ,
        (a * b) * c * (d * e) = (a * d) * (b * e) * c := fun _ _ _ _ _ => by ring
    rw [hmul_rearr, hpref_single, hlast_single, hpref_pair]; ring
  unfold polyHf antisym
  rw [Finset.smul_sum]
  simp only [Int.cast_id]
  rw [← Fintype.sum_equiv eWB
      (fun p => ((-1 : ℤ) ^ (k + 1)) • (wbSign (eWB p) •
        wbAction (eWB p) (polyU (k + 1) * ∏ i : Fin (k + 1), X i ^ f i)))
      (fun g => ((-1 : ℤ) ^ (k + 1)) • (wbSign g •
        wbAction g (polyU (k + 1) * ∏ i : Fin (k + 1), X i ^ f i)))
      (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  have hpart : ∀ b : Bool,
      (∑ h : WB k, ((-1 : ℤ) ^ (k + 1)) • (wbSign (eWB ((j, b), h)) •
        wbAction (eWB ((j, b), h)) (polyU (k + 1) * ∏ i : Fin (k + 1), X i ^ f i))) =
      ((-1 : ℤ) ^ (k + j.val) : MvPolynomial (Fin (k + 1)) ℤ) *
      (if b then (1 : MvPolynomial (Fin (k + 1)) ℤ) else -1) *
      (MvPolynomial.rename j.succAbove (((-1 : ℤ) ^ k) •
        ∑ h : WB k, wbSign h • wbAction h (polyU k * ∏ i : Fin k, X i ^ f' i))) *
      (∏ i : Fin k, zVar (j.succAbove i)) *
      ((flipExpr b (X j)) ^ (k + 1 + f (Fin.last k)) *
        ∏ i : Fin k, (1 - X (j.succAbove i) * (1 - flipExpr b (X j))) *
          (1 - (1 - X (j.succAbove i)) * (1 - flipExpr b (X j)))) := by
    intro b
    simp only [eWB, Equiv.coe_fn_mk, smul_smul, hsign j b, hterm j b]
    rw [map_smul, map_sum, Finset.smul_sum]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Finset.mul_sum, Finset.sum_mul, map_mul, map_intCast]
    refine Finset.sum_congr rfl fun h _ => ?_
    cases b <;> simp <;> ring
  rw [hpart true, hpart false]
  simp only [↓reduceIte, Bool.false_eq_true, flipExpr, sub_sub_cancel]
  ring

/-- Submatrix cofactor identity for the zero-cutoff matrix `matrixDf (k + 1) 0`. -/
lemma matrixDf_zero_submatrix_last_det (k : ℕ) (j : Fin (k + 1)) :
    ((matrixDf (k + 1) (fun _ => 0)).submatrix
        (Fin.last k).succAbove j.succAbove).det =
      (∏ i : Fin k, zVar (j.succAbove i)) *
        MvPolynomial.rename j.succAbove (polyDf k (fun _ => 0)) := by
  have hmat :
      (matrixDf (k + 1) (fun _ => 0)).submatrix (Fin.last k).succAbove j.succAbove =
      ((MvPolynomial.rename j.succAbove).mapMatrix (matrixDf k (fun _ => 0))) *
        Matrix.diagonal (fun r : Fin k => (zVar (j.succAbove r) : MvPolynomial (Fin (k + 1)) ℤ)) := by
    ext i r
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.mul_diagonal,
      AlgHom.mapMatrix_apply, Matrix.map_apply, matrixDf, Matrix.of_apply,
      map_sub, map_mul, map_pow, map_one, rename_X, zVar, Fin.val_castSucc, add_zero]
    have h1 : k + 1 - 1 - i.val = (k - 1 - i.val) + 1 := by have := i.isLt; omega
    have h2 : k + 1 + i.val = (k + i.val) + 1 := by omega
    rw [h1, h2]; ring_nf
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  congr 1
  exact (RingHom.map_det (MvPolynomial.rename j.succAbove).toRingHom (matrixDf k (fun _ => 0))).symm

/-- Key vanishing step: setting the last cutoff entry from `0` to `1` leaves `polyHf (k + 1) 0` unchanged. -/
lemma polyHf_last_one_eq_zero (k : ℕ) :
    polyHf (k + 1) (fun i => if i = Fin.last k then 1 else 0) = polyHf (k + 1) (fun _ => 0) := by
  suffices hdiff : ((-1 : ℤ) ^ (k + 1)) • polyHf (k + 1) (fun _ => 0) -
      ((-1 : ℤ) ^ (k + 1)) • polyHf (k + 1) (fun i => if i = Fin.last k then 1 else 0) = 0 by
    have heq := sub_eq_zero.mp hdiff
    have hmul := congrArg (fun p => ((-1 : ℤ) ^ (k + 1)) • p) heq
    have hsign : ((-1 : ℤ) ^ (k + 1)) * ((-1 : ℤ) ^ (k + 1)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    simp only [smul_smul, hsign, one_smul] at hmul
    exact hmul.symm
  let f0 : Fin (k + 1) → ℕ := fun _ => 0
  let f1 : Fin (k + 1) → ℕ := fun i => if i = Fin.last k then 1 else 0
  have hf1_cast : (fun i : Fin k => f1 i.castSucc) = fun _ => 0 := by
    ext i; simp [f1, Fin.castSucc_ne_last]
  have hf1_last : f1 (Fin.last k) = 1 := by simp [f1]
  -- Expand the difference using `polyHf_succ_expansion`!
  have hexp_diff :
      ((-1 : ℤ) ^ (k + 1)) • polyHf (k + 1) f0 - ((-1 : ℤ) ^ (k + 1)) • polyHf (k + 1) f1 =
      ∑ j : Fin (k + 1),
        ((-1 : ℤ) ^ (k + j.val) : MvPolynomial (Fin (k + 1)) ℤ) *
        (MvPolynomial.rename j.succAbove (polyPhi k)) *
        (∏ i : Fin k, zVar (j.succAbove i)) *
        (zVar j *
          ((1 - X j) ^ k *
              (∏ i : Fin k, (1 - X (j.succAbove i) * X j) * (1 - (1 - X (j.succAbove i)) * X j)) -
           X j ^ k *
              (∏ i : Fin k, (1 - X (j.succAbove i) * (1 - X j)) * (1 - (1 - X (j.succAbove i)) * (1 - X j))))) := by
    rw [polyHf_succ_expansion k f0, polyHf_succ_expansion k f1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hphi : ((-1 : ℤ) ^ k) • polyHf k (fun _ : Fin k => 0) = polyPhi k := rfl
    simp only [hf1_cast, hf1_last, f0, add_zero, hphi, zVar]
    rw [pow_succ (1 - X j) (k + 1), pow_succ (X j) (k + 1), pow_succ (1 - X j) k, pow_succ (X j) k]
    ring
  rw [hexp_diff]
  -- Move to `K = FractionRing (MvPolynomial (Fin (k + 1)) ℤ)` and apply Subsublemma 1.5.2 + `polyQ_basis_span`!
  let K := FractionRing (MvPolynomial (Fin (k + 1)) ℤ)
  let x : Fin (k + 1) → K := fun i => algebraMap (MvPolynomial (Fin (k + 1)) ℤ) K (X i)
  let alg := algebraMap (MvPolynomial (Fin (k + 1)) ℤ) K
  have hinj : Function.Injective alg := IsFractionRing.injective _ _
  have hmv_nz : ∀ p : MvPolynomial (Fin (k + 1)) ℤ, p ≠ 0 → alg p ≠ 0 :=
    fun p hp h0 => hp (hinj (by rw [h0, map_zero]))
  have hx_nz : ∀ j : Fin (k + 1), x j ≠ 0 := fun j =>
    hmv_nz (X j) (fun h => by have := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) h; simp at this)
  have hx_bar_nz : ∀ j : Fin (k + 1), 1 - x j ≠ 0 := fun j => by
    have h1 : alg (1 - X j) = 1 - x j := by simp [alg, x]
    rw [← h1]
    exact hmv_nz (1 - X j) (fun h => by have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h; simp at this)
  have halg_eq_eval : ∀ p : MvPolynomial (Fin (k + 1)) ℤ,
      alg p = MvPolynomial.eval₂ (Int.castRingHom K) x p := by
    intro p
    have h : alg = MvPolynomial.eval₂Hom (Int.castRingHom K) x := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [alg]
      · intro i; simp [alg, x]
    exact RingHom.congr_fun h p
  let Ωpoly : Polynomial (MvPolynomial (Fin (k + 1)) ℤ) :=
    MvPolynomial.finSuccEquiv ℤ (k + 1) (polyOmega (k + 2))
  have hΩ_deg : Ωpoly.natDegree ≤ (k + 1) / 2 := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact lemma_4_1_omega_deg (k + 1) 0
  let cd : ℕ → K := fun d => evalZAt x (Ωpoly.coeff d)
  have hΩ_expand : ∀ t : K,
      evalZAt (Fin.cons t x) (polyOmega (k + 2)) =
        ∑ d ∈ Finset.range ((k + 1) / 2 + 1), cd d * (t * (1 - t)) ^ d := by
    intro t
    have h1 : evalZAt (Fin.cons t x) (polyOmega (k + 2)) =
        (Ωpoly.map (MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => x i * (1 - x i)))).eval
          (t * (1 - t)) := by
      have hcomp :
          (Polynomial.evalRingHom (t * (1 - t))).comp
            ((Polynomial.mapRingHom
              (MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => x i * (1 - x i)))).comp
              (MvPolynomial.finSuccEquiv ℤ (k + 1)).toRingHom) =
          MvPolynomial.eval₂Hom (Int.castRingHom K)
            (fun i : Fin (k + 2) => Fin.cons (α := fun _ => K) t x i * (1 - Fin.cons (α := fun _ => K) t x i)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i
          refine Fin.cases ?_ (fun r => ?_) i
          · simp [MvPolynomial.finSuccEquiv_X_zero]
          · simp [MvPolynomial.finSuccEquiv_X_succ]
      exact (RingHom.congr_fun hcomp (polyOmega (k + 2))).symm
    rw [h1, Polynomial.eval_eq_sum_range' (n := (k + 1) / 2 + 1) (by
      have := Polynomial.natDegree_map_le (p := Ωpoly)
        (f := MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => x i * (1 - x i)))
      omega)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.coeff_map]; rfl
  have hΩ_perm_j : ∀ (j : Fin (k + 1)) (t : K),
      evalZAt (Fin.cons t (Fin.cons (x j) (x ∘ j.succAbove))) (polyOmega (k + 2)) =
        evalZAt (Fin.cons t x) (polyOmega (k + 2)) := by
    intro j t
    let σ0 : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.cases j (fun i => j.succAbove i)
        invFun := fun r => if h : r = j then 0 else (finRemove j r h).succ
        left_inv := fun r => Fin.cases (by simp) (fun i => by simp [Fin.succAbove_ne, finRemove_succAbove]) r
        right_inv := fun r => by
          by_cases h : r = j
          · subst h; simp
          · simp [h, succAbove_finRemove] }
    let σ : Equiv.Perm (Fin (k + 2)) :=
      { toFun := Fin.cases 0 (fun r => (σ0 r).succ)
        invFun := Fin.cases 0 (fun r => (σ0.symm r).succ)
        left_inv := fun r => Fin.cases (by simp) (fun i => by simp) r
        right_inv := fun r => Fin.cases (by simp) (fun i => by simp) r }
    have hvec : Fin.cons t (Fin.cons (x j) (x ∘ j.succAbove)) = (Fin.cons t x) ∘ σ := by
      ext r
      refine Fin.cases (by simp [σ]) (fun i => Fin.cases ?_ (fun u => by simp [σ, σ0]) i) r
      simp only [Function.comp_apply, Fin.cons_succ, Fin.cons_zero, σ, σ0, Equiv.coe_fn_mk,
        Fin.cases_succ, Fin.cases_zero]
    rw [hvec, evalZAt_perm _ σ (polyOmega_isSymmetric (k + 2))]
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
    alg.mapMatrix (matrixDf (k + 1) (fun _ => 0))
  let Cj : Fin (k + 1) → K := fun j =>
    (-1 : K) ^ (k + j.val) * (A.submatrix (Fin.last k).succAbove j.succAbove).det
  apply hinj
  rw [map_zero, map_sum]
  have hj_eq : ∀ j : Fin (k + 1),
      alg (((-1 : ℤ) ^ (k + j.val) : MvPolynomial (Fin (k + 1)) ℤ) *
        (MvPolynomial.rename j.succAbove (polyPhi k)) *
        (∏ i : Fin k, zVar (j.succAbove i)) *
        (zVar j *
          ((1 - X j) ^ k *
              (∏ i : Fin k, (1 - X (j.succAbove i) * X j) * (1 - (1 - X (j.succAbove i)) * X j)) -
           X j ^ k *
              (∏ i : Fin k, (1 - X (j.succAbove i) * (1 - X j)) * (1 - (1 - X (j.succAbove i)) * (1 - X j)))))) =
      ∑ d ∈ Finset.range ((k + 1) / 2 + 1),
        cd d * (-1 : K) ^ d *
        (Cj j * (x j ^ (d + 1) * (1 - x j) ^ (2 * k + 1 - 2 * d) -
                 (1 - x j) ^ (d + 1) * x j ^ (2 * k + 1 - 2 * d))) := by
    intro j
    have hphi_fac : polyPhi k = evalZ (polyOmega k) * polyDf k (fun _ => 0) := by
      rw [polyPhi_eq_delta_mul_omega k, polyDf_zero_eq_delta k, mul_comm]
    rw [hphi_fac, map_mul]
    have hCj_eq : Cj j =
        (-1 : K) ^ (k + j.val) * (∏ i : Fin k, x (j.succAbove i) * (1 - x (j.succAbove i))) *
          alg (MvPolynomial.rename j.succAbove (polyDf k (fun _ => 0))) := by
      have hdet := congrArg alg (matrixDf_zero_submatrix_last_det k j)
      rw [RingHom.map_det] at hdet
      have hsub : alg.mapMatrix ((matrixDf (k + 1) (fun _ => 0)).submatrix
          (Fin.last k).succAbove j.succAbove) =
          A.submatrix (Fin.last k).succAbove j.succAbove := by ext r c; rfl
      rw [hsub] at hdet
      simp only [Cj, hdet, map_mul, map_prod, zVar, map_sub, map_one, alg, x]; ring
    have hOmk_eq : alg (MvPolynomial.rename j.succAbove (evalZ (polyOmega k))) =
        evalZAt (x ∘ j.succAbove) (polyOmega k) := by
      rw [halg_eq_eval, eval₂_rename]
      have hcomp :
          (MvPolynomial.eval₂Hom (Int.castRingHom K) (x ∘ j.succAbove)).comp
            (evalZ (R := ℤ) (k := k)).toRingHom =
          MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => (x ∘ j.succAbove) i * (1 - (x ∘ j.succAbove) i)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [evalZ]
        · intro i; simp [evalZ, zVar]
      exact RingHom.congr_fun hcomp (polyOmega k)
    have hspec_bar := polyOmega_eval_bar_inv_pair_universal (x ∘ j.succAbove) (hx_bar_nz j)
    have hspec_pos := polyOmega_eval_inv_pair_universal (x ∘ j.succAbove) (hx_nz j)
    rw [hΩ_perm_j j (1 - x j)⁻¹, hΩ_expand] at hspec_bar
    rw [hΩ_perm_j j (x j)⁻¹, hΩ_expand] at hspec_pos
    have hstep1 :
        evalZAt (x ∘ j.succAbove) (polyOmega k) *
          (x j * (1 - x j) *
            ((1 - x j) ^ k *
                (∏ i : Fin k, (1 - x j * (x ∘ j.succAbove) i) * (1 - x j * (1 - (x ∘ j.succAbove) i))) -
             x j ^ k *
                (∏ i : Fin k, (1 - (1 - x j) * (x ∘ j.succAbove) i) * (1 - (1 - x j) * (1 - (x ∘ j.succAbove) i))))) =
        ∑ d ∈ Finset.range ((k + 1) / 2 + 1),
          cd d * (-1 : K) ^ d *
          (x j ^ (d + 1) * (1 - x j) ^ (2 * k + 1 - 2 * d) -
           (1 - x j) ^ (d + 1) * x j ^ (2 * k + 1 - 2 * d)) := by
      calc evalZAt (x ∘ j.succAbove) (polyOmega k) * _
          = x j * (1 - x j) * (1 - x j) ^ k *
              (evalZAt (x ∘ j.succAbove) (polyOmega k) *
                ∏ i : Fin k, (1 - x j * (x ∘ j.succAbove) i) * (1 - x j * (1 - (x ∘ j.succAbove) i))) -
            x j * (1 - x j) * x j ^ k *
              (evalZAt (x ∘ j.succAbove) (polyOmega k) *
                ∏ i : Fin k, (1 - (1 - x j) * (x ∘ j.succAbove) i) * (1 - (1 - x j) * (1 - (x ∘ j.succAbove) i))) := by ring
        _ = x j * (1 - x j) * (1 - x j) ^ k * ((1 - x j) ^ k *
              ∑ d ∈ Finset.range ((k + 1) / 2 + 1), cd d * ((1 - x j)⁻¹ * (1 - (1 - x j)⁻¹)) ^ d) -
            x j * (1 - x j) * x j ^ k * (x j ^ k *
              ∑ d ∈ Finset.range ((k + 1) / 2 + 1), cd d * ((x j)⁻¹ * (1 - (x j)⁻¹)) ^ d) := by
            rw [← hspec_bar, ← hspec_pos]
        _ = ∑ d ∈ Finset.range ((k + 1) / 2 + 1),
              cd d * (x j * ((1 - x j) ^ (2 * k + 1) * ((1 - x j)⁻¹ * (1 - (1 - x j)⁻¹)) ^ d) -
                      (1 - x j) * (x j ^ (2 * k + 1) * ((x j)⁻¹ * (1 - (x j)⁻¹)) ^ d)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun d _ => ?_
            have h2k : 2 * k + 1 = k + k + 1 := by omega
            rw [h2k, pow_succ, pow_add]; ring
        _ = _ := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_le : d ≤ (k + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            have h2d_le : 2 * d ≤ 2 * k + 1 := by omega
            have hz1 : (1 - x j) ^ (2 * k + 1) * ((1 - x j)⁻¹ * (1 - (1 - x j)⁻¹)) ^ d =
                (-1 : K) ^ d * x j ^ d * (1 - x j) ^ (2 * k + 1 - 2 * d) := by
              have hsplit : 2 * k + 1 = (2 * k + 1 - 2 * d) + 2 * d := by omega
              have hbase : (1 - x j) ^ 2 * ((1 - x j)⁻¹ * (1 - (1 - x j)⁻¹)) = -(x j) := by
                have hinv := mul_inv_cancel₀ (hx_bar_nz j)
                calc (1 - x j) ^ 2 * ((1 - x j)⁻¹ * (1 - (1 - x j)⁻¹))
                    = ((1 - x j) * (1 - x j)⁻¹) * (1 - x j) -
                      ((1 - x j) * (1 - x j)⁻¹) * ((1 - x j) * (1 - x j)⁻¹) := by ring
                  _ = -(x j) := by rw [hinv]; ring
              conv_lhs => rw [hsplit]
              rw [pow_add, mul_assoc, pow_mul, ← mul_pow, hbase, neg_eq_neg_one_mul, mul_pow]; ring
            have hz2 : x j ^ (2 * k + 1) * ((x j)⁻¹ * (1 - (x j)⁻¹)) ^ d =
                (-1 : K) ^ d * (1 - x j) ^ d * x j ^ (2 * k + 1 - 2 * d) := by
              have hsplit : 2 * k + 1 = (2 * k + 1 - 2 * d) + 2 * d := by omega
              have hbase : x j ^ 2 * ((x j)⁻¹ * (1 - (x j)⁻¹)) = -(1 - x j) := by
                have hinv := mul_inv_cancel₀ (hx_nz j)
                calc x j ^ 2 * ((x j)⁻¹ * (1 - (x j)⁻¹))
                    = (x j * (x j)⁻¹) * x j - (x j * (x j)⁻¹) * (x j * (x j)⁻¹) := by ring
                  _ = -(1 - x j) := by rw [hinv]; ring
              conv_lhs => rw [hsplit]
              rw [pow_add, mul_assoc, pow_mul, ← mul_pow, hbase, neg_eq_neg_one_mul, mul_pow]; ring
            rw [hz1, hz2, pow_succ (x j) d, pow_succ (1 - x j) d]; ring
    simp only [map_mul, map_pow, map_one, map_intCast, map_prod, zVar, map_sub]
    rw [hOmk_eq]
    let brack : K :=
      x j * (1 - x j) *
        ((1 - x j) ^ k *
            (∏ i : Fin k, (1 - x j * (x ∘ j.succAbove) i) * (1 - x j * (1 - (x ∘ j.succAbove) i))) -
         x j ^ k *
            (∏ i : Fin k, (1 - (1 - x j) * (x ∘ j.succAbove) i) * (1 - (1 - x j) * (1 - (x ∘ j.succAbove) i))))
    have halg_brack :
        alg (X j) * (1 - alg (X j)) *
          ((1 - alg (X j)) ^ k *
              ∏ i : Fin k, (1 - alg (X (j.succAbove i)) * alg (X j)) *
                (1 - (1 - alg (X (j.succAbove i))) * alg (X j)) -
           alg (X j) ^ k *
              ∏ i : Fin k, (1 - alg (X (j.succAbove i)) * (1 - alg (X j))) *
                (1 - (1 - alg (X (j.succAbove i))) * (1 - alg (X j)))) = brack := by
      dsimp only [brack]
      simp only [alg, x, Function.comp_apply]
      congr 1; congr 1 <;> (congr 1; refine Finset.prod_congr rfl fun i _ => by ring)
    rw [halg_brack]
    simp only [Int.cast_neg, Int.cast_one]
    calc ((-1 : K) ^ (k + j.val) *
            (evalZAt (x ∘ j.succAbove) (polyOmega k) * alg (MvPolynomial.rename j.succAbove (polyDf k (fun _ => 0)))) *
            ∏ i : Fin k, alg (X (j.succAbove i)) * (1 - alg (X (j.succAbove i)))) * brack
        = Cj j * (evalZAt (x ∘ j.succAbove) (polyOmega k) * brack) := by
            rw [hCj_eq]; simp only [alg, x]; ring
      _ = Cj j * ∑ d ∈ Finset.range ((k + 1) / 2 + 1),
            cd d * (-1 : K) ^ d *
            (x j ^ (d + 1) * (1 - x j) ^ (2 * k + 1 - 2 * d) -
             (1 - x j) ^ (d + 1) * x j ^ (2 * k + 1 - 2 * d)) := by rw [hstep1]
      _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hj_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd_le : d ≤ (k + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  let vD : Fin (k + 1) → K := fun j =>
    x j ^ (d + 1) * (1 - x j) ^ (2 * k + 1 - 2 * d) -
    (1 - x j) ^ (d + 1) * x j ^ (2 * k + 1 - 2 * d)
  have hfactor : (∑ j : Fin (k + 1), cd d * (-1 : K) ^ d * (Cj j * vD j)) =
      cd d * (-1 : K) ^ d * (A.updateRow (Fin.last k) vD).det := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Matrix.det_succ_row (A.updateRow (Fin.last k) vD) (Fin.last k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (A.updateRow (Fin.last k) vD).submatrix (Fin.last k).succAbove j.succAbove =
        A.submatrix (Fin.last k).succAbove j.succAbove := by
      ext r c
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      exact congrFun (Matrix.updateRow_ne (Fin.castSucc_ne_last r)) (j.succAbove c)
    rw [hsub, Matrix.updateRow_self]; simp only [Cj, Fin.val_last]; ring
  change (∑ j : Fin (k + 1), cd d * (-1 : K) ^ d * (Cj j * vD j)) = 0
  rw [hfactor]
  suffices hdet0 : (A.updateRow (Fin.last k) vD).det = 0 by rw [hdet0, mul_zero]
  -- Helper: any vector `s * (x_j (1-x_j))^a * ((1-x_j)^r - x_j^r)` with `1 <= a`, `1 <= r`, `a + (r-1)/2 <= k`
  -- lies in the span of rows `0, ..., k - 1` of `A`!
  have hspan_zero : ∀ (s : K) (a r : ℕ), 1 ≤ a → 1 ≤ r → a + (r - 1) / 2 ≤ k →
      (∀ j : Fin (k + 1), vD j = s * ((x j * (1 - x j)) ^ a * ((1 - x j) ^ r - x j ^ r))) →
      (A.updateRow (Fin.last k) vD).det = 0 := by
    intro s a r ha hr hdeg hvD
    let qD : Polynomial ℤ := Polynomial.X ^ a * polyQ r
    have hqD_deg : qD.natDegree ≤ k := by
      have hqd := polyQ_natDegree_le r hr
      calc qD.natDegree
          ≤ (Polynomial.X ^ a : Polynomial ℤ).natDegree + (polyQ r).natDegree := Polynomial.natDegree_mul_le
        _ ≤ a + (r - 1) / 2 := by rw [Polynomial.natDegree_X_pow]; exact Nat.add_le_add_left hqd _
        _ ≤ k := hdeg
    have hqD_low : ∀ t : ℕ, t < 0 + 1 → qD.coeff t = 0 := by
      intro t ht; simp only [qD, Polynomial.coeff_X_pow_mul']; simp [show ¬ a ≤ t by omega]
    rcases polyQ_basis_span (Nat.zero_le k) qD hqD_deg hqD_low with ⟨c, hc⟩
    refine det_updateRow_last_eq_zero_of_row_span (s := k - 0) (by omega) A (fun i => s * (c i : K)) vD ?_
    intro j
    have hev := congrArg (fun p : Polynomial ℤ => (1 - 2 * x j) * Polynomial.aeval (x j * (1 - x j)) p) hc
    have hpolyQ_K : ∀ m : ℕ,
        (1 - 2 * x j) * Polynomial.aeval (x j * (1 - x j)) (polyQ m) = (1 - x j) ^ m - x j ^ m := fun m => by
      have hq := polyQ_eval_z m (x j)
      simp only [Polynomial.aeval_def] at hq ⊢
      have halg : (@algebraMap ℤ K _ _ OreLocalization.instAlgebra) =
          (@algebraMap ℤ K _ _ (Ring.toIntAlgebra K)) := RingHom.ext_int _ _
      rw [halg]; exact hq
    have hLHS_ev : (1 - 2 * x j) * Polynomial.aeval (x j * (1 - x j)) qD =
        (x j * (1 - x j)) ^ a * ((1 - x j) ^ r - x j ^ r) := by
      simp only [qD, map_mul, map_pow, Polynomial.aeval_X]; rw [mul_left_comm, hpolyQ_K]
    have hRHS_ev :
        (1 - 2 * x j) * Polynomial.aeval (x j * (1 - x j))
          (∑ i : Fin (k - 0), Polynomial.C (c i) * (Polynomial.X ^ (k - i.val) * polyQ (2 * i.val + 1))) =
        ∑ i : Fin (k - 0), (c i : K) * A ⟨i.val, by omega⟩ j := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, map_pow, Polynomial.aeval_X]
      have hA_i : A ⟨i.val, by omega⟩ j =
          (x j * (1 - x j)) ^ (k - i.val) * ((1 - x j) ^ (2 * i.val + 1) - x j ^ (2 * i.val + 1)) := by
        simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, matrixDf, Matrix.of_apply,
          map_sub, map_mul, map_pow, map_one, alg, x, add_zero]
        have he1 : k + 1 - 1 - i.val = k - i.val := by omega
        have he2 : k + 1 + i.val = (k - i.val) + (2 * i.val + 1) := by have := i.isLt; omega
        rw [he1, he2, pow_add, pow_add, mul_pow]; ring
      rw [hA_i, ← hpolyQ_K (2 * i.val + 1)]
      have hC_int : Polynomial.aeval (x j * (1 - x j)) (Polynomial.C (c i)) = (c i : K) := by simp
      rw [hC_int]; ring
    rw [hLHS_ev, hRHS_ev] at hev
    rw [hvD j, hev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rcases lt_trichotomy (3 * d) (2 * k) with hlt | heq | hgt
  · refine hspan_zero 1 (d + 1) (2 * k - 3 * d) (by omega) (by omega) (by omega) fun j => ?_
    have he : 2 * k + 1 - 2 * d = (d + 1) + (2 * k - 3 * d) := by omega
    simp only [vD, he, pow_add, mul_pow]; ring
  · have hv0 : vD = 0 := by
      ext j
      have he : 2 * k + 1 - 2 * d = d + 1 := by omega
      simp only [vD, he, Pi.zero_apply]; ring
    rw [hv0]
    exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last k) (fun j => by simp)
  · refine hspan_zero (-1) (2 * k + 1 - 2 * d) (3 * d - 2 * k) (by omega) (by omega) (by omega) fun j => ?_
    have he : d + 1 = (2 * k + 1 - 2 * d) + (3 * d - 2 * k) := by omega
    simp only [vD, he, pow_add, mul_pow]; ring

/-- All-ones cutoff equals zero cutoff: `polyHf k (fun _ => 1) = polyHf k (fun _ => 0)`. -/
lemma polyHf_ones_eq_zeros : ∀ k : ℕ, polyHf k (fun _ => 1) = polyHf k (fun _ => 0)
  | 0 => by
    congr 1; ext i; exact Fin.elim0 i
  | k + 1 => by
    have hsign_cancel : ∀ p q : MvPolynomial (Fin (k + 1)) ℤ,
        ((-1 : ℤ) ^ (k + 1)) • p = ((-1 : ℤ) ^ (k + 1)) • q → p = q := fun p q h => by
      have h1 := congrArg (fun r => ((-1 : ℤ) ^ (k + 1)) • r) h
      have hs : ((-1 : ℤ) ^ (k + 1)) * ((-1 : ℤ) ^ (k + 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      simpa only [smul_smul, hs, one_smul] using h1
    apply hsign_cancel
    rw [polyHf_succ_expansion k (fun _ => 1)]
    have hih := polyHf_ones_eq_zeros k
    have hstep :
        (∑ j : Fin (k + 1),
          ((-1 : ℤ) ^ (k + j.val) : MvPolynomial (Fin (k + 1)) ℤ) *
          (MvPolynomial.rename j.succAbove (((-1 : ℤ) ^ k) • polyHf k (fun _ => 1))) *
          (∏ i : Fin k, zVar (j.succAbove i)) *
          ((1 - X j) ^ (k + 1 + 1) *
              (∏ i : Fin k, (1 - X (j.succAbove i) * X j) * (1 - (1 - X (j.succAbove i)) * X j)) -
           X j ^ (k + 1 + 1) *
              (∏ i : Fin k, (1 - X (j.succAbove i) * (1 - X j)) * (1 - (1 - X (j.succAbove i)) * (1 - X j))))) =
        ((-1 : ℤ) ^ (k + 1)) • polyHf (k + 1) (fun i => if i = Fin.last k then 1 else 0) := by
      rw [hih, polyHf_succ_expansion k (fun i => if i = Fin.last k then 1 else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.castSucc_ne_last]
    rw [hstep, polyHf_last_one_eq_zero k]

/-- Leading-zero stability of `polyHf`: replacing leading `0`s of `cutoffVec k l` by `1`s
leaves `polyHf` completely unchanged. -/
theorem polyHf_leading_zeros_eq_ones :
    ∀ {l k : ℕ}, l ≤ k →
      polyHf k (cutoffVec k l) = polyHf k (fun i => max (cutoffVec k l i) 1)
  | 0, k, _ => by
    have h0 : cutoffVec k 0 = fun _ => 0 := funext (cutoffVec_zero k)
    rw [h0]
    exact (polyHf_ones_eq_zeros k).symm
  | l + 1, 0, hlk => absurd hlk (by omega)
  | l + 1, k + 1, hlk => by
    have hlk' : l ≤ k := by omega
    have hsign_cancel : ∀ p q : MvPolynomial (Fin (k + 1)) ℤ,
        ((-1 : ℤ) ^ (k + 1)) • p = ((-1 : ℤ) ^ (k + 1)) • q → p = q := fun p q h => by
      have h1 := congrArg (fun r => ((-1 : ℤ) ^ (k + 1)) • r) h
      have hs : ((-1 : ℤ) ^ (k + 1)) * ((-1 : ℤ) ^ (k + 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      simpa only [smul_smul, hs, one_smul] using h1
    apply hsign_cancel
    rw [polyHf_succ_expansion k (cutoffVec (k + 1) (l + 1)),
        polyHf_succ_expansion k (fun i => max (cutoffVec (k + 1) (l + 1) i) 1)]
    have hcast1 : (fun i : Fin k => cutoffVec (k + 1) (l + 1) i.castSucc) = cutoffVec k l :=
      funext (cutoffVec_succ_castSucc hlk')
    have hcast2 : (fun i : Fin k => max (cutoffVec (k + 1) (l + 1) i.castSucc) 1) =
        fun i => max (cutoffVec k l i) 1 := by
      ext i; rw [cutoffVec_succ_castSucc hlk' i]
    have hlast1 : cutoffVec (k + 1) (l + 1) (Fin.last k) = l + 2 := cutoffVec_succ_last hlk'
    have hmax : max (l + 2) 1 = l + 2 := max_eq_left (by omega)
    rw [hcast1, hcast2, hlast1, hmax, polyHf_leading_zeros_eq_ones hlk']

/-! ## Part 2: Formal Power Series `gogSeries` and Coefficient Function `gogCoeff` -/

/-- Integer power of a formal power series with nonzero constant term, via its unit in `Units`. -/
noncomputable def psZPow {σ : Type*} (u : MvPowerSeries σ ℚ)
    (hu : MvPowerSeries.constantCoeff u ≠ 0) (e : ℤ) : MvPowerSeries σ ℚ :=
  (((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu)).unit ^ e :
    (MvPowerSeries σ ℚ)ˣ) : MvPowerSeries σ ℚ)

lemma psZPow_add {σ : Type*} (u : MvPowerSeries σ ℚ)
    (hu : MvPowerSeries.constantCoeff u ≠ 0) (a b : ℤ) :
    psZPow u hu (a + b) = psZPow u hu a * psZPow u hu b := by
  unfold psZPow; rw [zpow_add, Units.val_mul]

lemma psZPow_one {σ : Type*} (u : MvPowerSeries σ ℚ)
    (hu : MvPowerSeries.constantCoeff u ≠ 0) :
    psZPow u hu 1 = u := by
  unfold psZPow; simp

lemma psZPow_neg_one {σ : Type*} (u : MvPowerSeries σ ℚ)
    (hu : MvPowerSeries.constantCoeff u ≠ 0) :
    psZPow u hu (-1) = u⁻¹ := by
  unfold psZPow
  rw [zpow_neg_one]
  symm
  apply (MvPowerSeries.inv_eq_iff_mul_eq_one hu).mpr
  exact ((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu)).unit).inv_mul

lemma psZPow_neg_nat {σ : Type*} (u : MvPowerSeries σ ℚ)
    (hu : MvPowerSeries.constantCoeff u ≠ 0) (n : ℕ) :
    psZPow u hu (-(n : ℤ)) = (u ^ n)⁻¹ := by
  unfold psZPow
  rw [zpow_neg, zpow_natCast]
  symm
  apply (MvPowerSeries.inv_eq_iff_mul_eq_one (by rw [map_pow]; exact pow_ne_zero _ hu)).mpr
  have h := (((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu)).unit) ^ n).inv_mul
  simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec] using h

lemma psZPow_constantCoeff {σ : Type*} (u : MvPowerSeries σ ℚ)
    (hu : MvPowerSeries.constantCoeff u ≠ 0) (e : ℤ) :
    MvPowerSeries.constantCoeff (psZPow u hu e) = (MvPowerSeries.constantCoeff u) ^ e := by
  unfold psZPow
  let cc : (MvPowerSeries σ ℚ)ˣ →* ℚˣ := Units.map (MvPowerSeries.constantCoeff (R := ℚ) (σ := σ)).toMonoidHom
  let u0 : (MvPowerSeries σ ℚ)ˣ := (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu)).unit
  have h : ((cc (u0 ^ e) : ℚˣ) : ℚ) = ((cc u0 ^ e : ℚˣ) : ℚ) := congrArg Units.val (map_zpow cc u0 e)
  rw [Units.val_zpow_eq_zpow_val] at h
  exact h

lemma psZPow_rename {σ : Type*} (π : Equiv.Perm σ) (u : MvPowerSeries σ ℚ)
    (hu : MvPowerSeries.constantCoeff u ≠ 0)
    (hu' : MvPowerSeries.constantCoeff (MvPowerSeries.rename π u) ≠ 0) (e : ℤ) :
    MvPowerSeries.rename π (psZPow u hu e) = psZPow (MvPowerSeries.rename π u) hu' e := by
  unfold psZPow
  let rm : (MvPowerSeries σ ℚ)ˣ →* (MvPowerSeries σ ℚ)ˣ := Units.map (MvPowerSeries.rename π).toRingHom.toMonoidHom
  have h := congrArg Units.val (map_zpow rm ((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu)).unit) e)
  have hunit : rm ((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu)).unit) =
      (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu')).unit := by
    ext; simp [rm]
  rw [hunit] at h
  exact h

lemma mvPolyToPS_one_sub_X_cc {k : ℕ} (i : Fin k) :
    MvPowerSeries.constantCoeff (mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ)) ≠ 0 := by
  rw [mvPolyToPS_constantCoeff]; simp

/-- Pair-factor polynomial `∏_{i < j} (1 - x_i x_j)(1 - (1 - x_i) x_j)` in `ℚ[x_0, ..., x_{k-1}]`. -/
noncomputable def gogPairPoly (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
    (1 - X i * X j) * (1 - (1 - X i) * X j)

lemma gogPairPoly_cc (k : ℕ) : MvPolynomial.constantCoeff (gogPairPoly k) = 1 := by
  simp [gogPairPoly, map_prod, map_mul, map_sub, map_one]

/-- Formal power series `gogSeries k m` for `m : ℤ`:
`Φ_k * (∏ i, (1 - X i)^{-(m + i + 1)}) * (gogPairPoly k)⁻¹` in `ℚ[[x_0, ..., x_{k-1}]]`. -/
noncomputable def gogSeries (k : ℕ) (m : ℤ) : MvPowerSeries (Fin k) ℚ :=
  mvPolyToPS (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k)) *
  (∏ i : Fin k, psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(m + (i.val : ℤ) + 1))) *
  (mvPolyToPS (gogPairPoly k))⁻¹

/-- Coefficient function `gogCoeff k m α` (0 if any `α i = 0`, else `[∏ x_i^{α_i - 1}] (gogSeries k m)`). -/
noncomputable def gogCoeff (k : ℕ) (m : ℤ) (α : Fin k → ℕ) : ℚ :=
  if ∀ i : Fin k, 1 ≤ α i then
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (fun i => α i - 1)) (gogSeries k m)
  else 0

lemma gogCoeff_of_pos {k : ℕ} {m : ℤ} {α : Fin k → ℕ} (hα : ∀ i, 1 ≤ α i) :
    gogCoeff k m α =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (fun i => α i - 1)) (gogSeries k m) := by
  simp [gogCoeff, hα]

lemma gogCoeff_of_zero {k : ℕ} {m : ℤ} {α : Fin k → ℕ} {i : Fin k} (hi : α i = 0) :
    gogCoeff k m α = 0 := by
  have hnot : ¬ ∀ j : Fin k, 1 ≤ α j := fun h => by have := h i; omega
  simp [gogCoeff, hnot]

lemma mvPowerSeries_inv_mul_eq {σ : Type*} (a b : MvPowerSeries σ ℚ)
    (ha : MvPowerSeries.constantCoeff a ≠ 0) (hb : MvPowerSeries.constantCoeff b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  apply (MvPowerSeries.inv_eq_iff_mul_eq_one (by rw [map_mul]; exact mul_ne_zero ha hb)).mpr
  calc a⁻¹ * b⁻¹ * (a * b) = (a⁻¹ * a) * (b⁻¹ * b) := by ring
    _ = 1 * 1 := by rw [MvPowerSeries.inv_mul_cancel _ ha, MvPowerSeries.inv_mul_cancel _ hb]
    _ = 1 := one_mul 1

lemma mvPowerSeries_inv_prod {σ ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ ℚ)
    (hf : ∀ i ∈ s, MvPowerSeries.constantCoeff (f i) ≠ 0) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (MvPowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (one_mul 1)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_cc : MvPowerSeries.constantCoeff (f a) ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_cc : MvPowerSeries.constantCoeff (∏ i ∈ s, f i) ≠ 0 := by
      rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [mvPowerSeries_inv_mul_eq _ _ ha_cc hs_cc, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- At `m = n + 1`, `gogCoeff k (n + 1) a` equals `iterRes (gogIntegrandGen k a (n + 2 + ·))`
for any `a : Fin k → ℕ` with `∀ i, 1 ≤ a i`. -/
lemma gogCoeff_eq_iterRes_gen {k n : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) :
    gogCoeff k ((n : ℤ) + 1) a =
      iterRes (gogIntegrandGen k a (fun i => n + 2 + i.val)) := by
  rw [gogCoeff_of_pos ha]
  let P : MvPolynomial (Fin k) ℚ := MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k)
  let Q : MvPolynomial (Fin k) ℚ := (∏ i : Fin k, (1 - X i) ^ (n + 2 + i.val)) * gogPairPoly k
  have hQ_cc : MvPolynomial.constantCoeff Q ≠ 0 := by
    simp [Q, map_mul, map_prod, map_pow, map_sub, map_one, gogPairPoly_cc]
  have hform : gogIntegrandGen k a (fun i => n + 2 + i.val) =
      toRat P / ((∏ i : Fin k, ratX i ^ a i) * toRat Q) := by
    unfold gogIntegrandGen
    simp only [P, Q, gogPairPoly, intPolyToRat, RingHom.comp_apply, map_mul, map_prod, map_pow,
      map_sub, map_one, Finset.prod_mul_distrib]
    ring
  rw [hform, iterRes_eq_mvPowerSeries_coeff P Q hQ_cc a ha]
  congr 1
  unfold gogSeries
  have hQ_ps : (mvPolyToPS Q)⁻¹ =
      (∏ i : Fin k, psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(((n : ℤ) + 1) + (i.val : ℤ) + 1))) *
      (mvPolyToPS (gogPairPoly k))⁻¹ := by
    have h1 : mvPolyToPS Q = (∏ i : Fin k, (mvPolyToPS (1 - X i)) ^ (n + 2 + i.val)) * mvPolyToPS (gogPairPoly k) := by
      simp [Q, map_mul, map_prod, map_pow]
    rw [h1]
    have hcc1 : MvPowerSeries.constantCoeff (∏ i : Fin k, (mvPolyToPS (1 - X i)) ^ (n + 2 + i.val)) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ (mvPolyToPS_one_sub_X_cc i)
    have hcc2 : MvPowerSeries.constantCoeff (mvPolyToPS (gogPairPoly k)) ≠ 0 := by
      rw [mvPolyToPS_constantCoeff, gogPairPoly_cc]; norm_num
    rw [mvPowerSeries_inv_mul_eq _ _ hcc1 hcc2, mvPowerSeries_inv_prod]
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hexp : -(((n : ℤ) + 1) + (i.val : ℤ) + 1) = -((n + 2 + i.val : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, psZPow_neg_nat]
    · intro i _; rw [map_pow]; exact pow_ne_zero _ (mvPolyToPS_one_sub_X_cc i)
  rw [hQ_ps, mul_assoc]

/-- Direct link between `gogCoeff k (n + 1) (n + 1 - f)` and `iterRes (toRat (∏ X^f) * gogIntegrand0 n k)`. -/
lemma gogCoeff_sub_eq_iterRes {k n : ℕ} (f : Fin k → ℕ) (hf : ∀ i, f i ≤ n) :
    gogCoeff k ((n : ℤ) + 1) (fun i => n + 1 - f i) =
      iterRes (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f i) * gogIntegrand0 n k) := by
  have ha : ∀ i : Fin k, 1 ≤ n + 1 - f i := fun i => by have := hf i; omega
  rw [gogCoeff_eq_iterRes_gen (fun i => n + 1 - f i) ha]
  congr 1
  unfold gogIntegrand0 gogIntegrandGen
  rw [map_prod]
  have hX : (∏ i : Fin k, toRat ((X i : MvPolynomial (Fin k) ℚ) ^ f i)) =
      ∏ i : Fin k, ratX i ^ f i :=
    Finset.prod_congr rfl fun i _ => map_pow toRat (X i) (f i)
  rw [hX, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hcancel : ∀ i : Fin k, ratX i ^ (n + 1) = ratX i ^ f i * ratX i ^ (n + 1 - f i) := fun i => by
    rw [← pow_add]; congr 1; have := hf i; omega
  have hprod_eq : (∏ i : Fin k, ratX i ^ (n + 1)) =
      (∏ i : Fin k, ratX i ^ f i) * (∏ i : Fin k, ratX i ^ (n + 1 - f i)) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hcancel i
  rw [hprod_eq]
  have hnz : (∏ i : Fin k, ratX i ^ f i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ratX_ne_zero i)
  field_simp [hnz]

/-! ## Part 3: Adjacent-Pair Antisymmetry and Peeling Recurrence -/

/-- Multiplying a formal power series by `MvPowerSeries.X r` shifts the `r`-th exponent by `1`. -/
lemma mvPowerSeries_coeff_X_mul {σ : Type*} [DecidableEq σ] (r : σ) (S : MvPowerSeries σ ℚ) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X r * S) =
      if e r = 0 then 0 else MvPowerSeries.coeff (e - Finsupp.single r 1) S := by
  rw [mul_comm, MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial]
  by_cases h0 : e r = 0
  · have hnot : ¬ (Finsupp.single r 1 ≤ e) := fun h => by have := h r; simp [h0] at this
    simp [h0, hnot]
  · have hle : Finsupp.single r 1 ≤ e := fun i => by
      by_cases hi : i = r
      · subst hi; simp; omega
      · rw [Finsupp.single_eq_of_ne hi]; exact Nat.zero_le _
    simp [h0, hle]

/-- Multiplying a power series by `(1 - X r)⁻¹` sums coefficients in coordinate `r` from `0` to `e r`. -/
lemma coeff_inv_one_sub_X_mul {k : ℕ} (r : Fin k) (S : MvPowerSeries (Fin k) ℚ) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e ((mvPolyToPS (1 - X r : MvPolynomial (Fin k) ℚ))⁻¹ * S) =
      ∑ s ∈ Finset.range (e r + 1), MvPowerSeries.coeff (Finsupp.update e r s) S := by
  have hX_ps : mvPolyToPS (X r : MvPolynomial (Fin k) ℚ) = MvPowerSeries.X r := by
    simp [mvPolyToPS]
  have hrel : ∀ T : MvPowerSeries (Fin k) ℚ,
      mvPolyToPS (1 - X r : MvPolynomial (Fin k) ℚ) * T = T - MvPowerSeries.X r * T := fun T => by
    rw [map_sub, map_one, hX_ps, sub_mul, one_mul]
  suffices hgen : ∀ (t : ℕ) (e : Fin k →₀ ℕ), e r = t →
      MvPowerSeries.coeff e ((mvPolyToPS (1 - X r : MvPolynomial (Fin k) ℚ))⁻¹ * S) =
        ∑ s ∈ Finset.range (t + 1), MvPowerSeries.coeff (Finsupp.update e r s) S from
    hgen (e r) e rfl
  intro t
  induction t with
  | zero =>
    intro e he
    have hmul : mvPolyToPS (1 - X r : MvPolynomial (Fin k) ℚ) *
        ((mvPolyToPS (1 - X r : MvPolynomial (Fin k) ℚ))⁻¹ * S) = S := by
      rw [← mul_assoc, MvPowerSeries.mul_inv_cancel _ (mvPolyToPS_one_sub_X_cc r), one_mul]
    rw [hrel] at hmul
    have hc := congrArg (MvPowerSeries.coeff e) hmul
    rw [map_sub, mvPowerSeries_coeff_X_mul] at hc
    simp only [he, ↓reduceIte, sub_zero] at hc
    have hupd : Finsupp.update e r 0 = e := by
      ext i; by_cases h : i = r <;> simp [h, he]
    rw [Finset.range_one, Finset.sum_singleton, hupd, hc]
  | succ t ih =>
    intro e he
    have hmul : mvPolyToPS (1 - X r : MvPolynomial (Fin k) ℚ) *
        ((mvPolyToPS (1 - X r : MvPolynomial (Fin k) ℚ))⁻¹ * S) = S := by
      rw [← mul_assoc, MvPowerSeries.mul_inv_cancel _ (mvPolyToPS_one_sub_X_cc r), one_mul]
    rw [hrel] at hmul
    have hc := congrArg (MvPowerSeries.coeff e) hmul
    rw [map_sub, mvPowerSeries_coeff_X_mul] at hc
    have hne : e r ≠ 0 := by omega
    have hsub : e - Finsupp.single r 1 = Finsupp.update e r t := by
      ext i
      by_cases hi : i = r
      · subst hi; simp [he]
      · simp [hi]
    simp only [hne, ↓reduceIte, hsub] at hc
    have hprev := ih (Finsupp.update e r t) (by simp)
    rw [Finset.sum_range_succ]
    have hupd_self : Finsupp.update e r (t + 1) = e := by
      ext i; by_cases hi : i = r <;> simp [hi, he]
    have hupd_eq : ∑ s ∈ Finset.range (t + 1), MvPowerSeries.coeff (Finsupp.update e r s) S =
        ∑ s ∈ Finset.range (t + 1), MvPowerSeries.coeff (Finsupp.update (Finsupp.update e r t) r s) S := by
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1; ext i; by_cases hi : i = r <;> simp [hi]
    rw [hupd_self, hupd_eq, ← hprev]
    linarith

lemma mvPolyToPS_rename {k : ℕ} (π : Equiv.Perm (Fin k)) (p : MvPolynomial (Fin k) ℚ) :
    mvPolyToPS (MvPolynomial.rename π p) = MvPowerSeries.rename π (mvPolyToPS p) := by
  have hcomp : (mvPolyToPS (σ := Fin k)).comp (MvPolynomial.rename π).toRingHom =
      (MvPowerSeries.rename π).toRingHom.comp (mvPolyToPS (σ := Fin k)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [mvPolyToPS, MvPowerSeries.rename_C]
    · intro i; simp [mvPolyToPS, MvPowerSeries.rename_X]
  exact RingHom.congr_fun hcomp p

lemma mvPowerSeries_rename_inv {k : ℕ} (π : Equiv.Perm (Fin k)) (u : MvPowerSeries (Fin k) ℚ)
    (hu : MvPowerSeries.constantCoeff u ≠ 0) :
    (MvPowerSeries.rename π u)⁻¹ = MvPowerSeries.rename π u⁻¹ := by
  have hcc : MvPowerSeries.constantCoeff (MvPowerSeries.rename π u) ≠ 0 := by
    rwa [MvPowerSeries.constantCoeff_rename]
  apply (MvPowerSeries.inv_eq_iff_mul_eq_one hcc).mpr
  rw [← map_mul, MvPowerSeries.inv_mul_cancel _ hu, map_one]

/-- Adjacent-pair splitting of `gogPairPoly k`: separates `(1 - (1 - X r) * X r1)` from a
`(swap r r1)`-invariant polynomial `pairRest` with constant term `1`. -/
lemma gogPairPoly_split_adj {k : ℕ} (r : Fin k) (hr : r.val + 1 < k) :
    let r1 : Fin k := ⟨r.val + 1, hr⟩
    ∃ pairRest : MvPolynomial (Fin k) ℚ,
      gogPairPoly k = (1 - (1 - X r) * X r1) * pairRest ∧
      MvPolynomial.constantCoeff pairRest = 1 ∧
      MvPolynomial.rename (Equiv.swap r r1) pairRest = pairRest := by
  intro r1
  have hr1_val : r1.val = r.val + 1 := rfl
  have hr_lt_r1 : r < r1 := by change r.val < r1.val; omega
  have hr_ne : r ≠ r1 := ne_of_lt hr_lt_r1
  let F : Fin k → Fin k → MvPolynomial (Fin k) ℚ := fun i j =>
    (1 - X i * X j) * (1 - (1 - X i) * X j)
  let pairRest : MvPolynomial (Fin k) ℚ :=
    (1 - X r * X r1) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin k => i < r), F i r * F i r1) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin k => r1 < j), F r j * F r1 j) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ r ∧ i ≠ r1),
      ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j ∧ j ≠ r ∧ j ≠ r1), F i j)
  refine ⟨pairRest, ?_, ?_, ?_⟩
  · unfold gogPairPoly
    change (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), F i j) = _
    have hS1 : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), F i j) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => r < j), F r j) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => r1 < j), F r1 j) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ r ∧ i ≠ r1),
          ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), F i j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      have hmem_r1 : r1 ∈ (Finset.univ.erase r : Finset (Fin k)) :=
        Finset.mem_erase.mpr ⟨hr_ne.symm, Finset.mem_univ r1⟩
      rw [← Finset.mul_prod_erase _ _ hmem_r1, ← mul_assoc]
      congr 1
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext i; simp [and_comm]
    have hSr : (∏ j ∈ Finset.univ.filter (fun j : Fin k => r < j), F r j) =
        F r r1 * ∏ j ∈ Finset.univ.filter (fun j : Fin k => r1 < j), F r j := by
      have hmem : r1 ∈ Finset.univ.filter (fun j : Fin k => r < j) := by simp [hr_lt_r1]
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hlt⟩
        have h1 : j.val ≠ r1.val := fun h => hne (Fin.ext h)
        have h2 : r.val < j.val := hlt
        change r1.val < j.val; omega
      · intro hgt
        have h1 : r1.val < j.val := hgt
        exact ⟨fun h => by subst h; omega, show r.val < j.val by omega⟩
    have hSother :
        (∏ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ r ∧ i ≠ r1),
          ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), F i j) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin k => i < r), F i r * F i r1) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ r ∧ i ≠ r1),
          ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j ∧ j ≠ r ∧ j ≠ r1), F i j) := by
      have hinner : ∀ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ r ∧ i ≠ r1),
          (∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), F i j) =
          (if i < r then F i r * F i r1 else 1) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j ∧ j ≠ r ∧ j ≠ r1), F i j := by
        intro i hi
        have ⟨hir, hir1⟩ := (Finset.mem_filter.mp hi).2
        by_cases hlt : i < r
        · rw [ite_eq_left hlt]
          have hlt1 : i < r1 := lt_trans hlt hr_lt_r1
          have hmr : r ∈ Finset.univ.filter (fun j : Fin k => i < j) := by simp [hlt]
          rw [← Finset.mul_prod_erase _ _ hmr]
          have hmr1 : r1 ∈ (Finset.univ.filter (fun j : Fin k => i < j)).erase r :=
            Finset.mem_erase.mpr ⟨hr_ne.symm, by simp [hlt1]⟩
          rw [← Finset.mul_prod_erase _ _ hmr1, ← mul_assoc]
          congr 1
          refine Finset.prod_congr ?_ fun _ _ => rfl
          ext j; simp [and_assoc, and_comm, and_left_comm]
        · rw [ite_eq_right hlt, one_mul]
          refine Finset.prod_congr ?_ fun _ _ => rfl
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hi_ge : r.val ≤ i.val := Nat.le_of_not_lt hlt
          have hi_ne_r : i.val ≠ r.val := fun h => hir (Fin.ext h)
          have hi_ne_r1 : i.val ≠ r1.val := fun h => hir1 (Fin.ext h)
          constructor
          · intro hij
            have hij' : i.val < j.val := hij
            exact ⟨hij, fun h => by subst h; omega, fun h => by subst h; omega⟩
          · exact fun h => h.1
      rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hlt
        exact ⟨⟨ne_of_lt hlt, ne_of_lt (lt_trans hlt hr_lt_r1)⟩, hlt⟩
    rw [hS1, hSr, hSother]
    dsimp only [pairRest]
    rw [Finset.prod_mul_distrib (f := fun j => F r j) (g := fun j => F r1 j)]
    have hFr : F r r1 = (1 - (1 - X r) * X r1) * (1 - X r * X r1) := by dsimp only [F]; ring
    rw [hFr]
    ac_rfl
  · simp [pairRest, F, map_mul, map_prod, map_sub, map_one]
  · let π : Equiv.Perm (Fin k) := Equiv.swap r r1
    have hπ_r : π r = r1 := Equiv.swap_apply_left r r1
    have hπ_r1 : π r1 = r := Equiv.swap_apply_right r r1
    have hπ_other : ∀ i : Fin k, i ≠ r → i ≠ r1 → π i = i := fun i h1 h2 =>
      Equiv.swap_apply_of_ne_of_ne h1 h2
    have hF_ren : ∀ a b : Fin k, MvPolynomial.rename π (F a b) = F (π a) (π b) := fun a b => by
      simp [F]
    dsimp only [pairRest]
    rw [map_mul, map_mul, map_mul, map_prod, map_prod, map_prod]
    congr 1
    · congr 1
      · congr 1
        · simp [mul_comm]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hlt : i < r := (Finset.mem_filter.mp hi).2
          have hpi : π i = i := hπ_other i (ne_of_lt hlt) (ne_of_lt (lt_trans hlt hr_lt_r1))
          rw [map_mul, hF_ren, hF_ren, hpi, hπ_r, hπ_r1, mul_comm]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hgt : r1 < j := (Finset.mem_filter.mp hj).2
        have hpj : π j = j := hπ_other j (ne_of_gt (lt_trans hr_lt_r1 hgt)) (ne_of_gt hgt)
        rw [map_mul, hF_ren, hF_ren, hpj, hπ_r, hπ_r1, mul_comm]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
      rw [map_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      have ⟨_, hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
      rw [hF_ren, hπ_other i hi1 hi2, hπ_other j hj1 hj2]

/-- **Adjacent-Pair Antisymmetry (`gogCoeff_sum_adj`)**:
For any adjacent pair `(r, r + 1)`, summing `gogCoeff k m` over `t ∈ {1, ..., q}` in coordinate `r`
with coordinate `r + 1` equal to `q` shifts coordinate `r + 1` down to `q - 1` with coordinate `r` at `q`. -/
lemma gogCoeff_sum_adj {k : ℕ} (m : ℤ) (r : Fin k) (hr : r.val + 1 < k)
    (α : Fin k → ℕ) (hα : ∀ i, i ≠ r → 1 ≤ α i) :
    let r1 : Fin k := ⟨r.val + 1, hr⟩
    (∑ t ∈ Finset.Icc 1 (α r1), gogCoeff k m (Function.update α r t)) =
      gogCoeff k m (Function.update (Function.update α r (α r1)) r1 (α r1 - 1)) := by
  intro r1
  have hr_ne : r ≠ r1 := fun h => by have := congrArg Fin.val h; simp [r1] at this
  have hr1_pos : 1 ≤ α r1 := hα r1 hr_ne.symm
  let π : Equiv.Perm (Fin k) := Equiv.swap r r1
  let G : MvPowerSeries (Fin k) ℚ :=
    ((mvPolyToPS (1 - X r : MvPolynomial (Fin k) ℚ))⁻¹ - mvPolyToPS (X r1)) * gogSeries k m
  have hG_anti : MvPowerSeries.rename π G = -G := by
    have hfactor : ((mvPolyToPS (1 - X r : MvPolynomial (Fin k) ℚ))⁻¹ - mvPolyToPS (X r1)) =
        mvPolyToPS (1 - (1 - X r) * X r1) * (mvPolyToPS (1 - X r))⁻¹ := by
      have h1 : mvPolyToPS (1 - (1 - X r) * X r1 : MvPolynomial (Fin k) ℚ) =
          1 - mvPolyToPS (1 - X r) * mvPolyToPS (X r1) := by simp [map_sub, map_mul, map_one]
      rw [h1, sub_mul, one_mul, mul_right_comm,
        MvPowerSeries.mul_inv_cancel _ (mvPolyToPS_one_sub_X_cc r), one_mul]
    rcases gogPairPoly_split_adj r hr with ⟨pairRest, hpair_eq, hpairRest_cc, hpairRest_sym⟩
    have hG_form : G =
        mvPolyToPS (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k)) *
        ((psZPow (mvPolyToPS (1 - X r)) (mvPolyToPS_one_sub_X_cc r) (-(m + (r.val : ℤ) + 2)) *
          psZPow (mvPolyToPS (1 - X r1)) (mvPolyToPS_one_sub_X_cc r1) (-(m + (r.val : ℤ) + 2))) *
         ∏ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ r ∧ i ≠ r1),
           psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(m + (i.val : ℤ) + 1))) *
        (mvPolyToPS pairRest)⁻¹ := by
      dsimp only [G, gogSeries]
      rw [hfactor, hpair_eq, map_mul]
      have hcc_lin : MvPowerSeries.constantCoeff (mvPolyToPS (1 - (1 - X r) * X r1 : MvPolynomial (Fin k) ℚ)) ≠ 0 := by
        rw [mvPolyToPS_constantCoeff]; simp
      have hcc_rest : MvPowerSeries.constantCoeff (mvPolyToPS pairRest) ≠ 0 := by
        rw [mvPolyToPS_constantCoeff, hpairRest_cc]; norm_num
      rw [mvPowerSeries_inv_mul_eq _ _ hcc_lin hcc_rest]
      have hsingle_split :
          (∏ i : Fin k, psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(m + (i.val : ℤ) + 1))) =
          psZPow (mvPolyToPS (1 - X r)) (mvPolyToPS_one_sub_X_cc r) (-(m + (r.val : ℤ) + 1)) *
          psZPow (mvPolyToPS (1 - X r1)) (mvPolyToPS_one_sub_X_cc r1) (-(m + (r.val : ℤ) + 2)) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ r ∧ i ≠ r1),
            psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(m + (i.val : ℤ) + 1)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        have hmr1 : r1 ∈ (Finset.univ.erase r : Finset (Fin k)) := Finset.mem_erase.mpr ⟨hr_ne.symm, Finset.mem_univ r1⟩
        rw [← Finset.mul_prod_erase _ _ hmr1, ← mul_assoc]
        have hr1_exp : -(m + (r1.val : ℤ) + 1) = -(m + (r.val : ℤ) + 2) := by
          simp only [r1]; push_cast; ring
        rw [hr1_exp]
        congr 1
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext i; simp [and_comm]
      rw [hsingle_split]
      have hr_combine :
          (mvPolyToPS (1 - X r : MvPolynomial (Fin k) ℚ))⁻¹ *
            psZPow (mvPolyToPS (1 - X r)) (mvPolyToPS_one_sub_X_cc r) (-(m + (r.val : ℤ) + 1)) =
          psZPow (mvPolyToPS (1 - X r)) (mvPolyToPS_one_sub_X_cc r) (-(m + (r.val : ℤ) + 2)) := by
        rw [← psZPow_neg_one _ (mvPolyToPS_one_sub_X_cc r), ← psZPow_add]
        congr 1; ring
      have hcancel_lin :
          mvPolyToPS (1 - (1 - X r) * X r1 : MvPolynomial (Fin k) ℚ) *
            (mvPolyToPS (1 - (1 - X r) * X r1 : MvPolynomial (Fin k) ℚ))⁻¹ = 1 :=
        MvPowerSeries.mul_inv_cancel _ hcc_lin
      calc mvPolyToPS (1 - (1 - X r) * X r1) * (mvPolyToPS (1 - X r))⁻¹ *
            (mvPolyToPS (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k)) *
              (psZPow (mvPolyToPS (1 - X r)) (mvPolyToPS_one_sub_X_cc r) (-(m + (r.val : ℤ) + 1)) *
                psZPow (mvPolyToPS (1 - X r1)) (mvPolyToPS_one_sub_X_cc r1) (-(m + (r.val : ℤ) + 2)) *
                ∏ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ r ∧ i ≠ r1),
                  psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(m + (i.val : ℤ) + 1))) *
              ((mvPolyToPS (1 - (1 - X r) * X r1))⁻¹ * (mvPolyToPS pairRest)⁻¹))
          = (mvPolyToPS (1 - (1 - X r) * X r1) * (mvPolyToPS (1 - (1 - X r) * X r1))⁻¹) *
            mvPolyToPS (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k)) *
            ((((mvPolyToPS (1 - X r))⁻¹ *
                psZPow (mvPolyToPS (1 - X r)) (mvPolyToPS_one_sub_X_cc r) (-(m + (r.val : ℤ) + 1))) *
              psZPow (mvPolyToPS (1 - X r1)) (mvPolyToPS_one_sub_X_cc r1) (-(m + (r.val : ℤ) + 2))) *
             ∏ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ r ∧ i ≠ r1),
               psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(m + (i.val : ℤ) + 1))) *
            (mvPolyToPS pairRest)⁻¹ := by ring
        _ = _ := by rw [hcancel_lin, one_mul, hr_combine]
    rw [hG_form, map_mul, map_mul]
    have hphi_swap : MvPowerSeries.rename π (mvPolyToPS (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k))) =
        -mvPolyToPS (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k)) := by
      rw [← mvPolyToPS_rename]
      have h1 := polyPhi_isWBAlternating k (wbSwap r r1)
      rw [wbSign_swap hr_ne, Int.cast_neg, Int.cast_one, neg_one_smul] at h1
      have h2 : MvPolynomial.rename π (polyPhi k) = -polyPhi k := by
        have hswap : wbSwap r r1 = wbPerm π := rfl
        rw [hswap, wbAction_perm] at h1; exact h1
      have hcomm : MvPolynomial.rename π (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k)) =
          MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.rename π (polyPhi k)) := by
        have hc : (MvPolynomial.rename π).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
            (MvPolynomial.map (Int.castRingHom ℚ)).comp (MvPolynomial.rename π).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro i; simp
        exact RingHom.congr_fun hc (polyPhi k)
      rw [hcomm, h2, map_neg, map_neg]
    have hsingle_swap : MvPowerSeries.rename π
        ((psZPow (mvPolyToPS (1 - X r)) (mvPolyToPS_one_sub_X_cc r) (-(m + (r.val : ℤ) + 2)) *
          psZPow (mvPolyToPS (1 - X r1)) (mvPolyToPS_one_sub_X_cc r1) (-(m + (r.val : ℤ) + 2))) *
         ∏ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ r ∧ i ≠ r1),
           psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(m + (i.val : ℤ) + 1))) =
        (psZPow (mvPolyToPS (1 - X r)) (mvPolyToPS_one_sub_X_cc r) (-(m + (r.val : ℤ) + 2)) *
          psZPow (mvPolyToPS (1 - X r1)) (mvPolyToPS_one_sub_X_cc r1) (-(m + (r.val : ℤ) + 2))) *
         ∏ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ r ∧ i ≠ r1),
           psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(m + (i.val : ℤ) + 1)) := by
      have hren_lin : ∀ i : Fin k, MvPowerSeries.rename π (mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ)) =
          mvPolyToPS (1 - X (π i) : MvPolynomial (Fin k) ℚ) := fun i => by
        rw [← mvPolyToPS_rename]; simp
      rw [map_mul, map_mul, map_prod]
      congr 1
      · have h1 := psZPow_rename π (mvPolyToPS (1 - X r)) (mvPolyToPS_one_sub_X_cc r)
          (by rw [hren_lin]; exact mvPolyToPS_one_sub_X_cc _) (-(m + (r.val : ℤ) + 2))
        have h2 := psZPow_rename π (mvPolyToPS (1 - X r1)) (mvPolyToPS_one_sub_X_cc r1)
          (by rw [hren_lin]; exact mvPolyToPS_one_sub_X_cc _) (-(m + (r.val : ℤ) + 2))
        have hr_eq : MvPowerSeries.rename π (mvPolyToPS (1 - X r)) = mvPolyToPS (1 - X r1) := by
          rw [hren_lin]; simp [π]
        have hr1_eq : MvPowerSeries.rename π (mvPolyToPS (1 - X r1)) = mvPolyToPS (1 - X r) := by
          rw [hren_lin]; simp [π]
        rw [h1, h2]
        have heq1 : psZPow (MvPowerSeries.rename π (mvPolyToPS (1 - X r)))
              (by rw [hren_lin]; exact mvPolyToPS_one_sub_X_cc _) (-(m + (r.val : ℤ) + 2)) =
            psZPow (mvPolyToPS (1 - X r1)) (mvPolyToPS_one_sub_X_cc r1) (-(m + (r.val : ℤ) + 2)) := by
          congr 1
        have heq2 : psZPow (MvPowerSeries.rename π (mvPolyToPS (1 - X r1)))
              (by rw [hren_lin]; exact mvPolyToPS_one_sub_X_cc _) (-(m + (r.val : ℤ) + 2)) =
            psZPow (mvPolyToPS (1 - X r)) (mvPolyToPS_one_sub_X_cc r) (-(m + (r.val : ℤ) + 2)) := by
          congr 1
        rw [heq1, heq2, mul_comm]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
        have hpi : π i = i := Equiv.swap_apply_of_ne_of_ne hi1 hi2
        have hi_eq : MvPowerSeries.rename π (mvPolyToPS (1 - X i)) = mvPolyToPS (1 - X i) := by
          rw [hren_lin, hpi]
        rw [psZPow_rename π _ (mvPolyToPS_one_sub_X_cc i) (by rw [hi_eq]; exact mvPolyToPS_one_sub_X_cc i)]
        congr 1
    have hrest_swap : MvPowerSeries.rename π (mvPolyToPS pairRest)⁻¹ = (mvPolyToPS pairRest)⁻¹ := by
      have hcc_rest : MvPowerSeries.constantCoeff (mvPolyToPS pairRest) ≠ 0 := by
        rw [mvPolyToPS_constantCoeff, hpairRest_cc]; norm_num
      rw [← mvPowerSeries_rename_inv π _ hcc_rest, ← mvPolyToPS_rename, hpairRest_sym]
    rw [hphi_swap, hsingle_swap, hrest_swap]; ring
  let e : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => Function.update α r (α r1) i - 1)
  have he_fix : Finsupp.embDomain π.toEmbedding e = e := by
    ext i
    have hi : i = π.toEmbedding (π.symm i) := by simp
    conv_lhs => rw [hi]
    rw [Finsupp.embDomain_apply_self]
    by_cases h1 : i = r
    · subst h1; simp [e, π, hr_ne.symm]
    · by_cases h2 : i = r1
      · subst h2; simp [e, π, hr_ne.symm]
      · have hs : π.symm i = i := Equiv.swap_apply_of_ne_of_ne h1 h2
        simp [e, hs]
  have hcoeff_G0 : MvPowerSeries.coeff e G = 0 := by
    have h1 := MvPowerSeries.coeff_embDomain_rename π.toEmbedding G e
    rw [he_fix] at h1
    change MvPowerSeries.coeff e (MvPowerSeries.rename π G) = MvPowerSeries.coeff e G at h1
    rw [hG_anti, map_neg] at h1
    linarith
  dsimp only [G] at hcoeff_G0
  rw [sub_mul, map_sub] at hcoeff_G0
  have hterm1 : MvPowerSeries.coeff e ((mvPolyToPS (1 - X r : MvPolynomial (Fin k) ℚ))⁻¹ * gogSeries k m) =
      ∑ t ∈ Finset.Icc 1 (α r1), gogCoeff k m (Function.update α r t) := by
    rw [coeff_inv_one_sub_X_mul]
    have her : e r = α r1 - 1 := by simp [e]
    rw [her]
    have hrange : α r1 - 1 + 1 = α r1 := by omega
    rw [hrange]
    refine Finset.sum_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_range] at hs; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro t ht; simp only [Finset.mem_Icc] at ht
      exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro s _
      have hpos : ∀ i : Fin k, 1 ≤ Function.update α r (s + 1) i := fun i => by
        by_cases hi : i = r
        · subst hi; simp
        · rw [Function.update_of_ne hi]; exact hα i hi
      rw [gogCoeff_of_pos hpos]
      refine congrArg (fun d => MvPowerSeries.coeff d (gogSeries k m)) ?_
      ext i
      by_cases hi : i = r
      · subst hi; simp
      · simp [e, hi]
  have hterm2 : MvPowerSeries.coeff e (mvPolyToPS (X r1 : MvPolynomial (Fin k) ℚ) * gogSeries k m) =
      gogCoeff k m (Function.update (Function.update α r (α r1)) r1 (α r1 - 1)) := by
    have hX_ps : mvPolyToPS (X r1 : MvPolynomial (Fin k) ℚ) = MvPowerSeries.X r1 := by
      simp [mvPolyToPS]
    rw [hX_ps, mvPowerSeries_coeff_X_mul]
    have her1 : e r1 = α r1 - 1 := by simp [e, hr_ne.symm]
    by_cases h1 : α r1 = 1
    · have her1_0 : e r1 = 0 := by omega
      simp only [her1_0, ↓reduceIte]
      symm; exact gogCoeff_of_zero (i := r1) (by simp [h1])
    · have her1_ne : e r1 ≠ 0 := by omega
      simp only [her1_ne, ↓reduceIte]
      have hpos : ∀ i : Fin k, 1 ≤ Function.update (Function.update α r (α r1)) r1 (α r1 - 1) i := fun i => by
        by_cases hi1 : i = r1
        · subst hi1; simp; omega
        · rw [Function.update_of_ne hi1]
          by_cases hir : i = r
          · subst hir; simp; omega
          · rw [Function.update_of_ne hir]; exact hα i hir
      rw [gogCoeff_of_pos hpos]
      refine congrArg (fun d => MvPowerSeries.coeff d (gogSeries k m)) ?_
      ext i
      by_cases hi1 : i = r1
      · subst hi1; simp [her1]
      · by_cases hir : i = r
        · subst hir; simp [e, hi1]
        · simp [e, hi1, hir]
  rw [hterm1, hterm2] at hcoeff_G0
  linarith

/-- Weakly decreasing predicate on `Fin k → ℕ`. -/
def WeaklyDecr {k : ℕ} (α : Fin k → ℕ) : Prop :=
  ∀ i j : Fin k, i ≤ j → α j ≤ α i

/-- Finite set of all weakly decreasing tuples `b : Fin k → ℕ` with `1 ≤ b i ≤ α i`. -/
def weaklyDecrSet {k : ℕ} (α : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun i : Fin k => Finset.Icc 1 (α i)).filter
    (fun b => ∀ i j : Fin k, i ≤ j → b j ≤ b i)

/-- Truncated step bound `stepBound b 0 = b 0`, `stepBound b (i + 1) = min (b (i + 1)) (b i - 1)`. -/
def stepBound {k : ℕ} (b : Fin k → ℕ) (i : Fin k) : ℕ :=
  if h : i.val = 0 then b i else min (b i) (b ⟨i.val - 1, by omega⟩ - 1)

lemma stepBound_zero {k : ℕ} (b : Fin k → ℕ) (i : Fin k) (h : i.val = 0) :
    stepBound b i = b i := by
  simp [stepBound, h]

lemma stepBound_succ {k : ℕ} (b : Fin k → ℕ) (i : Fin k) (h : i.val ≠ 0) :
    stepBound b i = min (b i) (b ⟨i.val - 1, by omega⟩ - 1) := by
  simp [stepBound, h]

lemma stepBound_le {k : ℕ} (b : Fin k → ℕ) (i : Fin k) : stepBound b i ≤ b i := by
  unfold stepBound; split_ifs; exact le_rfl; exact min_le_left _ _

lemma stepBound_weaklyDecr {k : ℕ} {b : Fin k → ℕ} (hb : WeaklyDecr b) :
    WeaklyDecr (stepBound b) := by
  intro i j hij
  suffices hstep : ∀ (t : ℕ) (ht : t + 1 < k),
      stepBound b ⟨t + 1, ht⟩ ≤ stepBound b ⟨t, by omega⟩ by
    suffices hgen : ∀ (d : ℕ) (x y : Fin k), x.val + d = y.val → stepBound b y ≤ stepBound b x from
      hgen (j.val - i.val) i j (by have : i.val ≤ j.val := hij; omega)
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have : y = x := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      intro x y hxy
      let y' : Fin k := ⟨y.val - 1, by omega⟩
      have h1 : stepBound b y ≤ stepBound b y' := by
        have hy : y = ⟨y'.val + 1, by dsimp only [y']; have := y.isLt; omega⟩ :=
          Fin.ext (by dsimp only [y']; omega)
        conv_lhs => rw [hy]
        exact hstep y'.val (by dsimp only [y']; have := y.isLt; omega)
      have h2 : stepBound b y' ≤ stepBound b x := ih x y' (by dsimp only [y']; omega)
      exact le_trans h1 h2
  intro t ht
  rw [stepBound_succ b ⟨t + 1, ht⟩ (by simp)]
  by_cases ht0 : t = 0
  · rw [stepBound_zero b ⟨t, by omega⟩ ht0]
    exact le_trans (min_le_left _ _) (hb ⟨t, by omega⟩ ⟨t + 1, ht⟩ (show t ≤ t + 1 by omega))
  · rw [stepBound_succ b ⟨t, by omega⟩ ht0]
    refine le_min ?_ ?_
    · exact le_trans (min_le_left _ _) (hb ⟨t, by omega⟩ ⟨t + 1, ht⟩ (show t ≤ t + 1 by omega))
    · refine le_trans (min_le_right _ _) ?_
      have hle := hb ⟨t - 1, by omega⟩ ⟨t, by omega⟩ (show t - 1 ≤ t by omega)
      have heq1 : (⟨(⟨t + 1, ht⟩ : Fin k).val - 1, by omega⟩ : Fin k) = ⟨t, by omega⟩ := Fin.ext (by simp)
      have heq2 : (⟨(⟨t, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) = ⟨t - 1, by omega⟩ := Fin.ext (by simp)
      rw [heq1, heq2]; omega

/-- Partially peeled index set at threshold `s : ℕ`: coordinates `≥ s` are weakly decreasing. -/
def peelSet {k : ℕ} (α : Fin k → ℕ) (s : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun i : Fin k => Finset.Icc 1 (α i)).filter
    (fun b => ∀ i : Fin k, s ≤ i.val → ∀ h : i.val + 1 < k, b ⟨i.val + 1, h⟩ ≤ b i)

/-- Partially peeled bound at threshold `s : ℕ`: coordinates `> s` take `min (b i) (b (i-1) - 1)`. -/
def peelBound {k : ℕ} (s : ℕ) (b : Fin k → ℕ) (i : Fin k) : ℕ :=
  if h : s < i.val then min (b i) (b ⟨i.val - 1, by omega⟩ - 1) else b i

/-- **Peeling Recurrence (`gogCoeff_add_one_eq_sum`)**:
For all `m : ℤ` and weakly decreasing `α` with `∀ i, 1 ≤ α i`,
`gogCoeff k (m + 1) α = ∑ b ∈ weaklyDecrSet α, gogCoeff k m (stepBound b)`. -/
theorem gogCoeff_add_one_eq_sum {k : ℕ} (m : ℤ) (α : Fin k → ℕ)
    (hdec : WeaklyDecr α) (hpos : ∀ i, 1 ≤ α i) :
    gogCoeff k (m + 1) α = ∑ b ∈ weaklyDecrSet α, gogCoeff k m (stepBound b) := by
  -- Step 1: `gogCoeff k (m + 1) α = ∑ b ∈ peelSet α k, gogCoeff k m (peelBound k b)`
  have hstart : gogCoeff k (m + 1) α = ∑ b ∈ peelSet α k, gogCoeff k m (peelBound k b) := by
    have hseries : gogSeries k (m + 1) =
        (∏ i : Fin k, (mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ))⁻¹) * gogSeries k m := by
      unfold gogSeries
      have hprod : (∏ i : Fin k, psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-((m + 1) + (i.val : ℤ) + 1))) =
          (∏ i : Fin k, (mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ))⁻¹) *
          (∏ i : Fin k, psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(m + (i.val : ℤ) + 1))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← psZPow_neg_one _ (mvPolyToPS_one_sub_X_cc i), ← psZPow_add]
        congr 1; ring
      rw [hprod]; ring
    -- Apply `coeff_inv_one_sub_X_mul` over any finset `S : Finset (Fin k)`!
    have hprod_mul : ∀ (S : Finset (Fin k)) (e : Fin k →₀ ℕ),
        MvPowerSeries.coeff e ((∏ i ∈ S, (mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ))⁻¹) * gogSeries k m) =
        ∑ f ∈ Fintype.piFinset (fun i : Fin k => if i ∈ S then Finset.range (e i + 1) else {e i}),
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm f) (gogSeries k m) := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro e
        simp only [Finset.prod_empty, one_mul, Finset.notMem_empty, ↓reduceIte]
        have hsing : Fintype.piFinset (fun i : Fin k => ({e i} : Finset ℕ)) = {fun i => e i} := by
          ext f; simp [funext_iff]
        rw [hsing, Finset.sum_singleton]
        refine congrArg (fun d => MvPowerSeries.coeff d (gogSeries k m)) ?_
        ext i; simp
      | insert a s ha ih =>
        intro e
        rw [Finset.prod_insert ha, mul_assoc, coeff_inv_one_sub_X_mul]
        simp_rw [ih]
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
        · intro ⟨t, g⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range, Fintype.mem_piFinset] at hp ⊢
          intro i
          by_cases hia : i = a
          · have hg := hp.2 a
            simp only [ha, ↓reduceIte, Finset.mem_singleton, Finsupp.coe_update,
              Function.update_self] at hg
            rw [hia]; simp [hg, hp.1]
          · have hg := hp.2 i
            simp only [Finsupp.coe_update, Function.update_of_ne hia] at hg
            simp only [Finset.mem_insert, hia, false_or]; exact hg
        · intro ⟨t₁, g₁⟩ h1 ⟨t₂, g₂⟩ h2 hEq
          dsimp only at hEq
          subst hEq
          have ht1 : g₁ a = t₁ := by
            have := (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp h1).2) a
            simpa [ha] using this
          have ht2 : g₁ a = t₂ := by
            have := (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp h2).2) a
            simpa [ha] using this
          exact Sigma.ext (ht1.symm.trans ht2) (heq_of_eq rfl)
        · intro f hf
          simp only [Fintype.mem_piFinset] at hf
          have hfa : f a ∈ Finset.range (e a + 1) := by simpa using hf a
          refine ⟨⟨f a, f⟩, Finset.mem_sigma.mpr ⟨hfa, Fintype.mem_piFinset.mpr fun i => ?_⟩, rfl⟩
          by_cases hia : i = a
          · subst hia; simp [ha]
          · have hfi := hf i
            simp only [Finset.mem_insert, hia, false_or] at hfi
            simpa [Finsupp.coe_update, Function.update_of_ne hia] using hfi
        · intro _ _; rfl
    rw [gogCoeff_of_pos hpos, hseries, hprod_mul Finset.univ]
    have hpeel_k : peelSet α k = Fintype.piFinset (fun i : Fin k => Finset.Icc 1 (α i)) := by
      ext b; simp only [peelSet, Finset.mem_filter, and_iff_left_iff_imp]
      intro _ i hi; omega
    rw [hpeel_k]
    refine Finset.sum_bij (fun f _ i => f i + 1) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Fintype.mem_piFinset, Finset.mem_univ, ↓reduceIte, Finset.mem_range] at hf
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have h1 : f i < (α i - 1) + 1 := by simpa using hf i
      have h2 := hpos i; omega
    · intro f₁ _ f₂ _ h; ext i; have := congrFun h i; omega
    · intro b hb
      simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hb
      refine ⟨fun i => b i - 1, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · simp only [Finset.mem_univ, ↓reduceIte, Finset.mem_range]
        change b i - 1 < (α i - 1) + 1
        have := hb i; omega
      · ext i; dsimp only; have := hb i; omega
    · intro f _
      have hb_pos : ∀ i : Fin k, 1 ≤ peelBound k (fun j => f j + 1) i := fun i => by
        have hnot : ¬ (k < i.val) := by omega
        simp [peelBound, hnot]
      rw [gogCoeff_of_pos hb_pos]
      refine congrArg (fun d => MvPowerSeries.coeff d (gogSeries k m)) ?_
      ext i
      have hnot : ¬ (k < i.val) := by omega
      simp [peelBound, hnot]
  -- Step 2: Downward peeling step from `s + 1` to `s` (for `s + 1 < k`, or trivial for `s + 1 ≥ k`)!
  have hpeel_step : ∀ s : ℕ, s < k →
      (∑ b ∈ peelSet α (s + 1), gogCoeff k m (peelBound (s + 1) b)) =
      (∑ b ∈ peelSet α s, gogCoeff k m (peelBound s b)) := by
    intro s hs
    by_cases hs1 : s + 1 < k
    · let r : Fin k := ⟨s, hs⟩
      let r1 : Fin k := ⟨s + 1, hs1⟩
      have hr_ne : r ≠ r1 := fun h => by have := congrArg Fin.val h; simp [r, r1] at this
      -- Group `b ∈ peelSet α (s + 1)` by its projection `b' = Function.update b r 1`!
      let baseSet : Finset (Fin k → ℕ) := (peelSet α (s + 1)).filter (fun b => b r = 1)
      have hfib_lhs :
          (∑ b ∈ peelSet α (s + 1), gogCoeff k m (peelBound (s + 1) b)) =
          ∑ b0 ∈ baseSet, ∑ t ∈ Finset.Icc 1 (α r),
            gogCoeff k m (peelBound (s + 1) (Function.update b0 r t)) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun b _ => ⟨Function.update b r 1, b r⟩) ?_ ?_ ?_ ?_
        · intro b hb
          simp only [peelSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hb
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩,
            Finset.mem_Icc.mpr (hb.1 r)⟩
          · refine Fintype.mem_piFinset.mpr fun i => ?_
            dsimp only
            by_cases hi : i = r
            · subst hi; simp [hpos r]
            · rw [Function.update_of_ne hi]; exact Finset.mem_Icc.mpr (hb.1 i)
          · intro i hi hi1
            dsimp only
            have hir : i ≠ r := fun h => by subst h; simp [r] at hi
            have hi1r : (⟨i.val + 1, hi1⟩ : Fin k) ≠ r := fun h => by
              have := congrArg Fin.val h; simp [r] at this; omega
            rw [Function.update_of_ne hi1r, Function.update_of_ne hir]
            exact hb.2 i hi hi1
        · intro b₁ _ b₂ _ h
          have h1 : Function.update b₁ r 1 = Function.update b₂ r 1 := congrArg Sigma.fst h
          have h2 : b₁ r = b₂ r := by simpa using congrArg Sigma.snd h
          ext i
          by_cases hi : i = r
          · subst hi; exact h2
          · have := congrFun h1 i; simpa [hi] using this
        · intro ⟨b0, t⟩ hp
          simp only [Finset.mem_sigma, baseSet, peelSet, Finset.mem_filter, Fintype.mem_piFinset,
            Finset.mem_Icc] at hp
          refine ⟨Function.update b0 r t, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · refine Fintype.mem_piFinset.mpr fun i => ?_
            by_cases hi : i = r
            · subst hi; simp [hp.2]
            · rw [Function.update_of_ne hi]; exact Finset.mem_Icc.mpr (hp.1.1.1 i)
          · intro i hi hi1
            have hir : i ≠ r := fun h => by subst h; simp [r] at hi
            have hi1r : (⟨i.val + 1, hi1⟩ : Fin k) ≠ r := fun h => by
              have := congrArg Fin.val h; simp [r] at this; omega
            rw [Function.update_of_ne hi1r, Function.update_of_ne hir]
            exact hp.1.1.2 i hi hi1
          · refine Sigma.ext ?_ (by simp)
            ext i; by_cases hi : i = r
            · subst hi; simp [hp.1.2]
            · simp [hi]
        · intro b _
          congr 1; ext i; by_cases hi : i = r <;> simp [hi]
      have hfib_rhs :
          (∑ b ∈ peelSet α s, gogCoeff k m (peelBound s b)) =
          ∑ b0 ∈ baseSet, ∑ t ∈ Finset.Icc (b0 r1) (α r),
            gogCoeff k m (peelBound s (Function.update b0 r t)) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun b _ => ⟨Function.update b r 1, b r⟩) ?_ ?_ ?_ ?_
        · intro b hb
          simp only [peelSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hb
          have hbr1_le : b r1 ≤ b r := hb.2 r le_rfl hs1
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩,
            Finset.mem_Icc.mpr ⟨by dsimp only; rwa [Function.update_of_ne hr_ne.symm], (hb.1 r).2⟩⟩
          · refine Fintype.mem_piFinset.mpr fun i => ?_
            dsimp only
            by_cases hi : i = r
            · subst hi; simp [hpos r]
            · rw [Function.update_of_ne hi]; exact Finset.mem_Icc.mpr (hb.1 i)
          · intro i hi hi1
            dsimp only
            have hir : i ≠ r := fun h => by subst h; simp [r] at hi
            have hi1r : (⟨i.val + 1, hi1⟩ : Fin k) ≠ r := fun h => by
              have := congrArg Fin.val h; simp [r] at this; omega
            rw [Function.update_of_ne hi1r, Function.update_of_ne hir]
            exact hb.2 i (by omega) hi1
        · intro b₁ _ b₂ _ h
          have h1 : Function.update b₁ r 1 = Function.update b₂ r 1 := congrArg Sigma.fst h
          have h2 : b₁ r = b₂ r := by simpa using congrArg Sigma.snd h
          ext i
          by_cases hi : i = r
          · subst hi; exact h2
          · have := congrFun h1 i; simpa [hi] using this
        · intro ⟨b0, t⟩ hp
          simp only [Finset.mem_sigma, baseSet, peelSet, Finset.mem_filter, Fintype.mem_piFinset,
            Finset.mem_Icc] at hp
          refine ⟨Function.update b0 r t, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · refine Fintype.mem_piFinset.mpr fun i => ?_
            by_cases hi : i = r
            · subst hi; simp only [Function.update_self, Finset.mem_Icc]
              have := (hp.1.1.1 r1).1; omega
            · rw [Function.update_of_ne hi]; exact Finset.mem_Icc.mpr (hp.1.1.1 i)
          · intro i hi hi1
            by_cases his : i.val = s
            · have hir : i = r := Fin.ext his
              have hi1r : (⟨i.val + 1, hi1⟩ : Fin k) = r1 := Fin.ext (by simp [r1, his])
              rw [hi1r, hir, Function.update_self, Function.update_of_ne hr_ne.symm]
              exact hp.2.1
            · have hir : i ≠ r := fun h => his (congrArg Fin.val h)
              have hi1r : (⟨i.val + 1, hi1⟩ : Fin k) ≠ r := fun h => by
                have := congrArg Fin.val h; simp [r] at this; omega
              rw [Function.update_of_ne hi1r, Function.update_of_ne hir]
              exact hp.1.1.2 i (by omega) hi1
          · refine Sigma.ext ?_ (by simp)
            ext i; by_cases hi : i = r
            · subst hi; simp [hp.1.2]
            · simp [hi]
        · intro b _
          congr 1; ext i; by_cases hi : i = r <;> simp [hi]
      rw [hfib_lhs, hfib_rhs]
      refine Finset.sum_congr rfl fun b0 hb0 => ?_
      simp only [baseSet, peelSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hb0
      have hb0_r1_pos : 1 ≤ b0 r1 := (hb0.1.1 r1).1
      have hb0_r1_le : b0 r1 ≤ α r := le_trans (hb0.1.1 r1).2 (hdec r r1 (show r.val ≤ r1.val by simp [r, r1]))
      -- Check if any coordinate of `peelBound (s + 1) b0` other than `r` is `0`!
      by_cases hall : ∀ i : Fin k, i ≠ r → 1 ≤ peelBound (s + 1) b0 i
      · -- Apply `gogCoeff_sum_adj` to `β = peelBound (s + 1) b0`!
        let β : Fin k → ℕ := peelBound (s + 1) b0
        have hβ_r1 : β r1 = b0 r1 := by simp [β, peelBound, r1]
        have hpeel_s1_upd : ∀ t : ℕ,
            peelBound (s + 1) (Function.update b0 r t) = Function.update β r t := by
          intro t; ext i
          by_cases hir : i = r
          · subst hir; simp [peelBound, r]
          · rw [Function.update_of_ne hir]
            dsimp only [β, peelBound]
            split_ifs with hi
            · have hi_prev : (⟨i.val - 1, by omega⟩ : Fin k) ≠ r := fun h => by
                have := congrArg Fin.val h; simp [r] at this; omega
              rw [Function.update_of_ne hir, Function.update_of_ne hi_prev]
            · rw [Function.update_of_ne hir]
        have hpeel_s_upd : ∀ t : ℕ,
            peelBound s (Function.update b0 r t) =
              Function.update (Function.update β r t) r1 (min (b0 r1) (t - 1)) := by
          intro t; ext i
          by_cases hi1 : i = r1
          · subst hi1
            simp only [peelBound, r1, Nat.lt_succ_self, ↓reduceDIte, Function.update_self]
            have hprev' : (⟨s, by omega⟩ : Fin k) = r := rfl
            rw [Function.update_of_ne hr_ne.symm]
            simp only [Nat.add_sub_cancel, hprev', Function.update_self]; rfl
          · rw [Function.update_of_ne hi1]
            by_cases hir : i = r
            · subst hir; simp [peelBound, r]
            · rw [Function.update_of_ne hir]
              have hiff : (s < i.val) ↔ (s + 1 < i.val) := by
                have hne1 : i.val ≠ s + 1 := fun h => hi1 (Fin.ext h)
                omega
              dsimp only [β, peelBound]
              by_cases hgt : s + 1 < i.val
              · rw [dite_eq_left (hiff.mpr hgt), dite_eq_left hgt]
                have hi_prev : (⟨i.val - 1, by omega⟩ : Fin k) ≠ r := fun h => by
                  have := congrArg Fin.val h; simp [r] at this; omega
                rw [Function.update_of_ne hir, Function.update_of_ne hi_prev]
              · rw [dite_eq_right (fun h => hgt (hiff.mp h)), dite_eq_right hgt, Function.update_of_ne hir]
        simp_rw [hpeel_s1_upd, hpeel_s_upd]
        -- Split `Icc 1 (α r)` at `b0 r1`, and `Icc (b0 r1) (α r)` at `b0 r1`!
        have hsplit1 : Finset.Icc 1 (α r) = Finset.Icc 1 (b0 r1) ∪ Finset.Icc (b0 r1 + 1) (α r) := by
          ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj1 : Disjoint (Finset.Icc 1 (b0 r1)) (Finset.Icc (b0 r1 + 1) (α r)) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
        have hsplit2 : Finset.Icc (b0 r1) (α r) = insert (b0 r1) (Finset.Icc (b0 r1 + 1) (α r)) := by
          ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnotmem2 : b0 r1 ∉ Finset.Icc (b0 r1 + 1) (α r) := by simp
        rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_insert hnotmem2]
        congr 1
        · have hadj := gogCoeff_sum_adj m r hs1 β hall
          have hr1_eq : (⟨r.val + 1, hs1⟩ : Fin k) = r1 := rfl
          dsimp only at hadj
          rw [hr1_eq, hβ_r1] at hadj
          have hmin0 : min (b0 r1) (b0 r1 - 1) = b0 r1 - 1 := min_eq_right (by omega)
          rw [hmin0]; exact hadj
        · refine Finset.sum_congr rfl fun t ht => ?_
          simp only [Finset.mem_Icc] at ht
          have hmin : min (b0 r1) (t - 1) = b0 r1 := min_eq_left (by omega)
          rw [hmin]
          congr 1; ext i
          by_cases hi1 : i = r1
          · subst hi1; simp [hβ_r1, hr_ne.symm]
          · simp [hi1]
      · -- Some `i ≠ r` already has `peelBound (s + 1) b0 i = 0`, so EVERY term on BOTH sides is `0`!
        push Not at hall
        rcases hall with ⟨i0, hi0_ne, hi0_zero⟩
        have hi0_eq : peelBound (s + 1) b0 i0 = 0 := by omega
        have hi0_gt : s + 1 < i0.val := by
          by_contra hnot
          simp only [peelBound, hnot, ↓reduceDIte] at hi0_eq
          have := (hb0.1.1 i0).1; omega
        have hi0_prev : (⟨i0.val - 1, by omega⟩ : Fin k) ≠ r := fun h => by
          have := congrArg Fin.val h; simp [r] at this; omega
        have hlhs0 : ∀ t ∈ Finset.Icc 1 (α r),
            gogCoeff k m (peelBound (s + 1) (Function.update b0 r t)) = 0 := fun t _ => by
          apply gogCoeff_of_zero (i := i0)
          simp only [peelBound, hi0_gt, ↓reduceDIte] at hi0_eq ⊢
          rw [Function.update_of_ne hi0_ne, Function.update_of_ne hi0_prev]
          exact hi0_eq
        have hrhs0 : ∀ t ∈ Finset.Icc (b0 r1) (α r),
            gogCoeff k m (peelBound s (Function.update b0 r t)) = 0 := fun t _ => by
          apply gogCoeff_of_zero (i := i0)
          have hi0_gt' : s < i0.val := by omega
          simp only [peelBound, hi0_gt, ↓reduceDIte] at hi0_eq
          simp only [peelBound, hi0_gt', ↓reduceDIte]
          rw [Function.update_of_ne hi0_ne, Function.update_of_ne hi0_prev]
          exact hi0_eq
        rw [Finset.sum_eq_zero hlhs0, Finset.sum_eq_zero hrhs0]
    · -- `s + 1 = k`: `peelSet α (s + 1) = peelSet α s` and `peelBound (s + 1) = peelBound s`!
      have hset : peelSet α (s + 1) = peelSet α s := by
        ext b; simp only [peelSet, Finset.mem_filter]
        refine and_congr_right fun _ => ⟨fun h i hi hi1 => h i (by omega) hi1, fun h i hi hi1 => h i (by omega) hi1⟩
      rw [hset]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1; ext i
      have h1 : ¬ (s + 1 < i.val) := by omega
      have h2 : ¬ (s < i.val) := by omega
      simp [peelBound, h1, h2]
  -- Step 3: Chain `hpeel_step` from `k` down to `0`!
  have hchain : ∀ d : ℕ, d ≤ k →
      (∑ b ∈ peelSet α k, gogCoeff k m (peelBound k b)) =
      (∑ b ∈ peelSet α (k - d), gogCoeff k m (peelBound (k - d) b)) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [ih (by omega)]
      have heq : k - d = (k - (d + 1)) + 1 := by omega
      rw [heq]
      exact hpeel_step (k - (d + 1)) (by omega)
  rw [hstart, hchain k le_rfl, Nat.sub_self]
  have hset0 : peelSet α 0 = weaklyDecrSet α := by
    ext b; simp only [peelSet, weaklyDecrSet, Finset.mem_filter]
    refine and_congr_right fun _ => ⟨?_, fun h i _ hi1 => h i ⟨i.val + 1, hi1⟩ (by simp [Fin.le_def])⟩
    intro h i j hij
    induction hd : j.val - i.val generalizing j with
    | zero =>
      have : j = i := Fin.ext (by have : i.val ≤ j.val := hij; omega)
      rw [this]
    | succ d ih =>
      let j' : Fin k := ⟨j.val - 1, by omega⟩
      have h1 : b j ≤ b j' := by
        have hj : j = ⟨j'.val + 1, by simp [j']; have := j.isLt; omega⟩ := Fin.ext (by simp [j']; omega)
        conv_lhs => rw [hj]
        exact h j' (Nat.zero_le _) (by simp [j']; have := j.isLt; omega)
      have h2 : b j' ≤ b i := ih j' (by simp [Fin.le_def, j']; have : i.val ≤ j.val := hij; omega) (by simp [j']; omega)
      exact le_trans h1 h2
  rw [hset0]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1; ext i
  by_cases hi : i.val = 0
  · simp [peelBound, stepBound, hi]
  · have hpos_i : 0 < i.val := by omega
    simp [peelBound, stepBound, hi, hpos_i]

/-! ## Part 4: Staircase Vanishing and Staircase Evaluation -/

/-- **Staircase Vanishing (`gogCoeff_eq_zero_of_lt_staircase`)**:
If `α` is weakly decreasing and some coordinate falls below the staircase `k - i`,
then `gogCoeff k m α = 0` for every `m : ℤ`. -/
theorem gogCoeff_eq_zero_of_lt_staircase {k : ℕ} :
    ∀ (s : ℕ) (α : Fin k → ℕ), (∑ i : Fin k, α i) = s →
      WeaklyDecr α → (∃ i : Fin k, α i < k - i.val) → ∀ m : ℤ, gogCoeff k m α = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro α hs hdec hlt m
    by_cases hpos : ∀ i : Fin k, 1 ≤ α i
    · have hm : m = (m - 1) + 1 := by ring
      rw [hm, gogCoeff_add_one_eq_sum (m - 1) α hdec hpos]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb_mem := Finset.mem_filter.mp hb
      have hb_le : ∀ i, b i ≤ α i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb_mem.1 i)).2
      have hb_dec : WeaklyDecr b := hb_mem.2
      -- Find an index where `stepBound b i < α i`, or show `stepBound b` drops below staircase!
      have hsb_le : ∀ i, stepBound b i ≤ α i := fun i => le_trans (stepBound_le b i) (hb_le i)
      -- First check that `∃ j, stepBound b j < k - j.val`:
      rcases hlt with ⟨i0, hi0⟩
      have hsb_lt_stair : ∃ j : Fin k, stepBound b j < k - j.val :=
        ⟨i0, lt_of_le_of_lt (hsb_le i0) hi0⟩
      -- Next check whether `stepBound b = α`!
      by_cases heq : stepBound b = α
      · -- If `stepBound b = α`, then `α` is strictly decreasing, so `α i0 < k - i0` forces `α (k - 1) < 1`, contradiction!
        have hstrict : ∀ t : ℕ, ∀ ht : t + 1 < k, α ⟨t + 1, ht⟩ + 1 ≤ α ⟨t, by omega⟩ := by
          intro t ht
          have h1 : α ⟨t + 1, ht⟩ = stepBound b ⟨t + 1, ht⟩ := (congrFun heq _).symm
          rw [h1, stepBound_succ b ⟨t + 1, ht⟩ (by simp)]
          have hfin : (⟨(⟨t + 1, ht⟩ : Fin k).val - 1, by omega⟩ : Fin k) = ⟨t, by omega⟩ := Fin.ext (by simp)
          rw [hfin]
          have h2 : min (b ⟨t + 1, ht⟩) (b ⟨t, by omega⟩ - 1) ≤ b ⟨t, by omega⟩ - 1 := min_le_right _ _
          have h3 : b ⟨t, by omega⟩ ≤ α ⟨t, by omega⟩ := hb_le ⟨t, by omega⟩
          have h5 : 1 ≤ b ⟨t, by omega⟩ := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb_mem.1 ⟨t, by omega⟩)).1
          omega
        have hdesc : ∀ d : ℕ, ∀ h : i0.val + d < k, α ⟨i0.val + d, h⟩ + d ≤ α i0 := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ihd =>
            intro h
            have h1 := hstrict (i0.val + d) (by omega)
            have h2 := ihd (by omega)
            have hfin : (⟨i0.val + d + 1, by omega⟩ : Fin k) = ⟨i0.val + (d + 1), h⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin] at h1
            omega
        have hlast := hdesc (k - 1 - i0.val) (by have := i0.isLt; omega)
        have hlast_pos := hpos ⟨i0.val + (k - 1 - i0.val), by have := i0.isLt; omega⟩
        omega
      · -- `stepBound b ≠ α` and `stepBound b ≤ α`, so `∑ stepBound b < s`!
        have hsum_lt : (∑ i : Fin k, stepBound b i) < s := by
          rw [← hs]
          refine Finset.sum_lt_sum (fun i _ => hsb_le i) ?_
          by_contra hnot; push Not at hnot
          exact heq (funext fun i => le_antisymm (hsb_le i) (hnot i (Finset.mem_univ i)))
        exact ih _ hsum_lt (stepBound b) rfl (stepBound_weaklyDecr hb_dec) hsb_lt_stair (m - 1)
    · simp [gogCoeff, hpos]

/-- `constantCoeff (polyOmega k) = 1` for every `k : ℕ`. -/
lemma constantCoeff_polyOmega : ∀ k : ℕ, MvPolynomial.constantCoeff (polyOmega k) = 1
  | 0 => by rw [polyOmega_zero, map_one]
  | k + 1 => by
    have hcomp : (MvPolynomial.constantCoeff (σ := Fin k) (R := ℤ)).comp (evalLastZero k).toRingHom =
        MvPolynomial.constantCoeff (σ := Fin (k + 1)) (R := ℤ) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evalLastZero]
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [evalLastZero]
        · simp [evalLastZero]
    have h1 := RingHom.congr_fun hcomp (polyOmega (k + 1))
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    rw [← h1, polyOmega_eval_zero k, constantCoeff_polyOmega k]

/-- Vandermonde polynomial `∏_{i < j} (X i - X j)` in `ℚ[x_0, ..., x_{k-1}]`. -/
noncomputable def vandermondePoly (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (X i - X j)

/-- Every monomial of `vandermondePoly k` has total degree `k * (k - 1) / 2`. -/
lemma vandermondePoly_isHomogeneous (k : ℕ) :
    (vandermondePoly k).IsHomogeneous (k * (k - 1) / 2) := by
  have hlin : ∀ i j : Fin k, (X i - X j : MvPolynomial (Fin k) ℚ).IsHomogeneous 1 := fun i j =>
    (MvPolynomial.isHomogeneous_X ℚ i).sub (MvPolynomial.isHomogeneous_X ℚ j)
  have hprod : (vandermondePoly k).IsHomogeneous
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), 1) := by
    unfold vandermondePoly
    exact MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ =>
      MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ => hlin i j
  have hcard : (∑ i : Fin k, ∑ _j ∈ Finset.univ.filter (fun j : Fin k => i < j), 1) = k * (k - 1) / 2 := by
    have hinner : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => i < j)).card = k - 1 - i.val := by
      intro i
      have him : (Finset.univ.filter (fun j : Fin k => i < j)).image Fin.val = Finset.Ioo i.val k := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
        exact ⟨fun ⟨j, hj, hjm⟩ => ⟨by rw [← hjm]; exact hj, by rw [← hjm]; exact j.isLt⟩,
               fun ⟨h1, h2⟩ => ⟨⟨m, h2⟩, h1, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ioo]
      omega
    simp_rw [Finset.sum_const, smul_eq_mul, mul_one, hinner]
    clear hprod hlin hinner
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ, Nat.sub_add_eq]
      have h1 : ∀ i : Fin k, k - i.val - 1 = k - 1 - i.val := fun _ => by omega
      simp_rw [h1]
      rw [ih]
      cases k with
      | zero => simp
      | succ m =>
        have heven : 2 ∣ (m + 1) * m := by
          rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(t + t + 1) * t, by ring⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
        rcases heven with ⟨q, hq⟩
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        have hq2 : (m + 1 + 1) * (m + 1) = 2 * (m + 1 + q) := by linarith
        rw [hsub, hq, hq2]; omega
  rwa [hcard] at hprod

/-- The staircase coefficient `[∏ X_i^{k - 1 - i}] (vandermondePoly k)` equals `1`. -/
lemma vandermondePoly_staircase_coeff :
    ∀ k : ℕ, (vandermondePoly k).coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin k => k - 1 - i.val)) = 1
  | 0 => by
    have h0 : Finsupp.equivFunOnFinite.symm (fun i : Fin 0 => 0 - 1 - i.val) = 0 := by
      ext i; exact Fin.elim0 i
    rw [h0]; simp [vandermondePoly]
  | k + 1 => by
    have hsplit : vandermondePoly (k + 1) =
        (∏ j : Fin k, (X 0 - X j.succ : MvPolynomial (Fin (k + 1)) ℚ)) *
        MvPolynomial.rename Fin.succ (vandermondePoly k) := by
      unfold vandermondePoly
      rw [Fin.prod_univ_succ]
      congr 1
      · refine Finset.prod_bij (fun j hj => j.pred (by
            intro h0; subst h0
            exact Nat.not_lt_zero 0 (Finset.mem_filter.mp hj).2)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb h
          have ha' : 0 < a.val := (Finset.mem_filter.mp ha).2
          have hb' : 0 < b.val := (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val h; simp at this
          exact Fin.ext (by omega)
        · intro j _; exact ⟨j.succ, by simp [Fin.succ_pos], by simp⟩
        · intro j hj; simp
      · rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_prod]
        refine Finset.prod_bij (fun j hj => j.pred (by
            intro h0; subst h0
            exact Fin.not_lt_zero _ (Finset.mem_filter.mp hj).2)) ?_ ?_ ?_ ?_
        · intro j hj
          have hlt : i.succ < j := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : i.val + 1 < j.val := hlt
          change i.val < j.val - 1; omega
        · intro a ha b hb h
          have ha' : 0 < a.val := lt_trans (Nat.succ_pos i.val) (Finset.mem_filter.mp ha).2
          have hb' : 0 < b.val := lt_trans (Nat.succ_pos i.val) (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
        · intro j hj
          have hlt : i < j := (Finset.mem_filter.mp hj).2
          exact ⟨j.succ, by simp [hlt], by simp⟩
        · intro j hj; simp
    rw [hsplit]
    let e_tail : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin k => k - 1 - i.val)
    let e_full : Fin (k + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => k + 1 - 1 - i.val)
    have hcoeff_finSucc :
        ((∏ j : Fin k, (X 0 - X j.succ : MvPolynomial (Fin (k + 1)) ℚ)) *
          MvPolynomial.rename Fin.succ (vandermondePoly k)).coeff e_full =
        ((MvPolynomial.finSuccEquiv ℚ k
          ((∏ j : Fin k, (X 0 - X j.succ : MvPolynomial (Fin (k + 1)) ℚ)) *
            MvPolynomial.rename Fin.succ (vandermondePoly k))).coeff k).coeff e_tail := by
      have h1 := MvPolynomial.finSuccEquiv_coeff_coeff e_tail
        ((∏ j : Fin k, (X 0 - X j.succ : MvPolynomial (Fin (k + 1)) ℚ)) *
          MvPolynomial.rename Fin.succ (vandermondePoly k)) k
      have hcons : Finsupp.cons k e_tail = e_full := by
        ext i; refine Fin.cases (by simp [e_full]) (fun j => by simp [e_full, e_tail]; omega) i
      rw [hcons] at h1; exact h1.symm
    rw [hcoeff_finSucc, map_mul, map_prod]
    have hren : MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.rename Fin.succ (vandermondePoly k)) =
        Polynomial.C (vandermondePoly k) := by
      have hcomp : (MvPolynomial.finSuccEquiv ℚ k).toRingHom.comp (MvPolynomial.rename Fin.succ).toRingHom =
          Polynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [finSuccEquiv_C_eq]
        · intro i; simp [MvPolynomial.finSuccEquiv_X_succ]
      exact RingHom.congr_fun hcomp (vandermondePoly k)
    rw [hren, Polynomial.coeff_mul_C]
    have hlead : (∏ j : Fin k, MvPolynomial.finSuccEquiv ℚ k (X 0 - X j.succ : MvPolynomial (Fin (k + 1)) ℚ)).coeff k = 1 := by
      have hmon : ∀ j : Fin k,
          MvPolynomial.finSuccEquiv ℚ k (X 0 - X j.succ : MvPolynomial (Fin (k + 1)) ℚ) =
          Polynomial.X - Polynomial.C (X j : MvPolynomial (Fin k) ℚ) := fun j => by
        simp [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
      simp_rw [hmon]
      have hmonic : (∏ j : Fin k, (Polynomial.X - Polynomial.C (X j : MvPolynomial (Fin k) ℚ))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
      have hdeg : (∏ j : Fin k, (Polynomial.X - Polynomial.C (X j : MvPolynomial (Fin k) ℚ))).natDegree = k := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
        simp
      simpa only [hdeg] using hmonic.coeff_natDegree
    rw [hlead, one_mul]
    exact vandermondePoly_staircase_coeff k

/-- **Staircase Evaluation (`gogCoeff_staircase_eq_one`)**:
For every `k : ℕ` and `m : ℤ`, `gogCoeff k m (fun i => k - i.val) = 1`. -/
theorem gogCoeff_staircase_eq_one (k : ℕ) (m : ℤ) :
    gogCoeff k m (fun i => k - i.val) = 1 := by
  have hpos : ∀ i : Fin k, 1 ≤ k - i.val := fun i => by have := i.isLt; omega
  rw [gogCoeff_of_pos hpos]
  let deltaUnit : MvPolynomial (Fin k) ℚ :=
    (∏ i : Fin k, (1 - 2 * X i)) *
    ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (1 - X i - X j)
  have hdelta_fac : MvPolynomial.map (Int.castRingHom ℚ) (polyDelta k) =
      vandermondePoly k * deltaUnit := by
    unfold polyDelta vandermondePoly deltaUnit
    simp only [map_mul, map_prod, map_sub, map_one, map_ofNat, MvPolynomial.map_X, zVar]
    rw [mul_left_comm]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by ring
  let S_unit : MvPowerSeries (Fin k) ℚ :=
    mvPolyToPS deltaUnit *
    mvPolyToPS (MvPolynomial.map (Int.castRingHom ℚ) (evalZ (polyOmega k))) *
    (∏ i : Fin k, psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(m + (i.val : ℤ) + 1))) *
    (mvPolyToPS (gogPairPoly k))⁻¹
  have hS_cc : MvPowerSeries.constantCoeff S_unit = 1 := by
    have hcc_du : MvPolynomial.constantCoeff deltaUnit = 1 := by
      simp [deltaUnit, map_mul, map_prod, map_sub, map_one]
    have hcc_om : MvPolynomial.constantCoeff (MvPolynomial.map (Int.castRingHom ℚ) (evalZ (polyOmega k))) = 1 := by
      have h1 : MvPolynomial.constantCoeff (evalZ (polyOmega k)) = MvPolynomial.constantCoeff (polyOmega k) := by
        have hcomp : (MvPolynomial.constantCoeff (σ := Fin k) (R := ℤ)).comp (evalZ (R := ℤ) (k := k)).toRingHom =
            MvPolynomial.constantCoeff (σ := Fin k) (R := ℤ) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [evalZ]
          · intro i; simp [evalZ, zVar]
        exact RingHom.congr_fun hcomp (polyOmega k)
      rw [MvPolynomial.constantCoeff_map, h1, constantCoeff_polyOmega k, map_one]
    have hcc_single : MvPowerSeries.constantCoeff
        (∏ i : Fin k, psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(m + (i.val : ℤ) + 1))) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [psZPow_constantCoeff, mvPolyToPS_constantCoeff]
      simp
    have hcc_pair : MvPowerSeries.constantCoeff (mvPolyToPS (gogPairPoly k))⁻¹ = 1 := by
      rw [MvPowerSeries.constantCoeff_inv, mvPolyToPS_constantCoeff, gogPairPoly_cc, inv_one]
    dsimp only [S_unit]
    rw [map_mul, map_mul, map_mul, mvPolyToPS_constantCoeff, mvPolyToPS_constantCoeff,
      hcc_du, hcc_om, hcc_single, hcc_pair]
    norm_num
  have hfac : gogSeries k m = mvPolyToPS (vandermondePoly k) * S_unit := by
    unfold gogSeries S_unit
    rw [polyPhi_eq_delta_mul_omega k, map_mul, hdelta_fac, map_mul, map_mul]; ring
  rw [hfac, MvPowerSeries.coeff_mul]
  let e_stair : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin k => k - 1 - i.val)
  have he_eq : Finsupp.equivFunOnFinite.symm (fun i : Fin k => k - i.val - 1) = e_stair := by
    ext i; dsimp only [e_stair]
    change k - i.val - 1 = k - 1 - i.val; omega
  rw [he_eq]
  have hsum_deg : e_stair.sum (fun _ n => n) = k * (k - 1) / 2 := by
    have h1 : e_stair.sum (fun _ n => n) = ∑ i : Fin k, (k - 1 - i.val) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun i _ => by simp [e_stair]
    rw [h1]
    clear h1 e_stair he_eq hfac hS_cc S_unit hdelta_fac deltaUnit hpos
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ, Nat.sub_add_eq]
      have h1 : ∀ i : Fin k, k - i.val - 1 = k - 1 - i.val := fun _ => by omega
      simp_rw [h1]
      rw [ih]
      cases k with
      | zero => simp
      | succ m =>
        have heven : 2 ∣ (m + 1) * m := by
          rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(t + t + 1) * t, by ring⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
        rcases heven with ⟨q, hq⟩
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        have hq2 : (m + 1 + 1) * (m + 1) = 2 * (m + 1 + q) := by linarith
        rw [hsub, hq, hq2]; omega
  rw [Finset.sum_eq_single (e_stair, (0 : Fin k →₀ ℕ))]
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hS_cc, mul_one]
    change (vandermondePoly k).coeff e_stair = 1
    exact vandermondePoly_staircase_coeff k
  · intro ⟨a, b⟩ hab hne
    have hab_eq : a + b = e_stair := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases ha : MvPowerSeries.coeff a (mvPolyToPS (vandermondePoly k)) = 0
    · rw [ha, zero_mul]
    · exfalso
      have ha_poly : (vandermondePoly k).coeff a ≠ 0 := ha
      have hdeg_a : a.sum (fun _ n => n) = k * (k - 1) / 2 := by
        simpa [Finsupp.weight_apply] using vandermondePoly_isHomogeneous k ha_poly
      have hsum_add : a.sum (fun _ n => n) + b.sum (fun _ n => n) = e_stair.sum (fun _ n => n) := by
        rw [← hab_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      have hb_sum : b.sum (fun _ n => n) = 0 := by omega
      have hb0 : b = 0 := by
        ext i
        have hle : b i ≤ b.sum (fun _ n => n) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (f := fun j => b j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h0i : (0 : Fin k →₀ ℕ) i = 0 := rfl
        omega
      subst hb0
      rw [add_zero] at hab_eq
      exact hne (Prod.ext hab_eq rfl)
  · intro hnot
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero e_stair)) hnot

/-! ## Part 5: Combinatorial Recurrence Bijections for `BoundedGog` -/

/-- Extensionality helper directly on `mkGogCell` coordinates. -/
lemma mkGogCell_ext {n k : ℕ} {r₁ c₁ r₂ c₂ : ℕ} {hr₁ hc₁ h₁ hr₂ hc₂ h₂}
    (hr : r₁ = r₂) (hc : c₁ = c₂) :
    mkGogCell (n := n) (k := k) r₁ c₁ hr₁ hc₁ h₁ = mkGogCell r₂ c₂ hr₂ hc₂ h₂ :=
  gogCell_ext hr hc

/-- Terminal (bottom-right anti-diagonal) entries `a_i = g(n - k + i, k - 1 - i)` of an `(n, k)`-Gog trapezoid. -/
def termEntry {n k : ℕ} (hkn : k ≤ n) (g : GogTrapezoid n k) (i : Fin k) : ℕ :=
  g.entry (mkGogCell (n - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega))

lemma termEntry_weaklyDecr {n k : ℕ} (hkn : k ≤ n) (g : GogTrapezoid n k) :
    WeaklyDecr (termEntry hkn g) := by
  intro i j hij
  induction hd : j.val - i.val generalizing j with
  | zero =>
    have : j = i := Fin.ext (by have : i.val ≤ j.val := hij; omega)
    rw [this]
  | succ d ih =>
    let j' : Fin k := ⟨j.val - 1, by omega⟩
    have hj'_val : j'.val = j.val - 1 := rfl
    have hstep : termEntry hkn g j ≤ termEntry hkn g j' := by
      have hdiag := g.diag_le (n - k + j'.val) (k - 1 - j.val)
        (by omega) (by omega) (by omega) (by omega)
      have hc1 : mkGogCell (n := n) (k := k) (n - k + j'.val + 1) (k - 1 - j.val) (by omega) (by omega) (by omega) =
          mkGogCell (n - k + j.val) (k - 1 - j.val) (by omega) (by omega) (by omega) :=
        mkGogCell_ext (by omega) rfl
      have hc2 : mkGogCell (n := n) (k := k) (n - k + j'.val) (k - 1 - j.val + 1) (by omega) (by omega) (by omega) =
          mkGogCell (n - k + j'.val) (k - 1 - j'.val) (by omega) (by omega) (by omega) :=
        mkGogCell_ext rfl (by omega)
      rw [hc1, hc2] at hdiag
      exact hdiag
    have hprev := ih j' (show i.val ≤ j'.val by have : i.val ≤ j.val := hij; omega) (by omega)
    exact le_trans hstep hprev

/-- Terminal-bounded `(n, k)`-Gog trapezoids with `termEntry g i ≤ α i` for all `i : Fin k`. -/
abbrev BoundedGog (n k : ℕ) (hkn : k ≤ n) (α : Fin k → ℕ) :=
  { g : GogTrapezoid n k // ∀ i : Fin k, termEntry hkn g i ≤ α i }

/-- Row `0` of a `(k, k)`-Gog trapezoid is forced to be `(1, 2, ..., k)`. -/
lemma gogTriangle_row0 {k : ℕ} (g : GogTrapezoid k k) (c : Fin k) :
    g.entry (mkGogCell 0 c.val (by have := c.isLt; omega) c.isLt (by simp)) = c.val + 1 := by
  have hge := gogTrapezoid_ge_col_add_one g (mkGogCell 0 c.val (by have := c.isLt; omega) c.isLt (by simp))
  have hle := gogTrapezoid_le_add_one le_rfl g (mkGogCell 0 c.val (by have := c.isLt; omega) c.isLt (by simp))
  dsimp only [mkGogCell] at hge hle ⊢
  omega

/-- Moving up-right along an anti-diagonal weakly increases entries of a Gog trapezoid. -/
lemma gogTrapezoid_le_antiDiag {n k : ℕ} (g : GogTrapezoid n k) :
    ∀ (d r c : ℕ) (hr : r < n) (hc : c < k) (hrc : r + c < n)
      (hr' : r - d < n) (hc' : c + d < k) (hrc' : (r - d) + (c + d) < n),
      d ≤ r →
      g.entry (mkGogCell r c hr hc hrc) ≤ g.entry (mkGogCell (r - d) (c + d) hr' hc' hrc') := by
  intro d
  induction d with
  | zero =>
    intro r c hr hc hrc hr' hc' hrc' _
    have hcell : mkGogCell r c hr hc hrc = mkGogCell (r - 0) (c + 0) hr' hc' hrc' :=
      mkGogCell_ext (by omega) (by omega)
    rw [hcell]
  | succ d ih =>
    intro r c hr hc hrc hr' hc' hrc' hdr
    have h1 := g.diag_le (r - 1) c (by omega) (by omega) (by omega) (by omega)
    have hcell : mkGogCell (r - 1 + 1) c (by omega) hc (by omega) = mkGogCell r c hr hc hrc :=
      mkGogCell_ext (by omega) rfl
    rw [hcell] at h1
    have h2 := ih (r - 1) (c + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hcell2 : mkGogCell (r - 1 - d) (c + 1 + d) (by omega) (by omega) (by omega) =
        mkGogCell (r - (d + 1)) (c + (d + 1)) hr' hc' hrc' :=
      mkGogCell_ext (by omega) (by omega)
    rw [hcell2] at h2
    exact le_trans h1 h2

lemma gogTrapezoid_row_mono {n k : ℕ} (g : GogTrapezoid n k) :
    ∀ (d r c : ℕ) (hr : r < n) (hc : c < k) (hrc : r + c < n)
      (hc' : c + d < k) (hrc' : r + (c + d) < n),
      g.entry (mkGogCell r c hr hc hrc) ≤ g.entry (mkGogCell r (c + d) hr hc' hrc') := by
  intro d
  induction d with
  | zero =>
    intro r c hr hc hrc hc' hrc'
    have hcell : mkGogCell r c hr hc hrc = mkGogCell r (c + 0) hr hc' hrc' :=
      mkGogCell_ext rfl (by omega)
    rw [hcell]
  | succ d ih =>
    intro r c hr hc hrc hc' hrc'
    have h1 := ih r c hr hc hrc (by omega) (by omega)
    have h2 := le_of_lt (g.row_lt r (c + d) hr hc' (by omega) hrc')
    exact le_trans h1 h2

lemma gogTrapezoid_col_mono {n k : ℕ} (g : GogTrapezoid n k) :
    ∀ (d r c : ℕ) (hr : r < n) (hc : c < k) (hrc : r + c < n)
      (hr' : r + d < n) (hrc' : (r + d) + c < n),
      g.entry (mkGogCell r c hr hc hrc) ≤ g.entry (mkGogCell (r + d) c hr' hc hrc') := by
  intro d
  induction d with
  | zero =>
    intro r c hr hc hrc hr' hrc'
    have hcell : mkGogCell r c hr hc hrc = mkGogCell (r + 0) c hr' hc hrc' :=
      mkGogCell_ext (by omega) rfl
    rw [hcell]
  | succ d ih =>
    intro r c hr hc hrc hr' hrc'
    have h1 := ih r c hr hc hrc (by omega) (by omega)
    have h2 := g.col_le (r + d) c hr' hc (by omega) hrc'
    exact le_trans h1 h2

/-- Prepending row `0 = (1, ..., k + 1)` gives a bijection between `BoundedGog k k` and
`BoundedGog (k + 1) (k + 1)` whenever `c 0 = k + 1` and `c 1 ≤ k`. -/
def boundedGog_prependRow0_equiv {k : ℕ} (c : Fin (k + 1) → ℕ)
    (hc0 : c 0 = k + 1) (hc1 : ∀ i : Fin k, c i.succ ≤ k) :
    BoundedGog k k le_rfl (fun i => c i.succ) ≃ BoundedGog (k + 1) (k + 1) le_rfl c where
  toFun h :=
    ⟨{ entry := fun p =>
         if hr : p.1.1.val = 0 then p.1.2.val + 1
         else h.1.entry (mkGogCell (p.1.1.val - 1) p.1.2.val (by omega) (by have := p.2; omega) (by have := p.2; omega))
       pos := fun p => by split_ifs; omega; exact h.1.pos _
       le_n := fun p => by
         split_ifs
         · have := p.1.2.isLt; omega
         · have := h.1.le_n (mkGogCell (p.1.1.val - 1) p.1.2.val (by omega) (by have := p.2; omega) (by have := p.2; omega))
           omega
       row_lt := fun r j hr hj1 h1 h2 => by
         dsimp only [mkGogCell]
         split_ifs with h0
         · omega
         · exact h.1.row_lt (r - 1) j (by omega) (by omega) (by omega) (by omega)
       col_le := fun r j hr1 hj h1 h2 => by
         dsimp only [mkGogCell]
         have hr1_ne : ¬ (r + 1 = 0) := by omega
         rw [dite_eq_right hr1_ne]
         by_cases h0 : r = 0
         · rw [dite_eq_left h0]
           have hrow := gogTriangle_row0 h.1 ⟨j, by omega⟩
           have hc : mkGogCell (n := k) (k := k) (r + 1 - 1) j (by omega) (by omega) (by omega) =
               mkGogCell 0 j (by omega) (by omega) (by simp; omega) := mkGogCell_ext (by omega) rfl
           dsimp only [mkGogCell] at hc hrow
           rw [hc, hrow]
         · rw [dite_eq_right h0]
           have hc : mkGogCell (n := k) (k := k) (r + 1 - 1) j (by omega) (by omega) (by omega) =
               mkGogCell ((r - 1) + 1) j (by omega) (by omega) (by omega) := mkGogCell_ext (by omega) rfl
           dsimp only [mkGogCell] at hc
           rw [hc]
           exact h.1.col_le (r - 1) j (by omega) (by omega) (by omega) (by omega)
       diag_le := fun r j hr1 hj1 h1 h2 => by
         dsimp only [mkGogCell]
         have hr1_ne : ¬ (r + 1 = 0) := by omega
         rw [dite_eq_right hr1_ne]
         by_cases h0 : r = 0
         · rw [dite_eq_left h0]
           have hrow := gogTriangle_row0 h.1 ⟨j, by omega⟩
           have hc : mkGogCell (n := k) (k := k) (r + 1 - 1) j (by omega) (by omega) (by omega) =
               mkGogCell 0 j (by omega) (by omega) (by simp; omega) := mkGogCell_ext (by omega) rfl
           dsimp only [mkGogCell] at hc hrow
           rw [hc, hrow]; omega
         · rw [dite_eq_right h0]
           have hc : mkGogCell (n := k) (k := k) (r + 1 - 1) j (by omega) (by omega) (by omega) =
               mkGogCell ((r - 1) + 1) j (by omega) (by omega) (by omega) := mkGogCell_ext (by omega) rfl
           dsimp only [mkGogCell] at hc
           rw [hc]
           exact h.1.diag_le (r - 1) j (by omega) (by omega) (by omega) (by omega)
       right_cap := fun r hr hk1 h => by
         dsimp only [mkGogCell]
         split_ifs with h0
         · omega
         · omega },
     fun i => by
       refine Fin.cases ?_ (fun j => ?_) i
       · simp only [termEntry, Nat.sub_self, zero_add, Fin.val_zero, ↓reduceDIte, hc0]
         omega
       · simp only [termEntry, mkGogCell, Nat.sub_self, zero_add, Fin.val_succ, Nat.add_eq_zero_iff,
           one_ne_zero, and_false, ↓reduceDIte]
         have hcell : mkGogCell (n := k) (k := k) (j.val + 1 - 1) (k + 1 - 1 - (j.val + 1)) (by omega) (by omega) (by omega) =
             mkGogCell (k - k + j.val) (k - 1 - j.val) (by omega) (by omega) (by omega) :=
           mkGogCell_ext (by omega) (by omega)
         have h2 := h.2 j
         dsimp only [termEntry, mkGogCell] at h2 hcell
         rw [hcell]
         exact h2⟩
  invFun g :=
    ⟨{ entry := fun p =>
         g.1.entry (mkGogCell (p.1.1.val + 1) p.1.2.val (by omega) (by omega) (by have := p.2; omega))
       pos := fun p => g.1.pos _
       le_n := fun p => by
         have hkpos : 0 < k := by have := p.1.1.isLt; omega
         have h1 := gogTrapezoid_le_antiDiag g.1 p.1.1.val (p.1.1.val + 1) p.1.2.val
           (by omega) (by omega) (by have := p.2; omega) (by omega) (by have := p.2; omega) (by have := p.2; omega) (by omega)
         have h2 := gogTrapezoid_row_mono g.1 (k - 1 - (p.1.2.val + p.1.1.val)) 1 (p.1.2.val + p.1.1.val)
           (by omega) (by have := p.2; omega) (by have := p.2; omega)
           (by have := p.2; omega) (by have := p.2; omega)
         have hcell1 : mkGogCell (n := k + 1) (k := k + 1) (p.1.1.val + 1 - p.1.1.val) (p.1.2.val + p.1.1.val)
             (by omega) (by have := p.2; omega) (by have := p.2; omega) =
             mkGogCell 1 (p.1.2.val + p.1.1.val) (by omega) (by have := p.2; omega) (by have := p.2; omega) :=
           mkGogCell_ext (by omega) rfl
         let z0 : Fin k := ⟨0, hkpos⟩
         have hcell2 : mkGogCell (n := k + 1) (k := k + 1) 1 (p.1.2.val + p.1.1.val + (k - 1 - (p.1.2.val + p.1.1.val)))
             (by omega) (by have := p.2; omega) (by have := p.2; omega) =
             mkGogCell ((k + 1) - (k + 1) + z0.succ.val) ((k + 1) - 1 - z0.succ.val)
             (by omega) (by omega) (by omega) :=
           mkGogCell_ext (by simp [z0]) (by simp [z0]; have := p.2; omega)
         have h3 := g.2 z0.succ
         have h4 := hc1 z0
         rw [hcell1] at h1
         rw [hcell2] at h2
         exact le_trans (le_trans h1 h2) (le_trans h3 h4)
       row_lt := fun r j hr hj1 h1 h2 => g.1.row_lt (r + 1) j (by omega) (by omega) (by omega) (by omega)
       col_le := fun r j hr1 hj h1 h2 => g.1.col_le (r + 1) j (by omega) (by omega) (by omega) (by omega)
       diag_le := fun r j hr1 hj1 h1 h2 => g.1.diag_le (r + 1) j (by omega) (by omega) (by omega) (by omega)
       right_cap := fun r hr hk0 h => by
         have hr0 : r = 0 := by omega
         subst hr0
         have hcell : mkGogCell (n := k + 1) (k := k + 1) 1 (k - 1) (by omega) (by omega) (by omega) =
             mkGogCell ((k + 1) - (k + 1) + (⟨0, hk0⟩ : Fin k).succ.val)
               ((k + 1) - 1 - (⟨0, hk0⟩ : Fin k).succ.val) (by omega) (by omega) (by omega) :=
           mkGogCell_ext (by simp) (by simp)
         have h3 := g.2 (⟨0, hk0⟩ : Fin k).succ
         have h4 := hc1 ⟨0, hk0⟩
         dsimp only [termEntry] at h3
         rw [hcell]
         exact le_trans (le_trans h3 h4) (by omega) },
     fun j => by
       have hcell : mkGogCell (n := k + 1) (k := k + 1) (k - k + j.val + 1) (k - 1 - j.val) (by omega) (by omega) (by omega) =
           mkGogCell ((k + 1) - (k + 1) + j.succ.val) ((k + 1) - 1 - j.succ.val) (by omega) (by omega) (by omega) :=
         mkGogCell_ext (by simp) (by simp; omega)
       have h2 := g.2 j.succ
       dsimp only [termEntry] at h2 ⊢
       rw [hcell]
       exact h2⟩
  left_inv h := by
    apply Subtype.ext; ext ⟨⟨r, j⟩, hrj⟩
    simp only [mkGogCell, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
    exact congrArg h.1.entry (gogCell_ext (by simp) rfl)
  right_inv g := by
    apply Subtype.ext; ext ⟨⟨r, j⟩, hrj⟩
    dsimp only
    split_ifs with hr0
    · have hcell : (⟨(r, j), hrj⟩ : GogCell (k + 1) (k + 1)) =
          mkGogCell 0 j.val (Nat.succ_pos k) j.isLt (by have := j.isLt; omega) :=
        gogCell_ext hr0 rfl
      rw [hcell, gogTriangle_row0 g.1 j]
    · exact congrArg g.1.entry (gogCell_ext (by dsimp only [mkGogCell]; omega) rfl)

/-- Fiberwise decomposition of `BoundedGog n k hkn α` by its terminal anti-diagonal `b ∈ weaklyDecrSet α`. -/
lemma card_boundedGog_eq_sum_fiber {n k : ℕ} (hkn : k ≤ n) (α : Fin k → ℕ) :
    Fintype.card (BoundedGog n k hkn α) =
      ∑ b ∈ weaklyDecrSet α, Fintype.card { g : GogTrapezoid n k // termEntry hkn g = b } := by
  classical
  have h1 := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (BoundedGog n k hkn α)))
    (t := weaklyDecrSet α)
    (f := fun g => termEntry hkn g.1)
    (fun g _ => by
      dsimp only
      exact Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨by dsimp only [termEntry]; exact g.1.pos _, g.2 i⟩,
         termEntry_weaklyDecr hkn g.1⟩)
  rw [Finset.card_univ] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb_le : ∀ i : Fin k, b i ≤ α i := fun i =>
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hb).1 i)).2
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨g, hg⟩ => ⟨g.1, (Finset.mem_filter.mp hg).2⟩
      invFun := fun ⟨g, hg⟩ => ⟨⟨g, fun i => by rw [hg]; exact hb_le i⟩, by simp [hg]⟩
      left_inv := fun ⟨g, _⟩ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun ⟨g, _⟩ => Subtype.ext rfl }

/-- Non-dependent fiber bijection for `n = k = k' + 1` when `b 0 = k' + 1`. -/
def fiberGog_base_equiv {k' : ℕ} (b : Fin (k' + 1) → ℕ)
    (hb_pos : ∀ i, 1 ≤ b i) (hb_dec : WeaklyDecr b) (hb0 : b 0 = k' + 1) :
    { g : GogTrapezoid (k' + 1) (k' + 1) // termEntry le_rfl g = b } ≃
      BoundedGog k' k' le_rfl (fun i => stepBound b i.succ) where
  toFun g :=
    ⟨{ entry := fun p => g.1.entry (mkGogCell p.1.1.val p.1.2.val (by omega) (by omega) (by have := p.2; omega))
       pos := fun p => g.1.pos _
       le_n := fun p => by
         have h1 := gogTrapezoid_le_antiDiag g.1 p.1.1.val p.1.1.val p.1.2.val
           (by omega) (by omega) (by have := p.2; omega) (by omega) (by have := p.2; omega) (by have := p.2; omega) le_rfl
         have hcell : mkGogCell (n := k' + 1) (k := k' + 1) (p.1.1.val - p.1.1.val) (p.1.2.val + p.1.1.val)
             (by omega) (by have := p.2; omega) (by have := p.2; omega) =
             mkGogCell 0 (p.1.2.val + p.1.1.val) (Nat.succ_pos k') (by have := p.2; omega) (by simp; have := p.2; omega) :=
           mkGogCell_ext (by omega) rfl
         rw [hcell, gogTriangle_row0 g.1 ⟨p.1.2.val + p.1.1.val, by have := p.2; omega⟩] at h1
         dsimp only at h1; have := p.2; omega
       row_lt := fun r j hr hj1 h1 h2 => g.1.row_lt r j (by omega) (by omega) (by omega) (by omega)
       col_le := fun r j hr1 hj h1 h2 => g.1.col_le r j (by omega) (by omega) (by omega) (by omega)
       diag_le := fun r j hr1 hj1 h1 h2 => g.1.diag_le r j (by omega) (by omega) (by omega) (by omega)
       right_cap := fun r hr hk' h => by
         have hr0 : r = 0 := by omega
         subst hr0
         have hc : mkGogCell (n := k' + 1) (k := k' + 1) 0 (k' - 1) (by omega) (by omega) (by omega) =
             mkGogCell 0 (k' - 1) (Nat.succ_pos k') (by omega) (by omega) := mkGogCell_ext rfl rfl
         rw [hc, gogTriangle_row0 g.1 ⟨k' - 1, by omega⟩]; dsimp only; omega },
     fun i => by
       dsimp only
       rw [stepBound_succ b i.succ (by simp)]
       refine le_min ?_ ?_
       · have hg2 := congrFun g.2 i.succ
         rw [← hg2]
         have hcol := g.1.col_le i.val (k' - 1 - i.val) (by omega) (by omega) (by omega) (by omega)
         have hc1 : mkGogCell (n := k' + 1) (k := k' + 1) i.val (k' - 1 - i.val) (by omega) (by omega) (by omega) =
             mkGogCell (k' - k' + i.val) (k' - 1 - i.val) (by omega) (by omega) (by omega) :=
           mkGogCell_ext (by omega) rfl
         have hc2 : mkGogCell (n := k' + 1) (k := k' + 1) (i.val + 1) (k' - 1 - i.val) (by omega) (by omega) (by omega) =
             mkGogCell ((k' + 1) - (k' + 1) + i.succ.val) ((k' + 1) - 1 - i.succ.val) (by omega) (by omega) (by omega) :=
           mkGogCell_ext (by simp) (by simp; omega)
         rw [hc1, hc2] at hcol; exact hcol
       · have hg2 := congrFun g.2 ⟨i.succ.val - 1, by omega⟩
         rw [← hg2]
         have hrow := g.1.row_lt i.val (k' - 1 - i.val) (by omega) (by omega) (by omega) (by omega)
         have hc1 : mkGogCell (n := k' + 1) (k := k' + 1) i.val (k' - 1 - i.val) (by omega) (by omega) (by omega) =
             mkGogCell (k' - k' + i.val) (k' - 1 - i.val) (by omega) (by omega) (by omega) :=
           mkGogCell_ext (by omega) rfl
         have hc2 : mkGogCell (n := k' + 1) (k := k' + 1) i.val (k' - 1 - i.val + 1) (by omega) (by omega) (by omega) =
             mkGogCell ((k' + 1) - (k' + 1) + (⟨i.succ.val - 1, by omega⟩ : Fin (k' + 1)).val)
               ((k' + 1) - 1 - (⟨i.succ.val - 1, by omega⟩ : Fin (k' + 1)).val) (by omega) (by omega) (by omega) :=
           mkGogCell_ext (by simp) (by simp; omega)
         rw [hc1, hc2] at hrow; exact Nat.le_sub_one_of_lt hrow⟩
  invFun h :=
    ⟨{ entry := fun p =>
         if hsum : p.1.1.val + p.1.2.val = k' then b p.1.1
         else h.1.entry (mkGogCell p.1.1.val p.1.2.val (by have := p.2; omega) (by have := p.2; omega) (by have := p.2; omega))
       pos := fun p => by split_ifs; exact hb_pos _; exact h.1.pos _
       le_n := fun p => by
         split_ifs
         · have hle := hb_dec 0 p.1.1 (Fin.zero_le _); omega
         · have := h.1.le_n (mkGogCell p.1.1.val p.1.2.val (by have := p.2; omega) (by have := p.2; omega) (by have := p.2; omega))
           omega
       row_lt := fun r j hr hj1 h1 h2 => by
         dsimp only [mkGogCell]
         split_ifs with hs1 hs2 hs2
         · omega
         · omega
         · have hbd := h.2 ⟨r, by omega⟩
           dsimp only at hbd
           rw [stepBound_succ b (⟨r, by omega⟩ : Fin k').succ (by simp)] at hbd
           have hbd2 := le_trans hbd (min_le_right _ _)
           have hc : mkGogCell (n := k') (k := k') r j (by omega) (by omega) (by omega) =
               mkGogCell (k' - k' + (⟨r, by omega⟩ : Fin k').val) (k' - 1 - (⟨r, by omega⟩ : Fin k').val)
                 (by omega) (by omega) (by omega) := mkGogCell_ext (by simp) (by simp; omega)
           have hb_eq : b ⟨(⟨r, by omega⟩ : Fin k').succ.val - 1, by omega⟩ = b ⟨r, hr⟩ := rfl
           have hpos_b := hb_pos ⟨r, hr⟩
           dsimp only [termEntry, mkGogCell] at hbd2 hc
           rw [hc]; rw [hb_eq] at hbd2
           omega
         · exact h.1.row_lt r j (by omega) (by omega) (by omega) (by omega)
       col_le := fun r j hr1 hj h1 h2 => by
         dsimp only [mkGogCell]
         split_ifs with hs1 hs2 hs2
         · omega
         · omega
         · have hbd := h.2 ⟨r, by omega⟩
           dsimp only at hbd
           rw [stepBound_succ b (⟨r, by omega⟩ : Fin k').succ (by simp)] at hbd
           have hbd1 := le_trans hbd (min_le_left _ _)
           have hc : mkGogCell (n := k') (k := k') r j (by omega) (by omega) (by omega) =
               mkGogCell (k' - k' + (⟨r, by omega⟩ : Fin k').val) (k' - 1 - (⟨r, by omega⟩ : Fin k').val)
                 (by omega) (by omega) (by omega) := mkGogCell_ext (by simp) (by simp; omega)
           have hb_eq : b (⟨r, by omega⟩ : Fin k').succ = b ⟨r + 1, hr1⟩ := rfl
           dsimp only [termEntry, mkGogCell] at hbd1 hc
           rw [hc]; rw [hb_eq] at hbd1; exact hbd1
         · exact h.1.col_le r j (by omega) (by omega) (by omega) (by omega)
       diag_le := fun r j hr1 hj1 h1 h2 => by
         dsimp only [mkGogCell]
         split_ifs with hs1 hs2 hs2
         · exact hb_dec ⟨r, by omega⟩ ⟨r + 1, hr1⟩ (show r ≤ r + 1 by omega)
         · omega
         · omega
         · exact h.1.diag_le r j (by omega) (by omega) (by omega) (by omega)
       right_cap := fun r hr hk1 h => by
         dsimp only [mkGogCell]
         have hr0 : r = 0 := by omega
         subst hr0
         have hsum : 0 + (k' + 1 - 1) = k' := by omega
         rw [dite_eq_left hsum]
         have h0 : (⟨0, hr⟩ : Fin (k' + 1)) = 0 := rfl
         rw [h0, hb0]; omega },
     funext fun i => by
       simp only [termEntry, mkGogCell, Nat.sub_self, zero_add]
       have hsum : i.val + (k' + 1 - 1 - i.val) = k' := by have := i.isLt; omega
       rw [dite_eq_left hsum]⟩
  left_inv g := by
    apply Subtype.ext; ext ⟨⟨r, j⟩, hrj⟩
    dsimp only
    split_ifs with hsum
    · have hg2 := congrFun g.2 r
      rw [← hg2]
      have hcell : mkGogCell (n := k' + 1) (k := k' + 1) ((k' + 1) - (k' + 1) + r.val) ((k' + 1) - 1 - r.val)
          (by omega) (by omega) (by omega) = ⟨(r, j), hrj⟩ :=
        gogCell_ext (by dsimp only [mkGogCell]; omega) (by dsimp only [mkGogCell]; omega)
      dsimp only [termEntry]
      exact congrArg g.1.entry hcell
    · congr 1
  right_inv h := by
    apply Subtype.ext; ext ⟨⟨r, j⟩, hrj⟩
    dsimp only
    have hnot : ¬ (r.val + j.val = k') := by
      have : r.val + j.val < k' := hrj; omega
    rw [dite_eq_right hnot]

/-- Base-case cardinality recurrence for `n = k`:
`card (BoundedGog k k le_rfl α) = ∑ b ∈ weaklyDecrSet α, card (BoundedGog k k le_rfl (stepBound b))`. -/
lemma card_boundedGog_base_rec {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℕ)
    (hα0 : α ⟨0, hk⟩ ≤ k) :
    Fintype.card (BoundedGog k k le_rfl α) =
      ∑ b ∈ weaklyDecrSet α, Fintype.card (BoundedGog k k le_rfl (stepBound b)) := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [card_boundedGog_eq_sum_fiber le_rfl α]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_flt := Finset.mem_filter.mp hb
    have hb_icc : ∀ i, 1 ≤ b i ∧ b i ≤ α i := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb_flt.1 i)
    have hb_dec : WeaklyDecr b := hb_flt.2
    have hb0_le : b 0 ≤ k' + 1 := le_trans (hb_icc 0).2 hα0
    by_cases hb0 : b 0 = k' + 1
    · have hsb0 : stepBound b 0 = k' + 1 := by rw [stepBound_zero b 0 rfl, hb0]
      have hsb1 : ∀ i : Fin k', stepBound b i.succ ≤ k' := fun i => by
        rw [stepBound_succ b i.succ (by simp)]
        refine le_trans (min_le_right _ _) ?_
        have := hb_dec 0 ⟨i.succ.val - 1, by omega⟩ (Fin.zero_le _); omega
      exact Fintype.card_congr
        ((fiberGog_base_equiv b (fun i => (hb_icc i).1) hb_dec hb0).trans
          (boundedGog_prependRow0_equiv (stepBound b) hsb0 hsb1))
    · -- `b 0 < k' + 1`: both types are empty!
      have hlt : b 0 < k' + 1 := by omega
      have hemp1 : IsEmpty { g : GogTrapezoid (k' + 1) (k' + 1) // termEntry le_rfl g = b } :=
        ⟨fun ⟨g, hg⟩ => by
          have hrow := gogTriangle_row0 g ⟨k', Nat.lt_succ_self k'⟩
          have ht : termEntry le_rfl g 0 = k' + 1 := by
            have hcell : mkGogCell ((k' + 1) - (k' + 1) + (0 : Fin (k' + 1)).val)
                ((k' + 1) - 1 - (0 : Fin (k' + 1)).val) (by omega) (by omega) (by omega) =
                mkGogCell 0 k' (Nat.succ_pos k') (Nat.lt_succ_self k') (by simp) := mkGogCell_ext (by simp) (by simp)
            simpa [termEntry, hcell] using hrow
          have := congrFun hg 0; omega⟩
      have hemp2 : IsEmpty (BoundedGog (k' + 1) (k' + 1) le_rfl (stepBound b)) :=
        ⟨fun ⟨g, hg⟩ => by
          have hrow := gogTriangle_row0 g ⟨k', Nat.lt_succ_self k'⟩
          have ht : termEntry le_rfl g 0 = k' + 1 := by
            have hcell : mkGogCell ((k' + 1) - (k' + 1) + (0 : Fin (k' + 1)).val)
                ((k' + 1) - 1 - (0 : Fin (k' + 1)).val) (by omega) (by omega) (by omega) =
                mkGogCell 0 k' (Nat.succ_pos k') (Nat.lt_succ_self k') (by simp) := mkGogCell_ext (by simp) (by simp)
            simpa [termEntry, hcell] using hrow
          have h0 := hg 0
          rw [stepBound_zero b 0 rfl, ht] at h0; omega⟩
      simp [Fintype.card_eq_zero]

/-- At the staircase `α i = k - i`, `BoundedGog k k le_rfl α` has cardinality `1`. -/
lemma card_boundedGog_staircase (k : ℕ) :
    Fintype.card (BoundedGog k k le_rfl (fun i => k - i.val)) = 1 := by
  let g0 : BoundedGog k k le_rfl (fun i => k - i.val) :=
    ⟨{ entry := fun p => p.1.2.val + 1
       pos := fun _ => Nat.succ_pos _
       le_n := fun p => p.1.2.isLt
       row_lt := fun _ _ _ _ _ _ => by simp
       col_le := fun _ _ _ _ _ _ => by simp
       diag_le := fun _ _ _ _ _ _ => by simp
       right_cap := fun _ _ _ _ => by simp; omega },
     fun i => by simp [termEntry]; have := i.isLt; omega⟩
  have huniq : ∀ g : BoundedGog k k le_rfl (fun i => k - i.val), g = g0 := by
    intro g
    apply Subtype.ext; ext ⟨⟨r, j⟩, hrj⟩
    dsimp only at hrj
    have hge := gogTrapezoid_ge_col_add_one g.1 ⟨(r, j), hrj⟩
    have hcol := gogTrapezoid_col_mono g.1 (k - 1 - j.val - r.val) r.val j.val r.isLt j.isLt hrj (by omega) (by omega)
    have hcell : mkGogCell (n := k) (k := k) (r.val + (k - 1 - j.val - r.val)) j.val (by omega) j.isLt (by omega) =
        mkGogCell (k - k + (k - 1 - j.val)) (k - 1 - (k - 1 - j.val)) (by omega) (by omega) (by omega) :=
      mkGogCell_ext (by omega) (by omega)
    rw [hcell] at hcol
    have hbd := g.2 ⟨k - 1 - j.val, by omega⟩
    dsimp only [termEntry] at hbd
    have hcell2 : mkGogCell r.val j.val r.isLt j.isLt hrj = ⟨(r, j), hrj⟩ := gogCell_ext rfl rfl
    rw [hcell2] at hcol
    simp only [g0] at hge ⊢
    omega
  exact Fintype.card_eq_one_iff.mpr ⟨g0, huniq⟩

/-- **Base-Case Evaluation (`gogCoeff_eq_card_base`)**:
For all `k ≥ 1`, all `m : ℤ`, and all weakly decreasing `α` with `1 ≤ α i` and `α 0 ≤ k`,
`gogCoeff k m α = (Fintype.card (BoundedGog k k le_rfl α) : ℚ)`. -/
theorem gogCoeff_eq_card_base {k : ℕ} (hk : 1 ≤ k) :
    ∀ (s : ℕ) (α : Fin k → ℕ), (∑ i : Fin k, α i) = s →
      WeaklyDecr α → (∀ i : Fin k, 1 ≤ α i) → α ⟨0, hk⟩ ≤ k →
      ∀ m : ℤ, gogCoeff k m α = (Fintype.card (BoundedGog k k le_rfl α) : ℚ) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro α hs hdec hpos hα0 m
    by_cases hlt : ∃ i : Fin k, α i < k - i.val
    · rw [gogCoeff_eq_zero_of_lt_staircase s α hs hdec hlt m]
      have hemp : IsEmpty (BoundedGog k k le_rfl α) :=
        ⟨fun ⟨g, hg⟩ => by
          rcases hlt with ⟨i, hi⟩
          have hge := gogTrapezoid_ge_col_add_one g
            (mkGogCell (k - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega))
          have hbd := hg i
          dsimp only [termEntry, mkGogCell] at hge hbd
          have := i.isLt; omega⟩
      simp [Fintype.card_eq_zero]
    · push Not at hlt
      by_cases hstair : α = fun i => k - i.val
      · subst hstair
        rw [gogCoeff_staircase_eq_one k m, card_boundedGog_staircase k, Nat.cast_one]
      · have hm : m = (m - 1) + 1 := by ring
        rw [hm, gogCoeff_add_one_eq_sum (m - 1) α hdec hpos, card_boundedGog_base_rec hk α hα0,
          Nat.cast_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb_flt := Finset.mem_filter.mp hb
        have hb_le : ∀ i, b i ≤ α i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb_flt.1 i)).2
        have hb_dec : WeaklyDecr b := hb_flt.2
        have hsb_le : ∀ i, stepBound b i ≤ α i := fun i => le_trans (stepBound_le b i) (hb_le i)
        by_cases hsb_pos : ∀ i : Fin k, 1 ≤ stepBound b i
        · have hsb_ne : stepBound b ≠ α := by
            intro heq
            apply hstair
            ext i
            have hstrict : ∀ t : ℕ, ∀ ht : t + 1 < k, α ⟨t + 1, ht⟩ + 1 ≤ α ⟨t, by omega⟩ := by
              intro t ht
              have h1 : α ⟨t + 1, ht⟩ = stepBound b ⟨t + 1, ht⟩ := (congrFun heq _).symm
              rw [h1, stepBound_succ b ⟨t + 1, ht⟩ (by simp)]
              have hfin : (⟨(⟨t + 1, ht⟩ : Fin k).val - 1, by omega⟩ : Fin k) = ⟨t, by omega⟩ := Fin.ext (by simp)
              rw [hfin]
              have h2 := min_le_right (b ⟨t + 1, ht⟩) (b ⟨t, by omega⟩ - 1)
              have h3 := hb_le ⟨t, by omega⟩
              have h4 : 1 ≤ b ⟨t, by omega⟩ := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb_flt.1 ⟨t, by omega⟩)).1
              omega
            have hdesc : ∀ t : ℕ, ∀ ht : t < k, α ⟨t, ht⟩ + t ≤ α ⟨0, hk⟩ := by
              intro t
              induction t with
              | zero => intro _; simp
              | succ t iht =>
                intro ht
                have h1 := hstrict t ht
                have h2 := iht (by omega)
                omega
            have hup := hdesc i.val i.isLt
            have hfin_i : (⟨i.val, i.isLt⟩ : Fin k) = i := rfl
            rw [hfin_i] at hup
            have hlo := hlt i
            omega
          have hsum_lt : (∑ i : Fin k, stepBound b i) < s := by
            rw [← hs]
            refine Finset.sum_lt_sum (fun i _ => hsb_le i) ?_
            by_contra hnot; push Not at hnot
            exact hsb_ne (funext fun i => le_antisymm (hsb_le i) (hnot i (Finset.mem_univ i)))
          have hsb0 : stepBound b ⟨0, hk⟩ ≤ k := le_trans (hsb_le ⟨0, hk⟩) hα0
          exact ih _ hsum_lt (stepBound b) rfl (stepBound_weaklyDecr hb_dec) hsb_pos hsb0 (m - 1)
        · push Not at hsb_pos
          rcases hsb_pos with ⟨i0, hi0⟩
          have hi0_eq : stepBound b i0 = 0 := by omega
          rw [gogCoeff_of_zero hi0_eq]
          have hemp : IsEmpty (BoundedGog k k le_rfl (stepBound b)) :=
            ⟨fun ⟨g, hg⟩ => by have := g.pos (mkGogCell (k - k + i0.val) (k - 1 - i0.val) (by omega) (by omega) (by omega)); have := hg i0; dsimp only [termEntry] at this; omega⟩
          simp [Fintype.card_eq_zero]

/-- Non-dependent fiber bijection for the induction step `n -> n + 1` (`1 ≤ k ≤ n`):
deleting the bottom-right anti-diagonal `b` from an `(n + 1, k)`-Gog trapezoid gives a bijection
with `BoundedGog n k hkn (fun i => min (stepBound b i) n)`. -/
def fiberGog_step_equiv {n k : ℕ} (hkn : k ≤ n) (b : Fin k → ℕ)
    (hb_pos : ∀ i, 1 ≤ b i) (hb_le_n1 : ∀ i, b i ≤ n + 1) (hb_dec : WeaklyDecr b) :
    { g : GogTrapezoid (n + 1) k // termEntry (by omega) g = b } ≃
      BoundedGog n k hkn (fun i => min (stepBound b i) n) where
  toFun g :=
    ⟨{ entry := fun p => g.1.entry (mkGogCell p.1.1.val p.1.2.val (by omega) p.1.2.isLt (by have := p.2; omega))
       pos := fun p => g.1.pos _
       le_n := fun p => by
         have hle := gogTrapezoid_le_add_one (by omega) g.1
           (mkGogCell p.1.1.val p.1.2.val (by omega) p.1.2.isLt (by have := p.2; omega))
         have hp2 := p.2
         exact le_trans hle (by dsimp only [mkGogCell]; omega)
       row_lt := fun r j hr hj1 h1 h2 => g.1.row_lt r j (by omega) hj1 (by omega) (by omega)
       col_le := fun r j hr1 hj h1 h2 => g.1.col_le r j (by omega) hj (by omega) (by omega)
       diag_le := fun r j hr1 hj1 h1 h2 => g.1.diag_le r j (by omega) hj1 (by omega) (by omega)
       right_cap := fun r hr hk0 h => g.1.right_cap r (by omega) hk0 (by omega) },
     fun i => by
       refine le_min ?_ ?_
       · by_cases hi0 : i.val = 0
         · rw [stepBound_zero b i hi0]
           have hg2 := congrFun g.2 i
           rw [← hg2]
           have hcol := g.1.col_le (n - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega) (by omega)
           have hc2 : mkGogCell (n := n + 1) (k := k) (n - k + i.val + 1) (k - 1 - i.val) (by omega) (by omega) (by omega) =
               mkGogCell (n + 1 - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega) :=
             mkGogCell_ext (by omega) rfl
           rw [hc2] at hcol; exact hcol
         · rw [stepBound_succ b i hi0]
           refine le_min ?_ ?_
           · have hg2 := congrFun g.2 i
             rw [← hg2]
             have hcol := g.1.col_le (n - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega) (by omega)
             have hc2 : mkGogCell (n := n + 1) (k := k) (n - k + i.val + 1) (k - 1 - i.val) (by omega) (by omega) (by omega) =
                 mkGogCell (n + 1 - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega) :=
               mkGogCell_ext (by omega) rfl
             rw [hc2] at hcol; exact hcol
           · have hg2 := congrFun g.2 ⟨i.val - 1, by omega⟩
             rw [← hg2]
             have hrow := g.1.row_lt (n - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega) (by omega)
             have hc2 : mkGogCell (n := n + 1) (k := k) (n - k + i.val) (k - 1 - i.val + 1) (by omega) (by omega) (by omega) =
                 mkGogCell (n + 1 - k + (⟨i.val - 1, by omega⟩ : Fin k).val)
                   (k - 1 - (⟨i.val - 1, by omega⟩ : Fin k).val) (by omega) (by omega) (by omega) :=
               mkGogCell_ext (by simp; omega) (by simp; omega)
             rw [hc2] at hrow; exact Nat.le_sub_one_of_lt hrow
       · have hle := gogTrapezoid_le_add_one (by omega) g.1
           (mkGogCell (n - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega))
         exact le_trans hle (by dsimp only [mkGogCell]; omega)⟩
  invFun h :=
    ⟨{ entry := fun p =>
         if hsum : p.1.1.val + p.1.2.val = n then b ⟨k - 1 - p.1.2.val, by omega⟩
         else h.1.entry (mkGogCell p.1.1.val p.1.2.val (by have := p.2; omega) p.1.2.isLt (by have := p.2; omega))
       pos := fun p => by split_ifs; exact hb_pos _; exact h.1.pos _
       le_n := fun p => by
         split_ifs
         · exact hb_le_n1 _
         · have := h.1.le_n (mkGogCell p.1.1.val p.1.2.val (by have := p.2; omega) p.1.2.isLt (by have := p.2; omega))
           omega
       row_lt := fun r j hr hj1 h1 h2 => by
         dsimp only [mkGogCell]
         split_ifs with hs1 hs2 hs2
         · omega
         · omega
         · let i : Fin k := ⟨k - 1 - j, by omega⟩
           have hi_ne : i.val ≠ 0 := by simp [i]; omega
           have hbd := le_trans (h.2 i) (min_le_left _ _)
           rw [stepBound_succ b i hi_ne] at hbd
           have hbd2 := le_trans hbd (min_le_right _ _)
           have hc : mkGogCell (n := n) (k := k) r j (by omega) (by omega) (by omega) =
               mkGogCell (n - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega) :=
             mkGogCell_ext (by simp [i]; omega) (by simp [i]; omega)
           have hb_eq : b ⟨i.val - 1, by omega⟩ = b ⟨k - 1 - (j + 1), by omega⟩ := by
             exact congrArg b (Fin.ext (by simp [i]; omega))
           have hpos_b := hb_pos ⟨k - 1 - (j + 1), by omega⟩
           dsimp only [termEntry, mkGogCell] at hbd2 hc
           rw [hc]; rw [hb_eq] at hbd2; omega
         · exact h.1.row_lt r j (by omega) hj1 (by omega) (by omega)
       col_le := fun r j hr1 hj h1 h2 => by
         dsimp only [mkGogCell]
         split_ifs with hs1 hs2 hs2
         · omega
         · omega
         · let i : Fin k := ⟨k - 1 - j, by omega⟩
           have hbd := le_trans (h.2 i) (min_le_left _ _)
           have hbd1 : termEntry hkn h.1 i ≤ b i := le_trans hbd (stepBound_le b i)
           have hc : mkGogCell (n := n) (k := k) r j (by omega) hj (by omega) =
               mkGogCell (n - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega) :=
             mkGogCell_ext (by simp [i]; omega) (by simp [i]; omega)
           dsimp only [termEntry, mkGogCell] at hbd1 hc
           rw [hc]; exact hbd1
         · exact h.1.col_le r j (by omega) hj (by omega) (by omega)
       diag_le := fun r j hr1 hj1 h1 h2 => by
         dsimp only [mkGogCell]
         split_ifs with hs1 hs2 hs2
         · exact hb_dec ⟨k - 1 - (j + 1), by omega⟩ ⟨k - 1 - j, by omega⟩ (show k - 1 - (j + 1) ≤ k - 1 - j by omega)
         · omega
         · omega
         · exact h.1.diag_le r j (by omega) hj1 (by omega) (by omega)
       right_cap := fun r hr hk0 hsum0 => by
         dsimp only [mkGogCell]
         split_ifs with hsum
         · have hle := hb_le_n1 ⟨k - 1 - (k - 1), by omega⟩; omega
         · exact h.1.right_cap r (by omega) hk0 (by omega) },
     funext fun i => by
       simp only [termEntry, mkGogCell]
       have hsum : (n + 1 - k + i.val) + (k - 1 - i.val) = n := by have := i.isLt; omega
       rw [dite_eq_left hsum]
       congr 1; exact Fin.ext (by simp; have := i.isLt; omega)⟩
  left_inv g := by
    apply Subtype.ext; ext ⟨⟨r, j⟩, hrj⟩
    dsimp only
    split_ifs with hsum
    · have hg2 := congrFun g.2 ⟨k - 1 - j.val, by omega⟩
      rw [← hg2]
      have hcell : mkGogCell (n := n + 1) (k := k) (n + 1 - k + (k - 1 - j.val)) (k - 1 - (k - 1 - j.val))
          (by omega) (by omega) (by omega) = ⟨(r, j), hrj⟩ :=
        gogCell_ext (by dsimp only [mkGogCell]; have := j.isLt; omega)
          (by dsimp only [mkGogCell]; have := j.isLt; omega)
      simp [termEntry, hcell]
    · congr 1
  right_inv h := by
    apply Subtype.ext; ext ⟨⟨r, j⟩, hrj⟩
    dsimp only
    have hnot : ¬ (r.val + j.val = n) := by
      have : r.val + j.val < n := hrj; omega
    rw [dite_eq_right hnot]

/-- Step cardinality recurrence `n -> n + 1`:
`card (BoundedGog (n + 1) k _ α) = ∑ b ∈ weaklyDecrSet α, card (BoundedGog n k _ (min (stepBound b ·) n))`. -/
lemma card_boundedGog_step_rec {n k : ℕ} (hkn : k ≤ n) (α : Fin k → ℕ)
    (hα_le : ∀ i : Fin k, α i ≤ n + 1) :
    Fintype.card (BoundedGog (n + 1) k (by omega) α) =
      ∑ b ∈ weaklyDecrSet α, Fintype.card (BoundedGog n k hkn (fun i => min (stepBound b i) n)) := by
  rw [card_boundedGog_eq_sum_fiber (by omega) α]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb_flt := Finset.mem_filter.mp hb
  have hb_icc : ∀ i, 1 ≤ b i ∧ b i ≤ α i := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb_flt.1 i)
  exact Fintype.card_congr (fiberGog_step_equiv hkn b (fun i => (hb_icc i).1)
    (fun i => le_trans (hb_icc i).2 (hα_le i)) hb_flt.2)

/-! ## Part 6: Top-Boundary Equality and `n -> n + 1` Induction -/

/-- **Top-Boundary Equality (`gogCoeff_top_eq`)**:
When `1 ≤ k ≤ n`, `c` is weakly decreasing with `c 0 = n + 1` and `c i ≤ n` for `i > 0`,
`gogCoeff k (n + 1) c = gogCoeff k (n + 1) (Function.update c 0 n)`. -/
lemma gogCoeff_top_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (c : Fin k → ℕ)
    (hdec : WeaklyDecr c) (hpos : ∀ i, 1 ≤ c i)
    (hc0 : c ⟨0, hk⟩ = n + 1) (hc_rest : ∀ i : Fin k, i.val ≠ 0 → c i ≤ n) :
    gogCoeff k ((n : ℤ) + 1) c = gogCoeff k ((n : ℤ) + 1) (Function.update c ⟨0, hk⟩ n) := by
  let r0 : Fin k := ⟨0, hk⟩
  by_cases hlt : ∃ i : Fin k, c i < k - i.val
  · have hdec_upd : WeaklyDecr (Function.update c r0 n) := by
      intro i j hij
      by_cases hi : i = r0
      · subst hi
        by_cases hj : j = r0
        · subst hj; exact le_rfl
        · rw [Function.update_self, Function.update_of_ne hj]
          exact hc_rest j (fun h => hj (Fin.ext h))
      · have hj : j ≠ r0 := fun h => by
          subst h; exact hi (Fin.ext (Nat.eq_zero_of_le_zero hij))
        rw [Function.update_of_ne hi, Function.update_of_ne hj]
        exact hdec i j hij
    have hlt_upd : ∃ i : Fin k, Function.update c r0 n i < k - i.val := by
      rcases hlt with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      by_cases hir : i = r0
      · subst hir; simp only [r0] at hc0 hi; omega
      · rw [Function.update_of_ne hir]; exact hi
    rw [gogCoeff_eq_zero_of_lt_staircase _ c rfl hdec hlt,
        gogCoeff_eq_zero_of_lt_staircase _ (Function.update c r0 n) rfl hdec_upd hlt_upd]
  · push Not at hlt
    -- Use `gog_boundary_iterRes_zero` from `WeightedAveraging.lean`!
    have hvan := gog_boundary_iterRes_zero hk hkn c hc0
      (fun i _ => hlt i)
      (fun i hi => by have := hc_rest i hi; omega)
    -- Express `iterRes (gogIntegrandGen k c (update (n + 2 + ·) r0 (n + 1)))` as `gogCoeff c - gogCoeff (update c r0 n)`!
    let P : MvPolynomial (Fin k) ℚ := MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k)
    let b : Fin k → ℕ := Function.update (fun i : Fin k => n + 2 + i.val) r0 (n + 1)
    let Q : MvPolynomial (Fin k) ℚ := (∏ i : Fin k, (1 - X i) ^ b i) * gogPairPoly k
    have hQ_cc : MvPolynomial.constantCoeff Q ≠ 0 := by
      simp [Q, map_mul, map_prod, map_pow, map_sub, map_one, gogPairPoly_cc]
    have hform : gogIntegrandGen k c b = toRat P / ((∏ i : Fin k, ratX i ^ c i) * toRat Q) := by
      unfold gogIntegrandGen
      simp only [P, Q, gogPairPoly, intPolyToRat, RingHom.comp_apply, map_mul, map_prod, map_pow,
        map_sub, map_one, Finset.prod_mul_distrib]
      ring
    rw [hform, iterRes_eq_mvPowerSeries_coeff P Q hQ_cc c hpos] at hvan
    have hPS_eq : mvPolyToPS P * (mvPolyToPS Q)⁻¹ =
        mvPolyToPS (1 - X r0 : MvPolynomial (Fin k) ℚ) * gogSeries k ((n : ℤ) + 1) := by
      have hQ_ps : mvPolyToPS Q * mvPolyToPS (1 - X r0 : MvPolynomial (Fin k) ℚ) =
          (∏ i : Fin k, (mvPolyToPS (1 - X i)) ^ (n + 2 + i.val)) * mvPolyToPS (gogPairPoly k) := by
        simp only [Q, map_mul, map_prod, map_pow]
        have hsingle : (∏ i : Fin k, mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ) ^ b i) *
            mvPolyToPS (1 - X r0) =
            ∏ i : Fin k, mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ) ^ (n + 2 + i.val) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r0),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ r0)]
          have hb0 : b r0 = n + 1 := by dsimp only [b]; rw [Function.update_self]
          have hrest : ∏ i ∈ Finset.univ.erase r0, mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ) ^ b i =
              ∏ i ∈ Finset.univ.erase r0, mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ) ^ (n + 2 + i.val) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ r0 := (Finset.mem_erase.mp hi).1
            dsimp only [b]; rw [Function.update_of_ne hne]
          rw [hb0, hrest]
          have hr0v : n + 2 + r0.val = (n + 1) + 1 := by simp [r0]
          rw [hr0v, pow_succ]; ring
        calc (∏ i : Fin k, mvPolyToPS (1 - X i) ^ b i) * mvPolyToPS (gogPairPoly k) * mvPolyToPS (1 - X r0)
            = ((∏ i : Fin k, mvPolyToPS (1 - X i) ^ b i) * mvPolyToPS (1 - X r0)) * mvPolyToPS (gogPairPoly k) := by ring
          _ = _ := by rw [hsingle]
      have hQfull_inv :
          ((∏ i : Fin k, mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ) ^ (n + 2 + i.val)) *
            mvPolyToPS (gogPairPoly k))⁻¹ =
          (∏ i : Fin k, psZPow (mvPolyToPS (1 - X i)) (mvPolyToPS_one_sub_X_cc i) (-(((n : ℤ) + 1) + (i.val : ℤ) + 1))) *
          (mvPolyToPS (gogPairPoly k))⁻¹ := by
        have hcc1 : MvPowerSeries.constantCoeff (∏ i : Fin k, mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ) ^ (n + 2 + i.val)) ≠ 0 := by
          rw [map_prod]
          exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ (mvPolyToPS_one_sub_X_cc i)
        have hcc2 : MvPowerSeries.constantCoeff (mvPolyToPS (gogPairPoly k)) ≠ 0 := by
          rw [mvPolyToPS_constantCoeff, gogPairPoly_cc]; norm_num
        rw [mvPowerSeries_inv_mul_eq _ _ hcc1 hcc2, mvPowerSeries_inv_prod]
        · congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          have hexp : -(((n : ℤ) + 1) + (i.val : ℤ) + 1) = -((n + 2 + i.val : ℕ) : ℤ) := by push_cast; ring
          rw [hexp, psZPow_neg_nat]
        · intro i _; rw [map_pow]; exact pow_ne_zero _ (mvPolyToPS_one_sub_X_cc i)
      have hQ_ps_cc : MvPowerSeries.constantCoeff (mvPolyToPS Q) ≠ 0 := by
        rw [mvPolyToPS_constantCoeff]; exact hQ_cc
      have hinv_rel : (mvPolyToPS Q)⁻¹ =
          mvPolyToPS (1 - X r0 : MvPolynomial (Fin k) ℚ) *
          ((∏ i : Fin k, mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ) ^ (n + 2 + i.val)) *
            mvPolyToPS (gogPairPoly k))⁻¹ := by
        let fullPS : MvPowerSeries (Fin k) ℚ :=
          (∏ i : Fin k, mvPolyToPS (1 - X i : MvPolynomial (Fin k) ℚ) ^ (n + 2 + i.val)) *
          mvPolyToPS (gogPairPoly k)
        have hcc_full : MvPowerSeries.constantCoeff fullPS ≠ 0 := by
          dsimp only [fullPS]
          rw [← hQ_ps, map_mul]; exact mul_ne_zero hQ_ps_cc (mvPolyToPS_one_sub_X_cc r0)
        apply (MvPowerSeries.inv_eq_iff_mul_eq_one hQ_ps_cc).mpr
        change mvPolyToPS (1 - X r0) * fullPS⁻¹ * mvPolyToPS Q = 1
        calc mvPolyToPS (1 - X r0) * fullPS⁻¹ * mvPolyToPS Q
            = (mvPolyToPS Q * mvPolyToPS (1 - X r0)) * fullPS⁻¹ := by ring
          _ = fullPS * fullPS⁻¹ := by rw [hQ_ps]
          _ = 1 := MvPowerSeries.mul_inv_cancel _ hcc_full
      rw [hinv_rel, hQfull_inv]; unfold gogSeries; ring
    have hX_ps : mvPolyToPS (X r0 : MvPolynomial (Fin k) ℚ) = MvPowerSeries.X r0 := by
      simp [mvPolyToPS]
    have hPS_sub : mvPolyToPS (1 - X r0 : MvPolynomial (Fin k) ℚ) * gogSeries k ((n : ℤ) + 1) =
        gogSeries k ((n : ℤ) + 1) - MvPowerSeries.X r0 * gogSeries k ((n : ℤ) + 1) := by
      rw [map_sub, map_one, hX_ps, sub_mul, one_mul]
    rw [hPS_eq, hPS_sub, map_sub] at hvan
    have hX_term :
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (fun i => c i - 1))
          (MvPowerSeries.X r0 * gogSeries k ((n : ℤ) + 1)) =
        gogCoeff k ((n : ℤ) + 1) (Function.update c r0 n) := by
      rw [mvPowerSeries_coeff_X_mul]
      have her0 : (Finsupp.equivFunOnFinite.symm (fun i => c i - 1)) r0 = n := by
        simp [r0, hc0]
      have hn_ne : n ≠ 0 := by omega
      simp only [her0, hn_ne, ↓reduceIte]
      have hpos_upd : ∀ i : Fin k, 1 ≤ Function.update c r0 n i := fun i => by
        by_cases hi : i = r0
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hpos i
      rw [gogCoeff_of_pos hpos_upd]
      refine congrArg (fun d => MvPowerSeries.coeff d (gogSeries k ((n : ℤ) + 1))) ?_
      ext i
      by_cases hi : i = r0
      · subst hi
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
        change c ⟨0, hk⟩ - 1 - 1 = Function.update c r0 n r0 - 1
        rw [Function.update_self]; omega
      · simp [hi]
    rw [gogCoeff_of_pos hpos]
    rw [hX_term] at hvan
    linarith

/-- **Main Combinatorial Constant-Term Formula (`gogCoeff_eq_card_le`)**:
For all `1 ≤ k ≤ n` and every weakly decreasing `α : Fin k → ℕ` with `1 ≤ α i` and `α 0 ≤ n`,
`gogCoeff k (n + 1) α = (Fintype.card (BoundedGog n k hkn α) : ℚ)`. -/
theorem gogCoeff_eq_card_le {k : ℕ} (hk : 1 ≤ k) :
    ∀ (n : ℕ) (hkn : k ≤ n) (α : Fin k → ℕ),
      WeaklyDecr α → (∀ i : Fin k, 1 ≤ α i) → α ⟨0, hk⟩ ≤ n →
      gogCoeff k ((n : ℤ) + 1) α = (Fintype.card (BoundedGog n k hkn α) : ℚ) := by
  intro n
  induction n with
  | zero => intro hkn; omega
  | succ n ih =>
    intro hkn α hdec hpos hα0
    by_cases heq : k = n + 1
    · subst heq
      exact gogCoeff_eq_card_base hk _ α rfl hdec hpos hα0 (((n + 1 : ℕ) : ℤ) + 1)
    · have hkn' : k ≤ n := by omega
      have hα_le : ∀ i : Fin k, α i ≤ n + 1 := fun i =>
        le_trans (hdec ⟨0, hk⟩ i (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le i.val)) hα0
      have hcast : ((n + 1 : ℕ) : ℤ) + 1 = ((n : ℤ) + 1) + 1 := by push_cast; ring
      rw [hcast, gogCoeff_add_one_eq_sum ((n : ℤ) + 1) α hdec hpos,
          card_boundedGog_step_rec hkn' α hα_le, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb_flt := Finset.mem_filter.mp hb
      have hb_icc : ∀ i, 1 ≤ b i ∧ b i ≤ α i := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb_flt.1 i)
      have hb_dec : WeaklyDecr b := hb_flt.2
      have hsb_dec : WeaklyDecr (stepBound b) := stepBound_weaklyDecr hb_dec
      have hsb_rest : ∀ i : Fin k, i.val ≠ 0 → stepBound b i ≤ n := fun i hi => by
        rw [stepBound_succ b i hi]
        refine le_trans (min_le_right _ _) ?_
        have := le_trans (hb_icc ⟨i.val - 1, by omega⟩).2 (hα_le ⟨i.val - 1, by omega⟩); omega
      by_cases hsb_pos : ∀ i : Fin k, 1 ≤ stepBound b i
      · by_cases hb0_top : b ⟨0, hk⟩ = n + 1
        · have hsb0 : stepBound b ⟨0, hk⟩ = n + 1 := by rw [stepBound_zero b ⟨0, hk⟩ rfl, hb0_top]
          rw [gogCoeff_top_eq hk hkn' (stepBound b) hsb_dec hsb_pos hsb0 hsb_rest]
          have hupd_eq : Function.update (stepBound b) ⟨0, hk⟩ n = fun i => min (stepBound b i) n := by
            ext i
            by_cases hi : i = ⟨0, hk⟩
            · subst hi; simp [hsb0]
            · rw [Function.update_of_ne hi]
              have hle := hsb_rest i (fun h => hi (Fin.ext h))
              exact (min_eq_left hle).symm
          rw [hupd_eq]
          refine ih hkn' (fun i => min (stepBound b i) n) ?_ ?_ (min_le_right _ _)
          · intro i j hij; exact min_le_min_right n (hsb_dec i j hij)
          · intro i; exact le_min (hsb_pos i) (by omega)
        · have hsb0 : stepBound b ⟨0, hk⟩ ≤ n := by
            rw [stepBound_zero b ⟨0, hk⟩ rfl]
            have := le_trans (hb_icc ⟨0, hk⟩).2 hα0; omega
          rw [ih hkn' (stepBound b) hsb_dec hsb_pos hsb0]
          exact congrArg (Nat.cast : ℕ → ℚ)
            (Fintype.card_congr (Equiv.subtypeEquivRight fun g =>
              ⟨fun h i => le_min (h i) (g.le_n _), fun h i => le_trans (h i) (min_le_left _ _)⟩))
      · push Not at hsb_pos
        rcases hsb_pos with ⟨i0, hi0⟩
        have hi0_eq : stepBound b i0 = 0 := by omega
        rw [gogCoeff_of_zero hi0_eq]
        have hemp : IsEmpty (BoundedGog n k hkn' (fun i => min (stepBound b i) n)) :=
          ⟨fun ⟨g, hg⟩ => by
            have h1 := g.pos (mkGogCell (n - k + i0.val) (k - 1 - i0.val) (by omega) (by omega) (by omega))
            have h2 := hg i0; dsimp only [termEntry] at h2; omega⟩
        simp [Fintype.card_eq_zero]

/-! ## Part 7: End-to-End Gog Constant-Term Theorem (Eq. (2.4) of `paper.tex`) -/

/-- Bijection between `ReflectedGogTrapezoid n k l` and
`BoundedGog n k hkn (fun i => min (n + 1 - cutoffVec k l i) n)`. -/
def reflectedGogEquivBoundedGog {n k l : ℕ} (hlk : l ≤ k) (hn : k + l + 1 ≤ n) :
    ReflectedGogTrapezoid n k l ≃
      BoundedGog n k (by omega) (fun i => min (n + 1 - cutoffVec k l i) n) where
  toFun g :=
    ⟨g.1, fun i => by
      refine le_min ?_ (g.1.le_n _)
      by_cases hi : i.val + 1 ≤ k - l
      · rw [cutoffVec_eq_zero hi]
        have hle := g.1.le_n (mkGogCell (n - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega))
        dsimp only [termEntry]; omega
      · have hgt : k - l < i.val + 1 := by omega
        rw [cutoffVec_eq_pos hgt]
        let j : Fin k := ⟨k - 1 - i.val, by omega⟩
        have hjl : j.val < l := by simp [j]; omega
        have hbd := g.2 j hjl (by simp [j]; omega) (by simp [j]; omega)
        have hcell : mkGogCell (n := n) (k := k) (n - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega) =
            mkGogCell (n - 1 - j.val) j.val (by simp [j]; omega) j.isLt (by simp [j]; omega) :=
          mkGogCell_ext (by simp [j]; omega) (by simp [j])
        dsimp only [termEntry]
        rw [hcell]
        have hval : n - l + j.val = n + 1 - (i.val + l + 2 - k) := by simp [j]; omega
        omega⟩
  invFun g :=
    ⟨g.1, fun j hjl hi hij => by
      let i : Fin k := ⟨k - 1 - j.val, by omega⟩
      have hbd := le_trans (g.2 i) (min_le_left _ _)
      have hgt : k - l < i.val + 1 := by simp [i]; omega
      rw [cutoffVec_eq_pos hgt] at hbd
      have hcell : mkGogCell (n := n) (k := k) (n - 1 - j.val) j.val hi j.isLt hij =
          mkGogCell (n - k + i.val) (k - 1 - i.val) (by omega) (by omega) (by omega) :=
        mkGogCell_ext (by simp [i]; omega) (by simp [i]; omega)
      rw [hcell]
      dsimp only [termEntry] at hbd
      have hval : n + 1 - (i.val + l + 2 - k) = n - l + j.val := by simp [i]; omega
      omega⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The `W(B_k)`-invariant denominator kernel `T_denom(n, k)` shared by both the Gog and Magog
averaged integrands in Section 3 of `paper.tex`. -/
noncomputable def wbKernelDenom (n k : ℕ) : RatField k :=
  (∏ i : Fin k, ratX i ^ (n + k + 1) * (1 - ratX i) ^ (n + k + 1)) *
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
    (1 - ratX i * ratX j) * (1 - (1 - ratX i) * ratX j) *
    (1 - ratX i * (1 - ratX j)) * (1 - (1 - ratX i) * (1 - ratX j))

lemma wbRatAction_wbKernelDenom (n k : ℕ) (g : WB k) :
    wbRatAction g (wbKernelDenom n k) = wbKernelDenom n k := by
  have hsingle : wbRatAction g (∏ i : Fin k, ratX i ^ (n + k + 1) * (1 - ratX i) ^ (n + k + 1)) =
      ∏ i : Fin k, ratX i ^ (n + k + 1) * (1 - ratX i) ^ (n + k + 1) := by
    rw [map_prod]
    have hterm : ∀ i : Fin k,
        wbRatAction g (ratX i ^ (n + k + 1) * (1 - ratX i) ^ (n + k + 1)) =
          ratX (g.1 i) ^ (n + k + 1) * (1 - ratX (g.1 i)) ^ (n + k + 1) := fun i => by
      rw [map_mul, map_pow, map_pow, map_sub, map_one, wbRatAction_ratX]
      cases g.2 i <;> simp [flipExpr, mul_comm]
    simp_rw [hterm]
    exact Fintype.prod_equiv g.1 _ _ fun _ => rfl
  have hpair : wbRatAction g
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (1 - ratX i * ratX j) * (1 - (1 - ratX i) * ratX j) *
        (1 - ratX i * (1 - ratX j)) * (1 - (1 - ratX i) * (1 - ratX j))) =
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (1 - ratX i * ratX j) * (1 - (1 - ratX i) * ratX j) *
        (1 - ratX i * (1 - ratX j)) * (1 - (1 - ratX i) * (1 - ratX j)) := by
    let P4 : Fin k → Fin k → RatField k := fun a b =>
      (1 - ratX a * ratX b) * (1 - (1 - ratX a) * ratX b) *
      (1 - ratX a * (1 - ratX b)) * (1 - (1 - ratX a) * (1 - ratX b))
    have hP4_sym : ∀ a b : Fin k, P4 a b = P4 b a := fun a b => by dsimp only [P4]; ring
    have hP4_act : ∀ a b : Fin k, wbRatAction g (P4 a b) = P4 (g.1 a) (g.1 b) := fun a b => by
      dsimp only [P4]
      simp only [map_mul, map_sub, map_one, wbRatAction_ratX]
      cases g.2 a <;> cases g.2 b <;> simp [flipExpr] <;> ring
    have hbi :
        (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), P4 (g.1 i) (g.1 j)) =
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), P4 i j := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij
        (fun p _ => if g.1 p.1 < g.1 p.2 then ⟨g.1 p.1, g.1 p.2⟩ else ⟨g.1 p.2, g.1 p.1⟩)
        ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        have hij : i < j := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        have hne : g.1 i ≠ g.1 j := fun h => ne_of_lt hij (g.1.injective h)
        split_ifs with hlt
        · simp [hlt]
        · simp [lt_of_le_of_ne (not_lt.mp hlt) hne.symm]
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
        have hij₁ : i₁ < j₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).2
        have hij₂ : i₂ < j₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).2
        dsimp only at heq
        split_ifs at heq with c1 c2 c2
        · have hfst := g.1.injective (congrArg Sigma.fst heq)
          have hsnd := g.1.injective (by simpa using congrArg Sigma.snd heq)
          exact Sigma.ext hfst (heq_of_eq hsnd)
        · have hfst := g.1.injective (congrArg Sigma.fst heq)
          have hsnd := g.1.injective (by simpa using congrArg Sigma.snd heq)
          have h1v := congrArg Fin.val hfst
          have h2v := congrArg Fin.val hsnd
          have hlt1 : i₁.val < j₁.val := hij₁
          have hlt2 : i₂.val < j₂.val := hij₂
          omega
        · have hfst := g.1.injective (congrArg Sigma.fst heq)
          have hsnd := g.1.injective (by simpa using congrArg Sigma.snd heq)
          have h1v := congrArg Fin.val hfst
          have h2v := congrArg Fin.val hsnd
          have hlt1 : i₁.val < j₁.val := hij₁
          have hlt2 : i₂.val < j₂.val := hij₂
          omega
        · have hfst := g.1.injective (congrArg Sigma.fst heq)
          have hsnd := g.1.injective (by simpa using congrArg Sigma.snd heq)
          exact Sigma.ext hsnd (heq_of_eq hfst)
      · intro ⟨a, b⟩ hab
        have hlt : a < b := (Finset.mem_filter.mp (Finset.mem_sigma.mp hab).2).2
        have hne : g.1.symm a ≠ g.1.symm b := fun h => ne_of_lt hlt (g.1.symm.injective h)
        rcases lt_or_gt_of_ne hne with h1 | h2
        · refine ⟨⟨g.1.symm a, g.1.symm b⟩, by simp [h1], ?_⟩
          simp [hlt]
        · refine ⟨⟨g.1.symm b, g.1.symm a⟩, by simp [h2], ?_⟩
          simp [not_lt.mpr (le_of_lt hlt)]
      · intro ⟨i, j⟩ _
        split_ifs
        · rfl
        · exact hP4_sym (g.1 i) (g.1 j)
    change wbRatAction g (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), P4 i j) = _
    simp only [map_prod, hP4_act]
    exact hbi
  unfold wbKernelDenom; rw [map_mul, hsingle, hpair]

/-- **W(B_k)-Averaged Form of Gog Residue**: for `D + k ≤ n` and any cutoff `f` with `∀ i, f i ≤ D`,
`((Fintype.card (WB k) : ℚ)) * iterRes (toRat (∏ X^f) * gogIntegrand0 n k)` equals
`iterRes (intPolyToRat (polyPhi k) * intPolyToRat (polyHf k f) / wbKernelDenom n k)`. -/
theorem gog_iterRes_avg_eq {n k D : ℕ} (hDn : D + k ≤ n)
    (f : Fin k → ℕ) (hf : ∀ i, f i ≤ D) :
    (Fintype.card (WB k) : ℚ) *
      iterRes (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f i) * gogIntegrand0 n k) =
    iterRes (intPolyToRat (polyPhi k) * intPolyToRat (polyHf k f) / wbKernelDenom n k) := by
  have hM_deg : ∀ j : Fin k, (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f i).degreeOf j ≤ D := by
    have hpow_deg : ∀ (i j : Fin k) (m : ℕ),
        ((X i : MvPolynomial (Fin k) ℚ) ^ m).degreeOf j ≤ if j = i then m else 0 := by
      intro i j m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        refine le_trans (MvPolynomial.degreeOf_mul_le j _ _) ?_
        by_cases hij : j = i
        · subst hij; simp only [↓reduceIte] at ih ⊢; simp
        · simp only [hij, ↓reduceIte] at ih ⊢; rw [MvPolynomial.degreeOf_X]; simp; omega
    have hprod_deg : ∀ (s : Finset (Fin k)) (j : Fin k),
        (∏ i ∈ s, (X i : MvPolynomial (Fin k) ℚ) ^ f i).degreeOf j ≤ if j ∈ s then f j else 0 := by
      intro s j
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        refine le_trans (MvPolynomial.degreeOf_mul_le j _ _) ?_
        have h1 := hpow_deg a j (f a)
        by_cases hja : j = a
        · subst hja; simp [ha] at h1 ih ⊢; omega
        · simp [hja] at h1 ⊢; omega
    intro j
    exact le_trans (hprod_deg Finset.univ j) (by simp [hf j])
  have hintegrand :
      toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f i) * gogIntegrand0 n k =
        intPolyToRat (polyPhi k) * intPolyToRat (polyU k * ∏ i : Fin k, X i ^ f i) / wbKernelDenom n k := by
    unfold gogIntegrand0 gogIntegrandGen wbKernelDenom
    have hU : intPolyToRat (polyU k * ∏ i : Fin k, X i ^ f i) =
        (∏ i : Fin k, ratX i ^ f i) *
        (∏ i : Fin k, ratX i ^ k * (1 - ratX i) ^ (k - 1 - i.val)) *
        (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (1 - ratX i * (1 - ratX j)) * (1 - (1 - ratX i) * (1 - ratX j))) := by
      unfold polyU intPolyToRat
      simp only [RingHom.comp_apply, map_mul, map_prod, map_pow, map_sub, map_one,
        MvPolynomial.map_X]
      simp only [ratX]
      ring
    rw [hU]
    have hM_eq : toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f i) = ∏ i : Fin k, ratX i ^ f i := by
      simp only [map_prod, map_pow, ratX]
    rw [hM_eq]
    have hsingle_split :
        (∏ i : Fin k, ratX i ^ (n + k + 1) * (1 - ratX i) ^ (n + k + 1)) =
        (∏ i : Fin k, ratX i ^ (n + 1) * (1 - ratX i) ^ (n + 2 + i.val)) *
        (∏ i : Fin k, ratX i ^ k * (1 - ratX i) ^ (k - 1 - i.val)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have he1 : n + k + 1 = (n + 1) + k := by omega
      have he2 : n + k + 1 = (n + 2 + i.val) + (k - 1 - i.val) := by have := i.isLt; omega
      have hp1 : ratX i ^ (n + k + 1) = ratX i ^ (n + 1) * ratX i ^ k := by rw [he1, pow_add]
      have hp2 : (1 - ratX i) ^ (n + k + 1) = (1 - ratX i) ^ (n + 2 + i.val) * (1 - ratX i) ^ (k - 1 - i.val) := by
        rw [he2, pow_add]
      rw [hp1, hp2]; ring
    have hpair_split :
        (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (1 - ratX i * ratX j) * (1 - (1 - ratX i) * ratX j) *
          (1 - ratX i * (1 - ratX j)) * (1 - (1 - ratX i) * (1 - ratX j))) =
        (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (1 - ratX i * ratX j) * (1 - (1 - ratX i) * ratX j)) *
        (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (1 - ratX i * (1 - ratX j)) * (1 - (1 - ratX i) * (1 - ratX j))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hsingle_split, hpair_split]
    have hnz1 : (∏ i : Fin k, ratX i ^ k * (1 - ratX i) ^ (k - 1 - i.val)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (pow_ne_zero _ (ratX_ne_zero i))
        (pow_ne_zero _ (one_sub_ratX_ne_zero i))
    have hnz2 : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (1 - ratX i * (1 - ratX j)) * (1 - (1 - ratX i) * (1 - ratX j))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => by
        have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
        have h6 := gog_six_pair_factors_ne_zero i j hij
        exact mul_ne_zero h6.2.2.2.1 h6.2.2.2.2.2
    have hcancel_mul : ∀ (A B C D₁ D₂ E₁ E₂ : RatField k),
        E₁ ≠ 0 → E₂ ≠ 0 →
        A * (B / (D₁ * D₂)) = B * (A * E₁ * E₂) / ((D₁ * E₁) * (D₂ * E₂)) := by
      intro A B C D₁ D₂ E₁ E₂ h1 h2
      have h12 : E₁ * E₂ ≠ 0 := mul_ne_zero h1 h2
      calc A * (B / (D₁ * D₂))
          = (B * A) / (D₁ * D₂) := by ring
        _ = (B * A * (E₁ * E₂)) / ((D₁ * D₂) * (E₁ * E₂)) := (mul_div_mul_right (B * A) (D₁ * D₂) h12).symm
        _ = B * (A * E₁ * E₂) / ((D₁ * E₁) * (D₂ * E₂)) := by ring
    exact hcancel_mul _ _ 0 _ _ _ _ hnz1 hnz2
  have hsum : (Fintype.card (WB k) : ℚ) *
      iterRes (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f i) * gogIntegrand0 n k) =
      ∑ g : WB k, iterRes (wbRatAction g (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f i) * gogIntegrand0 n k)) := by
    have hconst : ∀ g : WB k,
        iterRes (wbRatAction g (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f i) * gogIntegrand0 n k)) =
        iterRes (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f i) * gogIntegrand0 n k) :=
      prop_3_2_gog_averaging hDn _ hM_deg
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, ← iterRes_sum]
  congr 1
  have hphi_alt : ∀ g : WB k, wbRatAction g (intPolyToRat (polyPhi k)) =
      (wbSign g : ℚ) * intPolyToRat (polyPhi k) := by
    intro g
    have h1 := polyPhi_isWBAlternating k g
    have hcomm : (wbAction (R := ℚ) g).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.map (Int.castRingHom ℚ)).comp (wbAction (R := ℤ) g).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [wbAction]
      · intro i; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, wbAction_X]
        cases g.2 i <;> simp [flipExpr]
    have hq : wbAction (R := ℚ) g (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k)) =
        (wbSign g : ℚ) • MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k) := by
      have := RingHom.congr_fun hcomm (polyPhi k)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      rw [this, h1, map_zsmul]; simp [Algebra.smul_def]
    change wbRatAction g (toRat (MvPolynomial.map (Int.castRingHom ℚ) (polyPhi k))) = _
    rw [wbRatAction_toRat, hq, Algebra.smul_def, map_mul]
    congr 1
    change toRat (MvPolynomial.C (wbSign g : ℚ)) = (wbSign g : ℚ)
    simp [toRat]
  have hU_act : ∀ g : WB k,
      wbRatAction g (intPolyToRat (polyU k * ∏ i : Fin k, X i ^ f i)) =
        intPolyToRat (wbAction g (polyU k * ∏ i : Fin k, X i ^ f i)) := by
    intro g
    have hcomm : (wbAction (R := ℚ) g).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.map (Int.castRingHom ℚ)).comp (wbAction (R := ℤ) g).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [wbAction]
      · intro i; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, wbAction_X]
        cases g.2 i <;> simp [flipExpr]
    change wbRatAction g (toRat (MvPolynomial.map (Int.castRingHom ℚ) _)) = _
    rw [wbRatAction_toRat]
    exact congrArg toRat (RingHom.congr_fun hcomm _)
  have hterm : ∀ g : WB k,
      wbRatAction g (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f i) * gogIntegrand0 n k) =
      ((wbSign g : ℚ) * intPolyToRat (polyPhi k) * intPolyToRat (wbAction g (polyU k * ∏ i : Fin k, X i ^ f i))) /
        wbKernelDenom n k := fun g => by
    rw [hintegrand, map_div₀, map_mul, wbRatAction_wbKernelDenom, hphi_alt, hU_act]
  simp_rw [hterm]
  rw [← Finset.sum_div]
  congr 1
  unfold polyHf antisym
  simp only [intPolyToRat, RingHom.comp_apply, map_sum, zsmul_eq_mul, map_mul, map_intCast,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hsign : wbSign g = 1 ∨ wbSign g = -1 := by
    unfold wbSign
    rcases Int.units_eq_one_or (Equiv.Perm.sign g.1) with hs | hs <;> rw [hs] <;>
    rcases Nat.even_or_odd (flipCount g.2) with ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [ht] <;>
    simp [← two_mul, pow_add, pow_mul]
  rcases hsign with h | h <;> rw [h] <;> simp

lemma gog_iterRes_eq_of_polyHf_eq {n k D : ℕ} (hDn : D + k ≤ n)
    (f₁ f₂ : Fin k → ℕ) (hf₁ : ∀ i, f₁ i ≤ D) (hf₂ : ∀ i, f₂ i ≤ D)
    (hHf : polyHf k f₁ = polyHf k f₂) :
    iterRes (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f₁ i) * gogIntegrand0 n k) =
    iterRes (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f₂ i) * gogIntegrand0 n k) := by
  have h1 := gog_iterRes_avg_eq hDn f₁ hf₁
  have h2 := gog_iterRes_avg_eq hDn f₂ hf₂
  rw [hHf] at h1
  have hcard_nz : (Fintype.card (WB k) : ℚ) ≠ 0 := by
    have hpos : 0 < Fintype.card (WB k) := Fintype.card_pos_iff.mpr ⟨wbOne k⟩
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  exact mul_left_cancel₀ hcard_nz (h1.trans h2.symm)

/-- **Equation (2.4) of `paper.tex` (`gog_pentagon_eq_iterRes`)**:
For every `(n, k, l)` in `WidthDomain n k l`, the number of `(n, k, l + 1)`-Gog pentagons equals
`iterRes (toRat (∏ i, X i ^ cutoffVec k l i) * gogIntegrand0 n k)`. -/
theorem gog_pentagon_eq_iterRes {n k l : ℕ} (hdom : WidthDomain n k l) :
    (Fintype.card (GogPentagon n k (l + 1)) : ℚ) =
      iterRes (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ cutoffVec k l i) * gogIntegrand0 n k) := by
  rcases hdom with ⟨hl1, hlk, hn⟩
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  -- Replace `cutoffVec k l` by `f' i = max (cutoffVec k l i) 1` using `polyHf_leading_zeros_eq_ones`!
  let f' : Fin k → ℕ := fun i => max (cutoffVec k l i) 1
  have hf_le : ∀ i : Fin k, cutoffVec k l i ≤ l + 1 := cutoffVec_le
  have hf'_le : ∀ i : Fin k, f' i ≤ l + 1 := fun i => max_le (cutoffVec_le i) (by omega)
  have hres_eq :
      iterRes (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ cutoffVec k l i) * gogIntegrand0 n k) =
      iterRes (toRat (∏ i : Fin k, (X i : MvPolynomial (Fin k) ℚ) ^ f' i) * gogIntegrand0 n k) :=
    gog_iterRes_eq_of_polyHf_eq (D := l + 1) (by omega) (cutoffVec k l) f' hf_le hf'_le
      (polyHf_leading_zeros_eq_ones hlk)
  rw [hres_eq, ← gogCoeff_sub_eq_iterRes f' (fun i => le_trans (hf'_le i) (by omega))]
  -- Identify `n + 1 - f' i = min (n + 1 - cutoffVec k l i) n`!
  have hbound_eq : (fun i : Fin k => n + 1 - f' i) = fun i => min (n + 1 - cutoffVec k l i) n := by
    ext i
    dsimp only [f']
    by_cases h0 : cutoffVec k l i = 0
    · rw [h0]; omega
    · have hge : 1 ≤ cutoffVec k l i := by omega
      have hmax : max (cutoffVec k l i) 1 = cutoffVec k l i := max_eq_left hge
      rw [hmax]; omega
  rw [hbound_eq]
  have hdec : WeaklyDecr (fun i : Fin k => min (n + 1 - cutoffVec k l i) n) := by
    intro i j hij
    refine min_le_min_right n ?_
    have hmon : cutoffVec k l i ≤ cutoffVec k l j := by
      unfold cutoffVec
      have hij' : i.val ≤ j.val := hij
      split_ifs <;> omega
    omega
  have hpos : ∀ i : Fin k, 1 ≤ min (n + 1 - cutoffVec k l i) n := fun i => by
    have := cutoffVec_le (k := k) (l := l) i
    omega
  have h0_le : min (n + 1 - cutoffVec k l ⟨0, hk1⟩) n ≤ n := min_le_right _ _
  rw [gogCoeff_eq_card_le hk1 n hkn _ hdec hpos h0_le]
  exact congrArg (Nat.cast (R := ℚ))
    (Fintype.card_congr ((gogPentagonEquivReflected hlk hn).trans (reflectedGogEquivBoundedGog hlk hn)))

end BehrendGogMagog
