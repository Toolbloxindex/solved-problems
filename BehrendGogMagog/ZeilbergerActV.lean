module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import BehrendGogMagog.PolynomialCore

@[expose] public section

namespace BehrendGogMagog

open MvPolynomial

/-!
# Zeilberger Act V: Reciprocal Specializations of `Ω_k`, Sublemma 1.5, and Lemma 4.1

This module proves from first principles (zero external axioms):
1. **Subsubsublemma 1.5.2.3 (`polyOmega_eval_zero`, `polyOmega_eval_one`):**
   `Ω_{k+1}(z_1, ..., z_k, 0) = Ω_k(z_1, ..., z_k)`.
2. **Subsublemma 1.5.2 (`polyOmega_eval_inv`, `polyOmega_eval_bar_inv`):**
   `x_j^{k-1} Ω_{k+1}[Z, z(1/x_j)] = Ω_{k-1}[Z_{≠j}] ∏_{i ≠ j} (x_j + z_i x̄_j^2)`
   and its `x_j ↔ x̄_j` reflection.
3. **Subsublemma 1.5.1 & Sublemma 1.5 (`zeilberger_sublemma_1_5`):**
   `Δ_k * 𝒜(V_k) = (-1)^k * Φ_k^2 = (-1)^k * H_0^2`.
4. **Lemma 4.1 (`polyOmega_degreeOf_le`):**
   `deg_{z_j} Ω_{k+1} ≤ k / 2`.
-/

/-! ## Helper Degree Bounds on `polyU`, `polyV`, `polyOmega`, `polyL` -/

/-- `polyL k` is the symmetric polynomial in `z_1, ..., z_k` satisfying
`(-1)^k • 𝒜(V_k) = Δ_k * evalZ (polyL k)`. -/
noncomputable def polyL (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  Classical.choose (wb_antisym_eq_delta_mul_evalZ
    (((-1 : ℤ) ^ k) • antisym (polyV k))
    (fun g => by rw [map_smul, antisym_isWBAlternating _ g, smul_comm]))

lemma polyL_isSymmetric (k : ℕ) : (polyL k).IsSymmetric :=
  (Classical.choose_spec (wb_antisym_eq_delta_mul_evalZ
    (((-1 : ℤ) ^ k) • antisym (polyV k))
    (fun g => by rw [map_smul, antisym_isWBAlternating _ g, smul_comm]))).1

lemma antisym_polyV_eq_delta_mul_L (k : ℕ) :
    ((-1 : ℤ) ^ k) • antisym (polyV k) = polyDelta k * evalZ (polyL k) :=
  (Classical.choose_spec (wb_antisym_eq_delta_mul_evalZ
    (((-1 : ℤ) ^ k) • antisym (polyV k))
    (fun g => by rw [map_smul, antisym_isWBAlternating _ g, smul_comm]))).2

lemma polyL_zero : polyL 0 = 1 := by
  have h := antisym_polyV_eq_delta_mul_L 0
  have huniv : (Finset.univ : Finset (WB 0)) = {wbOne 0} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i <;> exact Fin.elim0 i
  have h1 : polyDelta 0 * evalZ (polyL 0) = polyDelta 0 * evalZ 1 := by
    rw [← h]
    simp [polyV, polyDelta, antisym, huniv, wbSign, wbOne, flipCount, wbAction, evalZ]
  exact evalZ_injective (mul_left_cancel₀ (polyDelta_ne_zero 0) h1)

lemma polyOmega_one : polyOmega 1 = 1 := by
  symm
  apply polyOmega_unique
  have huniv : (Finset.univ : Finset (WB 1)) = {wbOne 1, wbFlip 0} := by
    ext ⟨π, ε⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hπ : π = 1 := Subsingleton.elim _ _
    cases hε : ε 0
    · left; exact Prod.ext hπ (funext fun i => by fin_cases i; simp [wbOne, hε])
    · right; exact Prod.ext hπ (funext fun i => by fin_cases i; simp [wbFlip, hε])
  have hne : wbOne 1 ≠ wbFlip 0 := by
    intro h; have := congrArg (fun g : WB 1 => g.2 0) h; simp [wbOne, wbFlip] at this
  have hU1 : polyU 1 = X 0 := by
    unfold polyU
    have hprod : (∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j : Fin 1 => i < j),
        ((1 - X i * (1 - X j)) * (1 - (1 - X i) * (1 - X j)) : MvPolynomial (Fin 1) ℤ)) = 1 := by
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
      exfalso; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      fin_cases i; fin_cases j; exact lt_irrefl _ hj
    rw [hprod, mul_one, Fin.prod_univ_one]; simp
  have hD1 : polyDelta 1 = 1 - 2 * X 0 := by
    unfold polyDelta
    have hprod : (∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j : Fin 1 => i < j),
        (zVar i - zVar j : MvPolynomial (Fin 1) ℤ)) = 1 := by
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
      exfalso; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      fin_cases i; fin_cases j; exact lt_irrefl _ hj
    rw [hprod, mul_one, Fin.prod_univ_one]
  unfold polyPhi polyH0 polyHf antisym
  simp only [pow_zero, Finset.prod_const_one, mul_one, hU1, hD1, huniv, Finset.sum_pair hne,
    wbSign_flip, wbAction_X, map_one, evalZ]
  have hsign1 : wbSign (wbOne 1) = 1 := by simp [wbSign, wbOne, flipCount]
  rw [hsign1]
  simp only [wbOne, wbFlip, flipExpr, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_one, id_eq,
    pow_one, one_smul, neg_one_smul, Int.cast_id, decide_true]
  ring

lemma polyL_one : polyL 1 = 1 := by
  have h := antisym_polyV_eq_delta_mul_L 1
  have huniv : (Finset.univ : Finset (WB 1)) = {wbOne 1, wbFlip 0} := by
    ext ⟨π, ε⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hπ : π = 1 := Subsingleton.elim _ _
    cases hε : ε 0
    · left; exact Prod.ext hπ (funext fun i => by fin_cases i; simp [wbOne, hε])
    · right; exact Prod.ext hπ (funext fun i => by fin_cases i; simp [wbFlip, hε])
  have hne : wbOne 1 ≠ wbFlip 0 := by
    intro h; have := congrArg (fun g : WB 1 => g.2 0) h; simp [wbOne, wbFlip] at this
  have hV1 : polyV 1 = X 0 ^ 2 := by
    unfold polyV
    have hprod : (∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j : Fin 1 => i < j),
        ((1 - (1 - X i) * X j) * (1 - X i * (1 - X j)) * (1 - (1 - X i) * (1 - X j)) :
          MvPolynomial (Fin 1) ℤ)) = 1 := by
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
      exfalso; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      fin_cases i; fin_cases j; exact lt_irrefl _ hj
    rw [hprod, mul_one, Fin.prod_univ_one]; simp
  have hD1 : polyDelta 1 = 1 - 2 * X 0 := by
    unfold polyDelta
    have hprod : (∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j : Fin 1 => i < j),
        (zVar i - zVar j : MvPolynomial (Fin 1) ℤ)) = 1 := by
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
      exfalso; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      fin_cases i; fin_cases j; exact lt_irrefl _ hj
    rw [hprod, mul_one, Fin.prod_univ_one]
  have hLHS : ((-1 : ℤ) ^ 1) • antisym (polyV 1) = polyDelta 1 * evalZ 1 := by
    unfold antisym
    simp only [hV1, hD1, huniv, Finset.sum_pair hne, wbSign_flip, map_pow, wbAction_X, map_one, evalZ]
    have hsign1 : wbSign (wbOne 1) = 1 := by simp [wbSign, wbOne, flipCount]
    rw [hsign1]
    simp only [wbOne, wbFlip, flipExpr, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_one, id_eq,
      pow_one, one_smul, neg_one_smul, Int.cast_id, decide_true]
    ring
  exact evalZ_injective (mul_left_cancel₀ (polyDelta_ne_zero 1) (h.symm.trans hLHS))

/-- `wbAction g` shifts `degreeOf`: `(wbAction g p).degreeOf j = p.degreeOf (g.1⁻¹ j)`. -/
lemma degreeOf_wbAction_le {k : ℕ} (g : WB k) (p : MvPolynomial (Fin k) ℤ) (j : Fin k) :
    (wbAction g p).degreeOf j ≤ p.degreeOf (g.1.symm j) := by
  -- Prove by bounding `degreeOf j (wbAction g (monomial d c)) ≤ d (g.1.symm j)`
  have hmon : ∀ (d : Fin k →₀ ℕ) (c : ℤ),
      (wbAction g (monomial d c)).degreeOf j ≤ d (g.1.symm j) := by
    intro d c
    rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, Finsupp.prod, map_prod]
    simp_rw [map_pow]
    calc (C c * ∏ i ∈ d.support, wbAction g (X i) ^ d i).degreeOf j
        ≤ (C c : MvPolynomial (Fin k) ℤ).degreeOf j +
          (∏ i ∈ d.support, wbAction g (X i) ^ d i).degreeOf j := degreeOf_mul_le j _ _
      _ ≤ 0 + ∑ i ∈ d.support, (wbAction g (X i) ^ d i).degreeOf j := by
          rw [degreeOf_C]; exact Nat.add_le_add_left (degreeOf_prod_le j _ _) _
      _ ≤ ∑ i ∈ d.support, if i = g.1.symm j then d i else 0 := by
          rw [zero_add]
          refine Finset.sum_le_sum fun i _ => ?_
          calc (wbAction g (X i) ^ d i).degreeOf j
              ≤ d i * (wbAction g (X i)).degreeOf j := degreeOf_pow_le j _ _
            _ ≤ if i = g.1.symm j then d i else 0 := by
                rw [wbAction_X]
                by_cases hij : i = g.1.symm j
                · subst hij
                  simp only [↓reduceIte, Equiv.apply_symm_apply]
                  have hdeg1 : (flipExpr (g.2 (g.1.symm j)) (X j : MvPolynomial (Fin k) ℤ)).degreeOf j ≤ 1 := by
                    cases g.2 (g.1.symm j)
                    · simp [flipExpr]
                    · simp only [flipExpr, ↓reduceIte]
                      exact le_trans (degreeOf_sub_le j _ _) (by simp)
                  calc d (g.1.symm j) * _ ≤ d (g.1.symm j) * 1 := Nat.mul_le_mul_left _ hdeg1
                    _ = d (g.1.symm j) := mul_one _
                · simp only [hij, ↓reduceIte]
                  have hne : g.1 i ≠ j := fun h => hij (by rw [← h, Equiv.symm_apply_apply])
                  have hdeg0 : (flipExpr (g.2 i) (X (g.1 i) : MvPolynomial (Fin k) ℤ)).degreeOf j = 0 := by
                    cases g.2 i
                    · simp [flipExpr, degreeOf_X, Ne.symm hne]
                    · simp only [flipExpr, ↓reduceIte]
                      have hle := degreeOf_sub_le j (1 : MvPolynomial (Fin k) ℤ) (X (g.1 i))
                      simp [degreeOf_X, Ne.symm hne] at hle; exact hle
                  rw [hdeg0, mul_zero]
      _ ≤ d (g.1.symm j) := by
          by_cases hmem : g.1.symm j ∈ d.support
          · rw [Finset.sum_ite_eq' d.support (g.1.symm j)]; simp [hmem]
          · rw [Finset.sum_ite_eq' d.support (g.1.symm j)]; simp [hmem]
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine degreeOf_sum_le j p.support _ _ fun d hd => ?_
  calc (wbAction g (monomial d (p.coeff d))).degreeOf j
      ≤ d (g.1.symm j) := hmon d (p.coeff d)
    _ ≤ p.degreeOf (g.1.symm j) := by
        rw [degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m : Fin k →₀ ℕ => m (g.1.symm j)) hd

private lemma degreeOf_linPair_le {k : ℕ} (a b : Fin k) (ba bb : Bool) (j : Fin k) :
    (1 - flipExpr ba (X a) * flipExpr bb (X b) : MvPolynomial (Fin k) ℤ).degreeOf j ≤
      (if j = a then 1 else 0) + (if j = b then 1 else 0) := by
  have hdeg : ∀ (t : Fin k) (bt : Bool),
      (flipExpr bt (X t) : MvPolynomial (Fin k) ℤ).degreeOf j ≤ if j = t then 1 else 0 := by
    intro t bt
    cases bt
    · simp only [flipExpr, Bool.false_eq_true, ↓reduceIte, degreeOf_X]; exact le_rfl
    · simp only [flipExpr, ↓reduceIte]
      calc (1 - X t : MvPolynomial (Fin k) ℤ).degreeOf j
          ≤ max ((1 : MvPolynomial (Fin k) ℤ).degreeOf j) ((X t : MvPolynomial (Fin k) ℤ).degreeOf j) :=
            degreeOf_sub_le j _ _
        _ ≤ if j = t then 1 else 0 := by simp [degreeOf_X]
  calc (1 - flipExpr ba (X a) * flipExpr bb (X b) : MvPolynomial (Fin k) ℤ).degreeOf j
      ≤ max ((1 : MvPolynomial (Fin k) ℤ).degreeOf j)
            ((flipExpr ba (X a) * flipExpr bb (X b) : MvPolynomial (Fin k) ℤ).degreeOf j) :=
        degreeOf_sub_le j _ _
    _ ≤ (flipExpr ba (X a) : MvPolynomial (Fin k) ℤ).degreeOf j +
        (flipExpr bb (X b) : MvPolynomial (Fin k) ℤ).degreeOf j := by
        rw [degreeOf_one, Nat.zero_max]; exact degreeOf_mul_le j _ _
    _ ≤ (if j = a then 1 else 0) + (if j = b then 1 else 0) :=
        Nat.add_le_add (hdeg a ba) (hdeg b bb)

lemma degreeOf_polyU_le {k : ℕ} (j : Fin k) : (polyU k).degreeOf j ≤ 4 * k - 3 := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
  unfold polyU
  calc _ ≤ (∏ i : Fin k, X i ^ k * (1 - X i) ^ (k - 1 - i.val) : MvPolynomial (Fin k) ℤ).degreeOf j +
          (∏ i : Fin k, ∏ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
            ((1 - X i * (1 - X r)) * (1 - (1 - X i) * (1 - X r)) : MvPolynomial (Fin k) ℤ)).degreeOf j :=
        degreeOf_mul_le j _ _
    _ ≤ (2 * k - 1) + 2 * (k - 1) := by
        refine Nat.add_le_add ?_ ?_
        · calc _ ≤ ∑ i : Fin k, (X i ^ k * (1 - X i) ^ (k - 1 - i.val) : MvPolynomial (Fin k) ℤ).degreeOf j :=
                degreeOf_prod_le j _ _
            _ ≤ ∑ i : Fin k, if i = j then 2 * k - 1 else 0 := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hij : i = j
                · subst hij
                  simp only [↓reduceIte]
                  calc _ ≤ k * (X i : MvPolynomial (Fin k) ℤ).degreeOf i +
                          (k - 1 - i.val) * (1 - X i : MvPolynomial (Fin k) ℤ).degreeOf i :=
                        le_trans (degreeOf_mul_le i _ _)
                          (Nat.add_le_add (degreeOf_pow_le i _ _) (degreeOf_pow_le i _ _))
                    _ ≤ k * 1 + (k - 1 - i.val) * 1 := by
                        have h1 : (1 - X i : MvPolynomial (Fin k) ℤ).degreeOf i ≤ 1 :=
                          le_trans (degreeOf_sub_le i _ _) (by simp)
                        exact Nat.add_le_add (by simp) (Nat.mul_le_mul_left _ h1)
                    _ ≤ 2 * k - 1 := by omega
                · simp only [hij, ↓reduceIte]
                  have hX : (X i : MvPolynomial (Fin k) ℤ).degreeOf j = 0 := by
                    simp [degreeOf_X, Ne.symm hij]
                  have h1X : (1 - X i : MvPolynomial (Fin k) ℤ).degreeOf j = 0 := by
                    have := degreeOf_sub_le j (1 : MvPolynomial (Fin k) ℤ) (X i)
                    simp [hX] at this; exact this
                  have hle : _ ≤ k * (X i : MvPolynomial (Fin k) ℤ).degreeOf j +
                      (k - 1 - i.val) * (1 - X i : MvPolynomial (Fin k) ℤ).degreeOf j :=
                    le_trans (degreeOf_mul_le j _ _)
                      (Nat.add_le_add (degreeOf_pow_le j _ _) (degreeOf_pow_le j _ _))
                  simp [hX, h1X] at hle; exact le_of_eq hle
            _ = 2 * k - 1 := by simp
        · calc _ ≤ ∑ i : Fin k, ∑ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
                  ((1 - X i * (1 - X r)) * (1 - (1 - X i) * (1 - X r)) : MvPolynomial (Fin k) ℤ).degreeOf j :=
                le_trans (degreeOf_prod_le j _ _) (Finset.sum_le_sum fun i _ => degreeOf_prod_le j _ _)
            _ ≤ ∑ i : Fin k, ∑ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
                  if j = i ∨ j = r then 2 else 0 := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r hr => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                have hne : i ≠ r := ne_of_lt hr
                have h1 := degreeOf_linPair_le i r false true j
                have h2 := degreeOf_linPair_le i r true true j
                have hmul := degreeOf_mul_le j
                  (1 - X i * (1 - X r) : MvPolynomial (Fin k) ℤ)
                  (1 - (1 - X i) * (1 - X r))
                simp only [flipExpr, Bool.false_eq_true, ↓reduceIte] at h1 h2
                by_cases hji : j = i
                · subst hji; simp [hne] at h1 h2 ⊢; omega
                · by_cases hjr : j = r
                  · subst hjr; simp [Ne.symm hne] at h1 h2 ⊢; omega
                  · simp [hji, hjr] at h1 h2 ⊢; omega
            _ = 2 * (k - 1) := by
                -- Reuse the exact same pair-count identity from `degreeOf_polyDelta`!
                have hcard_lt : (Finset.univ.filter (fun r : Fin k => j < r)).card +
                    (Finset.univ.filter (fun i : Fin k => i < j)).card =
                    (Finset.univ.filter (fun t : Fin k => t ≠ j)).card := by
                  rw [← Finset.card_union_of_disjoint]
                  · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    · rintro (h1 | h2); exact ne_of_gt h1; exact ne_of_lt h2
                    · intro hne; rcases lt_or_gt_of_ne hne with h1 | h2; exact Or.inr h1; exact Or.inl h2
                  · rw [Finset.disjoint_filter]; intro t _ h1 h2; exact lt_asymm h1 h2
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
                have hA : (∑ r ∈ Finset.univ.filter (fun r : Fin k => j < r),
                    if j = j ∨ j = r then 2 else 0) =
                    (Finset.univ.filter (fun r : Fin k => j < r)).card * 2 := by
                  simp
                have hB : (∑ i ∈ Finset.univ.erase j, ∑ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
                    if j = i ∨ j = r then 2 else 0) =
                    (Finset.univ.filter (fun i : Fin k => i < j)).card * 2 := by
                  have hsub : Finset.univ.filter (fun i : Fin k => i < j) ⊆ Finset.univ.erase j := by
                    intro i hi
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    exact Finset.mem_erase.mpr ⟨ne_of_lt hi, Finset.mem_univ i⟩
                  rw [← Finset.sum_subset hsub]
                  · have hconst : ∑ _i ∈ Finset.univ.filter (fun i : Fin k => i < j), 2 =
                        (Finset.univ.filter (fun i : Fin k => i < j)).card * 2 := by simp
                    rw [← hconst]
                    refine Finset.sum_congr rfl fun i hi => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    have hmem : j ∈ Finset.univ.filter (fun r : Fin k => i < r) := by simp [hi]
                    rw [← Finset.add_sum_erase _ _ hmem]
                    simp only [or_true, ↓reduceIte]
                    have hz : ∑ r ∈ (Finset.univ.filter (fun r : Fin k => i < r)).erase j,
                        (if j = i ∨ j = r then 2 else 0) = 0 := by
                      refine Finset.sum_eq_zero fun r hr => ?_
                      simp [ne_of_gt hi, Ne.symm (Finset.mem_erase.mp hr).1]
                    rw [hz, add_zero]
                  · intro i hi hnot
                    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                    refine Finset.sum_eq_zero fun r hr => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                    simp [Ne.symm hi, show j ≠ r from fun h => hnot (h ▸ hr)]
                rw [hA, hB, ← add_mul, hcard_lt, mul_comm]
                have hcard_ne : (Finset.univ.filter (fun t : Fin k => t ≠ j)).card = k - 1 := by
                  have h1 : Finset.univ.filter (fun t : Fin k => t ≠ j) = Finset.univ.erase j := by
                    ext t; simp
                  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
                rw [hcard_ne]
    _ = 4 * k - 3 := by omega

lemma degreeOf_polyV_le {k : ℕ} (j : Fin k) : (polyV k).degreeOf j ≤ 4 * k - 2 := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
  unfold polyV
  calc _ ≤ (∏ i : Fin k, (X i ^ (i.val + 2) : MvPolynomial (Fin k) ℤ)).degreeOf j +
          (∏ i : Fin k, ∏ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
            ((1 - (1 - X i) * X r) * (1 - X i * (1 - X r)) * (1 - (1 - X i) * (1 - X r)) :
              MvPolynomial (Fin k) ℤ)).degreeOf j := degreeOf_mul_le j _ _
    _ ≤ (k + 1) + 3 * (k - 1) := by
        refine Nat.add_le_add ?_ ?_
        · calc _ ≤ ∑ i : Fin k, (X i ^ (i.val + 2) : MvPolynomial (Fin k) ℤ).degreeOf j :=
                degreeOf_prod_le j _ _
            _ ≤ ∑ i : Fin k, if i = j then k + 1 else 0 := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hij : i = j
                · subst hij
                  simp only [↓reduceIte]
                  calc (X i ^ (i.val + 2) : MvPolynomial (Fin k) ℤ).degreeOf i
                      ≤ (i.val + 2) * (X i : MvPolynomial (Fin k) ℤ).degreeOf i := degreeOf_pow_le i _ _
                    _ ≤ k + 1 := by simp only [degreeOf_X, ↓reduceIte, mul_one]; have := i.isLt; omega
                · simp only [hij, ↓reduceIte]
                  have hle := degreeOf_pow_le j (X i : MvPolynomial (Fin k) ℤ) (i.val + 2)
                  simp [degreeOf_X, Ne.symm hij] at hle; exact le_of_eq hle
            _ = k + 1 := by simp
        · calc _ ≤ ∑ i : Fin k, ∑ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
                  ((1 - (1 - X i) * X r) * (1 - X i * (1 - X r)) * (1 - (1 - X i) * (1 - X r)) :
                    MvPolynomial (Fin k) ℤ).degreeOf j :=
                le_trans (degreeOf_prod_le j _ _) (Finset.sum_le_sum fun i _ => degreeOf_prod_le j _ _)
            _ ≤ ∑ i : Fin k, ∑ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
                  if j = i ∨ j = r then 3 else 0 := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r hr => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                have hne : i ≠ r := ne_of_lt hr
                have h1 := degreeOf_linPair_le i r true false j
                have h2 := degreeOf_linPair_le i r false true j
                have h3 := degreeOf_linPair_le i r true true j
                have hmul1 := degreeOf_mul_le j
                  ((1 - (1 - X i) * X r) * (1 - X i * (1 - X r)) : MvPolynomial (Fin k) ℤ)
                  (1 - (1 - X i) * (1 - X r))
                have hmul2 := degreeOf_mul_le j
                  (1 - (1 - X i) * X r : MvPolynomial (Fin k) ℤ)
                  (1 - X i * (1 - X r))
                simp only [flipExpr, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3
                by_cases hji : j = i
                · subst hji; simp [hne] at h1 h2 h3 ⊢; omega
                · by_cases hjr : j = r
                  · subst hjr; simp [Ne.symm hne] at h1 h2 h3 ⊢; omega
                  · simp [hji, hjr] at h1 h2 h3 ⊢; omega
            _ = 3 * (k - 1) := by
                have hcard_lt : (Finset.univ.filter (fun r : Fin k => j < r)).card +
                    (Finset.univ.filter (fun i : Fin k => i < j)).card =
                    (Finset.univ.filter (fun t : Fin k => t ≠ j)).card := by
                  rw [← Finset.card_union_of_disjoint]
                  · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    · rintro (h1 | h2); exact ne_of_gt h1; exact ne_of_lt h2
                    · intro hne; rcases lt_or_gt_of_ne hne with h1 | h2; exact Or.inr h1; exact Or.inl h2
                  · rw [Finset.disjoint_filter]; intro t _ h1 h2; exact lt_asymm h1 h2
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
                have hA : (∑ r ∈ Finset.univ.filter (fun r : Fin k => j < r),
                    if j = j ∨ j = r then 3 else 0) =
                    (Finset.univ.filter (fun r : Fin k => j < r)).card * 3 := by simp
                have hB : (∑ i ∈ Finset.univ.erase j, ∑ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
                    if j = i ∨ j = r then 3 else 0) =
                    (Finset.univ.filter (fun i : Fin k => i < j)).card * 3 := by
                  have hsub : Finset.univ.filter (fun i : Fin k => i < j) ⊆ Finset.univ.erase j := by
                    intro i hi
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    exact Finset.mem_erase.mpr ⟨ne_of_lt hi, Finset.mem_univ i⟩
                  rw [← Finset.sum_subset hsub]
                  · have hconst : ∑ _i ∈ Finset.univ.filter (fun i : Fin k => i < j), 3 =
                        (Finset.univ.filter (fun i : Fin k => i < j)).card * 3 := by simp
                    rw [← hconst]
                    refine Finset.sum_congr rfl fun i hi => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    have hmem : j ∈ Finset.univ.filter (fun r : Fin k => i < r) := by simp [hi]
                    rw [← Finset.add_sum_erase _ _ hmem]
                    simp only [or_true, ↓reduceIte]
                    have hz : ∑ r ∈ (Finset.univ.filter (fun r : Fin k => i < r)).erase j,
                        (if j = i ∨ j = r then 3 else 0) = 0 := by
                      refine Finset.sum_eq_zero fun r hr => ?_
                      simp [ne_of_gt hi, Ne.symm (Finset.mem_erase.mp hr).1]
                    rw [hz, add_zero]
                  · intro i hi hnot
                    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                    refine Finset.sum_eq_zero fun r hr => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                    simp [Ne.symm hi, show j ≠ r from fun h => hnot (h ▸ hr)]
                rw [hA, hB, ← add_mul, hcard_lt, mul_comm]
                have hcard_ne : (Finset.univ.filter (fun t : Fin k => t ≠ j)).card = k - 1 := by
                  have h1 : Finset.univ.filter (fun t : Fin k => t ≠ j) = Finset.univ.erase j := by
                    ext t; simp
                  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
                rw [hcard_ne]
    _ = 4 * k - 2 := by omega

lemma degreeOf_antisym_le {k D : ℕ} (p : MvPolynomial (Fin k) ℤ)
    (hp : ∀ i : Fin k, p.degreeOf i ≤ D) (j : Fin k) :
    (antisym p).degreeOf j ≤ D := by
  unfold antisym
  refine degreeOf_sum_le j Finset.univ _ _ fun g _ => ?_
  rw [zsmul_eq_mul, ← eq_intCast C]
  calc (C (wbSign g) * wbAction g p).degreeOf j
      ≤ (C (wbSign g) : MvPolynomial (Fin k) ℤ).degreeOf j + (wbAction g p).degreeOf j :=
        degreeOf_mul_le j _ _
    _ ≤ 0 + p.degreeOf (g.1.symm j) := by rw [degreeOf_C]; exact Nat.add_le_add_left (degreeOf_wbAction_le g p j) _
    _ ≤ D := by rw [zero_add]; exact hp _

lemma degreeOf_polyOmega_le_k_sub_one {k : ℕ} (j : Fin k) : (polyOmega k).degreeOf j ≤ k - 1 := by
  by_cases h0 : evalZ (polyOmega k) = 0
  · have hq : polyOmega k = 0 := evalZ_injective (by rw [h0, map_zero])
    simp [hq]
  · have hphi := polyPhi_eq_delta_mul_omega k
    have hdeg_phi : (polyPhi k).degreeOf j ≤ 4 * k - 3 := by
      unfold polyPhi polyH0 polyHf
      rw [zsmul_eq_mul, ← eq_intCast C]
      calc (C ((-1 : ℤ) ^ k) * antisym (polyU k * ∏ i : Fin k, X i ^ 0)).degreeOf j
          ≤ 0 + (antisym (polyU k)).degreeOf j := by
            have := degreeOf_mul_le j (C ((-1 : ℤ) ^ k) : MvPolynomial (Fin k) ℤ) (antisym (polyU k))
            simp only [pow_zero, Finset.prod_const_one, mul_one, degreeOf_C] at this ⊢
            exact this
        _ ≤ 4 * k - 3 := by rw [zero_add]; exact degreeOf_antisym_le (polyU k) degreeOf_polyU_le j
    rw [hphi, degreeOf_mul_eq j (polyDelta_ne_zero k) h0, degreeOf_polyDelta j,
      degreeOf_evalZ] at hdeg_phi
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
    omega

lemma degreeOf_polyL_le_k_sub_one {k : ℕ} (j : Fin k) : (polyL k).degreeOf j ≤ k - 1 := by
  by_cases h0 : evalZ (polyL k) = 0
  · have hq : polyL k = 0 := evalZ_injective (by rw [h0, map_zero])
    simp [hq]
  · have hV := antisym_polyV_eq_delta_mul_L k
    have hdeg_V : (((-1 : ℤ) ^ k) • antisym (polyV k)).degreeOf j ≤ 4 * k - 2 := by
      rw [zsmul_eq_mul, ← eq_intCast C]
      calc (C ((-1 : ℤ) ^ k) * antisym (polyV k)).degreeOf j
          ≤ 0 + (antisym (polyV k)).degreeOf j := by
            have := degreeOf_mul_le j (C ((-1 : ℤ) ^ k) : MvPolynomial (Fin k) ℤ) (antisym (polyV k))
            simp only [degreeOf_C] at this; exact this
        _ ≤ 4 * k - 2 := by rw [zero_add]; exact degreeOf_antisym_le (polyV k) degreeOf_polyV_le j
    rw [hV, degreeOf_mul_eq j (polyDelta_ne_zero k) h0, degreeOf_polyDelta j,
      degreeOf_evalZ] at hdeg_V
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
    omega

/-! ## Subsubsublemma 1.5.2.3: Evaluation at `x_k = 0` and `x_k = 1` -/

/-- Evaluation homomorphism setting the last variable `X (Fin.last k)` to `0` and keeping
the first `k` variables `X i.castSucc ↦ X i`. -/
noncomputable def evalLastZero (k : ℕ) : MvPolynomial (Fin (k + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin k) ℤ :=
  MvPolynomial.aeval (Fin.snoc (fun i : Fin k => X i) (0 : MvPolynomial (Fin k) ℤ))

/-- Helper: `evalLastZero k (polyDelta (k + 1)) = (∏ i : Fin k, zVar i) * polyDelta k`. -/
lemma evalLastZero_polyDelta (k : ℕ) :
    evalLastZero k (polyDelta (k + 1)) = (∏ i : Fin k, zVar i) * polyDelta k := by
  unfold polyDelta
  rw [map_mul, map_prod, map_prod, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hlast_lin : evalLastZero k (1 - 2 * X (Fin.last k)) = 1 := by
    simp [evalLastZero]
  have hlast_pairs : evalLastZero k (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => Fin.last k < j),
      (zVar (Fin.last k) - zVar j)) = 1 := by
    have hfilt : Finset.univ.filter (fun j : Fin (k + 1) => Fin.last k < j) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact not_lt.mpr (Fin.le_last j)
    rw [hfilt, Finset.prod_empty, map_one]
  rw [hlast_lin, hlast_pairs, mul_one, mul_one]
  -- Split each inner product `∏_{j > i.castSucc}` into `j = Fin.last k` and `j = r.castSucc` (`i < r`)
  have hinner : ∀ i : Fin k,
      evalLastZero k (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.castSucc < j),
        (zVar i.castSucc - zVar j)) =
      zVar i * ∏ r ∈ Finset.univ.filter (fun r : Fin k => i < r), (zVar i - zVar r) := by
    intro i
    have hmem : Fin.last k ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.castSucc < j) := by
      simp [Fin.castSucc_lt_last]
    rw [← Finset.mul_prod_erase _ _ hmem, map_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · simp only [zVar, map_sub, map_mul, map_one, evalLastZero, aeval_X, Fin.snoc_castSucc,
        Fin.snoc_last, sub_zero, zero_mul]
    · rw [map_prod]
      refine Finset.prod_bij (fun j hj => j.castPred (Finset.mem_erase.mp hj).1) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt : i.castSucc < j := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact hlt
      · intro a ha b hb h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨r.castSucc, ?_, by simp⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.castSucc_ne_last r, Fin.castSucc_lt_castSucc_iff.mpr hr⟩
      · intro j hj
        have hne : j ≠ Fin.last k := (Finset.mem_erase.mp hj).1
        have hXj : evalLastZero k (X j) = X (j.castPred hne) := by
          have hj_eq : j = (j.castPred hne).castSucc := (Fin.castSucc_castPred j hne).symm
          unfold evalLastZero
          rw [aeval_X]
          conv_lhs => rw [hj_eq]
          exact Fin.snoc_castSucc _ _ _
        have hXi : evalLastZero k (X i.castSucc) = X i := by simp [evalLastZero]
        simp only [zVar, map_sub, map_mul, map_one, hXi, hXj]
  simp_rw [hinner, Finset.prod_mul_distrib]
  have hlin : (∏ i : Fin k, evalLastZero k (1 - 2 * X i.castSucc)) = ∏ i : Fin k, (1 - 2 * X i) := by
    refine Finset.prod_congr rfl fun i _ => by
      rw [map_sub, map_one, map_mul, map_ofNat]
      simp [evalLastZero]
  rw [hlin]
  ring

/-- **Subsubsublemma 1.5.2.3 (`paper.tex` Lemma 4.1(1)):**
`Ω_{k+1}(z_1, ..., z_k, 0) = Ω_k(z_1, ..., z_k)`. -/
theorem polyOmega_eval_zero (k : ℕ) :
    evalLastZero k (polyOmega (k + 1)) = polyOmega k := by
  -- Apply `evalLastZero k` to `polyPhi (k + 1) = polyDelta (k + 1) * evalZ (polyOmega (k + 1))`
  have hcomm : (evalLastZero k).comp (evalZ (R := ℤ) (k := k + 1)) =
      (evalZ (R := ℤ) (k := k)).comp (evalLastZero k) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [evalLastZero, evalZ, zVar]
    · simp [evalLastZero, evalZ, zVar]
  have hLHS : evalLastZero k (polyPhi (k + 1)) = (∏ i : Fin k, zVar i) * polyPhi k := by
    unfold polyPhi polyH0 polyHf antisym
    simp only [pow_zero, Finset.prod_const_one, mul_one, map_smul, map_sum]
    -- Every `g ∈ WB (k + 1)` vanishes under `evalLastZero k` UNLESS `g.1 (Fin.last k) = Fin.last k` and `g.2 (Fin.last k) = true`!
    let Good : Finset (WB (k + 1)) :=
      Finset.univ.filter (fun g : WB (k + 1) => g.1 (Fin.last k) = Fin.last k ∧ g.2 (Fin.last k) = true)
    have hvanish : ∀ g : WB (k + 1), g ∉ Good → evalLastZero k (wbAction g (polyU (k + 1))) = 0 := by
      intro g hg
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hg
      let r : Fin (k + 1) := g.1.symm (Fin.last k)
      have hgr : g.1 r = Fin.last k := Equiv.apply_symm_apply g.1 (Fin.last k)
      unfold polyU
      rw [map_mul, map_mul, map_prod, map_prod]
      have hfactor0 : evalLastZero k (wbAction g (X r ^ (k + 1) * (1 - X r) ^ (k + 1 - 1 - r.val))) = 0 := by
        simp only [map_mul, map_pow, map_sub, map_one, wbAction_X, hgr]
        cases hbr : g.2 r
        · simp [flipExpr, evalLastZero]
        · have hrne : r ≠ Fin.last k := by
            intro hrl
            have h1 : g.1 (Fin.last k) = Fin.last k := hrl ▸ hgr
            have h2 : g.2 (Fin.last k) = true := hrl ▸ hbr
            exact hg h1 h2
          have hrlt : r.val < k := by
            have := r.isLt
            have hne : r.val ≠ k := fun h => hrne (Fin.ext h)
            omega
          have hpos : k + 1 - 1 - r.val ≠ 0 := by omega
          simp only [flipExpr, ↓reduceIte, map_sub, map_one, evalLastZero, aeval_X, Fin.snoc_last,
            sub_zero, sub_self]
          rw [zero_pow hpos, mul_zero]
      have hprod0 : (∏ i : Fin (k + 1), evalLastZero k (wbAction g (X i ^ (k + 1) * (1 - X i) ^ (k + 1 - 1 - i.val)))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) hfactor0
      rw [hprod0, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ Good) (fun g _ hng => by rw [hvanish g hng, smul_zero])]
    let permExt (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.lastCases (Fin.last k) (fun i => (π i).castSucc)
        invFun := Fin.lastCases (Fin.last k) (fun i => (π.symm i).castSucc)
        left_inv := fun x => Fin.lastCases (by simp) (fun i => by simp) x
        right_inv := fun x => Fin.lastCases (by simp) (fun i => by simp) x }
    let liftWB (h : WB k) : WB (k + 1) := (permExt h.1, Fin.snoc (α := fun _ => Bool) h.2 true)
    have hpermExt_sign : ∀ π : Equiv.Perm (Fin k), Equiv.Perm.sign (permExt π) = Equiv.Perm.sign π := by
      intro π
      let φ : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k + 1)) :=
        { toFun := permExt
          map_one' := by ext x; refine Fin.lastCases (by simp [permExt]) (fun i => by simp [permExt]) x
          map_mul' := fun a b => by
            ext x; refine Fin.lastCases (by simp [permExt]) (fun i => by simp [permExt]) x }
      have hswap : ∀ a b : Fin k, φ (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
        intro a b; ext x
        refine Fin.lastCases ?_ (fun i => ?_) x
        · simp [φ, permExt, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm]
        · by_cases h1 : i = a
          · subst h1; simp [φ, permExt]
          · by_cases h2 : i = b
            · subst h2; simp [φ, permExt]
            · simp [φ, permExt, Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne (fun h => h1 (Fin.castSucc_inj.mp h))
                  (fun h => h2 (Fin.castSucc_inj.mp h))]
      change Equiv.Perm.sign (φ π) = Equiv.Perm.sign π
      refine Equiv.Perm.swap_induction_on π (by simp) ?_
      intro f x y hxy ih
      rw [map_mul, map_mul, map_mul, hswap, ih, Equiv.Perm.sign_swap hxy,
        Equiv.Perm.sign_swap (fun h => hxy (Fin.castSucc_inj.mp h))]
    have hlift_sign : ∀ h : WB k, wbSign (liftWB h) = -wbSign h := by
      intro h
      unfold wbSign liftWB flipCount
      rw [hpermExt_sign]
      have hcard : (Finset.univ.filter (fun i : Fin (k + 1) =>
          Fin.snoc (α := fun _ => Bool) h.2 true i = true)).card =
          (Finset.univ.filter (fun i : Fin k => h.2 i = true)).card + 1 := by
        have hmem : Fin.last k ∈ Finset.univ.filter (fun i : Fin (k + 1) =>
            Fin.snoc (α := fun _ => Bool) h.2 true i = true) := by simp
        rw [← Finset.card_erase_add_one hmem]
        congr 1
        refine Finset.card_bij (fun i hi => i.castPred (Finset.mem_erase.mp hi).1) ?_ ?_ ?_
        · intro i hi
          have hne : i ≠ Fin.last k := (Finset.mem_erase.mp hi).1
          have htr := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          have hi_eq : i = (i.castPred hne).castSucc := (Fin.castSucc_castPred i hne).symm
          rw [hi_eq, Fin.snoc_castSucc] at htr
          simp [htr]
        · intro a ha b hb heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨r.castSucc, ?_, by simp⟩
          simp [Fin.castSucc_ne_last, hr]
      rw [hcard, pow_succ]; ring
    have hlift_val : ∀ h : WB k,
        evalLastZero k (wbAction (liftWB h) (polyU (k + 1))) =
        (∏ i : Fin k, zVar i) * wbAction h (polyU k) := by
      intro h
      have hX_cast : ∀ i : Fin k,
          evalLastZero k (wbAction (liftWB h) (X i.castSucc)) = wbAction h (X i) := by
        intro i
        simp only [wbAction_X, liftWB, permExt, Equiv.coe_fn_mk, Fin.lastCases_castSucc,
          Fin.snoc_castSucc]
        cases h.2 i <;> simp [flipExpr, evalLastZero]
      have hX_last : evalLastZero k (wbAction (liftWB h) (X (Fin.last k))) = 1 := by
        simp [wbAction_X, liftWB, permExt, flipExpr, evalLastZero]
      unfold polyU
      rw [map_mul, map_mul, map_prod, map_prod, map_prod, map_prod,
        Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hlast1 : evalLastZero k (wbAction (liftWB h)
          (X (Fin.last k) ^ (k + 1) * (1 - X (Fin.last k)) ^ (k + 1 - 1 - (Fin.last k).val))) = 1 := by
        simp [hX_last]
      have hlast2 : evalLastZero k (wbAction (liftWB h)
          (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => Fin.last k < j),
            (1 - X (Fin.last k) * (1 - X j)) * (1 - (1 - X (Fin.last k)) * (1 - X j)))) = 1 := by
        have hfilt : Finset.univ.filter (fun j : Fin (k + 1) => Fin.last k < j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact not_lt.mpr (Fin.le_last j)
        rw [hfilt, Finset.prod_empty, map_one, map_one]
      rw [hlast1, hlast2, mul_one, mul_one]
      have hP1 : (∏ i : Fin k, evalLastZero k (wbAction (liftWB h)
            (X i.castSucc ^ (k + 1) * (1 - X i.castSucc) ^ (k + 1 - 1 - i.castSucc.val)))) =
          (∏ i : Fin k, zVar i) *
          wbAction h (∏ i : Fin k, X i ^ k * (1 - X i) ^ (k - 1 - i.val)) := by
        have hperm_z : (∏ i : Fin k, (zVar i : MvPolynomial (Fin k) ℤ)) =
            ∏ i : Fin k, wbAction h (zVar i) := by
          simp_rw [wbAction_zVar]
          exact (Fintype.prod_equiv h.1 _ _ fun _ => rfl).symm
        rw [hperm_z, map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [map_mul, map_pow, map_sub, map_one, hX_cast i, zVar, Fin.val_castSucc]
        have hexp : k + 1 - 1 - i.val = (k - 1 - i.val) + 1 := by have := i.isLt; omega
        rw [hexp, pow_succ, pow_succ]
        ring
      have hP2 : (∏ i : Fin k, evalLastZero k (wbAction (liftWB h)
            (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.castSucc < j),
              (1 - X i.castSucc * (1 - X j)) * (1 - (1 - X i.castSucc) * (1 - X j))))) =
          wbAction h (∏ i : Fin k, ∏ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
            (1 - X i * (1 - X r)) * (1 - (1 - X i) * (1 - X r))) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hmem : Fin.last k ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.castSucc < j) := by
          simp [Fin.castSucc_lt_last]
        rw [← Finset.mul_prod_erase _ _ hmem, map_mul, map_mul]
        have hpair_last : evalLastZero k (wbAction (liftWB h)
            ((1 - X i.castSucc * (1 - X (Fin.last k))) *
             (1 - (1 - X i.castSucc) * (1 - X (Fin.last k))))) = 1 := by
          simp [hX_last]
        rw [hpair_last, one_mul, map_prod, map_prod, map_prod]
        refine Finset.prod_bij (fun j hj => j.castPred (Finset.mem_erase.mp hj).1) ?_ ?_ ?_ ?_
        · intro j hj
          have hlt : i.castSucc < j := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          exact hlt
        · intro a ha b hb heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨r.castSucc, ?_, by simp⟩
          simp [Fin.castSucc_ne_last, hr]
        · intro j hj
          have hne : j ≠ Fin.last k := (Finset.mem_erase.mp hj).1
          have hj_eq : j = (j.castPred hne).castSucc := (Fin.castSucc_castPred j hne).symm
          conv_lhs => rw [hj_eq]
          simp only [map_mul, map_sub, map_one, hX_cast]
      rw [hP1, hP2, map_mul, mul_assoc]
    rw [Finset.smul_sum, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
    symm
    refine Finset.sum_bij (fun h _ => liftWB h) ?_ ?_ ?_ ?_
    · intro h _
      simp [Good, liftWB, permExt]
    · intro a _ b _ heq
      have h1 : permExt a.1 = permExt b.1 := congrArg Prod.fst heq
      have h2 : Fin.snoc (α := fun _ => Bool) a.2 true = Fin.snoc (α := fun _ => Bool) b.2 true :=
        congrArg Prod.snd heq
      refine Prod.ext ?_ ?_
      · ext i
        have := congrArg (fun π => π i.castSucc) h1
        simpa [permExt] using congrArg Fin.val this
      · ext i
        have := congrFun h2 i.castSucc
        simpa using this
    · intro g hg
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have hne_last : ∀ i : Fin k, g.1 i.castSucc ≠ Fin.last k := fun i h =>
        Fin.castSucc_ne_last i (g.1.injective (h.trans hg.1.symm))
      have hne_last_symm : ∀ i : Fin k, g.1.symm i.castSucc ≠ Fin.last k := fun i h =>
        Fin.castSucc_ne_last i (g.1.symm.injective (h.trans (Equiv.symm_apply_eq g.1 |>.mpr hg.1.symm).symm))
      let π : Equiv.Perm (Fin k) :=
        { toFun := fun i => (g.1 i.castSucc).castPred (hne_last i)
          invFun := fun i => (g.1.symm i.castSucc).castPred (hne_last_symm i)
          left_inv := fun i => by
            apply Fin.castSucc_injective
            rw [Fin.castSucc_castPred, Fin.castSucc_castPred, Equiv.symm_apply_apply]
          right_inv := fun i => by
            apply Fin.castSucc_injective
            rw [Fin.castSucc_castPred, Fin.castSucc_castPred, Equiv.apply_symm_apply] }
      refine ⟨(π, fun i => g.2 i.castSucc), Finset.mem_univ _, ?_⟩
      refine Prod.ext ?_ ?_
      · ext x
        refine Fin.lastCases ?_ (fun i => ?_) x
        · simp [liftWB, permExt, hg.1]
        · simp [liftWB, permExt, π]
      · ext x
        refine Fin.lastCases ?_ (fun i => ?_) x
        · simp [liftWB, hg.2]
        · simp [liftWB]
    · intro h _
      rw [hlift_sign, hlift_val, pow_succ]
      simp only [zsmul_eq_mul, Int.cast_id, Int.cast_neg, Int.cast_mul, Int.cast_one]
      ring
  have heq := congrArg (evalLastZero k) (polyPhi_eq_delta_mul_omega (k + 1))
  have hcomm_val : evalLastZero k (evalZ (polyOmega (k + 1))) = evalZ (evalLastZero k (polyOmega (k + 1))) :=
    AlgHom.congr_fun hcomm (polyOmega (k + 1))
  rw [hLHS, map_mul, evalLastZero_polyDelta, hcomm_val, polyPhi_eq_delta_mul_omega k] at heq
  have hz_nz : (∏ i : Fin k, (zVar i : MvPolynomial (Fin k) ℤ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ h0
    have := congrArg (MvPolynomial.eval (fun _ => (2 : ℤ))) h0
    simp [zVar] at this
  have hcancel : polyDelta k * evalZ (polyOmega k) = polyDelta k * evalZ (evalLastZero k (polyOmega (k + 1))) :=
    mul_left_cancel₀ hz_nz (by linear_combination heq)
  exact (evalZ_injective (mul_left_cancel₀ (polyDelta_ne_zero k) hcancel)).symm

end BehrendGogMagog
