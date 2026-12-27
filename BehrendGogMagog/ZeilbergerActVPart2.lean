module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import BehrendGogMagog.ZeilbergerActV

@[expose] public section

namespace BehrendGogMagog

open MvPolynomial

/-!
# Zeilberger Act V (Part 2): Subsublemma 1.5.2, Sublemma 1.5, and Lemma 4.1

This module completes Zeilberger Act V completely from first principles:
1. **Subsublemma 1.5.2 (`polyOmega_eval_inv_pair`, `polyOmega_eval_inv`, `polyOmega_eval_bar_inv`):**
   Reciprocal specializations of `Ω_{k+1}` at `t = z(1/x_j)` and `t = z(1/(1-x_j))`.
2. **Subsublemma 1.5.1 & Sublemma 1.5 (`polyL_eq_polyOmega_sq`, `zeilberger_sublemma_1_5`):**
   `Δ_k * 𝒜(V_k) = (-1)^k * Φ_k^2 = (-1)^k * H_0^2`.
3. **Lemma 4.1 (`polyOmega_degreeOf_le`):**
   `deg_{z_j} Ω_{k+1} ≤ k / 2`.
-/

/-! ## Generic Evaluation of Polynomials and Field Helpers -/

/-- Evaluate `Q ∈ ℤ[z_1, ..., z_k]` at `(v 0 * (1 - v 0), ..., v (k-1) * (1 - v (k-1)))` in any commutative ring `A`. -/
noncomputable def evalZAt {A : Type*} [CommRing A] {k : ℕ} (v : Fin k → A)
    (Q : MvPolynomial (Fin k) ℤ) : A :=
  MvPolynomial.eval₂ (Int.castRingHom A) (fun i => v i * (1 - v i)) Q

lemma eval₂_evalZ {A : Type*} [CommRing A] {k : ℕ} (v : Fin k → A)
    (Q : MvPolynomial (Fin k) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom A) v (evalZ Q) = evalZAt v Q := by
  have h : (MvPolynomial.eval₂Hom (Int.castRingHom A) v).comp (evalZ (R := ℤ) (k := k)).toRingHom =
      MvPolynomial.eval₂Hom (Int.castRingHom A) (fun i => v i * (1 - v i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evalZ]
    · intro i; simp [evalZ, zVar]
  exact RingHom.congr_fun h Q

lemma eval₂_rename {A : Type*} [CommRing A] {k m : ℕ} (v : Fin m → A) (f : Fin k → Fin m)
    (P : MvPolynomial (Fin k) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom A) v (MvPolynomial.rename f P) =
      MvPolynomial.eval₂ (Int.castRingHom A) (v ∘ f) P := by
  rw [MvPolynomial.eval₂_rename]

lemma evalZAt_perm {A : Type*} [CommRing A] {k : ℕ} (v : Fin k → A) (π : Equiv.Perm (Fin k))
    {Q : MvPolynomial (Fin k) ℤ} (hQ : Q.IsSymmetric) :
    evalZAt (v ∘ π) Q = evalZAt v Q := by
  unfold evalZAt
  change MvPolynomial.eval₂ (Int.castRingHom A) ((fun i => v i * (1 - v i)) ∘ π) Q = _
  rw [← eval₂_rename (v := fun i => v i * (1 - v i)) (f := π)]
  have hsym := hQ π
  exact congrArg (MvPolynomial.eval₂ (Int.castRingHom A) (fun i => v i * (1 - v i))) hsym

lemma evalZAt_wbFlip {A : Type*} [CommRing A] {k : ℕ} (v : Fin k → A) (ε : Fin k → Bool)
    (Q : MvPolynomial (Fin k) ℤ) :
    evalZAt (fun i => flipExpr (ε i) (v i)) Q = evalZAt v Q := by
  unfold evalZAt
  congr 1; ext i
  cases h : ε i
  · simp [flipExpr, h]
  · simp [flipExpr, h]; ring

lemma eval₂_evalLastZero {A : Type*} [CommRing A] {k : ℕ} (v : Fin k → A)
    (P : MvPolynomial (Fin (k + 1)) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom A) v (evalLastZero k P) =
      MvPolynomial.eval₂ (Int.castRingHom A) (Fin.snoc v 0) P := by
  have h : (MvPolynomial.eval₂Hom (Int.castRingHom A) v).comp (evalLastZero k).toRingHom =
      MvPolynomial.eval₂Hom (Int.castRingHom A) (Fin.snoc v 0) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evalLastZero]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [evalLastZero]
      · simp [evalLastZero]
  exact RingHom.congr_fun h P

/-- Evaluating `Ω_{k+1}` with last entry `0` or `1` gives `Ω_k`. -/
lemma evalZAt_polyOmega_snoc_zero {A : Type*} [CommRing A] {k : ℕ} (v : Fin k → A) :
    evalZAt (Fin.snoc v 0) (polyOmega (k + 1)) = evalZAt v (polyOmega k) := by
  have h := congrArg (MvPolynomial.eval₂ (Int.castRingHom A) (fun i => v i * (1 - v i)))
    (polyOmega_eval_zero k)
  rw [eval₂_evalLastZero] at h
  unfold evalZAt
  convert h using 2
  ext i
  refine Fin.lastCases (by simp) (fun j => by simp) i

lemma evalZAt_polyOmega_snoc_one {A : Type*} [CommRing A] {k : ℕ} (v : Fin k → A) :
    evalZAt (Fin.snoc v 1) (polyOmega (k + 1)) = evalZAt v (polyOmega k) := by
  have h : (fun i : Fin (k + 1) => Fin.snoc (α := fun _ => A) v 1 i * (1 - Fin.snoc (α := fun _ => A) v 1 i)) =
      (fun i : Fin (k + 1) => Fin.snoc (α := fun _ => A) v 0 i * (1 - Fin.snoc (α := fun _ => A) v 0 i)) := by
    ext i; refine Fin.lastCases (by simp) (fun j => by simp) i
  have heq : evalZAt (Fin.snoc v 1) (polyOmega (k + 1)) = evalZAt (Fin.snoc v 0) (polyOmega (k + 1)) := by
    unfold evalZAt; rw [h]
  rw [heq, evalZAt_polyOmega_snoc_zero]

/-! ## Subsubsubsublemma 1.5.2.2.1 (6-Line Pigeonhole Vanishing) -/

/-- **Subsubsubsublemma 1.5.2.2.1:** In any commutative ring `A`, if `x₀ * x₁ = 1` and
`(1 - x₁) * x₂ = 1`, then for every `(π, ε) ∈ W(B_{k})`, if `0, 1, 2` are among the images
of `π` (for `k ≥ 3`), the pair-factor product in `polyU k` vanishes at `v`! -/
lemma pairProd_vanish_of_triple {A : Type*} [CommRing A] {k : ℕ} (v : Fin k → A)
    {i₀ i₁ i₂ : Fin k} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hr1 : v i₀ * v i₁ = 1) (hr2 : (1 - v i₁) * v i₂ = 1)
    (g : WB k) :
    MvPolynomial.eval₂ (Int.castRingHom A) v (wbAction g (polyU k)) = 0 := by
  -- Note the third relation `(1 - v i₀) * (1 - v i₂) = 1`:
  -- Wait: `(1 - v i₀) * (1 - v i₂) = 1 - v i₀ - v i₂ + v i₀ v i₂`:
  -- Multiply by `v i₁`? Even simpler:
  -- `(1 - v i₁) * v i₂ = 1 ⟹ v i₂ - v i₁ v i₂ = 1 ⟹ v i₁ v i₂ = v i₂ - 1`.
  -- Multiply `v i₀ * v i₁ = 1` by `v i₂`: `v i₀ (v i₂ - 1) = v i₂ ⟹ v i₀ v i₂ - v i₀ - v i₂ = 0 ⟹ (1 - v i₀)(1 - v i₂) = 1`!
  have hr3 : (1 - v i₀) * (1 - v i₂) = 1 := by
    have h1 : v i₁ * v i₂ = v i₂ - 1 := by linear_combination -hr2
    have h2 : v i₀ * (v i₁ * v i₂) = v i₂ := by rw [← mul_assoc, hr1, one_mul]
    rw [h1] at h2
    linear_combination h2
  -- Let `p₀, p₁, p₂` be the preimages of `i₀, i₁, i₂` under `g.1`
  let p₀ := g.1.symm i₀
  let p₁ := g.1.symm i₁
  let p₂ := g.1.symm i₂
  have hp01 : p₀ ≠ p₁ := fun h => h01 (g.1.symm.injective h)
  have hp02 : p₀ ≠ p₂ := fun h => h02 (g.1.symm.injective h)
  have hp12 : p₁ ≠ p₂ := fun h => h12 (g.1.symm.injective h)
  -- Helper: if `a < b` and `(1 - w_a * (1 - w_b)) * (1 - (1 - w_a) * (1 - w_b)) = 0`, then whole term is 0!
  have hkill : ∀ a b : Fin k, a < b →
      (1 - flipExpr (g.2 a) (v (g.1 a)) * (1 - flipExpr (g.2 b) (v (g.1 b)))) *
      (1 - (1 - flipExpr (g.2 a) (v (g.1 a))) * (1 - flipExpr (g.2 b) (v (g.1 b)))) = 0 →
      MvPolynomial.eval₂ (Int.castRingHom A) v (wbAction g (polyU k)) = 0 := by
    intro a b hab hzero
    unfold polyU
    rw [map_mul, eval₂_mul, map_prod, eval₂_prod, map_prod, eval₂_prod]
    have hinner : MvPolynomial.eval₂ (Int.castRingHom A) v (wbAction g
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => a < j),
          (1 - X a * (1 - X j)) * (1 - (1 - X a) * (1 - X j)))) = 0 := by
      rw [map_prod, eval₂_prod]
      refine Finset.prod_eq_zero (show b ∈ Finset.univ.filter (fun j : Fin k => a < j) by simp [hab]) ?_
      simp only [map_mul, map_sub, map_one, eval₂_mul, eval₂_sub, eval₂_one, wbAction_X]
      have hf : ∀ t : Fin k, MvPolynomial.eval₂ (Int.castRingHom A) v (flipExpr (g.2 t) (X (g.1 t))) =
          flipExpr (g.2 t) (v (g.1 t)) := fun t => by cases g.2 t <;> simp [flipExpr]
      rw [hf a, hf b]
      exact hzero
    have houter : (∏ i : Fin k, MvPolynomial.eval₂ (Int.castRingHom A) v (wbAction g
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          (1 - X i * (1 - X j)) * (1 - (1 - X i) * (1 - X j))))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) hinner
    rw [houter, mul_zero]
  -- Helper: if `x * y = 1` or `(1 - x) * y = 1`, then `(1 - flip b x * y) * (1 - (1 - flip b x) * y) = 0`!
  have hpair_zero : ∀ (ba : Bool) (x y : A), (x * y = 1 ∨ (1 - x) * y = 1) →
      (1 - flipExpr ba x * y) * (1 - (1 - flipExpr ba x) * y) = 0 := by
    intro ba x y hxy
    cases ba <;> rcases hxy with h | h <;> simp [flipExpr]
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring
  -- Whichever of `p₀, p₁, p₂` is largest kills the product!
  rcases lt_or_gt_of_ne hp01 with h01' | h10'
  · rcases lt_or_gt_of_ne hp12 with h12' | h21'
    · -- `p₂` is largest (`p₀ < p₂` and `p₁ < p₂`)
      cases hε : g.2 p₂
      · -- `1 - flip false (v i₂) = 1 - v i₂`, pairs with `i₀` via `hr3`!
        apply hkill p₀ p₂ (lt_trans h01' h12')
        simp only [p₀, p₂, Equiv.apply_symm_apply, hε, flipExpr, Bool.false_eq_true, ↓reduceIte]
        exact hpair_zero (g.2 p₀) (v i₀) (1 - v i₂) (Or.inr hr3)
      · -- `1 - flip true (v i₂) = v i₂`, pairs with `i₁` via `hr2`!
        apply hkill p₁ p₂ h12'
        simp only [p₁, p₂, Equiv.apply_symm_apply, hε, flipExpr, ↓reduceIte, sub_sub_cancel]
        exact hpair_zero (g.2 p₁) (v i₁) (v i₂) (Or.inr hr2)
    · -- `p₁` is largest (`p₀ < p₁` and `p₂ < p₁`)
      cases hε : g.2 p₁
      · -- `1 - flip false (v i₁) = 1 - v i₁`, pairs with `i₂` via `hr2`!
        apply hkill p₂ p₁ h21'
        simp only [p₂, p₁, Equiv.apply_symm_apply, hε, flipExpr, Bool.false_eq_true, ↓reduceIte]
        exact hpair_zero (g.2 p₂) (v i₂) (1 - v i₁) (Or.inl (by rw [mul_comm]; exact hr2))
      · -- `1 - flip true (v i₁) = v i₁`, pairs with `i₀` via `hr1`!
        apply hkill p₀ p₁ h01'
        simp only [p₀, p₁, Equiv.apply_symm_apply, hε, flipExpr, ↓reduceIte, sub_sub_cancel]
        exact hpair_zero (g.2 p₀) (v i₀) (v i₁) (Or.inl hr1)
  · rcases lt_or_gt_of_ne hp02 with h02' | h20'
    · -- `p₂` is largest (`p₀ < p₂` and `p₁ < p₂`)
      cases hε : g.2 p₂
      · apply hkill p₀ p₂ h02'
        simp only [p₀, p₂, Equiv.apply_symm_apply, hε, flipExpr, Bool.false_eq_true, ↓reduceIte]
        exact hpair_zero (g.2 p₀) (v i₀) (1 - v i₂) (Or.inr hr3)
      · apply hkill p₁ p₂ (lt_trans h10' h02')
        simp only [p₁, p₂, Equiv.apply_symm_apply, hε, flipExpr, ↓reduceIte, sub_sub_cancel]
        exact hpair_zero (g.2 p₁) (v i₁) (v i₂) (Or.inr hr2)
    · -- `p₀` is largest (`p₁ < p₀` and `p₂ < p₀`)
      cases hε : g.2 p₀
      · -- `1 - flip false (v i₀) = 1 - v i₀`, pairs with `i₂` via `hr3`!
        apply hkill p₂ p₀ h20'
        simp only [p₂, p₀, Equiv.apply_symm_apply, hε, flipExpr, Bool.false_eq_true, ↓reduceIte]
        exact hpair_zero (g.2 p₂) (v i₂) (1 - v i₀) (Or.inr (by rw [mul_comm]; exact hr3))
      · -- `1 - flip true (v i₀) = v i₀`, pairs with `i₁` via `hr1`!
        apply hkill p₁ p₀ h10'
        simp only [p₁, p₀, Equiv.apply_symm_apply, hε, flipExpr, ↓reduceIte, sub_sub_cancel]
        exact hpair_zero (g.2 p₁) (v i₁) (v i₀) (Or.inl (by rw [mul_comm]; exact hr1))

/-! ## Subsublemma 1.5.2: Reciprocal Specializations of `Ω_k` -/

/-- Helper: univariate polynomial `P : Polynomial K` with `natDegree ≤ d` agreeing with `Q`
at `d + 1` distinct points equals `Q`. -/
lemma poly_eq_of_eval_eq_on_finset {K : Type*} [Field K] {P Q : Polynomial K} {S : Finset K}
    (hP : P.natDegree ≤ S.card - 1) (hQ : Q.natDegree ≤ S.card - 1) (hS : 1 ≤ S.card)
    (heq : ∀ a ∈ S, P.eval a = Q.eval a) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).natDegree ≤ S.card - 1 :=
    le_trans (Polynomial.natDegree_sub_le P Q) (max_le hP hQ)
  have hroots : S.val ⊆ (P - Q).roots := by
    intro a ha
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub,
      heq a ha, sub_self]
  have hcard : S.card ≤ (P - Q).roots.card := by
    calc S.card = S.val.card := rfl
      _ ≤ (P - Q).roots.card := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hroots)
  have hle := Polynomial.card_roots' (P - Q)
  omega

/-- Helper: cleared-denominator evaluation of `polyDelta (m + 2)` at `(T⁻¹, T, y)`. -/
noncomputable def deltaClearedPoly {K : Type*} [Field K] {m : ℕ} (y : Fin m → K) : Polynomial K :=
  (Polynomial.X - Polynomial.C 2) * (1 - 2 * Polynomial.X) *
  (Polynomial.X - 1) * (1 + Polynomial.X ^ 3) *
  (∏ j : Fin m,
    (Polynomial.X - 1 - Polynomial.C (y j * (1 - y j)) * Polynomial.X ^ 2) *
    (Polynomial.X * (1 - Polynomial.X) - Polynomial.C (y j * (1 - y j)))) *
  Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom K) y (polyDelta m))

lemma deltaClearedPoly_eval_eq {K : Type*} [Field K] {m : ℕ} (y : Fin m → K)
    {t : K} (ht : t ≠ 0) :
    (deltaClearedPoly y).eval t =
      t ^ (2 * m + 3) * MvPolynomial.eval₂ (Int.castRingHom K)
        (Fin.cons t⁻¹ (Fin.cons t y)) (polyDelta (m + 2)) := by
  -- Expand `polyDelta (m + 2)` at `Fin.cons t⁻¹ (Fin.cons t y)` directly!
  let v : Fin (m + 2) → K := Fin.cons t⁻¹ (Fin.cons t y)
  have hv0 : v 0 = t⁻¹ := rfl
  have hv1 : v 1 = t := rfl
  have hvs : ∀ j : Fin m, v j.succ.succ = y j := fun j => rfl
  unfold polyDelta
  rw [eval₂_mul, eval₂_prod, eval₂_prod]
  -- Split `∏ i : Fin (m + 2)` twice using `Fin.prod_univ_succ`
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  -- Pair products from `i = 0` (`j = 1` and `j = r.succ.succ`)
  have hp0 : (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (0 : Fin (m + 2)) < j),
      MvPolynomial.eval₂ (Int.castRingHom K) v (zVar 0 - zVar j)) =
      (t⁻¹ * (1 - t⁻¹) - t * (1 - t)) *
      ∏ r : Fin m, (t⁻¹ * (1 - t⁻¹) - y r * (1 - y r)) := by
    have hmem : (1 : Fin (m + 2)) ∈ Finset.univ.filter (fun j : Fin (m + 2) => (0 : Fin (m + 2)) < j) := by
      simp
    rw [← Finset.mul_prod_erase _ _ hmem]
    congr 1
    · simp [zVar, hv0, hv1]
    · refine Finset.prod_bij (fun j hj => (j.pred (by
          have := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2; exact ne_of_gt this)).pred (by
          intro h0
          have h1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
          apply h1
          have := congrArg Fin.succ h0
          simpa using this)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb h
        have ha0 : a ≠ 0 := ne_of_gt (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
        have hb0 : b ≠ 0 := ne_of_gt (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
        have h1 := congrArg Fin.succ h
        simp only [Fin.succ_pred] at h1
        have h2 := congrArg Fin.succ h1
        simpa only [Fin.succ_pred] using h2
      · intro r _
        refine ⟨r.succ.succ, ?_, by simp⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨by intro h; have := congrArg Fin.val h; simp at this, by simp⟩
      · intro j hj
        have hj0 : j ≠ 0 := ne_of_gt (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
        have hjeq : j = ((j.pred hj0).pred (fun h0 => hj1 (by
            have := congrArg Fin.succ h0; simpa using this))).succ.succ := by simp
        have hvj : v j = y ((j.pred hj0).pred (fun h0 => hj1 (by
            have := congrArg Fin.succ h0; simpa using this))) := by
          conv_lhs => rw [hjeq]
          exact hvs _
        simp [zVar, hv0, hvj]
  have hp1 : (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (1 : Fin (m + 2)) < j),
      MvPolynomial.eval₂ (Int.castRingHom K) v (zVar 1 - zVar j)) =
      ∏ r : Fin m, (t * (1 - t) - y r * (1 - y r)) := by
    refine Finset.prod_bij (fun j hj => (j.pred (by
        have hlt := (Finset.mem_filter.mp hj).2
        intro h0; subst h0; simp at hlt)).pred (by
        have hlt := (Finset.mem_filter.mp hj).2
        intro h0
        have := congrArg Fin.succ h0; simp only [Fin.succ_pred] at this; subst this; exact lt_irrefl _ hlt))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have h1 := congrArg Fin.succ h
      simp only [Fin.succ_pred] at h1
      have h2 := congrArg Fin.succ h1
      simpa only [Fin.succ_pred] using h2
    · intro r _
      refine ⟨r.succ.succ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; simp
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      have hj0 : j ≠ 0 := fun h0 => by subst h0; simp at hlt
      have hj1 : j.pred hj0 ≠ 0 := fun h0 => by
        have := congrArg Fin.succ h0; simp only [Fin.succ_pred] at this; subst this; exact lt_irrefl _ hlt
      have hjeq : j = ((j.pred hj0).pred hj1).succ.succ := by simp
      have hvj : v j = y ((j.pred hj0).pred hj1) := by
        conv_lhs => rw [hjeq]
        exact hvs _
      simp [zVar, hv1, hvj]
  have hprest : (∏ i : Fin m, MvPolynomial.eval₂ (Int.castRingHom K) v
      (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i.succ.succ < j),
        (zVar i.succ.succ - zVar j))) =
      ∏ i : Fin m, ∏ r ∈ Finset.univ.filter (fun r : Fin m => i < r),
        (y i * (1 - y i) - y r * (1 - y r)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [eval₂_prod]
    refine Finset.prod_bij (fun j hj => (j.pred (by
        have hlt := (Finset.mem_filter.mp hj).2
        intro h0; subst h0; simp at hlt)).pred (by
        have hlt := (Finset.mem_filter.mp hj).2
        intro h0
        have := congrArg Fin.succ h0; simp only [Fin.succ_pred] at this; subst this
        simp [Fin.lt_def] at hlt)) ?_ ?_ ?_ ?_
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_pred, Fin.val_succ] at hlt ⊢
      omega
    · intro a ha b hb h
      have h1 := congrArg Fin.succ h
      simp only [Fin.succ_pred] at h1
      have h2 := congrArg Fin.succ h1
      simpa only [Fin.succ_pred] using h2
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨r.succ.succ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hr)
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      have hj0 : j ≠ 0 := fun h0 => by subst h0; simp at hlt
      have hj1 : j.pred hj0 ≠ 0 := fun h0 => by
        have := congrArg Fin.succ h0; simp only [Fin.succ_pred] at this; subst this
        simp [Fin.lt_def] at hlt
      have hjeq : j = ((j.pred hj0).pred hj1).succ.succ := by simp
      have hvj : v j = y ((j.pred hj0).pred hj1) := by
        conv_lhs => rw [hjeq]
        exact hvs _
      simp [zVar, hvs, hvj]
  have hdm : MvPolynomial.eval₂ (Int.castRingHom K) y (polyDelta m) =
      (∏ i : Fin m, (1 - 2 * y i)) *
      ∏ i : Fin m, ∏ r ∈ Finset.univ.filter (fun r : Fin m => i < r),
        (y i * (1 - y i) - y r * (1 - y r)) := by
    unfold polyDelta
    change MvPolynomial.eval₂Hom (Int.castRingHom K) y _ = _
    simp only [map_mul, map_prod, map_sub, map_one, map_ofNat, eval₂Hom_X', zVar]
  have hp0' : MvPolynomial.eval₂ (Int.castRingHom K) v
      (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (0 : Fin (m + 2)) < j),
        (zVar 0 - zVar j)) =
      (t⁻¹ * (1 - t⁻¹) - t * (1 - t)) * ∏ r : Fin m, (t⁻¹ * (1 - t⁻¹) - y r * (1 - y r)) := by
    rw [eval₂_prod]; exact hp0
  have hp1' : MvPolynomial.eval₂ (Int.castRingHom K) v
      (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (1 : Fin (m + 2)) < j),
        (zVar 1 - zVar j)) =
      ∏ r : Fin m, (t * (1 - t) - y r * (1 - y r)) := by
    rw [eval₂_prod]; exact hp1
  rw [show (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) = 1 from rfl, hp0', hp1', hprest]
  unfold deltaClearedPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_prod, hdm]
  have hlin0 : MvPolynomial.eval₂ (Int.castRingHom K) v (1 - 2 * X 0) = 1 - 2 * t⁻¹ := by
    simp [hv0]
  have hlin1 : MvPolynomial.eval₂ (Int.castRingHom K) v (1 - 2 * X 1) = 1 - 2 * t := by
    simp [hv1]
  have hlin_rest : (∏ i : Fin m, MvPolynomial.eval₂ (Int.castRingHom K) v (1 - 2 * X i.succ.succ)) =
      ∏ i : Fin m, (1 - 2 * y i) := by
    refine Finset.prod_congr rfl fun i _ => by simp [hvs]
  rw [hlin0, hlin1, hlin_rest]
  -- Now distribute `t ^ (2 * m + 3) = t^3 * ∏_{j : Fin m} t^2`!
  have hpow : t ^ (2 * m + 3) = t ^ 3 * ∏ _j : Fin m, t ^ 2 := by
    rw [Finset.prod_const, Finset.card_fin, ← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow]
  have hcore : t ^ 3 * ((1 - 2 * t⁻¹) * (1 - 2 * t) * (t⁻¹ * (1 - t⁻¹) - t * (1 - t))) =
      (t - 2) * (1 - 2 * t) * (t - 1) * (1 + t ^ 3) := by
    field_simp; ring
  have hprod_eq : (∏ _j : Fin m, t ^ 2) *
      ((∏ r : Fin m, (t⁻¹ * (1 - t⁻¹) - y r * (1 - y r))) *
       (∏ r : Fin m, (t * (1 - t) - y r * (1 - y r)))) =
      ∏ j : Fin m, ((t - 1 - y j * (1 - y j) * t ^ 2) * (t * (1 - t) - y j * (1 - y j))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    field_simp
  calc (t - 2) * (1 - 2 * t) * (t - 1) * (1 + t ^ 3) *
        (∏ j : Fin m, ((t - 1 - y j * (1 - y j) * t ^ 2) * (t * (1 - t) - y j * (1 - y j)))) *
        ((∏ i : Fin m, (1 - 2 * y i)) *
          ∏ i : Fin m, ∏ r ∈ Finset.univ.filter (fun r : Fin m => i < r),
            (y i * (1 - y i) - y r * (1 - y r)))
      = (t ^ 3 * ((1 - 2 * t⁻¹) * (1 - 2 * t) * (t⁻¹ * (1 - t⁻¹) - t * (1 - t)))) *
        ((∏ _j : Fin m, t ^ 2) *
          ((∏ r : Fin m, (t⁻¹ * (1 - t⁻¹) - y r * (1 - y r))) *
           (∏ r : Fin m, (t * (1 - t) - y r * (1 - y r))))) *
        ((∏ i : Fin m, (1 - 2 * y i)) *
          ∏ i : Fin m, ∏ r ∈ Finset.univ.filter (fun r : Fin m => i < r),
            (y i * (1 - y i) - y r * (1 - y r))) := by
        rw [hcore, hprod_eq]
    _ = t ^ 3 * (∏ _j : Fin m, t ^ 2) *
        ((1 - 2 * t⁻¹) * ((1 - 2 * t) * ∏ i : Fin m, (1 - 2 * y i)) *
          ((t⁻¹ * (1 - t⁻¹) - t * (1 - t)) * (∏ r : Fin m, (t⁻¹ * (1 - t⁻¹) - y r * (1 - y r))) *
            ((∏ r : Fin m, (t * (1 - t) - y r * (1 - y r))) *
              ∏ i : Fin m, ∏ r ∈ Finset.univ.filter (fun r : Fin m => i < r),
                (y i * (1 - y i) - y r * (1 - y r))))) := by ring

/-- Exact degree `4m + 6` and nonvanishing at `0` of `deltaClearedPoly` over the function field. -/
lemma deltaClearedPoly_natDegree_and_eval_zero {m : ℕ} :
    let K := FractionRing (MvPolynomial (Fin m) ℤ)
    let y : Fin m → K := fun i => algebraMap (MvPolynomial (Fin m) ℤ) K (X i)
    (deltaClearedPoly y).natDegree = 4 * m + 6 ∧ (deltaClearedPoly y).eval 0 ≠ 0 := by
  intro K y
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) ℤ) K) :=
    IsFractionRing.injective _ _
  have hy_z_nz : ∀ j : Fin m, y j * (1 - y j) ≠ 0 := by
    intro j h0
    have h1 : algebraMap (MvPolynomial (Fin m) ℤ) K (zVar j) = 0 := by
      simpa [y, zVar] using h0
    have h2 : (zVar j : MvPolynomial (Fin m) ℤ) = 0 := hinj (by rw [h1, map_zero])
    have := congrArg (MvPolynomial.eval (fun _ => (2 : ℤ))) h2; simp [zVar] at this
  have hdelta_nz : MvPolynomial.eval₂ (Int.castRingHom K) y (polyDelta m) ≠ 0 := by
    have heq : MvPolynomial.eval₂ (Int.castRingHom K) y (polyDelta m) =
        algebraMap (MvPolynomial (Fin m) ℤ) K (polyDelta m) := by
      have h : MvPolynomial.eval₂Hom (Int.castRingHom K) y =
          (algebraMap (MvPolynomial (Fin m) ℤ) K) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; simp [y]
      exact RingHom.congr_fun h (polyDelta m)
    rw [heq]
    intro h0
    exact polyDelta_ne_zero m (hinj (by rw [h0, map_zero]))
  -- Check each factor's `natDegree` and `eval 0 ≠ 0`
  have hf1_deg : (Polynomial.X - Polynomial.C (2 : K)).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C 2
  have hf1_0 : (Polynomial.X - Polynomial.C (2 : K)).eval 0 ≠ 0 := by simp
  have hf2_deg : (1 - 2 * Polynomial.X : Polynomial K).natDegree = 1 := by
    have h : (1 - 2 * Polynomial.X : Polynomial K) = Polynomial.C (-2 : K) * Polynomial.X + Polynomial.C 1 := by
      rw [map_neg, map_ofNat, map_one]; ring
    rw [h, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X, Polynomial.natDegree_C]; omega
  have hf2_0 : (1 - 2 * Polynomial.X : Polynomial K).eval 0 ≠ 0 := by simp
  have hf3_deg : (Polynomial.X - 1 : Polynomial K).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : K)
  have hf3_0 : (Polynomial.X - 1 : Polynomial K).eval 0 ≠ 0 := by simp
  have hf4_deg : (1 + Polynomial.X ^ 3 : Polynomial K).natDegree = 3 := by
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; omega
  have hf4_0 : (1 + Polynomial.X ^ 3 : Polynomial K).eval 0 ≠ 0 := by simp
  have hf5_deg : ∀ j : Fin m,
      ((Polynomial.X - 1 - Polynomial.C (y j * (1 - y j)) * Polynomial.X ^ 2) *
       (Polynomial.X * (1 - Polynomial.X) - Polynomial.C (y j * (1 - y j)))).natDegree = 4 := by
    intro j
    have ha_deg : (Polynomial.X - 1 - Polynomial.C (y j * (1 - y j)) * Polynomial.X ^ 2).natDegree = 2 := by
      have h : Polynomial.X - 1 - Polynomial.C (y j * (1 - y j)) * Polynomial.X ^ 2 =
          Polynomial.C (-(y j * (1 - y j))) * Polynomial.X ^ 2 + (Polynomial.X - 1) := by
        rw [map_neg]; ring
      rw [h, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr (hy_z_nz j)), Polynomial.natDegree_X_pow]
      · rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr (hy_z_nz j)), Polynomial.natDegree_X_pow, hf3_deg]; omega
    have hb_deg : (Polynomial.X * (1 - Polynomial.X) - Polynomial.C (y j * (1 - y j))).natDegree = 2 := by
      have h : Polynomial.X * (1 - Polynomial.X) - Polynomial.C (y j * (1 - y j)) =
          Polynomial.C (-1 : K) * Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C (y j * (1 - y j))) := by
        rw [map_neg, map_one]; ring
      rw [h, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]
      · rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow,
          Polynomial.natDegree_X_sub_C]; omega
    have ha_nz : Polynomial.X - 1 - Polynomial.C (y j * (1 - y j)) * Polynomial.X ^ 2 ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at ha_deg; omega
    have hb_nz : Polynomial.X * (1 - Polynomial.X) - Polynomial.C (y j * (1 - y j)) ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at hb_deg; omega
    rw [Polynomial.natDegree_mul ha_nz hb_nz, ha_deg, hb_deg]
  have hf5_0 : ∀ j : Fin m,
      ((Polynomial.X - 1 - Polynomial.C (y j * (1 - y j)) * Polynomial.X ^ 2) *
       (Polynomial.X * (1 - Polynomial.X) - Polynomial.C (y j * (1 - y j)))).eval 0 ≠ 0 := by
    intro j
    have hev : ((Polynomial.X - 1 - Polynomial.C (y j * (1 - y j)) * Polynomial.X ^ 2) *
        (Polynomial.X * (1 - Polynomial.X) - Polynomial.C (y j * (1 - y j)))).eval 0 =
        y j * (1 - y j) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_pow]
      ring
    rw [hev]
    exact hy_z_nz j
  have hprod_nz : (∏ j : Fin m,
      ((Polynomial.X - 1 - Polynomial.C (y j * (1 - y j)) * Polynomial.X ^ 2) *
       (Polynomial.X * (1 - Polynomial.X) - Polynomial.C (y j * (1 - y j))))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ h0; exact hf5_0 j (by rw [h0, Polynomial.eval_zero])
  have hprod_deg : (∏ j : Fin m,
      ((Polynomial.X - 1 - Polynomial.C (y j * (1 - y j)) * Polynomial.X ^ 2) *
       (Polynomial.X * (1 - Polynomial.X) - Polynomial.C (y j * (1 - y j))))).natDegree = 4 * m := by
    rw [Polynomial.natDegree_prod _ _ (fun j _ h0 => hf5_0 j (by rw [h0, Polynomial.eval_zero]))]
    simp_rw [hf5_deg, Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
  constructor
  · unfold deltaClearedPoly
    have h1nz : (Polynomial.X - Polynomial.C (2 : K)) ≠ 0 := fun h => hf1_0 (by rw [h, Polynomial.eval_zero])
    have h2nz : (1 - 2 * Polynomial.X : Polynomial K) ≠ 0 := fun h => hf2_0 (by rw [h, Polynomial.eval_zero])
    have h3nz : (Polynomial.X - 1 : Polynomial K) ≠ 0 := fun h => hf3_0 (by rw [h, Polynomial.eval_zero])
    have h4nz : (1 + Polynomial.X ^ 3 : Polynomial K) ≠ 0 := fun h => hf4_0 (by rw [h, Polynomial.eval_zero])
    have hcnz : Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom K) y (polyDelta m)) ≠ 0 :=
      Polynomial.C_ne_zero.mpr hdelta_nz
    rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1nz h2nz) h3nz) h4nz) hprod_nz) hcnz,
      Polynomial.natDegree_C, add_zero,
      Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1nz h2nz) h3nz) h4nz) hprod_nz,
      Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero h1nz h2nz) h3nz) h4nz,
      Polynomial.natDegree_mul (mul_ne_zero h1nz h2nz) h3nz,
      Polynomial.natDegree_mul h1nz h2nz,
      hf1_deg, hf2_deg, hf3_deg, hf4_deg, hprod_deg]
    omega
  · unfold deltaClearedPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf1_0 hf2_0) hf3_0) hf4_0) ?_) hdelta_nz
    rw [Finset.prod_ne_zero_iff]
    exact fun j _ => by simpa [Polynomial.eval_mul] using hf5_0 j

/-- **Subsubsublemma 1.5.2.1 (`zeilberger_asm.tex`):** For any field `K` and `y : Fin m → K`,
there exists a polynomial `P : Polynomial K` with `P.natDegree ≤ 6 * m + 6` such that for all `t ≠ 0`,
`P.eval t = t ^ (3 * m + 3) * eval₂ (Fin.cons t⁻¹ (Fin.cons t y)) (polyPhi (m + 2))`. -/
lemma phi_cleared_poly_exists {K : Type*} [Field K] {m : ℕ} (y : Fin m → K) :
    ∃ P : Polynomial K, P.natDegree ≤ 6 * m + 6 ∧
      ∀ t : K, t ≠ 0 →
        P.eval t = t ^ (3 * m + 3) * MvPolynomial.eval₂ (Int.castRingHom K)
          (Fin.cons t⁻¹ (Fin.cons t y)) (polyPhi (m + 2)) := by
  -- Construct `P` term-by-term over `g : WB (m + 2)`!
  -- For each `g : WB (m + 2)`, construct `P_g : Polynomial K` of degree `≤ 6 * m + 6` matching
  -- `t ^ (3 * m + 3) * eval₂ v (wbAction g (polyU (m + 2)))`!
  have hterm : ∀ g : WB (m + 2), ∃ Pg : Polynomial K, Pg.natDegree ≤ 6 * m + 6 ∧
      ∀ t : K, t ≠ 0 →
        Pg.eval t = t ^ (3 * m + 3) * MvPolynomial.eval₂ (Int.castRingHom K)
          (Fin.cons t⁻¹ (Fin.cons t y)) (wbAction g (polyU (m + 2))) := by
    intro g
    let α : Fin (m + 2) := g.1.symm 0
    let β : Fin (m + 2) := g.1.symm 1
    have hαβ : α ≠ β := fun h => by have := g.1.symm.injective h; simp at this
    -- Helper: for any `r ∉ {α, β}`, `g.1 r` is some `j.succ.succ`, so `v (g.1 r) = y j` (constant in `t`)!
    let cOf (r : Fin (m + 2)) (hr0 : r ≠ α) (hr1 : r ≠ β) : K :=
      let q := g.1 r
      have hq0 : q ≠ 0 := fun h => hr0 (g.1.injective (by simp [q, α, h]))
      have hq1 : q ≠ 1 := fun h => hr1 (g.1.injective (by simp [q, β, h]))
      y ((q.pred hq0).pred (fun h => hq1 (by have := congrArg Fin.succ h; simpa using this)))
    have hcOf_eq : ∀ (r : Fin (m + 2)) (hr0 : r ≠ α) (hr1 : r ≠ β) (t : K),
        Fin.cons (α := fun _ => K) t⁻¹ (Fin.cons (α := fun _ => K) t y) (g.1 r) = cOf r hr0 hr1 := by
      intro r hr0 hr1 t
      have hq0 : g.1 r ≠ 0 := fun h => hr0 (g.1.injective (by simp [α, h]))
      have hq1 : g.1 r ≠ 1 := fun h => hr1 (g.1.injective (by simp [β, h]))
      have hqeq : g.1 r = (((g.1 r).pred hq0).pred
          (fun h => hq1 (by have := congrArg Fin.succ h; simpa using this))).succ.succ := by simp
      conv_lhs => rw [hqeq]
      rfl
    -- Case 1: if `ε (max α β) = true`, the pair `(min α β, max α β)` kills the entire term (`Pg = 0`)!
    let lo := min α β
    let hi := max α β
    have hlo_lt_hi : lo < hi := lt_of_le_of_ne (min_le_max) (by
      rcases lt_or_gt_of_ne hαβ with h | h
      · simp [lo, hi, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), ne_of_lt h]
      · simp [lo, hi, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), ne_of_lt h])
    by_cases hhi_true : g.2 hi = true
    · refine ⟨0, by simp, fun t ht => ?_⟩
      simp only [Polynomial.eval_zero]
      symm
      rw [mul_eq_zero]; right
      -- Show the pair factor `(lo, hi)` is `0`!
      unfold polyU
      rw [map_mul, eval₂_mul, map_prod, eval₂_prod, map_prod, eval₂_prod]
      have hinner : MvPolynomial.eval₂ (Int.castRingHom K) (Fin.cons t⁻¹ (Fin.cons t y))
          (wbAction g (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => lo < j),
            (1 - X lo * (1 - X j)) * (1 - (1 - X lo) * (1 - X j)))) = 0 := by
        rw [map_prod, eval₂_prod]
        refine Finset.prod_eq_zero (show hi ∈ Finset.univ.filter (fun j : Fin (m + 2) => lo < j) by
          simp [hlo_lt_hi]) ?_
        simp only [map_mul, map_sub, map_one, eval₂_mul, eval₂_sub, eval₂_one, wbAction_X]
        have hf : ∀ s : Fin (m + 2),
            MvPolynomial.eval₂ (Int.castRingHom K) (Fin.cons t⁻¹ (Fin.cons t y))
              (flipExpr (g.2 s) (X (g.1 s))) =
            flipExpr (g.2 s) (Fin.cons (α := fun _ => K) t⁻¹ (Fin.cons (α := fun _ => K) t y) (g.1 s)) := fun s => by
          cases g.2 s <;> simp [flipExpr]
        rw [hf lo, hf hi, hhi_true]
        simp only [flipExpr, ↓reduceIte, sub_sub_cancel]
        have hprod1 : Fin.cons (α := fun _ => K) t⁻¹ (Fin.cons (α := fun _ => K) t y) (g.1 lo) *
            Fin.cons (α := fun _ => K) t⁻¹ (Fin.cons (α := fun _ => K) t y) (g.1 hi) = 1 := by
          rcases lt_or_gt_of_ne hαβ with h | h
          · have hlo : lo = α := min_eq_left (le_of_lt h)
            have hhi : hi = β := max_eq_right (le_of_lt h)
            rw [hlo, hhi]; simp [α, β, inv_mul_cancel₀ ht]
          · have hlo : lo = β := min_eq_right (le_of_lt h)
            have hhi : hi = α := max_eq_left (le_of_lt h)
            rw [hlo, hhi]; simp [α, β, mul_inv_cancel₀ ht]
        cases g.2 lo <;> simp [hprod1]
      have houter : (∏ i : Fin (m + 2), MvPolynomial.eval₂ (Int.castRingHom K)
          (Fin.cons t⁻¹ (Fin.cons t y)) (wbAction g
            (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
              (1 - X i * (1 - X j)) * (1 - (1 - X i) * (1 - X j))))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ lo) hinner
      rw [houter, mul_zero]
    · -- Case 2: `g.2 hi = false`! Build each polynomial factor explicitly in `Polynomial K`!
      have hhi_false : g.2 hi = false := Bool.eq_false_iff.mpr hhi_true
      -- Build polynomial `P_other_const : K` for all factors not involving `α` or `β`,
      -- `P_pair_ab : Polynomial K` for `t^2 * pair(lo, hi)` (deg ≤ 4),
      -- `P_pairs_r : Polynomial K` for `t^(2m) * ∏_{r ∉ {α, β}} pair(r, α) * pair(r, β)` (deg ≤ 4m),
      -- `P_single : Polynomial K` for `t^(m+1) * single(α) * single(β)` (deg ≤ 2m + 2).
      -- Helper for `t * (1 - u * (1 - v))` where one of `u, v` is `t⁻¹` or `1 - t⁻¹` and other is const `c`:
      -- For `r ∉ {α, β}`, let `w_r = flipExpr (g.2 r) (cOf r hr0 hr1)`.
      -- Pair factor between `r` and `α` (value `t⁻¹` or `1 - t⁻¹`):
      let pairAlpha (r : Fin (m + 2)) (hr0 : r ≠ α) (hr1 : r ≠ β) : Polynomial K :=
        let wr := flipExpr (g.2 r) (cOf r hr0 hr1)
        if r < α then
          -- `t^2 * (1 - wr * (1 - flip (g.2 α) t⁻¹)) * (1 - (1 - wr) * (1 - flip (g.2 α) t⁻¹))`
          if g.2 α then
            (Polynomial.X - Polynomial.C wr) * (Polynomial.X - Polynomial.C (1 - wr))
          else
            (Polynomial.X - Polynomial.C wr * (Polynomial.X - 1)) *
            (Polynomial.X - Polynomial.C (1 - wr) * (Polynomial.X - 1))
        else
          -- `α < r`: `t^2 * (1 - flip (g.2 α) t⁻¹ * (1 - wr)) * (1 - (1 - flip (g.2 α) t⁻¹) * (1 - wr))`
          -- Note: symmetric under `flip (g.2 α)`! Always `(t - (1 - wr)) * (t - (t - 1) * (1 - wr))`!
          (Polynomial.X - Polynomial.C (1 - wr)) *
          (Polynomial.X - (Polynomial.X - 1) * Polynomial.C (1 - wr))
      let pairBeta (r : Fin (m + 2)) (hr0 : r ≠ α) (hr1 : r ≠ β) : Polynomial K :=
        let wr := flipExpr (g.2 r) (cOf r hr0 hr1)
        if r < β then
          if g.2 β then
            (1 - Polynomial.C wr * Polynomial.X) * (1 - Polynomial.C (1 - wr) * Polynomial.X)
          else
            (1 - Polynomial.C wr * (1 - Polynomial.X)) * (1 - Polynomial.C (1 - wr) * (1 - Polynomial.X))
        else
          (1 - Polynomial.X * Polynomial.C (1 - wr)) * (1 - (1 - Polynomial.X) * Polynomial.C (1 - wr))
      -- `pairAlpha` has degree `≤ 2` and evaluates to `t^2 * pair(r, α)`!
      have hpairAlpha_deg : ∀ r hr0 hr1, (pairAlpha r hr0 hr1).natDegree ≤ 2 := by
        intro r hr0 hr1
        unfold pairAlpha
        have hlin : ∀ (a b : K), (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
          intro a b
          calc _ ≤ max (Polynomial.C a * Polynomial.X).natDegree (Polynomial.C b).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ 1 := max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp)
        split_ifs
        · exact le_trans Polynomial.natDegree_mul_le (by
            rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C])
        · have h1 : (Polynomial.X - Polynomial.C (flipExpr (g.2 r) (cOf r hr0 hr1)) * (Polynomial.X - 1)).natDegree ≤ 1 := by
            have heq : Polynomial.X - Polynomial.C (flipExpr (g.2 r) (cOf r hr0 hr1)) * (Polynomial.X - 1) =
                Polynomial.C (1 - flipExpr (g.2 r) (cOf r hr0 hr1)) * Polynomial.X +
                  Polynomial.C (flipExpr (g.2 r) (cOf r hr0 hr1)) := by simp; ring
            rw [heq]; exact hlin _ _
          have h2 : (Polynomial.X - Polynomial.C (1 - flipExpr (g.2 r) (cOf r hr0 hr1)) * (Polynomial.X - 1)).natDegree ≤ 1 := by
            have heq : Polynomial.X - Polynomial.C (1 - flipExpr (g.2 r) (cOf r hr0 hr1)) * (Polynomial.X - 1) =
                Polynomial.C (flipExpr (g.2 r) (cOf r hr0 hr1)) * Polynomial.X +
                  Polynomial.C (1 - flipExpr (g.2 r) (cOf r hr0 hr1)) := by simp; ring
            rw [heq]; exact hlin _ _
          exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h1 h2)
        · have h1 : (Polynomial.X - Polynomial.C (1 - flipExpr (g.2 r) (cOf r hr0 hr1))).natDegree ≤ 1 := by
            rw [Polynomial.natDegree_X_sub_C]
          have h2 : (Polynomial.X - (Polynomial.X - 1) * Polynomial.C (1 - flipExpr (g.2 r) (cOf r hr0 hr1))).natDegree ≤ 1 := by
            have heq : Polynomial.X - (Polynomial.X - 1) * Polynomial.C (1 - flipExpr (g.2 r) (cOf r hr0 hr1)) =
                Polynomial.C (flipExpr (g.2 r) (cOf r hr0 hr1)) * Polynomial.X +
                  Polynomial.C (1 - flipExpr (g.2 r) (cOf r hr0 hr1)) := by simp; ring
            rw [heq]; exact hlin _ _
          exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h1 h2)
      have hpairBeta_deg : ∀ r hr0 hr1, (pairBeta r hr0 hr1).natDegree ≤ 2 := by
        intro r hr0 hr1
        unfold pairBeta
        have hlin : ∀ (a b : K), (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
          intro a b
          calc _ ≤ max (Polynomial.C a * Polynomial.X).natDegree (Polynomial.C b).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ 1 := max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp)
        split_ifs
        · have h1 : ∀ c : K, (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 := fun c => by
            have heq : 1 - Polynomial.C c * Polynomial.X = Polynomial.C (-c) * Polynomial.X + Polynomial.C 1 := by
              simp; ring
            rw [heq]; exact hlin _ _
          exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (h1 _) (h1 _))
        · have h1 : ∀ c : K, (1 - Polynomial.C c * (1 - Polynomial.X)).natDegree ≤ 1 := fun c => by
            have heq : 1 - Polynomial.C c * (1 - Polynomial.X) = Polynomial.C c * Polynomial.X + Polynomial.C (1 - c) := by
              simp; ring
            rw [heq]; exact hlin _ _
          exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (h1 _) (h1 _))
        · have h1 : ∀ c : K, (1 - Polynomial.X * Polynomial.C c).natDegree ≤ 1 := fun c => by
            have heq : 1 - Polynomial.X * Polynomial.C c = Polynomial.C (-c) * Polynomial.X + Polynomial.C 1 := by
              simp; ring
            rw [heq]; exact hlin _ _
          have h2 : ∀ c : K, (1 - (1 - Polynomial.X) * Polynomial.C c).natDegree ≤ 1 := fun c => by
            have heq : 1 - (1 - Polynomial.X) * Polynomial.C c = Polynomial.C c * Polynomial.X + Polynomial.C (1 - c) := by
              simp; ring
            rw [heq]; exact hlin _ _
          exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (h1 _) (h2 _))
      -- Pair factor `(lo, hi)` multiplied by `t^2`: since `g.2 hi = false`:
      -- If `α < β` (`hi = β`): `t^2 * (1 - flip (g.2 α) t⁻¹ * (1 - t)) * (1 - (1 - flip (g.2 α) t⁻¹) * (1 - t))`
      --   = `(t - (1 - t)) * (t - (t - 1) * (1 - t))` = `(2t - 1)(t + (t - 1)^2)` (deg 3 ≤ 4)!
      -- If `β < α` (`hi = α`): `t^2 * (1 - flip (g.2 β) t * (1 - t⁻¹)) * (1 - (1 - flip (g.2 β) t) * (1 - t⁻¹))`
      --   = `(t - t * (t - 1)) * (t - (1 - t) * (t - 1))` (deg 4)!
      let pairAB : Polynomial K :=
        if α < β then
          (Polynomial.X - (1 - Polynomial.X)) * (Polynomial.X - (Polynomial.X - 1) * (1 - Polynomial.X))
        else
          (Polynomial.X - Polynomial.X * (Polynomial.X - 1)) *
          (Polynomial.X - (1 - Polynomial.X) * (Polynomial.X - 1))
      have hpairAB_deg : pairAB.natDegree ≤ 4 := by
        unfold pairAB
        have h2 : ∀ a b c : K, (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree ≤ 2 := by
          intro a b c
          calc _ ≤ max (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X).natDegree (Polynomial.C c).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ 2 := max_le (le_trans (Polynomial.natDegree_add_le _ _)
                (max_le (le_trans Polynomial.natDegree_mul_le (by simp))
                  (le_trans Polynomial.natDegree_mul_le (by simp)))) (by simp)
        split_ifs
        · have ha : (Polynomial.X - (1 - Polynomial.X) : Polynomial K).natDegree ≤ 2 := by
            have heq : (Polynomial.X - (1 - Polynomial.X) : Polynomial K) =
                Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C (-1) := by
              simp only [map_zero, map_ofNat, map_neg, map_one]; ring
            rw [heq]; exact h2 _ _ _
          have hb : (Polynomial.X - (Polynomial.X - 1) * (1 - Polynomial.X) : Polynomial K).natDegree ≤ 2 := by
            have heq : (Polynomial.X - (Polynomial.X - 1) * (1 - Polynomial.X) : Polynomial K) =
                Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 := by
              simp only [map_neg, map_one]; ring
            rw [heq]; exact h2 _ _ _
          exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ha hb)
        · have ha : (Polynomial.X - Polynomial.X * (Polynomial.X - 1) : Polynomial K).natDegree ≤ 2 := by
            have heq : (Polynomial.X - Polynomial.X * (Polynomial.X - 1) : Polynomial K) =
                Polynomial.C (-1) * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 0 := by
              simp only [map_zero, map_ofNat, map_neg, map_one]; ring
            rw [heq]; exact h2 _ _ _
          have hb : (Polynomial.X - (1 - Polynomial.X) * (Polynomial.X - 1) : Polynomial K).natDegree ≤ 2 := by
            have heq : (Polynomial.X - (1 - Polynomial.X) * (Polynomial.X - 1) : Polynomial K) =
                Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 := by
              simp; ring
            rw [heq]; exact h2 _ _ _
          exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ha hb)
      -- Single-variable factor `t^{m+1} * single(α) * single(β)` (degree `≤ 2 * m + 2`):
      let singleAB : Polynomial K :=
        if g.2 α = false ∧ g.2 β = false then
          Polynomial.X ^ α.val * (Polynomial.X - 1) ^ (m + 1 - α.val) * (1 - Polynomial.X) ^ (m + 1 - β.val)
        else if g.2 α = true then
          Polynomial.X ^ α.val * (Polynomial.X - 1) ^ (m + 2) * (1 - Polynomial.X) ^ (m + 1 - β.val)
        else
          Polynomial.X ^ (α.val - 1 - β.val) * (Polynomial.X - 1) ^ (m + 1 - α.val) * (1 - Polynomial.X) ^ (m + 2)
      have hsingleAB_deg : singleAB.natDegree ≤ 2 * m + 2 := by
        have h1X : (1 - Polynomial.X : Polynomial K).natDegree ≤ 1 := by
          have heq : (1 - Polynomial.X : Polynomial K) = Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 := by
            simp; ring
          rw [heq]
          exact le_trans (Polynomial.natDegree_add_le _ _)
            (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
        have hX1 : (Polynomial.X - 1 : Polynomial K).natDegree ≤ 1 := by
          simpa using le_of_eq (Polynomial.natDegree_X_sub_C (1 : K))
        have hpow_le : ∀ (p : Polynomial K) (e : ℕ), p.natDegree ≤ 1 → (p ^ e).natDegree ≤ e := fun p e hp =>
          le_trans Polynomial.natDegree_pow_le (by nlinarith)
        unfold singleAB
        split_ifs with hff hαt
        · calc _ ≤ (Polynomial.X ^ α.val * (Polynomial.X - 1) ^ (m + 1 - α.val) : Polynomial K).natDegree +
                  ((1 - Polynomial.X) ^ (m + 1 - β.val) : Polynomial K).natDegree := Polynomial.natDegree_mul_le
            _ ≤ (α.val + (m + 1 - α.val)) + (m + 1 - β.val) := Nat.add_le_add
                (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (by simp) (hpow_le _ _ hX1)))
                (hpow_le _ _ h1X)
            _ ≤ 2 * m + 2 := by have := α.isLt; omega
        · -- Here `g.2 α = true`, so `α ≠ hi`, hence `α < β`!
          have hαltβ : α.val < β.val := by
            rcases lt_or_gt_of_ne hαβ with h | h
            · exact h
            · exfalso
              have hhi : hi = α := max_eq_left (le_of_lt h)
              rw [hhi, hαt] at hhi_false; exact Bool.noConfusion hhi_false
          calc _ ≤ (Polynomial.X ^ α.val * (Polynomial.X - 1) ^ (m + 2) : Polynomial K).natDegree +
                  ((1 - Polynomial.X) ^ (m + 1 - β.val) : Polynomial K).natDegree := Polynomial.natDegree_mul_le
            _ ≤ (α.val + (m + 2)) + (m + 1 - β.val) := Nat.add_le_add
                (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (by simp) (hpow_le _ _ hX1)))
                (hpow_le _ _ h1X)
            _ ≤ 2 * m + 2 := by have := β.isLt; omega
        · -- Here `g.2 α = false` and `g.2 β = true`, so `β ≠ hi`, hence `β < α`!
          have hβltα : β.val < α.val := by
            rcases lt_or_gt_of_ne hαβ with h | h
            · exfalso
              have hβt : g.2 β = true := by
                cases h1 : g.2 α <;> cases h2 : g.2 β <;> simp_all
              have hhi : hi = β := max_eq_right (le_of_lt h)
              rw [hhi, hβt] at hhi_false; exact Bool.noConfusion hhi_false
            · exact h
          calc _ ≤ (Polynomial.X ^ (α.val - 1 - β.val) * (Polynomial.X - 1) ^ (m + 1 - α.val) : Polynomial K).natDegree +
                  ((1 - Polynomial.X) ^ (m + 2) : Polynomial K).natDegree := Polynomial.natDegree_mul_le
            _ ≤ ((α.val - 1 - β.val) + (m + 1 - α.val)) + (m + 2) := Nat.add_le_add
                (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (by simp) (hpow_le _ _ hX1)))
                (hpow_le _ _ h1X)
            _ ≤ 2 * m + 2 := by have := α.isLt; omega
      -- Collect the constant factor `constRest : K` for all factors not involving `α` or `β`
      let Rest : Finset (Fin (m + 2)) := (Finset.univ.erase α).erase β
      have hRest_card : Rest.card = m := by
        have hmem : β ∈ Finset.univ.erase α := Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩
        rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_fin]
        omega
      let singleRest : K := ∏ r ∈ Rest.attach,
        let hr0 : r.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
        let hr1 : r.1 ≠ β := (Finset.mem_erase.mp r.2).1
        let wr := flipExpr (g.2 r.1) (cOf r.1 hr0 hr1)
        wr ^ (m + 2) * (1 - wr) ^ (m + 1 - r.1.val)
      let pairRest : K := ∏ r ∈ Rest.attach, ∏ s ∈ Rest.attach,
        if r.1 < s.1 then
          let hr0 : r.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
          let hr1 : r.1 ≠ β := (Finset.mem_erase.mp r.2).1
          let hs0 : s.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp s.2).2).1
          let hs1 : s.1 ≠ β := (Finset.mem_erase.mp s.2).1
          let wr := flipExpr (g.2 r.1) (cOf r.1 hr0 hr1)
          let ws := flipExpr (g.2 s.1) (cOf s.1 hs0 hs1)
          (1 - wr * (1 - ws)) * (1 - (1 - wr) * (1 - ws))
        else 1
      let prodPairsAB : Polynomial K := ∏ r ∈ Rest.attach,
        let hr0 : r.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
        let hr1 : r.1 ≠ β := (Finset.mem_erase.mp r.2).1
        pairAlpha r.1 hr0 hr1 * pairBeta r.1 hr0 hr1
      let Pg : Polynomial K := Polynomial.C (singleRest * pairRest) * singleAB * pairAB * prodPairsAB
      have hprodPairsAB_deg : prodPairsAB.natDegree ≤ 4 * m := by
        calc prodPairsAB.natDegree
            ≤ ∑ r ∈ Rest.attach, (pairAlpha r.1 (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
                (Finset.mem_erase.mp r.2).1 *
                pairBeta r.1 (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
                (Finset.mem_erase.mp r.2).1).natDegree := Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _r ∈ Rest.attach, 4 := Finset.sum_le_sum fun r _ =>
                le_trans Polynomial.natDegree_mul_le
                  (Nat.add_le_add
                    (hpairAlpha_deg r.1 (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
                      (Finset.mem_erase.mp r.2).1)
                    (hpairBeta_deg r.1 (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
                      (Finset.mem_erase.mp r.2).1))
          _ = 4 * m := by rw [Finset.sum_const, Finset.card_attach, hRest_card, smul_eq_mul, mul_comm]
      refine ⟨Pg, ?_, ?_⟩
      · calc Pg.natDegree
            ≤ (Polynomial.C (singleRest * pairRest) * singleAB * pairAB).natDegree + prodPairsAB.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (singleRest * pairRest) * singleAB).natDegree + pairAB.natDegree) + prodPairsAB.natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ (((Polynomial.C (singleRest * pairRest)).natDegree + singleAB.natDegree) + pairAB.natDegree) + prodPairsAB.natDegree :=
              Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
          _ ≤ 6 * m + 6 := by
              rw [Polynomial.natDegree_C]
              omega
      · intro t ht
        let v : Fin (m + 2) → K := Fin.cons t⁻¹ (Fin.cons t y)
        let w : Fin (m + 2) → K := fun r => flipExpr (g.2 r) (v (g.1 r))
        have heval_w : ∀ r : Fin (m + 2),
            MvPolynomial.eval₂Hom (Int.castRingHom K) v (wbAction g (X r)) = w r := by
          intro r; rw [wbAction_X]; cases hgr : g.2 r <;> simp [flipExpr, hgr, w]
        have hU_eval : MvPolynomial.eval₂ (Int.castRingHom K) v (wbAction g (polyU (m + 2))) =
            (∏ i : Fin (m + 2), w i ^ (m + 2) * (1 - w i) ^ (m + 1 - i.val)) *
            ∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
              (1 - w i * (1 - w j)) * (1 - (1 - w i) * (1 - w j)) := by
          unfold polyU
          change MvPolynomial.eval₂Hom (Int.castRingHom K) v _ = _
          simp only [map_mul, map_prod, map_pow, map_sub, map_one, heval_w]
          rfl
        rw [hU_eval]
        -- Split single-variable product into `α, β, Rest`
        have hS_split : (∏ i : Fin (m + 2), w i ^ (m + 2) * (1 - w i) ^ (m + 1 - i.val)) =
            (w α ^ (m + 2) * (1 - w α) ^ (m + 1 - α.val)) *
            (w β ^ (m + 2) * (1 - w β) ^ (m + 1 - β.val)) * singleRest := by
          have hmemβ : β ∈ Finset.univ.erase α := Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ α), ← Finset.mul_prod_erase _ _ hmemβ, ← mul_assoc]
          congr 1
          rw [← Finset.prod_attach Rest]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hr0 : r.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
          have hr1 : r.1 ≠ β := (Finset.mem_erase.mp r.2).1
          simp only [w, v, hcOf_eq r.1 hr0 hr1 t]
        -- Check `singleAB.eval t = t^(m+1) * single(α) * single(β)`
        have hS_AB : singleAB.eval t =
            t ^ (m + 1) * ((w α ^ (m + 2) * (1 - w α) ^ (m + 1 - α.val)) *
              (w β ^ (m + 2) * (1 - w β) ^ (m + 1 - β.val))) := by
          have hvα : v (g.1 α) = t⁻¹ := by simp [v, α]
          have hvβ : v (g.1 β) = t := by simp [v, β]
          unfold singleAB
          split_ifs with hff hαt
          · rcases hff with ⟨h1, h2⟩
            simp only [w, hvα, hvβ, h1, h2, flipExpr, Bool.false_eq_true, ↓reduceIte,
              Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_one]
            have h1t : (1 - t⁻¹) ^ (m + 1 - α.val) = (t - 1) ^ (m + 1 - α.val) / t ^ (m + 1 - α.val) := by
              rw [← div_pow]; congr 1; field_simp
            have hαle : α.val ≤ m + 1 := Nat.lt_succ_iff.mp α.isLt
            rw [h1t, inv_pow]
            field_simp [ht]
            have hexp : m + 1 = α.val + (m + 1 - α.val) := by omega
            have htp : t ^ (m + 1) = t ^ α.val * t ^ (m + 1 - α.val) := by rw [← pow_add, ← hexp]
            rw [htp]; ring
          · have hβf : g.2 β = false := by
              rcases lt_or_gt_of_ne hαβ with h | h
              · have hhi : hi = β := max_eq_right (le_of_lt h); rw [← hhi]; exact hhi_false
              · exfalso; have hhi : hi = α := max_eq_left (le_of_lt h); rw [hhi, hαt] at hhi_false; exact Bool.noConfusion hhi_false
            simp only [w, hvα, hvβ, hαt, hβf, flipExpr, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel,
              Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_one]
            have h1t : (1 - t⁻¹) ^ (m + 2) = (t - 1) ^ (m + 2) / t ^ (m + 2) := by
              rw [← div_pow]; congr 1; field_simp
            have hαle : α.val ≤ m + 1 := Nat.lt_succ_iff.mp α.isLt
            rw [h1t, inv_pow]
            field_simp [ht]
            have hexp : m + 1 = α.val + (m + 1 - α.val) := by omega
            have htp : t ^ (m + 1) = t ^ α.val * t ^ (m + 1 - α.val) := by rw [← pow_add, ← hexp]
            rw [htp]; ring
          · have hαf : g.2 α = false := Bool.eq_false_iff.mpr hαt
            have hβt : g.2 β = true := by
              cases h2 : g.2 β
              · exfalso; exact hff ⟨hαf, h2⟩
              · rfl
            have hβltα : β.val < α.val := by
              rcases lt_or_gt_of_ne hαβ with h | h
              · exfalso; have hhi : hi = β := max_eq_right (le_of_lt h); rw [hhi, hβt] at hhi_false; exact Bool.noConfusion hhi_false
              · exact h
            simp only [w, hvα, hvβ, hαf, hβt, flipExpr, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel,
              Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_one]
            have h1t : (1 - t⁻¹) ^ (m + 1 - α.val) = (t - 1) ^ (m + 1 - α.val) / t ^ (m + 1 - α.val) := by
              rw [← div_pow]; congr 1; field_simp
            have hαle : α.val ≤ m + 1 := Nat.lt_succ_iff.mp α.isLt
            rw [h1t, inv_pow]
            field_simp [ht]
            have hexp1 : m + 1 = (α.val - 1 - β.val) + (m + 1 - α.val) + (β.val + 1) := by omega
            have hexp2 : m + 2 = (m + 1 - β.val) + (β.val + 1) := by omega
            have htp1 : t ^ (m + 1) = t ^ (α.val - 1 - β.val) * t ^ (m + 1 - α.val) * t ^ (β.val + 1) := by
              rw [← pow_add, ← pow_add, ← hexp1]
            have htp2 : t ^ (m + 2) = t ^ (m + 1 - β.val) * t ^ (β.val + 1) := by
              rw [← pow_add, ← hexp2]
            rw [htp1, htp2]; ring
        -- Split the double product over `i < j` into: `(lo, hi)`, pairs `(r, α)`, pairs `(r, β)`, and pairs `(r, s) ∈ Rest × Rest`!
        let fpair (i j : Fin (m + 2)) : K := (1 - w i * (1 - w j)) * (1 - (1 - w i) * (1 - w j))
        have hP_split : (∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j), fpair i j) =
            fpair lo hi *
            (∏ r ∈ Rest.attach, (if r.1 < α then fpair r.1 α else fpair α r.1) *
              (if r.1 < β then fpair r.1 β else fpair β r.1)) * pairRest := by
          -- Convert to product over unordered pairs / ordered pairs `p : Fin (m+2) × Fin (m+2)` with `p.1 < p.2`
          let AllP := Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) => p.1 < p.2)
          have hAll : (∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j), fpair i j) =
              ∏ p ∈ AllP, fpair p.1 p.2 := by
            have hfilt : ((Finset.univ : Finset (Fin (m + 2))) ×ˢ Finset.univ).filter
                (fun p : Fin (m + 2) × Fin (m + 2) => p.1 < p.2) = AllP := by ext p; simp [AllP]
            rw [← hfilt, Finset.prod_filter, Finset.prod_product]
            refine Finset.prod_congr rfl fun i _ => by rw [← Finset.prod_filter]
          rw [hAll]
          -- Partition `AllP` into 4 disjoint pieces:
          -- `P0 = {(lo, hi)}`, `PA` (touching `α` and `Rest`), `PB` (touching `β` and `Rest`), `PR` (both in `Rest`)
          let PA := Rest.attach.image (fun r => if r.1 < α then (r.1, α) else (α, r.1))
          let PB := Rest.attach.image (fun r => if r.1 < β then (r.1, β) else (β, r.1))
          let PR := AllP.filter (fun p => p.1 ∈ Rest ∧ p.2 ∈ Rest)
          have hpart : AllP = insert (lo, hi) (PA ∪ PB ∪ PR) := by
            ext ⟨a, b⟩
            simp only [AllP, PA, PB, PR, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_attach, Prod.mk.injEq]
            constructor
            · intro hab
              by_cases ha0 : a = α
              · by_cases hb1 : b = β
                · left; subst ha0 hb1; exact ⟨(min_eq_left (le_of_lt hab)).symm, (max_eq_right (le_of_lt hab)).symm⟩
                · right; left; left
                  have hbR : b ∈ Rest := by
                    simp only [Rest, Finset.mem_erase, Finset.mem_univ, and_true]
                    exact ⟨hb1, ne_of_gt (ha0 ▸ hab)⟩
                  refine ⟨⟨b, hbR⟩, ?_⟩
                  have hnot : ¬ b < α := not_lt.mpr (le_of_lt (ha0 ▸ hab))
                  simp [hnot, ha0]
              · by_cases ha1 : a = β
                · by_cases hb0 : b = α
                  · left; subst ha1 hb0; exact ⟨(min_eq_right (le_of_lt hab)).symm, (max_eq_left (le_of_lt hab)).symm⟩
                  · right; left; right
                    have hbR : b ∈ Rest := by
                      simp only [Rest, Finset.mem_erase, Finset.mem_univ, and_true]
                      exact ⟨ne_of_gt (ha1 ▸ hab), hb0⟩
                    refine ⟨⟨b, hbR⟩, ?_⟩
                    have hnot : ¬ b < β := not_lt.mpr (le_of_lt (ha1 ▸ hab))
                    simp [hnot, ha1]
                · have haR : a ∈ Rest := by
                    simp only [Rest, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨ha1, ha0⟩
                  by_cases hb0 : b = α
                  · right; left; left; refine ⟨⟨a, haR⟩, ?_⟩; simp [hb0 ▸ hab, hb0]
                  · by_cases hb1 : b = β
                    · right; left; right; refine ⟨⟨a, haR⟩, ?_⟩; simp [hb1 ▸ hab, hb1]
                    · right; right
                      have hbR : b ∈ Rest := by
                        simp only [Rest, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨hb1, hb0⟩
                      exact ⟨hab, haR, hbR⟩
            · rintro (⟨rfl, rfl⟩ | ((⟨r, hr⟩ | ⟨r, hr⟩) | ⟨hab, _, _⟩))
              · exact hlo_lt_hi
              · have hr0 : r.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
                split_ifs at hr with hlt
                · rcases hr with ⟨rfl, rfl⟩; exact hlt
                · rcases hr with ⟨rfl, rfl⟩; exact lt_of_le_of_ne (not_lt.mp hlt) hr0.symm
              · have hr1 : r.1 ≠ β := (Finset.mem_erase.mp r.2).1
                split_ifs at hr with hlt
                · rcases hr with ⟨rfl, rfl⟩; exact hlt
                · rcases hr with ⟨rfl, rfl⟩; exact lt_of_le_of_ne (not_lt.mp hlt) hr1.symm
              · exact hab
          have hdisj_AB : Disjoint PA PB := by
            rw [Finset.disjoint_left]
            intro p hpA hpB
            simp only [PA, PB, Finset.mem_image, Finset.mem_attach, true_and] at hpA hpB
            rcases hpA with ⟨r, rfl⟩
            rcases hpB with ⟨s, hs⟩
            have hr0 : r.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
            have hr1 : r.1 ≠ β := (Finset.mem_erase.mp r.2).1
            have hs0 : s.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp s.2).2).1
            have hs1 : s.1 ≠ β := (Finset.mem_erase.mp s.2).1
            split_ifs at hs <;> simp only [Prod.mk.injEq] at hs
            · exact hαβ.symm hs.2
            · exact hs0 hs.1
            · exact hr1 hs.1.symm
            · exact hαβ.symm hs.1
          have hdisj_ABR : Disjoint (PA ∪ PB) PR := by
            rw [Finset.disjoint_left]
            intro p hpAB hpR
            simp only [PR, Finset.mem_filter] at hpR
            have h1 := hpR.2.1; have h2 := hpR.2.2
            simp only [Rest, Finset.mem_erase] at h1 h2
            simp only [Finset.mem_union, PA, PB, Finset.mem_image, Finset.mem_attach, true_and] at hpAB
            rcases hpAB with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · split_ifs at h1 h2; exact h2.2.1 rfl; exact h1.2.1 rfl
            · split_ifs at h1 h2; exact h2.1 rfl; exact h1.1 rfl
          have hnm_lo : (lo, hi) ∉ PA ∪ PB ∪ PR := by
            intro hmem
            have hlo_ab : lo = α ∨ lo = β := min_choice α β
            have hhi_ab : hi = α ∨ hi = β := max_choice α β
            simp only [Finset.mem_union, PA, PB, PR, Finset.mem_image, Finset.mem_attach, true_and,
              Finset.mem_filter] at hmem
            rcases hmem with ((⟨r, hr⟩ | ⟨r, hr⟩) | ⟨_, h1, _⟩)
            · have hr0 : r.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
              have hr1 : r.1 ≠ β := (Finset.mem_erase.mp r.2).1
              split_ifs at hr <;> simp only [Prod.mk.injEq] at hr
              · rcases hlo_ab with h | h; exact hr0 (hr.1.trans h); exact hr1 (hr.1.trans h)
              · rcases hhi_ab with h | h; exact hr0 (hr.2.trans h); exact hr1 (hr.2.trans h)
            · have hr0 : r.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
              have hr1 : r.1 ≠ β := (Finset.mem_erase.mp r.2).1
              split_ifs at hr <;> simp only [Prod.mk.injEq] at hr
              · rcases hlo_ab with h | h; exact hr0 (hr.1.trans h); exact hr1 (hr.1.trans h)
              · rcases hhi_ab with h | h; exact hr0 (hr.2.trans h); exact hr1 (hr.2.trans h)
            · simp only [Rest, Finset.mem_erase] at h1
              rcases hlo_ab with h | h; exact h1.2.1 h; exact h1.1 h
          rw [hpart, Finset.prod_insert hnm_lo, Finset.prod_union hdisj_ABR, Finset.prod_union hdisj_AB]
          have hPA_eq : (∏ p ∈ PA, fpair p.1 p.2) = ∏ r ∈ Rest.attach, if r.1 < α then fpair r.1 α else fpair α r.1 := by
            rw [Finset.prod_image]
            · refine Finset.prod_congr rfl fun r _ => by split_ifs <;> rfl
            · intro r _ s _ hrs
              have hr0 : r.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
              have hs0 : s.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp s.2).2).1
              dsimp only at hrs
              split_ifs at hrs <;> simp only [Prod.mk.injEq] at hrs
              · exact Subtype.ext hrs.1
              · exact absurd hrs.1 hr0
              · exact absurd hrs.2 hr0
              · exact Subtype.ext hrs.2
          have hPB_eq : (∏ p ∈ PB, fpair p.1 p.2) = ∏ r ∈ Rest.attach, if r.1 < β then fpair r.1 β else fpair β r.1 := by
            rw [Finset.prod_image]
            · refine Finset.prod_congr rfl fun r _ => by split_ifs <;> rfl
            · intro r _ s _ hrs
              have hr1 : r.1 ≠ β := (Finset.mem_erase.mp r.2).1
              have hs1 : s.1 ≠ β := (Finset.mem_erase.mp s.2).1
              dsimp only at hrs
              split_ifs at hrs <;> simp only [Prod.mk.injEq] at hrs
              · exact Subtype.ext hrs.1
              · exact absurd hrs.1 hr1
              · exact absurd hrs.2 hr1
              · exact Subtype.ext hrs.2
          have hPR_eq : (∏ p ∈ PR, fpair p.1 p.2) = pairRest := by
            unfold pairRest
            rw [← Finset.prod_product']
            have hbij : (∏ p ∈ PR, fpair p.1 p.2) =
                ∏ q ∈ (Rest.attach ×ˢ Rest.attach).filter (fun q => q.1.1 < q.2.1), fpair q.1.1 q.2.1 := by
              refine Finset.prod_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
                ⟨p.2, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_ ?_
              · intro p hp
                simp only [PR, AllP, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_product, Finset.mem_attach] at hp ⊢
                exact hp.1
              · intro a _ b _ h
                exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
                  (congrArg Subtype.val (congrArg Prod.snd h))
              · intro q hq
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_attach, true_and] at hq
                refine ⟨(q.1.1, q.2.1), ?_, rfl⟩
                simp [PR, AllP, hq, q.1.2, q.2.2]
              · intro p _; rfl
            rw [hbij, Finset.prod_filter]
            refine Finset.prod_congr rfl fun q _ => ?_
            split_ifs with hlt
            · have hr0 : q.1.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp q.1.2).2).1
              have hr1 : q.1.1 ≠ β := (Finset.mem_erase.mp q.1.2).1
              have hs0 : q.2.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp q.2.2).2).1
              have hs1 : q.2.1 ≠ β := (Finset.mem_erase.mp q.2.2).1
              simp only [fpair, w, v, hcOf_eq q.1.1 hr0 hr1 t, hcOf_eq q.2.1 hs0 hs1 t]
            · rfl
          rw [hPA_eq, hPB_eq, hPR_eq, ← Finset.prod_mul_distrib]
          ring
        -- Evaluate `pairAB` and `prodPairsAB`
        have hAB_eval : pairAB.eval t = t ^ 2 * fpair lo hi := by
          have hvα : v (g.1 α) = t⁻¹ := by simp [v, α]
          have hvβ : v (g.1 β) = t := by simp [v, β]
          unfold pairAB fpair
          split_ifs with hlt
          · have hlo : lo = α := min_eq_left (le_of_lt hlt)
            have hhi : hi = β := max_eq_right (le_of_lt hlt)
            have hβf : g.2 β = false := hhi ▸ hhi_false
            rw [hlo, hhi]
            simp only [w, hvα, hvβ, hβf, flipExpr, Bool.false_eq_true, ↓reduceIte,
              Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
            cases g.2 α <;> simp <;> field_simp [ht]
          · have hgt : β < α := lt_of_le_of_ne (not_lt.mp hlt) hαβ.symm
            have hlo : lo = β := min_eq_right (le_of_lt hgt)
            have hhi : hi = α := max_eq_left (le_of_lt hgt)
            have hαf : g.2 α = false := hhi ▸ hhi_false
            rw [hlo, hhi]
            simp only [w, hvα, hvβ, hαf, flipExpr, Bool.false_eq_true, ↓reduceIte,
              Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
            cases g.2 β <;> simp <;> field_simp [ht]
        have hR_eval : prodPairsAB.eval t = t ^ (2 * m) *
            ∏ r ∈ Rest.attach, (if r.1 < α then fpair r.1 α else fpair α r.1) *
              (if r.1 < β then fpair r.1 β else fpair β r.1) := by
          have hvα : v (g.1 α) = t⁻¹ := by simp [v, α]
          have hvβ : v (g.1 β) = t := by simp [v, β]
          have ht2m : t ^ (2 * m) = ∏ _r ∈ Rest.attach, t ^ 2 := by
            rw [Finset.prod_const, Finset.card_attach, hRest_card, ← pow_mul, mul_comm]
          rw [ht2m, ← Finset.prod_mul_distrib]
          unfold prodPairsAB
          rw [Polynomial.eval_prod]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hr0 : r.1 ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
          have hr1 : r.1 ≠ β := (Finset.mem_erase.mp r.2).1
          have hwr : w r.1 = flipExpr (g.2 r.1) (cOf r.1 hr0 hr1) := by simp [w, v, hcOf_eq r.1 hr0 hr1 t]
          rw [Polynomial.eval_mul]
          have hA : (pairAlpha r.1 hr0 hr1).eval t =
              t ^ 2 * (if r.1 < α then fpair r.1 α else fpair α r.1) := by
            unfold pairAlpha fpair
            split_ifs with hlt hαt
            · rw [hwr]
              simp only [w, hvα, hαt, flipExpr, ↓reduceIte, sub_sub_cancel,
                Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
              field_simp [ht]
            · have hαf : g.2 α = false := Bool.eq_false_iff.mpr hαt
              rw [hwr]
              simp only [w, hvα, hαf, flipExpr, Bool.false_eq_true, ↓reduceIte,
                Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                Polynomial.eval_one]
              field_simp [ht]
            · rw [hwr]
              simp only [w, hvα, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C, Polynomial.eval_one]
              cases g.2 α <;> simp [flipExpr] <;> field_simp [ht]
          have hB : (pairBeta r.1 hr0 hr1).eval t =
              if r.1 < β then fpair r.1 β else fpair β r.1 := by
            unfold pairBeta fpair
            split_ifs with hlt hβt
            · rw [hwr]
              simp only [w, hvβ, hβt, flipExpr, ↓reduceIte, sub_sub_cancel,
                Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                Polynomial.eval_one]
            · have hβf : g.2 β = false := Bool.eq_false_iff.mpr hβt
              rw [hwr]
              simp only [w, hvβ, hβf, flipExpr, Bool.false_eq_true, ↓reduceIte,
                Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                Polynomial.eval_one]
            · rw [hwr]
              simp only [w, hvβ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C, Polynomial.eval_one]
              cases g.2 β
              · simp [flipExpr]
              · simp [flipExpr]; ring
          rw [hA, hB]; ring
        -- Combine everything!
        have hpow_tot : t ^ (3 * m + 3) = t ^ (m + 1) * t ^ 2 * t ^ (2 * m) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hS_split, hP_split]
        simp only [Pg, Polynomial.eval_mul, Polynomial.eval_C,
          hS_AB, hAB_eval, hR_eval, hpow_tot]
        ring
  choose Pfun hPdeg hPeval using hterm
  refine ⟨Polynomial.C (((-1 : ℤ) ^ (m + 2) : K)) * ∑ g : WB (m + 2), Polynomial.C ((wbSign g : K)) * Pfun g, ?_, ?_⟩
  · calc _ ≤ (Polynomial.C (((-1 : ℤ) ^ (m + 2) : K))).natDegree +
            (∑ g : WB (m + 2), Polynomial.C ((wbSign g : K)) * Pfun g).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + (6 * m + 6) := by
          rw [Polynomial.natDegree_C]
          refine Nat.add_le_add_left (Polynomial.natDegree_sum_le_of_forall_le _ _ fun g _ => ?_) _
          calc (Polynomial.C ((wbSign g : K)) * Pfun g).natDegree
              ≤ (Polynomial.C ((wbSign g : K))).natDegree + (Pfun g).natDegree := Polynomial.natDegree_mul_le
            _ ≤ 6 * m + 6 := by rw [Polynomial.natDegree_C, zero_add]; exact hPdeg g
      _ = 6 * m + 6 := zero_add _
  · intro t ht
    unfold polyPhi polyH0 polyHf antisym
    simp only [pow_zero, Finset.prod_const_one, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, zsmul_eq_mul, Int.cast_id]
    change _ = t ^ (3 * m + 3) * MvPolynomial.eval₂Hom (Int.castRingHom K) (Fin.cons t⁻¹ (Fin.cons t y)) _
    simp only [map_mul, map_sum, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [show MvPolynomial.eval₂Hom (Int.castRingHom K) (Fin.cons t⁻¹ (Fin.cons t y)) (wbAction g (polyU (m + 2))) =
        MvPolynomial.eval₂ (Int.castRingHom K) (Fin.cons t⁻¹ (Fin.cons t y)) (wbAction g (polyU (m + 2))) from rfl,
      hPeval g t ht]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring

/-- **Subsublemma 1.5.2 (Core Pair Specialization, `zeilberger_asm.tex` `(Dominique)`):**
In `K = FractionRing (MvPolynomial (Fin m) ℤ)` with `y_i = X_i` and any `t ≠ 0` in `K` (or in `RatFunc K`),
`t^m * Ω_{m+2}(t⁻¹, t, y_0, ..., y_{m-1}) = Ω_m(y_0, ..., y_{m-1}) * ∏_{j} (1 - (1 - t) y_j)(1 - (1 - t)(1 - y_j))`!
Stated directly as an identity in `MvPolynomial` / `Polynomial K` via cleared denominator `t^m`! -/
theorem polyOmega_eval_inv_pair_poly (m : ℕ) :
    let K := FractionRing (MvPolynomial (Fin m) ℤ)
    let y : Fin m → K := fun i => algebraMap (MvPolynomial (Fin m) ℤ) K (X i)
    ∃ Q : Polynomial K,
      Q = Polynomial.C (evalZAt y (polyOmega m)) *
          ∏ j : Fin m, (1 - (1 - Polynomial.X) * Polynomial.C (y j)) *
            (1 - (1 - Polynomial.X) * Polynomial.C (1 - y j)) ∧
      ∀ t : K, t ≠ 0 →
        Q.eval t = t ^ m * evalZAt (Fin.cons t⁻¹ (Fin.cons t y)) (polyOmega (m + 2)) := by
  intro K y
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) ℤ) K) :=
    IsFractionRing.injective _ _
  -- Build cleared polynomial `W(T) = T^N * Ω_{m+2}(T⁻¹, T, y)` for large `N = 2*(m+1) + m`
  let N : ℕ := 3 * m + 2
  -- First show `T^{2*(m+1)} * Ω_{m+2}(T⁻¹, T, y)` is a polynomial `W0 : Polynomial K`
  have hW0_exists : ∃ W0 : Polynomial K, ∀ t : K, t ≠ 0 →
      W0.eval t = t ^ (2 * m + 2) * evalZAt (Fin.cons t⁻¹ (Fin.cons t y)) (polyOmega (m + 2)) := by
    -- Express `polyOmega (m + 2)` as a sum of monomials `c * ∏ z_i^{d i}` with `d 0 ≤ m + 1`!
    let P := polyOmega (m + 2)
    have hdeg0 : P.degreeOf 0 ≤ m + 1 := by
      simpa [P] using degreeOf_polyOmega_le_k_sub_one (k := m + 2) (0 : Fin (m + 2))
    let W0 : Polynomial K := ∑ d ∈ P.support,
      Polynomial.C (((P.coeff d : ℤ) : K) * ∏ j : Fin m, (y j * (1 - y j)) ^ (d j.succ.succ)) *
      Polynomial.X ^ (2 * m + 2 - 2 * d 0) * (Polynomial.X - 1) ^ (d 0) *
      (Polynomial.X * (1 - Polynomial.X)) ^ (d 1)
    refine ⟨W0, fun t ht => ?_⟩
    unfold evalZAt W0
    rw [Polynomial.eval_finsetSum]
    change _ = t ^ (2 * m + 2) * MvPolynomial.eval₂Hom (Int.castRingHom K) _ P
    conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d 0 ≤ m + 1 := by
      calc d 0 ≤ P.degreeOf 0 := by rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun e => e 0) hd
        _ ≤ m + 1 := hdeg0
    conv_rhs =>
      rw [monomial_eq, map_mul, eval₂Hom_C, Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ (by simp),
        map_prod, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, map_pow,
      eval₂Hom_X', eq_intCast]
    have hzt : (t⁻¹ * (1 - t⁻¹)) ^ d 0 = (t - 1) ^ d 0 / t ^ (2 * d 0) := by
      rw [pow_mul, ← div_pow]
      congr 1
      have hmul : (t⁻¹ * (1 - t⁻¹)) * t ^ 2 = t - 1 := by
        have h1 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
        calc (t⁻¹ * (1 - t⁻¹)) * t ^ 2 = (t⁻¹ * t) * t - (t⁻¹ * t) * (t⁻¹ * t) := by ring
          _ = t - 1 := by rw [h1]; ring
      exact eq_div_of_mul_eq (pow_ne_zero 2 ht) hmul
    have hpow : t ^ (2 * m + 2) = t ^ (2 * m + 2 - 2 * d 0) * t ^ (2 * d 0) := by
      rw [← pow_add]; congr 1; omega
    rw [hzt, hpow, show (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) = 1 from rfl]
    have hcancel : t ^ (2 * d 0) * ((t - 1) ^ d 0 / t ^ (2 * d 0)) = (t - 1) ^ d 0 :=
      mul_div_cancel₀ _ (pow_ne_zero _ ht)
    calc ((P.coeff d : ℤ) : K) * (∏ j : Fin m, (y j * (1 - y j)) ^ d j.succ.succ) *
          t ^ (2 * m + 2 - 2 * d 0) * (t - 1) ^ d 0 * (t * (1 - t)) ^ d 1
        = ((P.coeff d : ℤ) : K) * (∏ j : Fin m, (y j * (1 - y j)) ^ d j.succ.succ) *
          t ^ (2 * m + 2 - 2 * d 0) * (t ^ (2 * d 0) * ((t - 1) ^ d 0 / t ^ (2 * d 0))) *
          (t * (1 - t)) ^ d 1 := by rw [hcancel]
      _ = t ^ (2 * m + 2 - 2 * d 0) * t ^ (2 * d 0) *
          (((P.coeff d : ℤ) : K) * (((t - 1) ^ d 0 / t ^ (2 * d 0)) *
            ((t * (1 - t)) ^ d 1 * ∏ j : Fin m, (y j * (1 - y j)) ^ d j.succ.succ))) := by ring
  rcases hW0_exists with ⟨W0, hW0⟩
  rcases phi_cleared_poly_exists y with ⟨P, hPdeg, hPeval⟩
  have hDinfo := deltaClearedPoly_natDegree_and_eval_zero (m := m)
  have hDdeg : (deltaClearedPoly y).natDegree = 4 * m + 6 := hDinfo.1
  have hD0 : (deltaClearedPoly y).eval 0 ≠ 0 := hDinfo.2
  have hDnz : deltaClearedPoly y ≠ 0 := fun h => hD0 (by rw [h, Polynomial.eval_zero])
  -- In `Polynomial K`, `deltaClearedPoly y * W0 = Polynomial.X ^ (m + 2) * P`!
  -- Both sides agree at all `t = (n + 1 : K)` (since `K` has characteristic 0)!
  have hDW : deltaClearedPoly y * W0 = Polynomial.X ^ (m + 2) * P := by
    let D_max := max ((deltaClearedPoly y * W0).natDegree) ((Polynomial.X ^ (m + 2) * P).natDegree)
    let S : Finset K := (Finset.range (D_max + 1)).image (fun n : ℕ => ((n + 1 : ℕ) : K))
    have hScard : S.card = D_max + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := Nat.cast_injective (R := K) h; omega), Finset.card_range]
    refine poly_eq_of_eval_eq_on_finset (S := S) (by omega) (by omega) (by omega) ?_
    intro t htS
    simp only [S, Finset.mem_image, Finset.mem_range] at htS
    rcases htS with ⟨n, _, rfl⟩
    have ht : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [deltaClearedPoly_eval_eq y ht, hW0 _ ht, hPeval _ ht]
    have hphi := congrArg (MvPolynomial.eval₂ (Int.castRingHom K)
      (Fin.cons ((n + 1 : ℕ) : K)⁻¹ (Fin.cons ((n + 1 : ℕ) : K) y))) (polyPhi_eq_delta_mul_omega (m + 2))
    rw [eval₂_mul, eval₂_evalZ] at hphi
    rw [hphi]
    have hexp : (2 * m + 3) + (2 * m + 2) = (m + 2) + (3 * m + 3) := by omega
    set c : K := ((n + 1 : ℕ) : K)
    set dVal : K := MvPolynomial.eval₂ (Int.castRingHom K) (Fin.cons c⁻¹ (Fin.cons c y)) (polyDelta (m + 2))
    set oVal : K := evalZAt (Fin.cons c⁻¹ (Fin.cons c y)) (polyOmega (m + 2))
    calc c ^ (2 * m + 3) * dVal * (c ^ (2 * m + 2) * oVal)
        = c ^ ((2 * m + 3) + (2 * m + 2)) * (dVal * oVal) := by rw [pow_add]; ring
      _ = c ^ ((m + 2) + (3 * m + 3)) * (dVal * oVal) := by rw [hexp]
      _ = c ^ (m + 2) * (c ^ (3 * m + 3) * (dVal * oVal)) := by rw [pow_add]; ring
  -- Since `(deltaClearedPoly y).eval 0 ≠ 0`, `X ^ (m + 2)` is coprime to `deltaClearedPoly y`, so `X ^ (m + 2) ∣ W0`!
  have hXdvd : Polynomial.X ^ (m + 2) ∣ W0 := by
    have hcop : IsCoprime (Polynomial.X ^ (m + 2) : Polynomial K) (deltaClearedPoly y) := by
      refine IsCoprime.pow_left ?_
      have hnot : ¬ (Polynomial.X ∣ deltaClearedPoly y) := by
        intro hd
        rcases hd with ⟨r, hr⟩
        exact hD0 (by rw [hr]; simp)
      exact (Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hnot
    exact hcop.dvd_of_dvd_mul_left ⟨P, hDW⟩
  rcases hXdvd with ⟨Q, hQ⟩
  have hDQ : deltaClearedPoly y * Q = P := by
    have h1 : Polynomial.X ^ (m + 2) * (deltaClearedPoly y * Q) = Polynomial.X ^ (m + 2) * P := by
      calc Polynomial.X ^ (m + 2) * (deltaClearedPoly y * Q)
          = deltaClearedPoly y * (Polynomial.X ^ (m + 2) * Q) := by ring
        _ = deltaClearedPoly y * W0 := by rw [← hQ]
        _ = Polynomial.X ^ (m + 2) * P := hDW
    have hXnz : (Polynomial.X ^ (m + 2) : Polynomial K) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    exact mul_left_cancel₀ hXnz h1
  have hQeval : ∀ t : K, t ≠ 0 →
      Q.eval t = t ^ m * evalZAt (Fin.cons t⁻¹ (Fin.cons t y)) (polyOmega (m + 2)) := by
    intro t ht
    have h1 := congrArg (Polynomial.eval t) hQ
    rw [hW0 t ht, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h1
    have hpow : t ^ (2 * m + 2) = t ^ (m + 2) * t ^ m := by rw [← pow_add]; congr 1; omega
    rw [hpow, mul_assoc] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ ht) h1.symm
  have hQdeg : Q.natDegree ≤ 2 * m := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hd := congrArg Polynomial.natDegree hDQ
      rw [Polynomial.natDegree_mul hDnz hQ0, hDdeg] at hd
      omega
  -- Define RHS polynomial of degree `≤ 2 * m`
  let RHS : Polynomial K :=
    Polynomial.C (evalZAt y (polyOmega m)) *
      ∏ j : Fin m, (1 - (1 - Polynomial.X) * Polynomial.C (y j)) *
        (1 - (1 - Polynomial.X) * Polynomial.C (1 - y j))
  have hRHS_deg : RHS.natDegree ≤ 2 * m := by
    have hlin : ∀ c : K, (1 - (1 - Polynomial.X) * Polynomial.C c).natDegree ≤ 1 := fun c => by
      have heq : 1 - (1 - Polynomial.X) * Polynomial.C c = Polynomial.C c * Polynomial.X + Polynomial.C (1 - c) := by
        simp; ring
      rw [heq]
      exact le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
    calc RHS.natDegree
        ≤ (Polynomial.C (evalZAt y (polyOmega m))).natDegree +
          (∏ j : Fin m, (1 - (1 - Polynomial.X) * Polynomial.C (y j)) *
            (1 - (1 - Polynomial.X) * Polynomial.C (1 - y j))).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + ∑ _j : Fin m, 2 := by
          rw [Polynomial.natDegree_C]
          refine Nat.add_le_add_left (le_trans (Polynomial.natDegree_prod_le _ _)
            (Finset.sum_le_sum fun j _ => le_trans Polynomial.natDegree_mul_le
              (Nat.add_le_add (hlin _) (hlin _)))) _
      _ = 2 * m := by simp [mul_comm]
  -- Helper: distinctness of `y_j` in `K` (injectivity of `algebraMap`)
  have hmv_nz : ∀ p : MvPolynomial (Fin m) ℤ, p ≠ 0 → algebraMap (MvPolynomial (Fin m) ℤ) K p ≠ 0 :=
    fun p hp h0 => hp (hinj (by rw [h0, map_zero]))
  have hy_nz : ∀ j : Fin m, y j ≠ 0 := fun j =>
    hmv_nz (X j) (fun h => by have := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) h; simp at this)
  have hy_bar_nz : ∀ j : Fin m, 1 - y j ≠ 0 := fun j => by
    have halg : algebraMap (MvPolynomial (Fin m) ℤ) K (1 - X j) = 1 - y j := by simp [y]
    rw [← halg]
    exact hmv_nz (1 - X j) (fun h => by have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h; simp at this)
  -- Check that `deltaClearedPoly y` does NOT vanish at `t = 1 - (y r)⁻¹` or `t = 1 - (1 - y r)⁻¹`!
  have hD_eval_root_nz : ∀ (r : Fin m) (b : Bool),
      let yr := flipExpr b (y r)
      (deltaClearedPoly y).eval (1 - yr⁻¹) ≠ 0 := by
    intro r b yr
    -- Instead of checking 6 separate factors in `K`, evaluate `y` at a concrete rational specialization?
    -- No! Every factor of `deltaClearedPoly y` evaluated at `1 - yr⁻¹` is a rational function of `y` that is
    -- nonzero in `K` because we can evaluate its numerator at a concrete integer point!
    -- Even better: directly check each factor of `deltaClearedPoly y` at `t = 1 - yr⁻¹`!
    have hyr_nz : yr ≠ 0 := by cases b <;> simp [yr, flipExpr, hy_nz, hy_bar_nz]
    have hyr_ne1 : yr ≠ 1 := by
      cases b
      · simp only [yr, flipExpr, Bool.false_eq_true, ↓reduceIte]; exact sub_ne_zero.mp (hy_bar_nz r) |>.symm
      · simp only [yr, flipExpr, ↓reduceIte]; intro h; exact hy_nz r (by linear_combination -h)
    have ht_nz : 1 - yr⁻¹ ≠ 0 := by
      intro h; apply hyr_ne1
      have h1 : yr * (1 - yr⁻¹) = yr - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hyr_nz]
      rw [h, mul_zero] at h1; exact sub_eq_zero.mp h1.symm
    have hpoly_ne : ∀ (p : MvPolynomial (Fin m) ℤ), (∃ pt : Fin m → ℤ, MvPolynomial.eval pt p ≠ 0) →
        algebraMap (MvPolynomial (Fin m) ℤ) K p ≠ 0 := by
      rintro p ⟨pt, hpt⟩; exact hmv_nz p (fun h => hpt (by rw [h, map_zero]))
    have hdelta_m_nz : MvPolynomial.eval₂ (Int.castRingHom K) y (polyDelta m) ≠ 0 := by
      have heq : MvPolynomial.eval₂ (Int.castRingHom K) y (polyDelta m) =
          algebraMap (MvPolynomial (Fin m) ℤ) K (polyDelta m) := by
        have h : MvPolynomial.eval₂Hom (Int.castRingHom K) y = algebraMap (MvPolynomial (Fin m) ℤ) K := by
          apply MvPolynomial.ringHom_ext <;> simp [y]
        exact RingHom.congr_fun h _
      rw [heq]; exact hmv_nz _ (polyDelta_ne_zero m)
    -- Show `yr` is algebraically transcendental over `ℤ`: `p.eval yr ≠ 0` for any nonzero `p : Polynomial ℤ`!
    have hyr_trans : ∀ (p : Polynomial ℤ), p ≠ 0 → Polynomial.aeval yr p ≠ 0 := by
      intro p hp h0
      let img : MvPolynomial (Fin m) ℤ := Polynomial.aeval (flipExpr b (X r : MvPolynomial (Fin m) ℤ)) p
      have himg : algebraMap (MvPolynomial (Fin m) ℤ) K img = Polynomial.aeval yr p := by
        have h : (algebraMap (MvPolynomial (Fin m) ℤ) K).comp
            (Polynomial.aeval (flipExpr b (X r : MvPolynomial (Fin m) ℤ))).toRingHom =
            (Polynomial.aeval (R := ℤ) yr).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro c; simp
          · cases b <;> simp [yr, flipExpr, y]
        exact RingHom.congr_fun h p
      have himg0 : img = 0 := hinj (by rw [himg, h0, map_zero])
      -- Evaluate `img` at `x_r = t` for every `t : ℤ`!
      have hall : ∀ c : ℤ, p.eval c = 0 := by
        intro c
        have hev := congrArg (MvPolynomial.eval (fun _ : Fin m => flipExpr b c)) himg0
        simp only [img, map_zero] at hev
        have hcomp : (MvPolynomial.eval (fun _ : Fin m => flipExpr b c)).comp
            (Polynomial.aeval (flipExpr b (X r : MvPolynomial (Fin m) ℤ))).toRingHom =
            Polynomial.evalRingHom c := by
          apply Polynomial.ringHom_ext
          · intro a; simp
          · cases b <;> simp [flipExpr]
        have hv := RingHom.congr_fun hcomp p
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_evalRingHom] at hv
        rw [← hv]; exact hev
      -- A nonzero polynomial over `ℤ` cannot vanish at all integers!
      let pQ : Polynomial ℚ := p.map (Int.castRingHom ℚ)
      have hpQ : pQ ≠ 0 := by
        intro h; apply hp; ext n
        have := congrArg (fun q : Polynomial ℚ => q.coeff n) h
        simpa [pQ] using this
      let T : Finset ℚ := (Finset.range (pQ.natDegree + 1)).image (fun n : ℕ => (n : ℚ))
      have hT : T.card = pQ.natDegree + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have hzero : pQ = 0 := poly_eq_of_eval_eq_on_finset (S := T) (by omega) (by simp) (by omega)
        (fun a ha => by
          simp only [T, Finset.mem_image, Finset.mem_range] at ha
          rcases ha with ⟨n, _, rfl⟩
          simp only [pQ, Polynomial.eval_zero, Polynomial.eval_map]
          have := congrArg (Int.castRingHom ℚ) (hall (n : ℤ))
          simpa [Polynomial.eval₂_at_intCast] using this)
      exact hpQ hzero
    -- Now check every factor of `deltaClearedPoly y` at `t = 1 - yr⁻¹`!
    unfold deltaClearedPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat,
      Polynomial.eval_prod]
    have hf1 : (1 - yr⁻¹) - 2 ≠ 0 := by
      intro h
      have hpol : yr + 1 = 0 := by
        have h1 : -(yr * ((1 - yr⁻¹) - 2)) = yr + 1 := by
          have := mul_inv_cancel₀ hyr_nz; linear_combination this
        rw [h, mul_zero, neg_zero] at h1; exact h1.symm
      exact hyr_trans (Polynomial.X + 1) (by intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
        (by simpa using hpol)
    have hf2 : 1 - 2 * (1 - yr⁻¹) ≠ 0 := by
      intro h
      have hpol : yr - 2 = 0 := by
        have h1 : -(yr * (1 - 2 * (1 - yr⁻¹))) = yr - 2 := by
          have := mul_inv_cancel₀ hyr_nz; linear_combination -2 * this
        rw [h, mul_zero, neg_zero] at h1; exact h1.symm
      exact hyr_trans (Polynomial.X - 2) (by intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
        (by simpa [map_ofNat] using hpol)
    have hf3 : (1 - yr⁻¹) - 1 ≠ 0 := by simp [hyr_nz]
    have hf4 : 1 + (1 - yr⁻¹) ^ 3 ≠ 0 := by
      intro h
      have hpol : yr ^ 3 + (yr - 1) ^ 3 = 0 := by
        have hinv : yr * yr⁻¹ = 1 := mul_inv_cancel₀ hyr_nz
        have h1 : yr ^ 3 * (1 + (1 - yr⁻¹) ^ 3) = yr ^ 3 + (yr - 1) ^ 3 := by
          calc yr ^ 3 * (1 + (1 - yr⁻¹) ^ 3) = yr ^ 3 + (yr * (1 - yr⁻¹)) ^ 3 := by ring
            _ = yr ^ 3 + (yr - 1) ^ 3 := by rw [mul_sub, mul_one, hinv]
        rw [h, mul_zero] at h1; exact h1.symm
      exact hyr_trans (Polynomial.X ^ 3 + (Polynomial.X - 1) ^ 3)
        (by intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
        (by simpa using hpol)
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hf4) ?_) hdelta_m_nz
    rw [Finset.prod_ne_zero_iff]
    intro j _
    -- Check `((t - 1) - z_j t^2) * (t(1 - t) - z_j) ≠ 0` at `t = 1 - yr⁻¹`!
    have hinv : yr * yr⁻¹ = 1 := mul_inv_cancel₀ hyr_nz
    have hyr_sq_t : yr ^ 2 * (1 - yr⁻¹) ^ 2 = (yr - 1) ^ 2 := by
      rw [← mul_pow, mul_sub, mul_one, hinv]
    by_cases hjr : j = r
    · subst hjr
      have hz_eq : y j * (1 - y j) = yr * (1 - yr) := by
        cases b
        · simp [yr, flipExpr]
        · simp [yr, flipExpr]; ring
      rw [hz_eq]
      refine mul_ne_zero ?_ ?_
      · intro h
        have h2 : -(yr ^ 2 * ((1 - yr⁻¹ - 1) - yr * (1 - yr) * (1 - yr⁻¹) ^ 2)) =
            yr * (1 + (1 - yr) * (yr - 1) ^ 2) := by
          calc -(yr ^ 2 * ((1 - yr⁻¹ - 1) - yr * (1 - yr) * (1 - yr⁻¹) ^ 2))
              = yr * (yr * yr⁻¹) + yr * (1 - yr) * (yr ^ 2 * (1 - yr⁻¹) ^ 2) := by ring
            _ = yr * (1 + (1 - yr) * (yr - 1) ^ 2) := by rw [hinv, hyr_sq_t]; ring
        rw [h, mul_zero, neg_zero] at h2
        have hpol : 1 + (1 - yr) * (yr - 1) ^ 2 = 0 := (mul_eq_zero.mp h2.symm).resolve_left hyr_nz
        exact hyr_trans (1 + (1 - Polynomial.X) * (Polynomial.X - 1) ^ 2)
          (by intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
          (by simpa using hpol)
      · intro h
        have hpol : (yr - 1) - yr ^ 3 * (1 - yr) = 0 := by
          have h1 : yr ^ 2 * ((1 - yr⁻¹) * (1 - (1 - yr⁻¹)) - yr * (1 - yr)) =
              (yr - 1) - yr ^ 3 * (1 - yr) := by
            calc yr ^ 2 * ((1 - yr⁻¹) * (1 - (1 - yr⁻¹)) - yr * (1 - yr))
                = (yr * (1 - yr⁻¹)) * (yr * yr⁻¹) - yr ^ 3 * (1 - yr) := by ring
              _ = (yr - 1) - yr ^ 3 * (1 - yr) := by rw [mul_sub, mul_one, hinv]; ring
          rw [h, mul_zero] at h1; exact h1.symm
        exact hyr_trans ((Polynomial.X - 1) - Polynomial.X ^ 3 * (1 - Polynomial.X))
          (by intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
          (by simpa using hpol)
    · -- `j ≠ r`: `y j` and `y r` are distinct indeterminates in `MvPolynomial (Fin m) ℤ`!
      refine mul_ne_zero ?_ ?_
      · intro h
        have hnum : -yr - y j * (1 - y j) * (yr - 1) ^ 2 = 0 := by
          have h1 : yr ^ 2 * ((1 - yr⁻¹ - 1) - y j * (1 - y j) * (1 - yr⁻¹) ^ 2) =
              -yr - y j * (1 - y j) * (yr - 1) ^ 2 := by
            calc yr ^ 2 * ((1 - yr⁻¹ - 1) - y j * (1 - y j) * (1 - yr⁻¹) ^ 2)
                = -yr * (yr * yr⁻¹) - y j * (1 - y j) * (yr ^ 2 * (1 - yr⁻¹) ^ 2) := by ring
              _ = -yr - y j * (1 - y j) * (yr - 1) ^ 2 := by rw [hinv, hyr_sq_t]; ring
          rw [h, mul_zero] at h1; exact h1.symm
        let p : MvPolynomial (Fin m) ℤ :=
          -(flipExpr b (X r)) - X j * (1 - X j) * (flipExpr b (X r) - 1) ^ 2
        have hp_alg : algebraMap (MvPolynomial (Fin m) ℤ) K p = -yr - y j * (1 - y j) * (yr - 1) ^ 2 := by
          cases b <;> simp [p, yr, flipExpr, y]
        have hp0 : p = 0 := hinj (by rw [hp_alg, hnum, map_zero])
        -- Evaluate at `x_r ↦ flipExpr b 2`, `x_j ↦ 0`: gives `-2 - 0 = -2 ≠ 0`!
        have hev := congrArg (MvPolynomial.eval (fun i : Fin m => if i = r then flipExpr b 2 else 0)) hp0
        cases b <;> simp [p, flipExpr, hjr] at hev
      · intro h
        have hnum : (yr - 1) - y j * (1 - y j) * yr ^ 2 = 0 := by
          have h1 : yr ^ 2 * ((1 - yr⁻¹) * (1 - (1 - yr⁻¹)) - y j * (1 - y j)) =
              (yr - 1) - y j * (1 - y j) * yr ^ 2 := by
            calc yr ^ 2 * ((1 - yr⁻¹) * (1 - (1 - yr⁻¹)) - y j * (1 - y j))
                = (yr * (1 - yr⁻¹)) * (yr * yr⁻¹) - y j * (1 - y j) * yr ^ 2 := by ring
              _ = (yr - 1) - y j * (1 - y j) * yr ^ 2 := by rw [mul_sub, mul_one, hinv]; ring
          rw [h, mul_zero] at h1; exact h1.symm
        let p : MvPolynomial (Fin m) ℤ :=
          (flipExpr b (X r) - 1) - X j * (1 - X j) * (flipExpr b (X r)) ^ 2
        have hp_alg : algebraMap (MvPolynomial (Fin m) ℤ) K p = (yr - 1) - y j * (1 - y j) * yr ^ 2 := by
          cases b <;> simp [p, yr, flipExpr, y]
        have hp0 : p = 0 := hinj (by rw [hp_alg, hnum, map_zero])
        -- Evaluate at `x_r ↦ flipExpr b 2`, `x_j ↦ 0`: gives `1 - 0 = 1 ≠ 0`!
        have hev := congrArg (MvPolynomial.eval (fun i : Fin m => if i = r then flipExpr b 2 else 0)) hp0
        cases b <;> simp [p, flipExpr, hjr] at hev
  -- Now prove `Q.eval (1 - yr⁻¹) = 0` for all `r : Fin m` and `b : Bool` using `pairProd_vanish_of_triple`!
  have hQ_root : ∀ (r : Fin m) (b : Bool), Q.eval (1 - (flipExpr b (y r))⁻¹) = 0 := by
    intro r b
    let yr := flipExpr b (y r)
    have hyr_nz : yr ≠ 0 := by cases b <;> simp [yr, flipExpr, hy_nz, hy_bar_nz]
    have hyr_ne1 : yr ≠ 1 := by
      cases b
      · simp only [yr, flipExpr, Bool.false_eq_true, ↓reduceIte]; exact sub_ne_zero.mp (hy_bar_nz r) |>.symm
      · simp only [yr, flipExpr, ↓reduceIte]; intro h; exact hy_nz r (by linear_combination -h)
    have ht_nz : 1 - yr⁻¹ ≠ 0 := by
      intro h; apply hyr_ne1
      have h1 : yr * (1 - yr⁻¹) = yr - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hyr_nz]
      rw [h, mul_zero] at h1; exact sub_eq_zero.mp h1.symm
    have hD_nz := hD_eval_root_nz r b
    have hDQ_eval := congrArg (Polynomial.eval (1 - yr⁻¹)) hDQ
    rw [Polynomial.eval_mul, hPeval (1 - yr⁻¹) ht_nz] at hDQ_eval
    -- Show `eval₂ v (polyPhi (m + 2)) = 0`!
    have hPhi0 : MvPolynomial.eval₂ (Int.castRingHom K)
        (Fin.cons (1 - yr⁻¹)⁻¹ (Fin.cons (1 - yr⁻¹) y)) (polyPhi (m + 2)) = 0 := by
      -- If `b = true`, flip coordinate `r.succ.succ` using `wbFlip` (since `polyPhi` is `W(B_{m+2})`-alternating)!
      let v : Fin (m + 2) → K := Fin.cons (1 - yr⁻¹)⁻¹ (Fin.cons (1 - yr⁻¹) y)
      have h01 : (0 : Fin (m + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
      have h0r : (0 : Fin (m + 2)) ≠ r.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
      have h1r : (1 : Fin (m + 2)) ≠ r.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
      cases hb : b
      · -- `yr = y r`, so `(1 - v 1) * v (r.succ.succ) = yr⁻¹ * yr = 1`!
        unfold polyPhi polyH0 polyHf antisym
        change MvPolynomial.eval₂Hom (Int.castRingHom K) v _ = 0
        simp only [pow_zero, Finset.prod_const_one, mul_one, zsmul_eq_mul, Int.cast_id, map_mul,
          map_sum, map_intCast]
        rw [Finset.sum_eq_zero]
        · simp
        · intro g _
          have hvan := pairProd_vanish_of_triple v (i₀ := 0) (i₁ := 1) (i₂ := r.succ.succ)
            h01 h0r h1r
            (by change (1 - yr⁻¹)⁻¹ * (1 - yr⁻¹) = 1; exact inv_mul_cancel₀ ht_nz)
            (by
              change (1 - (1 - yr⁻¹)) * y r = 1
              rw [sub_sub_cancel]
              have hyr_eq : yr = y r := by simp [yr, hb, flipExpr]
              rw [hyr_eq]; exact inv_mul_cancel₀ (hyr_eq ▸ hyr_nz)) g
          change (wbSign g : K) * MvPolynomial.eval₂ (Int.castRingHom K) v (wbAction g (polyU (m + 2))) = 0
          rw [hvan, mul_zero]
      · -- `yr = 1 - y r`: apply `wbAction (wbFlip r.succ.succ)` which negates `polyPhi` and flips `v (r.succ.succ)` to `1 - y r = yr`!
        let v' : Fin (m + 2) → K := fun i => if i = r.succ.succ then 1 - v i else v i
        have hv'_eq : MvPolynomial.eval₂ (Int.castRingHom K) v (polyPhi (m + 2)) =
            -MvPolynomial.eval₂ (Int.castRingHom K) v' (polyPhi (m + 2)) := by
          have halt := polyPhi_isWBAlternating (m + 2) (wbFlip r.succ.succ)
          rw [wbSign_flip] at halt
          have hcomp : (MvPolynomial.eval₂Hom (Int.castRingHom K) v).comp (wbAction (wbFlip r.succ.succ)).toRingHom =
              MvPolynomial.eval₂Hom (Int.castRingHom K) v' := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · intro i
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                wbAction_X, wbFlip, eval₂Hom_X']
              by_cases hi : i = r.succ.succ
              · subst hi; simp [flipExpr, v']
              · simp [flipExpr, hi, v']
          have h1 := RingHom.congr_fun hcomp (polyPhi (m + 2))
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
          rw [halt] at h1
          simp only [neg_one_smul, map_neg, Int.cast_id] at h1
          exact neg_eq_iff_eq_neg.mp h1
        rw [hv'_eq, neg_eq_zero]
        unfold polyPhi polyH0 polyHf antisym
        change MvPolynomial.eval₂Hom (Int.castRingHom K) v' _ = 0
        simp only [pow_zero, Finset.prod_const_one, mul_one, zsmul_eq_mul, Int.cast_id, map_mul,
          map_sum, map_intCast]
        rw [Finset.sum_eq_zero]
        · simp
        · intro g _
          have hvan := pairProd_vanish_of_triple v' (i₀ := 0) (i₁ := 1) (i₂ := r.succ.succ)
            h01 h0r h1r
            (by
              simp only [v', h0r, h1r, ↓reduceIte]
              change (1 - yr⁻¹)⁻¹ * (1 - yr⁻¹) = 1
              exact inv_mul_cancel₀ ht_nz)
            (by
              simp only [v', h1r, ↓reduceIte]
              change (1 - (1 - yr⁻¹)) * (1 - y r) = 1
              rw [sub_sub_cancel]
              have hyr_eq : yr = 1 - y r := by simp [yr, hb, flipExpr]
              rw [hyr_eq]; exact inv_mul_cancel₀ (hyr_eq ▸ hyr_nz)) g
          change (wbSign g : K) * MvPolynomial.eval₂ (Int.castRingHom K) v' (wbAction g (polyU (m + 2))) = 0
          rw [hvan, mul_zero]
    rw [hPhi0, mul_zero] at hDQ_eval
    exact (mul_eq_zero.mp hDQ_eval).resolve_left hD_nz
  -- Check `Q.eval 1 = RHS.eval 1 = evalZAt y (polyOmega m)`!
  have hQ_one : Q.eval 1 = RHS.eval 1 := by
    rw [hQeval 1 one_ne_zero, one_pow, one_mul, inv_one]
    -- `Fin.cons 1 (Fin.cons 1 y)` is a permutation of `Fin.snoc (Fin.snoc y 1) 1`!
    let σ : Equiv.Perm (Fin (m + 2)) :=
      { toFun := fun i =>
          if h0 : i = 0 then Fin.last (m + 1)
          else if h1 : i = 1 then (Fin.last m).castSucc
          else ((i.pred h0).pred (fun h => h1 (by have := congrArg Fin.succ h; simpa using this))).castSucc.castSucc
        invFun := Fin.lastCases 0 (Fin.lastCases 1 (fun j => j.succ.succ))
        left_inv := fun i => by
          by_cases h0 : i = 0
          · subst h0; simp
          · by_cases h1 : i = 1
            · subst h1; simp [h0]
            · simp [h0, h1]
        right_inv := fun i => by
          refine Fin.lastCases (by simp) (Fin.lastCases (by simp) (fun j => ?_)) i
          have h0 : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
          have h1 : j.succ.succ ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
          simp [h0, h1] }
    have hvec : Fin.cons (1 : K) (Fin.cons 1 y) = (Fin.snoc (Fin.snoc y 1) 1) ∘ σ := by
      ext i
      by_cases h0 : i = 0
      · subst h0; simp [σ]
      · by_cases h1 : i = 1
        · subst h1; simp [σ]
        · have hi : i = ((i.pred h0).pred (fun h => h1 (by have := congrArg Fin.succ h; simpa using this))).succ.succ := by
            simp
          simp only [Function.comp_apply, σ, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte, Fin.snoc_castSucc]
          conv_lhs => rw [hi]
          rfl
    rw [hvec, evalZAt_perm _ σ (polyOmega_isSymmetric (m + 2)),
      evalZAt_polyOmega_snoc_one, evalZAt_polyOmega_snoc_one]
    simp [RHS, Polynomial.eval_prod]
  -- Collect the `2 * m + 1` distinct points `S = {1} ∪ {1 - (y r)⁻¹} ∪ {1 - (1 - y r)⁻¹}`!
  let pts : Fin m × Bool → K := fun p => 1 - (flipExpr p.2 (y p.1))⁻¹
  have hpts_inj : Function.Injective pts := by
    intro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
    simp only [pts] at h
    have heq : flipExpr b₁ (y r₁) = flipExpr b₂ (y r₂) := inv_injective (by linear_combination -h)
    have hp_eq : flipExpr b₁ (X r₁ : MvPolynomial (Fin m) ℤ) = flipExpr b₂ (X r₂) :=
      hinj (by cases b₁ <;> cases b₂ <;> simpa [flipExpr, y] using heq)
    by_cases hr : r₁ = r₂
    · subst hr
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) hp_eq; simp [flipExpr] at this
      · exfalso; have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) hp_eq; simp [flipExpr] at this
      · rfl
    · exfalso
      -- Evaluate `hp_eq` at `x_{r₁} = 2`, all others `0` (vs `x_{r₁} = 3`, all others `0`)
      have h2 := congrArg (MvPolynomial.eval (fun i : Fin m => if i = r₁ then (2 : ℤ) else 0)) hp_eq
      have h3 := congrArg (MvPolynomial.eval (fun i : Fin m => if i = r₁ then (3 : ℤ) else 0)) hp_eq
      cases b₁ <;> cases b₂ <;> simp [flipExpr, Ne.symm hr] at h2 h3
  have h1_not_mem : (1 : K) ∉ Finset.univ.image pts := by
    intro hmem
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨⟨r, b⟩, h⟩
    simp only [pts] at h
    have h0 : (flipExpr b (y r))⁻¹ = 0 := by linear_combination -h
    have hyr_nz : flipExpr b (y r) ≠ 0 := by cases b <;> simp [flipExpr, hy_nz, hy_bar_nz]
    exact inv_ne_zero hyr_nz h0
  let S : Finset K := insert 1 (Finset.univ.image pts)
  have hScard : S.card = 2 * m + 1 := by
    rw [Finset.card_insert_of_notMem h1_not_mem, Finset.card_image_of_injective _ hpts_inj,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hQ_eq_RHS : Q = RHS := by
    refine poly_eq_of_eval_eq_on_finset (S := S) (by omega) (by omega) (by omega) ?_
    intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with rfl | ⟨⟨r, b⟩, rfl⟩
    · exact hQ_one
    · rw [hQ_root r b]
      unfold RHS
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]
      symm; rw [mul_eq_zero]; right
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      cases b
      · simp only [pts, flipExpr, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
        rw [inv_mul_cancel₀ (hy_nz r), sub_self, zero_mul]
      · simp only [pts, flipExpr, ↓reduceIte, sub_sub_cancel]
        rw [inv_mul_cancel₀ (hy_bar_nz r), sub_self, mul_zero]
  exact ⟨Q, hQ_eq_RHS, hQeval⟩

/-- **Subsublemma 1.5.2 (Universal Field Version):**
For any field `F` of characteristic `0`, any `t ≠ 0` in `F`, and any `y : Fin m → F`:
`t^m * Ω_{m+2}(t⁻¹, t, y) = Ω_m(y) * ∏ j, (1 - (1 - t) y_j)(1 - (1 - t)(1 - y_j))`. -/
theorem polyOmega_eval_inv_pair_universal {F : Type*} [Field F] {m : ℕ}
    (y : Fin m → F) {t : F} (ht : t ≠ 0) :
    t ^ m * evalZAt (Fin.cons t⁻¹ (Fin.cons t y)) (polyOmega (m + 2)) =
      evalZAt y (polyOmega m) *
        ∏ j : Fin m, (1 - (1 - t) * y j) * (1 - (1 - t) * (1 - y j)) := by
  -- Pull back `polyOmega_eval_inv_pair_poly` to a polynomial identity in `MvPolynomial (Fin (m + 1)) ℤ`!
  let K := FractionRing (MvPolynomial (Fin m) ℤ)
  let yK : Fin m → K := fun i => algebraMap (MvPolynomial (Fin m) ℤ) K (X i)
  rcases polyOmega_eval_inv_pair_poly m with ⟨Q, hQ_eq, hQ_eval⟩
  -- Define LHS and RHS as genuine polynomials in `MvPolynomial (Fin (m + 1)) ℤ` (with `X 0 = t`, `X j.succ = y j`):
  let P := polyOmega (m + 2)
  have hdeg0 : P.degreeOf 0 ≤ m + 1 := by
    simpa [P] using degreeOf_polyOmega_le_k_sub_one (k := m + 2) (0 : Fin (m + 2))
  let LHS_mv : MvPolynomial (Fin (m + 1)) ℤ :=
    ∑ d ∈ P.support,
      C (P.coeff d) * (X 0) ^ (2 * m + 2 - 2 * d 0) * (X 0 - 1) ^ (d 0) *
      (X 0 * (1 - X 0)) ^ (d 1) * ∏ j : Fin m, (X j.succ * (1 - X j.succ)) ^ (d j.succ.succ)
  let RHS_mv : MvPolynomial (Fin (m + 1)) ℤ :=
    (X 0) ^ (m + 2) *
      MvPolynomial.aeval (fun j : Fin m => X j.succ * (1 - X j.succ)) (polyOmega m) *
      ∏ j : Fin m, (1 - (1 - X 0) * X j.succ) * (1 - (1 - X 0) * (1 - X j.succ))
  -- Map both into `Polynomial K` via `X 0 ↦ Polynomial.X`, `X j.succ ↦ Polynomial.C (yK j)`!
  let φ : MvPolynomial (Fin (m + 1)) ℤ →+* Polynomial K :=
    MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial K))
      (Fin.cons Polynomial.X (fun j : Fin m => Polynomial.C (yK j)))
  have hφ_inj : Function.Injective φ := by
    -- `φ` factors as `MvPolynomial (Fin (m + 1)) ℤ ≃ Polynomial (MvPolynomial (Fin m) ℤ) ↪ Polynomial K`!
    let e := MvPolynomial.finSuccEquiv ℤ m
    have hcomp : φ = (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin m) ℤ) K)).comp e.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ, e]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [φ, e, MvPolynomial.finSuccEquiv_X_zero]
        · simp [φ, e, yK, MvPolynomial.finSuccEquiv_X_succ]
    rw [hcomp]
    exact (Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp e.injective
  -- Show `φ LHS_mv = φ RHS_mv` by evaluating at infinitely many nonzero `s ∈ K`!
  have hφ_eq : φ LHS_mv = φ RHS_mv := by
    let D := max (φ LHS_mv).natDegree (φ RHS_mv).natDegree
    let S : Finset K := (Finset.range (D + 1)).image (fun n : ℕ => ((n + 1 : ℕ) : K))
    have hScard : S.card = D + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := Nat.cast_injective (R := K) h; omega), Finset.card_range]
    refine poly_eq_of_eval_eq_on_finset (S := S) (by omega) (by omega) (by omega) ?_
    intro s hs
    simp only [S, Finset.mem_image, Finset.mem_range] at hs
    rcases hs with ⟨n, _, rfl⟩
    set u : K := ((n + 1 : ℕ) : K)
    have hu : u ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hev_φ : ∀ p : MvPolynomial (Fin (m + 1)) ℤ,
        (φ p).eval u = MvPolynomial.eval₂ (Int.castRingHom K) (Fin.cons u yK) p := by
      intro p
      have h : (Polynomial.evalRingHom u).comp φ =
          MvPolynomial.eval₂Hom (Int.castRingHom K) (Fin.cons u yK) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro i; refine Fin.cases (by simp [φ]) (fun j => by simp [φ]) i
      exact RingHom.congr_fun h p
    rw [hev_φ, hev_φ]
    -- Compute LHS at `(u, yK)` = `u^(2m+2) * evalZAt (Fin.cons u⁻¹ (Fin.cons u yK)) P`
    have hL : MvPolynomial.eval₂ (Int.castRingHom K) (Fin.cons u yK) LHS_mv =
        u ^ (2 * m + 2) * evalZAt (Fin.cons u⁻¹ (Fin.cons u yK)) P := by
      unfold LHS_mv evalZAt
      change MvPolynomial.eval₂Hom (Int.castRingHom K) (Fin.cons u yK) _ =
        u ^ (2 * m + 2) * MvPolynomial.eval₂Hom (Int.castRingHom K) _ P
      rw [map_sum]
      conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : d 0 ≤ m + 1 := by
        calc d 0 ≤ P.degreeOf 0 := by rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun e => e 0) hd
          _ ≤ m + 1 := hdeg0
      conv_rhs =>
        rw [monomial_eq, map_mul, eval₂Hom_C, Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ (by simp),
          map_prod, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [map_mul, map_pow, map_sub, map_one, map_prod, eval₂Hom_C, eval₂Hom_X',
        Fin.cons_zero, Fin.cons_succ]
      have hzt : (u⁻¹ * (1 - u⁻¹)) ^ d 0 = (u - 1) ^ d 0 / u ^ (2 * d 0) := by
        rw [pow_mul, ← div_pow]
        congr 1
        have hmul : (u⁻¹ * (1 - u⁻¹)) * u ^ 2 = u - 1 := by
          have h1 : u⁻¹ * u = 1 := inv_mul_cancel₀ hu
          calc (u⁻¹ * (1 - u⁻¹)) * u ^ 2 = (u⁻¹ * u) * u - (u⁻¹ * u) * (u⁻¹ * u) := by ring
            _ = u - 1 := by rw [h1]; ring
        exact eq_div_of_mul_eq (pow_ne_zero 2 hu) hmul
      have hpow : u ^ (2 * m + 2) = u ^ (2 * m + 2 - 2 * d 0) * u ^ (2 * d 0) := by
        rw [← pow_add]; congr 1; omega
      rw [hzt, hpow, show (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) = 1 from rfl]
      have hcancel : u ^ (2 * d 0) * ((u - 1) ^ d 0 / u ^ (2 * d 0)) = (u - 1) ^ d 0 :=
        mul_div_cancel₀ _ (pow_ne_zero _ hu)
      calc ((Int.castRingHom K) (P.coeff d)) * u ^ (2 * m + 2 - 2 * d 0) * (u - 1) ^ d 0 *
            (u * (1 - u)) ^ d 1 * ∏ j : Fin m, (yK j * (1 - yK j)) ^ d j.succ.succ
          = ((Int.castRingHom K) (P.coeff d)) * u ^ (2 * m + 2 - 2 * d 0) *
            (u ^ (2 * d 0) * ((u - 1) ^ d 0 / u ^ (2 * d 0))) * (u * (1 - u)) ^ d 1 *
            ∏ j : Fin m, (yK j * (1 - yK j)) ^ d j.succ.succ := by rw [hcancel]
        _ = u ^ (2 * m + 2 - 2 * d 0) * u ^ (2 * d 0) *
            (((Int.castRingHom K) (P.coeff d)) * (((u - 1) ^ d 0 / u ^ (2 * d 0)) *
              ((u * (1 - u)) ^ d 1 * ∏ j : Fin m, (yK j * (1 - yK j)) ^ d j.succ.succ))) := by ring
    have hR : MvPolynomial.eval₂ (Int.castRingHom K) (Fin.cons u yK) RHS_mv =
        u ^ (m + 2) * Q.eval u := by
      rw [hQ_eq]
      unfold RHS_mv evalZAt
      have haev : MvPolynomial.eval₂ (Int.castRingHom K) (Fin.cons u yK)
          (MvPolynomial.aeval (fun j : Fin m => X j.succ * (1 - X j.succ)) (polyOmega m)) =
          MvPolynomial.eval₂ (Int.castRingHom K) (fun j : Fin m => yK j * (1 - yK j)) (polyOmega m) := by
        have h : (MvPolynomial.eval₂Hom (Int.castRingHom K) (Fin.cons u yK)).comp
            (MvPolynomial.aeval (fun j : Fin m => (X j.succ * (1 - X j.succ) : MvPolynomial (Fin (m + 1)) ℤ))).toRingHom =
            MvPolynomial.eval₂Hom (Int.castRingHom K) (fun j : Fin m => yK j * (1 - yK j)) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro j; simp
        exact RingHom.congr_fun h (polyOmega m)
      change MvPolynomial.eval₂Hom (Int.castRingHom K) (Fin.cons u yK) _ = _
      simp only [map_mul, map_pow, map_prod, map_sub, map_one, eval₂Hom_X', Fin.cons_zero, Fin.cons_succ,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]
      rw [show MvPolynomial.eval₂Hom (Int.castRingHom K) (Fin.cons u yK) _ =
          MvPolynomial.eval₂ (Int.castRingHom K) (fun j : Fin m => yK j * (1 - yK j)) (polyOmega m) from haev]
      change u ^ (m + 2) * _ * _ = u ^ (m + 2) * (_ * _)
      ring
    rw [hL, hR, hQ_eval u hu]
    have hpow : u ^ (2 * m + 2) = u ^ (m + 2) * u ^ m := by rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  have hmv_eq : LHS_mv = RHS_mv := hφ_inj hφ_eq
  -- Evaluate `LHS_mv = RHS_mv` at `Fin.cons t y` in `F` and cancel `t^(m+2) ≠ 0`!
  have hevF := congrArg (MvPolynomial.eval₂ (Int.castRingHom F) (Fin.cons t y)) hmv_eq
  have hLF : MvPolynomial.eval₂ (Int.castRingHom F) (Fin.cons t y) LHS_mv =
      t ^ (2 * m + 2) * evalZAt (Fin.cons t⁻¹ (Fin.cons t y)) P := by
    unfold LHS_mv evalZAt
    change MvPolynomial.eval₂Hom (Int.castRingHom F) (Fin.cons t y) _ =
      t ^ (2 * m + 2) * MvPolynomial.eval₂Hom (Int.castRingHom F) _ P
    rw [map_sum]
    conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d 0 ≤ m + 1 := by
      calc d 0 ≤ P.degreeOf 0 := by rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun e => e 0) hd
        _ ≤ m + 1 := hdeg0
    conv_rhs =>
      rw [monomial_eq, map_mul, eval₂Hom_C, Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ (by simp),
        map_prod, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [map_mul, map_pow, map_sub, map_one, map_prod, eval₂Hom_C, eval₂Hom_X',
      Fin.cons_zero, Fin.cons_succ]
    have hzt : (t⁻¹ * (1 - t⁻¹)) ^ d 0 = (t - 1) ^ d 0 / t ^ (2 * d 0) := by
      rw [pow_mul, ← div_pow]
      congr 1
      have hmul : (t⁻¹ * (1 - t⁻¹)) * t ^ 2 = t - 1 := by
        have h1 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
        calc (t⁻¹ * (1 - t⁻¹)) * t ^ 2 = (t⁻¹ * t) * t - (t⁻¹ * t) * (t⁻¹ * t) := by ring
          _ = t - 1 := by rw [h1]; ring
      exact eq_div_of_mul_eq (pow_ne_zero 2 ht) hmul
    have hpow : t ^ (2 * m + 2) = t ^ (2 * m + 2 - 2 * d 0) * t ^ (2 * d 0) := by
      rw [← pow_add]; congr 1; omega
    rw [hzt, hpow, show (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) = 1 from rfl]
    have hcancel : t ^ (2 * d 0) * ((t - 1) ^ d 0 / t ^ (2 * d 0)) = (t - 1) ^ d 0 :=
      mul_div_cancel₀ _ (pow_ne_zero _ ht)
    calc ((Int.castRingHom F) (P.coeff d)) * t ^ (2 * m + 2 - 2 * d 0) * (t - 1) ^ d 0 *
          (t * (1 - t)) ^ d 1 * ∏ j : Fin m, (y j * (1 - y j)) ^ d j.succ.succ
        = ((Int.castRingHom F) (P.coeff d)) * t ^ (2 * m + 2 - 2 * d 0) *
          (t ^ (2 * d 0) * ((t - 1) ^ d 0 / t ^ (2 * d 0))) * (t * (1 - t)) ^ d 1 *
          ∏ j : Fin m, (y j * (1 - y j)) ^ d j.succ.succ := by rw [hcancel]
      _ = t ^ (2 * m + 2 - 2 * d 0) * t ^ (2 * d 0) *
          (((Int.castRingHom F) (P.coeff d)) * (((t - 1) ^ d 0 / t ^ (2 * d 0)) *
            ((t * (1 - t)) ^ d 1 * ∏ j : Fin m, (y j * (1 - y j)) ^ d j.succ.succ))) := by ring
  have hRF : MvPolynomial.eval₂ (Int.castRingHom F) (Fin.cons t y) RHS_mv =
      t ^ (m + 2) * (evalZAt y (polyOmega m) *
        ∏ j : Fin m, (1 - (1 - t) * y j) * (1 - (1 - t) * (1 - y j))) := by
    unfold RHS_mv evalZAt
    have haev : MvPolynomial.eval₂ (Int.castRingHom F) (Fin.cons t y)
        (MvPolynomial.aeval (fun j : Fin m => X j.succ * (1 - X j.succ)) (polyOmega m)) =
        MvPolynomial.eval₂ (Int.castRingHom F) (fun j : Fin m => y j * (1 - y j)) (polyOmega m) := by
      have h : (MvPolynomial.eval₂Hom (Int.castRingHom F) (Fin.cons t y)).comp
          (MvPolynomial.aeval (fun j : Fin m => (X j.succ * (1 - X j.succ) : MvPolynomial (Fin (m + 1)) ℤ))).toRingHom =
          MvPolynomial.eval₂Hom (Int.castRingHom F) (fun j : Fin m => y j * (1 - y j)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro j; simp
      exact RingHom.congr_fun h (polyOmega m)
    change MvPolynomial.eval₂Hom (Int.castRingHom F) (Fin.cons t y) _ = _
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, eval₂Hom_X', Fin.cons_zero, Fin.cons_succ]
    rw [show MvPolynomial.eval₂Hom (Int.castRingHom F) (Fin.cons t y) _ =
        MvPolynomial.eval₂ (Int.castRingHom F) (fun j : Fin m => y j * (1 - y j)) (polyOmega m) from haev]
    ring
  rw [hLF, hRF] at hevF
  have hpow : t ^ (2 * m + 2) = t ^ (m + 2) * t ^ m := by rw [← pow_add]; congr 1; omega
  rw [hpow, mul_assoc] at hevF
  exact mul_left_cancel₀ (pow_ne_zero _ ht) hevF

/-- Convenient `x_j ↔ 1 - x_j` reflected version of Subsublemma 1.5.2. -/
theorem polyOmega_eval_bar_inv_pair_universal {F : Type*} [Field F] {m : ℕ}
    (y : Fin m → F) {t : F} (ht : 1 - t ≠ 0) :
    (1 - t) ^ m * evalZAt (Fin.cons (1 - t)⁻¹ (Fin.cons t y)) (polyOmega (m + 2)) =
      evalZAt y (polyOmega m) *
        ∏ j : Fin m, (1 - t * y j) * (1 - t * (1 - y j)) := by
  have h := polyOmega_eval_inv_pair_universal y (t := 1 - t) ht
  have heq : evalZAt (Fin.cons (1 - t)⁻¹ (Fin.cons (1 - t) y)) (polyOmega (m + 2)) =
      evalZAt (Fin.cons (1 - t)⁻¹ (Fin.cons t y)) (polyOmega (m + 2)) := by
    unfold evalZAt; congr 1; ext i
    refine Fin.cases rfl (Fin.cases (by simp; ring) (fun _ => rfl)) i
  rw [heq, sub_sub_cancel] at h
  exact h

/-! ## Subsublemma 1.5.1, Sublemma 1.5 (`Δ * 𝒜(V) = (-1)^k Φ_k^2`), and Lemma 4.1 -/

/-- Zeilberger's `2^k`-term sign sum formula `(1.5.1d)` for `polyL k` in any field `F` where
`2 * x_i - 1 ≠ 0` and `x_i + x_j - 1 ≠ 0`, `x_i - x_j ≠ 0`! -/
lemma evalZAt_polyL_sign_sum {F : Type*} [Field F] {k : ℕ} (x : Fin k → F)
    (h1 : ∀ i : Fin k, 1 - 2 * x i ≠ 0)
    (h2 : ∀ i j : Fin k, i < j → x i * (1 - x i) - x j * (1 - x j) ≠ 0) :
    evalZAt x (polyL k) =
      ∑ ε : Fin k → Bool,
        (∏ i : Fin k, (flipExpr (ε i) (x i)) ^ 2 / (2 * flipExpr (ε i) (x i) - 1)) *
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
          ((1 - (1 - flipExpr (ε i) (x i)) * flipExpr (ε j) (x j)) *
           (1 - flipExpr (ε i) (x i) * (1 - flipExpr (ε j) (x j))) *
           (1 - (1 - flipExpr (ε i) (x i)) * (1 - flipExpr (ε j) (x j)))) /
          (flipExpr (ε j) (x j) + flipExpr (ε i) (x i) - 1) := by
  have hdelta_eval : MvPolynomial.eval₂ (Int.castRingHom F) x (polyDelta k) =
      (∏ i : Fin k, (1 - 2 * x i)) *
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (x i * (1 - x i) - x j * (1 - x j)) := by
    unfold polyDelta
    change MvPolynomial.eval₂Hom (Int.castRingHom F) x _ = _
    simp only [map_mul, map_prod, map_sub, map_one, map_ofNat, eval₂Hom_X', zVar]
  have hdelta_nz : MvPolynomial.eval₂ (Int.castRingHom F) x (polyDelta k) ≠ 0 := by
    rw [hdelta_eval]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => h1 i)
      (Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
        h2 i j (Finset.mem_filter.mp hj).2)
  -- Start from `(-1)^k • 𝒜(V) = Δ * evalZ (polyL k)` evaluated at `x`
  have hmain := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom F) x) (antisym_polyV_eq_delta_mul_L k)
  rw [map_mul, show MvPolynomial.eval₂Hom (Int.castRingHom F) x (evalZ (polyL k)) = evalZAt x (polyL k) from
    eval₂_evalZ x _] at hmain
  -- Multiply desired equation by `Δ(x) ≠ 0`
  apply mul_left_cancel₀ hdelta_nz
  rw [show MvPolynomial.eval₂ (Int.castRingHom F) x (polyDelta k) =
    MvPolynomial.eval₂Hom (Int.castRingHom F) x (polyDelta k) from rfl, ← hmain]
  -- Expand LHS: `(-1)^k * ∑_{ε : Fin k → Bool} (-1)^{|ε|} * ∑_{π : Perm (Fin k)} sgn(π) * eval(x, (π, ε) V)`
  unfold antisym
  simp only [zsmul_eq_mul, Int.cast_id, map_mul, map_sum, map_pow, map_neg, map_one,
    map_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
  change ((-1 : F) ^ k) * ∑ g : WB k, (wbSign g : F) *
    MvPolynomial.eval₂ (Int.castRingHom F) x (wbAction g (polyV k)) =
    MvPolynomial.eval₂ (Int.castRingHom F) x (polyDelta k) * _
  -- Split `∑ g : WB k` as `∑ ε : Fin k → Bool, ∑ π : Equiv.Perm (Fin k)`
  -- Careful: in `g = (π, ε)`, `wbAction g (X i) = flipExpr (ε i) (X (π i))`!
  -- Reindex `(π, ε) ↦ (π, ε ∘ π⁻¹)` so the sign flip is indexed by the variable `j = π i` (i.e. `y_j = flipExpr (δ j) (x j)`)!
  let reidx : (Equiv.Perm (Fin k) × (Fin k → Bool)) ≃ (Equiv.Perm (Fin k) × (Fin k → Bool)) :=
    { toFun := fun ⟨π, δ⟩ => (π, fun i => δ (π i))
      invFun := fun ⟨π, ε⟩ => (π, fun j => ε (π.symm j))
      left_inv := fun ⟨π, δ⟩ => Prod.ext rfl (funext fun j => by simp)
      right_inv := fun ⟨π, ε⟩ => Prod.ext rfl (funext fun i => by simp) }
  have hsum_reidx :
      (∑ g : WB k, (wbSign g : F) * MvPolynomial.eval₂ (Int.castRingHom F) x (wbAction g (polyV k))) =
      ∑ δ : Fin k → Bool, (-1 : F) ^ flipCount δ *
        ∑ π : Equiv.Perm (Fin k), (Equiv.Perm.sign π : F) *
          MvPolynomial.eval₂ (Int.castRingHom F) (fun i => flipExpr (δ (π i)) (x (π i))) (polyV k) := by
    rw [← Fintype.sum_equiv reidx
        (fun p => (wbSign (reidx p) : F) *
          MvPolynomial.eval₂ (Int.castRingHom F) x (wbAction (reidx p) (polyV k)))
        (fun g => (wbSign g : F) *
          MvPolynomial.eval₂ (Int.castRingHom F) x (wbAction g (polyV k)))
        (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hsign : (wbSign (reidx (π, δ)) : F) = (-1 : F) ^ flipCount δ * (Equiv.Perm.sign π : F) := by
      simp only [reidx, Equiv.coe_fn_mk, wbSign, flipCount_comp_perm, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one]
      ring
    have heval : MvPolynomial.eval₂ (Int.castRingHom F) x (wbAction (reidx (π, δ)) (polyV k)) =
        MvPolynomial.eval₂ (Int.castRingHom F) (fun i => flipExpr (δ (π i)) (x (π i))) (polyV k) := by
      have h : (MvPolynomial.eval₂Hom (Int.castRingHom F) x).comp (wbAction (reidx (π, δ))).toRingHom =
          MvPolynomial.eval₂Hom (Int.castRingHom F) (fun i => flipExpr (δ (π i)) (x (π i))) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            wbAction_X, reidx, Equiv.coe_fn_mk, eval₂Hom_X']
          cases δ (π i) <;> simp [flipExpr]
      exact RingHom.congr_fun h (polyV k)
    rw [hsign, heval]; ring
  rw [hsum_reidx, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  -- Fix `δ : Fin k → Bool` and set `y i := flipExpr (δ i) (x i)`.
  let y : Fin k → F := fun i => flipExpr (δ i) (x i)
  -- For EVERY `π`, the symmetric factors of `polyV k` at `y ∘ π` are IDENTICAL!
  have hy_lin_nz : ∀ i : Fin k, 2 * y i - 1 ≠ 0 := by
    intro i; have hi := h1 i
    cases hδ : δ i
    · simp only [y, hδ, flipExpr, Bool.false_eq_true, ↓reduceIte]; intro h; apply hi; linear_combination -h
    · simp only [y, hδ, flipExpr, ↓reduceIte]; intro h; apply hi; linear_combination h
  have hy_pair_nz : ∀ i j : Fin k, i < j → y j + y i - 1 ≠ 0 := by
    intro i j hij h0
    have h2ij := h2 i j hij
    have hzi : y i * (1 - y i) = x i * (1 - x i) := by
      cases h : δ i
      · simp [y, h, flipExpr]
      · simp [y, h, flipExpr]; ring
    have hzj : y j * (1 - y j) = x j * (1 - x j) := by
      cases h : δ j
      · simp [y, h, flipExpr]
      · simp [y, h, flipExpr]; ring
    apply h2ij
    rw [← hzi, ← hzj]
    have : y i * (1 - y i) - y j * (1 - y j) = (y j - y i) * (y j + y i - 1) := by ring
    rw [this, h0, mul_zero]
  -- Evaluate `polyV k` at `y ∘ π`:
  -- `∏ i, (y (π i))^(i + 2) * ∏_{i < j} sym_pair(y (π i), y (π j))`
  -- Note `sym_pair(a, b) = (1 - (1-a)b)(1 - a(1-b))(1 - (1-a)(1-b))` IS SYMMETRIC in `(a, b)`!
  let spair (a b : F) : F := (1 - (1 - a) * b) * (1 - a * (1 - b)) * (1 - (1 - a) * (1 - b))
  have hspair_symm : ∀ a b : F, spair a b = spair b a := fun a b => by unfold spair; ring
  have hV_perm : ∀ π : Equiv.Perm (Fin k),
      MvPolynomial.eval₂ (Int.castRingHom F) (y ∘ π) (polyV k) =
      (∏ i : Fin k, y i ^ 2) *
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), spair (y i) (y j)) *
      (∏ i : Fin k, y (π i) ^ i.val) := by
    intro π
    unfold polyV
    rw [eval₂_mul, eval₂_prod, eval₂_prod]
    have h1_prod : (∏ i : Fin k, MvPolynomial.eval₂ (Int.castRingHom F) (y ∘ π) (X i ^ (i.val + 2))) =
        (∏ i : Fin k, y i ^ 2) * (∏ i : Fin k, y (π i) ^ i.val) := by
      have hsq : (∏ i : Fin k, y i ^ 2) = ∏ i : Fin k, y (π i) ^ 2 :=
        (Fintype.prod_equiv π _ _ fun _ => rfl).symm
      rw [hsq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by simp [pow_add, mul_comm]
    -- Reindex the symmetric unordered pair product `∏_{i < j} spair (y (π i)) (y (π j))`
    have h2_prod : (∏ i : Fin k, MvPolynomial.eval₂ (Int.castRingHom F) (y ∘ π)
          (∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
            (1 - (1 - X i) * X j) * (1 - X i * (1 - X j)) * (1 - (1 - X i) * (1 - X j)))) =
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), spair (y i) (y j) := by
      let P2 := Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)
      have htoP : ∀ f : Fin k → Fin k → F,
          (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), f i j) =
          ∏ p ∈ P2, f p.1 p.2 := by
        intro f
        have hfilt : ((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ).filter
            (fun p : Fin k × Fin k => p.1 < p.2) = P2 := by ext p; simp [P2]
        rw [← hfilt, Finset.prod_filter, Finset.prod_product]
        refine Finset.prod_congr rfl fun i _ => by rw [← Finset.prod_filter]
      have hL : (∏ i : Fin k, MvPolynomial.eval₂ (Int.castRingHom F) (y ∘ π)
            (∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
              (1 - (1 - X i) * X j) * (1 - X i * (1 - X j)) * (1 - (1 - X i) * (1 - X j)))) =
          ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), spair (y (π i)) (y (π j)) := by
        refine Finset.prod_congr rfl fun i _ => by
          rw [eval₂_prod]; refine Finset.prod_congr rfl fun j _ => by simp [spair]
      rw [hL, htoP, htoP]
      refine Finset.prod_bij (fun p _ => if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1))
        ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hne : π p.1 ≠ π p.2 := fun h => ne_of_lt hp (π.injective h)
        split_ifs with hlt
        · exact hlt
        · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      · intro a ha b hb h
        simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h
        · exact Prod.ext (π.injective h.1) (π.injective h.2)
        · exfalso; have h1' := π.injective h.1; have h2' := π.injective h.2
          rw [h1', h2'] at ha; exact lt_asymm ha hb
        · exfalso; have h1' := π.injective h.1; have h2' := π.injective h.2
          rw [← h1', ← h2'] at hb; exact lt_asymm ha hb
        · exact Prod.ext (π.injective h.2) (π.injective h.1)
      · intro q hq
        simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hne : π.symm q.1 ≠ π.symm q.2 := fun h => ne_of_lt hq (π.symm.injective h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨(π.symm q.1, π.symm q.2), by simp [P2, hlt], ?_⟩
          simp [hq]
        · refine ⟨(π.symm q.2, π.symm q.1), by simp [P2, hgt], ?_⟩
          have hnot : ¬ q.2 < q.1 := not_lt.mpr (le_of_lt hq)
          simp [hnot]
      · intro p _
        split_ifs
        · rfl
        · exact hspair_symm _ _
    rw [h1_prod, h2_prod]; ring
  simp_rw [show ∀ π : Equiv.Perm (Fin k),
      (fun i => flipExpr (δ (π i)) (x (π i))) = y ∘ π from fun _ => rfl, hV_perm]
  -- Factor symmetric part out of `∑ π`, leaving the Vandermonde determinant `∏_{i < j} (y j - y i)`!
  have hvand : (∑ π : Equiv.Perm (Fin k), (Equiv.Perm.sign π : F) * ∏ i : Fin k, y (π i) ^ i.val) =
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (y j - y i) := by
    have hdet := Matrix.det_vandermonde y
    have hfilt : ∀ i : Fin k, Finset.Ioi i = Finset.univ.filter (fun j : Fin k => i < j) := by
      intro i; ext j; simp
    simp_rw [hfilt] at hdet
    rw [← hdet, Matrix.det_apply]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, Matrix.vandermonde_apply]
  have hsum_fact :
      (∑ π : Equiv.Perm (Fin k), (Equiv.Perm.sign π : F) *
        ((∏ i : Fin k, y i ^ 2) *
          (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), spair (y i) (y j)) *
          (∏ i : Fin k, y (π i) ^ i.val))) =
      (∏ i : Fin k, y i ^ 2) *
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), spair (y i) (y j)) *
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (y j - y i)) := by
    rw [← hvand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => by ring
  rw [hsum_fact, hdelta_eval]
  -- Now compare `(-1)^k * (-1)^{|δ|} * (∏ y_i^2) * (∏_{i<j} spair(y_i, y_j)) * (∏_{i<j} (y_j - y_i))`
  -- with `Δ(x) * (∏ y_i^2 / (2 y_i - 1)) * (∏_{i<j} spair(y_i, y_j) / (y_j + y_i - 1))`!
  -- Notice:
  -- 1. `∏_i (1 - 2 x_i) = (-1)^k * (-1)^{|δ|} * ∏_i (2 y_i - 1)`!
  -- 2. `∏_{i<j} (x_i(1-x_i) - x_j(1-x_j)) = ∏_{i<j} (y_j - y_i) * (y_j + y_i - 1)`!
  have hlin_rel : (∏ i : Fin k, (1 - 2 * x i)) =
      (-1 : F) ^ k * (-1 : F) ^ flipCount δ * ∏ i : Fin k, (2 * y i - 1) := by
    have hflip : (-1 : F) ^ flipCount δ = ∏ i : Fin k, if δ i then (-1 : F) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; rfl
    have hk_pow : (-1 : F) ^ k = ∏ _i : Fin k, (-1 : F) := by simp
    rw [hflip, hk_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hδ : δ i
    · simp [y, hδ, flipExpr]
    · simp [y, hδ, flipExpr]; ring
  have hpair_rel : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (x i * (1 - x i) - x j * (1 - x j))) =
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (y j - y i)) *
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (y j + y i - 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hzi : x i * (1 - x i) = y i * (1 - y i) := by
      cases h : δ i
      · simp [y, h, flipExpr]
      · simp [y, h, flipExpr]; ring
    have hzj : x j * (1 - x j) = y j * (1 - y j) := by
      cases h : δ j
      · simp [y, h, flipExpr]
      · simp [y, h, flipExpr]; ring
    rw [hzi, hzj]; ring
  have hprod_div1 : (∏ i : Fin k, (2 * y i - 1)) * (∏ i : Fin k, y i ^ 2 / (2 * y i - 1)) =
      ∏ i : Fin k, y i ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => mul_div_cancel₀ _ (hy_lin_nz i)
  have hprod_div2 :
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (y j + y i - 1)) *
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), spair (y i) (y j) / (y j + y i - 1)) =
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), spair (y i) (y j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj =>
      mul_div_cancel₀ _ (hy_pair_nz i j (Finset.mem_filter.mp hj).2)
  rw [hlin_rel, hpair_rel]
  -- Cancel `(-1)^k * (-1)^{|δ|}` and substitute `hprod_div1`, `hprod_div2`!
  calc (-1 : F) ^ k * ((-1 : F) ^ flipCount δ * ((∏ i, y i ^ 2) *
        (∏ i, ∏ j with i < j, spair (y i) (y j)) *
        (∏ i, ∏ j with i < j, (y j - y i))))
      = (-1 : F) ^ k * (-1 : F) ^ flipCount δ *
        ((∏ i, (2 * y i - 1)) * (∏ i, y i ^ 2 / (2 * y i - 1))) *
        ((∏ i, ∏ j with i < j, (y j + y i - 1)) *
          (∏ i, ∏ j with i < j, spair (y i) (y j) / (y j + y i - 1))) *
        (∏ i, ∏ j with i < j, (y j - y i)) := by rw [hprod_div1, hprod_div2]; ring
    _ = (-1 : F) ^ k * (-1 : F) ^ flipCount δ * (∏ i, (2 * y i - 1)) *
        ((∏ i, ∏ j with i < j, (y j - y i)) * (∏ i, ∏ j with i < j, (y j + y i - 1))) *
        ((∏ i, y i ^ 2 / (2 * y i - 1)) *
          (∏ i, ∏ j with i < j, spair (y i) (y j) / (y j + y i - 1))) := by ring

set_option maxHeartbeats 800000 in
/-- **Subsublemma 1.5.1 (Parts (a), (b), (c)) & Sublemma 1.5 (`zeilberger_asm.tex`):**
`polyL k = (polyOmega k) ^ 2` for every `k : ℕ`! -/
theorem polyL_eq_polyOmega_sq (k : ℕ) : polyL k = (polyOmega k) ^ 2 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rw [polyL_zero, polyOmega_zero]; ring
    | 1 => rw [polyL_one, polyOmega_one]; ring
    | m + 2 =>
      -- Work in `K = FractionRing (MvPolynomial (Fin (m + 1)) ℤ)` with `x_1, ..., x_{m+1}` = `y_0, ..., y_m`,
      -- and view `polyL (m + 2) - (polyOmega (m + 2))^2` as a univariate polynomial in `z_0` over `K`!
      let K := FractionRing (MvPolynomial (Fin (m + 1)) ℤ)
      let y : Fin (m + 1) → K := fun i => algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K (X i)
      have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K) :=
        IsFractionRing.injective _ _
      have hmv_nz : ∀ p : MvPolynomial (Fin (m + 1)) ℤ, p ≠ 0 →
          algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K p ≠ 0 :=
        fun p hp h0 => hp (hinj (by rw [h0, map_zero]))
      have hy_nz : ∀ i : Fin (m + 1), y i ≠ 0 := fun i =>
        hmv_nz (X i) (fun h => by have := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) h; simp at this)
      have hy_bar_nz : ∀ i : Fin (m + 1), 1 - y i ≠ 0 := fun i => by
        have halg : algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K (1 - X i) = 1 - y i := by simp [y]
        rw [← halg]
        exact hmv_nz (1 - X i) (fun h => by have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h; simp at this)
      have hy_lin_nz : ∀ i : Fin (m + 1), 1 - 2 * y i ≠ 0 := fun i => by
        have halg : algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K (1 - 2 * X i) = 1 - 2 * y i := by
          simp [y, map_ofNat]
        rw [← halg]
        exact hmv_nz (1 - 2 * X i) (fun h => by have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h; simp at this)
      have hy_z_diff_nz : ∀ i j : Fin (m + 1), i < j → y i * (1 - y i) - y j * (1 - y j) ≠ 0 := by
        intro i j hij
        have hnz : (zVar i - zVar j : MvPolynomial (Fin (m + 1)) ℤ) ≠ 0 := by
          intro h0
          have := congrArg (MvPolynomial.eval (fun t : Fin (m + 1) => (t.val + 1 : ℤ))) h0
          simp only [zVar, map_sub, map_mul, map_one, eval_X, map_zero] at this
          have hlt : i.val < j.val := hij
          nlinarith
        have halg : algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K (zVar i - zVar j) =
            y i * (1 - y i) - y j * (1 - y j) := by simp [zVar, y]
        rw [← halg]; exact hmv_nz _ hnz
      -- Map `MvPolynomial (Fin (m + 2)) ℤ →+* Polynomial K` sending `X 0 ↦ Polynomial.X`, `X i.succ ↦ Polynomial.C (y i * (1 - y i))`!
      let ψ : MvPolynomial (Fin (m + 2)) ℤ →+* Polynomial K :=
        MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial K))
          (Fin.cons Polynomial.X (fun i : Fin (m + 1) => Polynomial.C (y i * (1 - y i))))
      have hψ_inj : Function.Injective ψ := by
        let e := MvPolynomial.finSuccEquiv ℤ (m + 1)
        let evalZ_K : MvPolynomial (Fin (m + 1)) ℤ →+* K :=
          (algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K).comp (evalZ (R := ℤ) (k := m + 1)).toRingHom
        have hevalZ_K_inj : Function.Injective evalZ_K := hinj.comp evalZ_injective
        have hcomp : ψ = (Polynomial.mapRingHom evalZ_K).comp e.toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [ψ, e, evalZ_K]
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [ψ, e, MvPolynomial.finSuccEquiv_X_zero]
            · simp [ψ, e, evalZ_K, evalZ, zVar, y, MvPolynomial.finSuccEquiv_X_succ]
        rw [hcomp]
        exact (Polynomial.map_injective _ hevalZ_K_inj).comp e.injective
      have hψ_eval : ∀ (p : MvPolynomial (Fin (m + 2)) ℤ) (t : K),
          (ψ p).eval (t * (1 - t)) = evalZAt (Fin.cons t y) p := by
        intro p t
        have h : (Polynomial.evalRingHom (t * (1 - t))).comp ψ =
            MvPolynomial.eval₂Hom (Int.castRingHom K)
              (fun i : Fin (m + 2) => Fin.cons (α := fun _ => K) t y i * (1 - Fin.cons (α := fun _ => K) t y i)) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [ψ]
          · intro i; refine Fin.cases (by simp [ψ]) (fun j => by simp [ψ]) i
        exact RingHom.congr_fun h p
      have hψ_deg : ∀ p : MvPolynomial (Fin (m + 2)) ℤ, (ψ p).natDegree ≤ p.degreeOf 0 := by
        intro p
        let e := MvPolynomial.finSuccEquiv ℤ (m + 1)
        let evalZ_K : MvPolynomial (Fin (m + 1)) ℤ →+* K :=
          (algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K).comp (evalZ (R := ℤ) (k := m + 1)).toRingHom
        have hcomp : ψ = (Polynomial.mapRingHom evalZ_K).comp e.toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [ψ, e, evalZ_K]
          · intro i
            refine Fin.cases (by simp [ψ, e, MvPolynomial.finSuccEquiv_X_zero])
              (fun j => by simp [ψ, e, evalZ_K, evalZ, zVar, y, MvPolynomial.finSuccEquiv_X_succ]) i
        rw [hcomp, RingHom.comp_apply, Polynomial.coe_mapRingHom]
        calc ((e p).map evalZ_K).natDegree ≤ (e p).natDegree := Polynomial.natDegree_map_le
          _ = p.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv p
      -- Degree of `ψ (polyL (m + 2))` is `≤ m + 1 ≤ 2m + 2`, degree of `ψ ((polyOmega (m + 2))^2)` is `≤ 2m + 2`!
      have hdegL : (ψ (polyL (m + 2))).natDegree ≤ 2 * m + 2 := by
        have := degreeOf_polyL_le_k_sub_one (k := m + 2) (0 : Fin (m + 2))
        have := hψ_deg (polyL (m + 2)); omega
      have hdegO : (ψ ((polyOmega (m + 2)) ^ 2)).natDegree ≤ 2 * m + 2 := by
        rw [map_pow]
        have := degreeOf_polyOmega_le_k_sub_one (k := m + 2) (0 : Fin (m + 2))
        have := hψ_deg (polyOmega (m + 2))
        calc ((ψ (polyOmega (m + 2))) ^ 2).natDegree ≤ 2 * (ψ (polyOmega (m + 2))).natDegree :=
              Polynomial.natDegree_pow_le
          _ ≤ 2 * m + 2 := by omega
      -- Now verify `evalZAt (Fin.cons t y) (polyL (m + 2)) = (evalZAt (Fin.cons t y) (polyOmega (m + 2)))^2`
      -- at the `2 * m + 3` distinct values of `t * (1 - t)`:
      -- (1) `t = 0` (`z = 0`),
      -- (2) `t = (y r)⁻¹` for `r : Fin (m + 1)`,
      -- (3) `t = (1 - y r)⁻¹` for `r : Fin (m + 1)`!
      -- Step (1): At `t = 0` (`Subsublemma 1.5.1(c)`):
      have h_at_zero : evalZAt (Fin.cons (0 : K) y) (polyL (m + 2)) =
          (evalZAt (Fin.cons (0 : K) y) (polyOmega (m + 2))) ^ 2 := by
        -- Compute LHS via `evalZAt_polyL_sign_sum` at `x = Fin.cons 0 y`!
        have hx1 : ∀ i : Fin (m + 2), 1 - 2 * Fin.cons (α := fun _ => K) (0 : K) y i ≠ 0 := fun i =>
          Fin.cases (by norm_num) (fun j => hy_lin_nz j) i
        have hx2 : ∀ i j : Fin (m + 2), i < j →
            Fin.cons (α := fun _ => K) (0 : K) y i * (1 - Fin.cons (α := fun _ => K) (0 : K) y i) -
            Fin.cons (α := fun _ => K) (0 : K) y j * (1 - Fin.cons (α := fun _ => K) (0 : K) y j) ≠ 0 := by
          intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j
            simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_sub, neg_ne_zero]
            exact mul_ne_zero (hy_nz j') (hy_bar_nz j')
          · refine Fin.cases (fun h => by simp at h) (fun j' hij' => ?_) j
            exact hy_z_diff_nz i' j' (Fin.succ_lt_succ_iff.mp hij')
        rw [evalZAt_polyL_sign_sum (Fin.cons (0 : K) y) hx1 hx2]
        -- Only `ε 0 = true` survives (when `ε 0 = false`, `flipExpr false 0 = 0`, so `0^2 / (-1) = 0`)!
        let x0 : Fin (m + 2) → K := Fin.cons (0 : K) y
        have hLHS_eq : evalZAt y (polyL (m + 1)) =
            ∑ ε : Fin (m + 2) → Bool,
              (∏ i : Fin (m + 2), (flipExpr (ε i) (x0 i)) ^ 2 /
                (2 * flipExpr (ε i) (x0 i) - 1)) *
              ∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
                ((1 - (1 - flipExpr (ε i) (x0 i)) * flipExpr (ε j) (x0 j)) *
                 (1 - flipExpr (ε i) (x0 i) * (1 - flipExpr (ε j) (x0 j))) *
                 (1 - (1 - flipExpr (ε i) (x0 i)) * (1 - flipExpr (ε j) (x0 j)))) /
                (flipExpr (ε j) (x0 j) + flipExpr (ε i) (x0 i) - 1) := by
          rw [evalZAt_polyL_sign_sum y hy_lin_nz hy_z_diff_nz]
          let GoodE := Finset.univ.filter (fun ε : Fin (m + 2) → Bool => ε 0 = true)
          have hvan : ∀ ε : Fin (m + 2) → Bool, ε ∉ GoodE →
              (∏ i : Fin (m + 2), (flipExpr (ε i) (x0 i)) ^ 2 /
                (2 * flipExpr (ε i) (x0 i) - 1)) *
              (∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
                ((1 - (1 - flipExpr (ε i) (x0 i)) * flipExpr (ε j) (x0 j)) *
                 (1 - flipExpr (ε i) (x0 i) * (1 - flipExpr (ε j) (x0 j))) *
                 (1 - (1 - flipExpr (ε i) (x0 i)) * (1 - flipExpr (ε j) (x0 j)))) /
                (flipExpr (ε j) (x0 j) + flipExpr (ε i) (x0 i) - 1)) = 0 := by
            intro ε hε
            simp only [GoodE, Finset.mem_filter, Finset.mem_univ, true_and] at hε
            have h0 : ε 0 = false := Bool.eq_false_iff.mpr hε
            have hp0 : (∏ i : Fin (m + 2), (flipExpr (ε i) (x0 i)) ^ 2 /
                (2 * flipExpr (ε i) (x0 i) - 1)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [x0, h0, flipExpr])
            rw [hp0, zero_mul]
          rw [← Finset.sum_subset (Finset.subset_univ GoodE) (fun ε _ hne => hvan ε hne)]
          refine Finset.sum_bij (fun δ _ => Fin.cons true δ) ?_ ?_ ?_ ?_
          · intro δ _; simp [GoodE]
          · intro a _ b _ h; ext i; have := congrFun h i.succ; simpa using this
          · intro ε hε
            simp only [GoodE, Finset.mem_filter, Finset.mem_univ, true_and] at hε
            refine ⟨fun i => ε i.succ, Finset.mem_univ _, ?_⟩
            ext i; refine Fin.cases (by simp [hε]) (fun j => by simp) i
          · intro δ _
            let ε : Fin (m + 2) → Bool := Fin.cons true δ
            have h0_1 : (flipExpr (ε 0) (x0 0)) ^ 2 /
                (2 * flipExpr (ε 0) (x0 0) - 1) = 1 := by
              simp [ε, x0, flipExpr]; norm_num
            have h0_2 : (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (0 : Fin (m + 2)) < j),
                ((1 - (1 - flipExpr (ε 0) (x0 0)) *
                    flipExpr (ε j) (x0 j)) *
                 (1 - flipExpr (ε 0) (x0 0) *
                    (1 - flipExpr (ε j) (x0 j))) *
                 (1 - (1 - flipExpr (ε 0) (x0 0)) *
                    (1 - flipExpr (ε j) (x0 j)))) /
                (flipExpr (ε j) (x0 j) +
                  flipExpr (ε 0) (x0 0) - 1)) = 1 := by
              refine Finset.prod_eq_one fun j hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hj0 : j ≠ 0 := ne_of_gt hj
              have hjeq : j = (j.pred hj0).succ := (Fin.succ_pred j hj0).symm
              rw [hjeq]
              have hε0 : ε 0 = true := rfl
              have hx00 : x0 0 = 0 := rfl
              have hεj : ε (j.pred hj0).succ = δ (j.pred hj0) := rfl
              have hx0j : x0 (j.pred hj0).succ = y (j.pred hj0) := rfl
              rw [hε0, hx00, hεj, hx0j]
              have hf0 : flipExpr true (0 : K) = 1 := by simp [flipExpr]
              rw [hf0]
              have hnz : flipExpr (δ (j.pred hj0)) (y (j.pred hj0)) ≠ 0 := by
                cases δ (j.pred hj0) <;> simp [flipExpr, hy_nz, hy_bar_nz]
              simp only [sub_self, zero_mul, sub_zero, one_mul, mul_one, sub_sub_cancel,
                add_sub_cancel_right]
              exact div_self hnz
            conv_rhs =>
              arg 1
              rw [Fin.prod_univ_succ]
            conv_rhs =>
              arg 2
              rw [Fin.prod_univ_succ]
            change _ = (flipExpr (ε 0) (x0 0) ^ 2 / (2 * flipExpr (ε 0) (x0 0) - 1) * _) *
                ((∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (0 : Fin (m + 2)) < j), _) * _)
            rw [h0_1, one_mul, h0_2, one_mul]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            refine Finset.prod_bij (fun j hj => j.succ) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact Fin.succ_lt_succ_iff.mpr hj
            · intro a _ b _ h; exact Fin.succ_inj.mp h
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hj0 : j ≠ 0 := fun h => by subst h; simp at hj
              refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact Fin.succ_lt_succ_iff.mp (by simpa using hj)
            · intro j _; simp [x0]
        rw [← hLHS_eq, ih (m + 1) (by omega)]
        -- Compare `(evalZAt y (polyOmega (m + 1)))^2` with `(evalZAt (Fin.cons 0 y) (polyOmega (m + 2)))^2`!
        have hO_zero : evalZAt (Fin.cons (0 : K) y) (polyOmega (m + 2)) = evalZAt y (polyOmega (m + 1)) := by
          let σ : Equiv.Perm (Fin (m + 2)) :=
            { toFun := Fin.cases (Fin.last (m + 1)) (fun j => j.castSucc)
              invFun := Fin.lastCases 0 (fun j => j.succ)
              left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
              right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i }
          have hvec : Fin.cons (0 : K) y = (Fin.snoc y 0) ∘ σ := by
            ext i; refine Fin.cases (by simp [σ]) (fun j => by simp [σ]) i
          rw [hvec, evalZAt_perm _ σ (polyOmega_isSymmetric (m + 2)), evalZAt_polyOmega_snoc_zero]
        rw [hO_zero]; unfold evalZAt; rw [eval₂_pow]
      -- Step (2) & (3): At `t = (flipExpr b (y r))⁻¹` for `r : Fin (m + 1)` and `b : Bool`!
      -- Use symmetry in `y` + `evalZAt_polyL_sign_sum` + Zeilberger's 2 trivial identities `(1.5.1.1)` and `(1.5.1.2)`!
      have h_at_inv : ∀ (r : Fin (m + 1)) (b : Bool),
          evalZAt (Fin.cons (flipExpr b (y r))⁻¹ y) (polyL (m + 2)) =
            (evalZAt (Fin.cons (flipExpr b (y r))⁻¹ y) (polyOmega (m + 2))) ^ 2 := by
        intro r b
        -- First permute `y r` to position `0` (index `1` in `Fin (m + 2)`) and flip `y r` by `b`!
        let eRest : Fin m ≃ {i : Fin (m + 1) // i ≠ r} :=
          Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl])
        let y' : Fin m → K := fun j => y (eRest j).1
        let yr : K := flipExpr b (y r)
        have hyr_nz : yr ≠ 0 := by cases b <;> simp [yr, flipExpr, hy_nz, hy_bar_nz]
        -- Construct permutation `σ : Equiv.Perm (Fin (m + 2))` sending `0 ↦ 0`, `1 ↦ r.succ`, `j.succ.succ ↦ (eRest j).1.succ`
        let σ0 : Equiv.Perm (Fin (m + 1)) :=
          { toFun := Fin.cases r (fun j => (eRest j).1)
            invFun := fun i => if h : i = r then 0 else (eRest.symm ⟨i, h⟩).succ
            left_inv := fun i => by
              refine Fin.cases ?_ (fun j => ?_) i
              · simp
              · have hne : (eRest j).1 ≠ r := (eRest j).2
                simp [hne]
            right_inv := fun i => by
              by_cases h : i = r
              · subst h; simp
              · simp [h] }
        let σ : Equiv.Perm (Fin (m + 2)) :=
          { toFun := Fin.cases 0 (fun i => (σ0 i).succ)
            invFun := Fin.cases 0 (fun i => (σ0.symm i).succ)
            left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
            right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
        have hperm_vec : ∀ Q : MvPolynomial (Fin (m + 2)) ℤ, Q.IsSymmetric →
            evalZAt (Fin.cons yr⁻¹ y) Q = evalZAt (Fin.cons yr⁻¹ (Fin.cons yr y')) Q := by
          intro Q hQ
          rw [← evalZAt_perm _ σ hQ]
          have hvec : (Fin.cons yr⁻¹ y) ∘ σ =
              fun i => flipExpr (if i = 1 then b else false)
                (Fin.cons (α := fun _ => K) yr⁻¹ (Fin.cons (α := fun _ => K) yr y') i) := by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [σ, flipExpr]
            · refine Fin.cases ?_ (fun t => ?_) j
              · simp only [Function.comp_apply, σ, σ0, Equiv.coe_fn_mk, Fin.cases_succ,
                  Fin.cases_zero, Fin.cons_succ, Fin.cons_zero, yr]
                cases b <;> simp [flipExpr]
              · have hne : t.succ.succ ≠ (1 : Fin (m + 2)) := by
                  intro h; have := congrArg Fin.val h; simp at this
                simp [σ, σ0, y', hne, flipExpr]
          rw [hvec, evalZAt_wbFlip]
        rw [hperm_vec _ (polyL_isSymmetric (m + 2)), hperm_vec _ (polyOmega_isSymmetric (m + 2))]
        -- Now prove `evalZAt (Fin.cons yr⁻¹ (Fin.cons yr y')) (polyL (m + 2)) = (evalZAt (Fin.cons yr⁻¹ (Fin.cons yr y')) (polyOmega (m + 2)))^2`!
        -- RHS by Subsublemma 1.5.2 (`polyOmega_eval_inv_pair_universal`) + IH on `m`!
        have hRHS_O := polyOmega_eval_inv_pair_universal y' hyr_nz
        -- Check nonvanishing hypotheses for `evalZAt_polyL_sign_sum` at `v := Fin.cons yr⁻¹ (Fin.cons yr y')`!
        let v : Fin (m + 2) → K := Fin.cons yr⁻¹ (Fin.cons yr y')
        have hyr_trans : ∀ (p : Polynomial ℤ), p ≠ 0 → Polynomial.aeval yr p ≠ 0 := by
          intro p hp h0
          let img : MvPolynomial (Fin (m + 1)) ℤ := Polynomial.aeval (flipExpr b (X r : MvPolynomial (Fin (m + 1)) ℤ)) p
          have himg : algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K img = Polynomial.aeval yr p := by
            have h : (algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K).comp
                (Polynomial.aeval (R := ℤ) (flipExpr b (X r : MvPolynomial (Fin (m + 1)) ℤ))).toRingHom =
                (Polynomial.aeval (R := ℤ) yr).toRingHom := by
              apply Polynomial.ringHom_ext
              · intro c; simp
              · cases b <;> simp [yr, flipExpr, y]
            exact RingHom.congr_fun h p
          have himg0 : img = 0 := hinj (by rw [himg, h0, map_zero])
          have hall : ∀ c : ℤ, p.eval c = 0 := by
            intro c
            have hev := congrArg (MvPolynomial.eval (fun _ : Fin (m + 1) => flipExpr b c)) himg0
            simp only [img, map_zero] at hev
            have hcomp : (MvPolynomial.eval (fun _ : Fin (m + 1) => flipExpr b c)).comp
                (Polynomial.aeval (flipExpr b (X r : MvPolynomial (Fin (m + 1)) ℤ))).toRingHom =
                Polynomial.evalRingHom c := by
              apply Polynomial.ringHom_ext
              · intro a; simp
              · cases b <;> simp [flipExpr]
            have hv := RingHom.congr_fun hcomp p
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Polynomial.coe_evalRingHom] at hv
            rw [← hv]; exact hev
          let pQ : Polynomial ℚ := p.map (Int.castRingHom ℚ)
          have hpQ : pQ ≠ 0 := by
            intro h; apply hp; ext n
            have := congrArg (fun q : Polynomial ℚ => q.coeff n) h
            simpa [pQ] using this
          let T : Finset ℚ := (Finset.range (pQ.natDegree + 1)).image (fun n : ℕ => (n : ℚ))
          have hT : T.card = pQ.natDegree + 1 := by
            rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
          exact hpQ (poly_eq_of_eval_eq_on_finset (S := T) (by omega) (by simp) (by omega)
            (fun a ha => by
              simp only [T, Finset.mem_image, Finset.mem_range] at ha
              rcases ha with ⟨n, _, rfl⟩
              simp only [pQ, Polynomial.eval_zero, Polynomial.eval_map]
              have := congrArg (Int.castRingHom ℚ) (hall (n : ℤ))
              simpa [Polynomial.eval₂_at_intCast] using this))
        have hv1 : ∀ i : Fin (m + 2), 1 - 2 * v i ≠ 0 := by
          intro i
          refine Fin.cases ?_ (Fin.cases ?_ (fun j => hy_lin_nz (eRest j).1)) i
          · simp only [v, Fin.cons_zero]
            intro h
            have hpol : yr - 2 = 0 := by
              have h1 : yr * (1 - 2 * yr⁻¹) = yr - 2 := by
                rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hyr_nz, mul_one]
              rw [← h1, h, mul_zero]
            exact hyr_trans (Polynomial.X - 2) (by intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
              (by simpa [map_ofNat] using hpol)
          · simp only [v, Fin.cons_succ, Fin.cons_zero]
            have h := hy_lin_nz r
            cases b
            · simpa [yr, flipExpr] using h
            · intro h0; apply h
              simp only [yr, flipExpr, ↓reduceIte] at h0
              linear_combination -h0
        have hv2 : ∀ i j : Fin (m + 2), i < j → v i * (1 - v i) - v j * (1 - v j) ≠ 0 := by
          intro i j
          refine Fin.cases ?_ (Fin.cases ?_ (fun i' => ?_)) i
          · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (Fin.cases ?_ (fun j' _ => ?_)) j
            · intro _; simp only [v, Fin.cons_zero, Fin.cons_succ]
              intro h
              have hpol : (yr - 1) * (1 + yr ^ 3) = 0 := by
                have h1 : yr ^ 2 * (yr⁻¹ * (1 - yr⁻¹) - yr * (1 - yr)) = (yr - 1) * (1 + yr ^ 3) := by
                  have hinv : yr ^ 2 * yr⁻¹ = yr := by rw [sq, mul_assoc, mul_inv_cancel₀ hyr_nz, mul_one]
                  have hinv2 : yr ^ 2 * (yr⁻¹ * yr⁻¹) = 1 := by
                    rw [sq, mul_mul_mul_comm, mul_inv_cancel₀ hyr_nz, one_mul]
                  calc yr ^ 2 * (yr⁻¹ * (1 - yr⁻¹) - yr * (1 - yr))
                      = yr ^ 2 * yr⁻¹ - yr ^ 2 * (yr⁻¹ * yr⁻¹) - yr ^ 3 * (1 - yr) := by ring
                    _ = yr - 1 - yr ^ 3 * (1 - yr) := by rw [hinv, hinv2]
                    _ = (yr - 1) * (1 + yr ^ 3) := by ring
                rw [← h1, h, mul_zero]
              exact hyr_trans ((Polynomial.X - 1) * (1 + Polynomial.X ^ 3))
                (by intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
                (by simpa using hpol)
            · simp only [v, Fin.cons_zero, Fin.cons_succ]
              intro h
              have hpol : (yr - 1) - y (eRest j').1 * (1 - y (eRest j').1) * yr ^ 2 = 0 := by
                have h1 : yr ^ 2 * (yr⁻¹ * (1 - yr⁻¹) - y (eRest j').1 * (1 - y (eRest j').1)) =
                    (yr - 1) - y (eRest j').1 * (1 - y (eRest j').1) * yr ^ 2 := by
                  have hinv : yr ^ 2 * yr⁻¹ = yr := by rw [sq, mul_assoc, mul_inv_cancel₀ hyr_nz, mul_one]
                  have hinv2 : yr ^ 2 * (yr⁻¹ * yr⁻¹) = 1 := by
                    rw [sq, mul_mul_mul_comm, mul_inv_cancel₀ hyr_nz, one_mul]
                  calc yr ^ 2 * (yr⁻¹ * (1 - yr⁻¹) - y (eRest j').1 * (1 - y (eRest j').1))
                      = yr ^ 2 * yr⁻¹ - yr ^ 2 * (yr⁻¹ * yr⁻¹) - y (eRest j').1 * (1 - y (eRest j').1) * yr ^ 2 := by ring
                    _ = (yr - 1) - y (eRest j').1 * (1 - y (eRest j').1) * yr ^ 2 := by rw [hinv, hinv2]
                rw [← h1, h, mul_zero]
              let p : MvPolynomial (Fin (m + 1)) ℤ :=
                (flipExpr b (X r) - 1) - X (eRest j').1 * (1 - X (eRest j').1) * (flipExpr b (X r)) ^ 2
              have hp_alg : algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K p =
                  (yr - 1) - y (eRest j').1 * (1 - y (eRest j').1) * yr ^ 2 := by
                cases b <;> simp [p, yr, flipExpr, y]
              have hp0 : p = 0 := hinj (by rw [hp_alg, hpol, map_zero])
              have hev := congrArg (MvPolynomial.eval (fun t : Fin (m + 1) => if t = r then flipExpr b 2 else 0)) hp0
              cases b <;> simp [p, flipExpr, (eRest j').2] at hev
          · refine Fin.cases (fun h => by simp at h) (Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_)) j
            simp only [v, Fin.cons_succ, Fin.cons_zero, y']
            have hzi : yr * (1 - yr) = y r * (1 - y r) := by
              cases b
              · simp [yr, flipExpr]
              · simp [yr, flipExpr]; ring
            rw [hzi]
            rcases lt_or_gt_of_ne (eRest j').2.symm with hlt | hgt
            · exact hy_z_diff_nz r (eRest j').1 hlt
            · exact neg_ne_zero.mp (by rw [neg_sub]; exact hy_z_diff_nz (eRest j').1 r hgt)
          · refine Fin.cases (fun h => by simp at h) (Fin.cases (fun h => by simp [Fin.lt_def] at h) (fun j' hij' => ?_)) j
            simp only [v, Fin.cons_succ, y']
            have hne : (eRest i').1 ≠ (eRest j').1 := fun h =>
              ne_of_lt (Fin.succ_lt_succ_iff.mp (Fin.succ_lt_succ_iff.mp hij')) (eRest.injective (Subtype.ext h))
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hy_z_diff_nz (eRest i').1 (eRest j').1 hlt
            · exact neg_ne_zero.mp (by rw [neg_sub]; exact hy_z_diff_nz (eRest j').1 (eRest i').1 hgt)
        have hy'1 : ∀ j : Fin m, 1 - 2 * y' j ≠ 0 := fun j => hy_lin_nz (eRest j).1
        have hy'2 : ∀ i j : Fin m, i < j → y' i * (1 - y' i) - y' j * (1 - y' j) ≠ 0 := by
          intro i j hij
          have hne : (eRest i).1 ≠ (eRest j).1 := fun h => ne_of_lt hij (eRest.injective (Subtype.ext h))
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hy_z_diff_nz (eRest i).1 (eRest j).1 hlt
          · exact neg_ne_zero.mp (by rw [neg_sub]; exact hy_z_diff_nz (eRest j).1 (eRest i).1 hgt)
        -- Apply `evalZAt_polyL_sign_sum` to `v` and `y'`!
        rw [evalZAt_polyL_sign_sum v hv1 hv2]
        -- Only `ε 0 = false ∧ ε 1 = false` survives because `(1 - (1-a)b)(1 - a(1-b))(1 - (1-a)(1-b))` vanishes on `{yr⁻¹, yr}` whenever either is flipped!
        let GoodE := Finset.univ.filter (fun ε : Fin (m + 2) → Bool => ε 0 = false ∧ ε 1 = false)
        have hvan : ∀ ε : Fin (m + 2) → Bool, ε ∉ GoodE →
            (∏ i : Fin (m + 2), (flipExpr (ε i) (v i)) ^ 2 / (2 * flipExpr (ε i) (v i) - 1)) *
            (∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
              ((1 - (1 - flipExpr (ε i) (v i)) * flipExpr (ε j) (v j)) *
               (1 - flipExpr (ε i) (v i) * (1 - flipExpr (ε j) (v j))) *
               (1 - (1 - flipExpr (ε i) (v i)) * (1 - flipExpr (ε j) (v j)))) /
              (flipExpr (ε j) (v j) + flipExpr (ε i) (v i) - 1)) = 0 := by
          intro ε hε
          simp only [GoodE, Finset.mem_filter, Finset.mem_univ, true_and] at hε
          have hpair0 : (∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
              ((1 - (1 - flipExpr (ε i) (v i)) * flipExpr (ε j) (v j)) *
               (1 - flipExpr (ε i) (v i) * (1 - flipExpr (ε j) (v j))) *
               (1 - (1 - flipExpr (ε i) (v i)) * (1 - flipExpr (ε j) (v j)))) /
              (flipExpr (ε j) (v j) + flipExpr (ε i) (v i) - 1)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
            refine Finset.prod_eq_zero (show (1 : Fin (m + 2)) ∈ Finset.univ.filter (fun j => (0 : Fin (m + 2)) < j) by simp) ?_
            rw [div_eq_zero_iff]; left
            simp only [v, Fin.cons_zero]
            change (1 - (1 - flipExpr (ε 0) yr⁻¹) * flipExpr (ε 1) yr) *
              (1 - flipExpr (ε 0) yr⁻¹ * (1 - flipExpr (ε 1) yr)) *
              (1 - (1 - flipExpr (ε 0) yr⁻¹) * (1 - flipExpr (ε 1) yr)) = 0
            cases h0 : ε 0 <;> cases h1 : ε 1
            · exact absurd ⟨h0, h1⟩ hε
            · simp [flipExpr, inv_mul_cancel₀ hyr_nz]
            · simp [flipExpr, inv_mul_cancel₀ hyr_nz]
            · simp [flipExpr, inv_mul_cancel₀ hyr_nz]
          rw [hpair0, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ GoodE) (fun ε _ hne => hvan ε hne)]
        -- Reindex `GoodE` by `δ : Fin m → Bool` via `Fin.cons false (Fin.cons false δ)` and use Zeilberger `(1.5.1.1)` and `(1.5.1.2)`!
        have hL_eval : (∑ ε ∈ GoodE,
            (∏ i : Fin (m + 2), (flipExpr (ε i) (v i)) ^ 2 / (2 * flipExpr (ε i) (v i) - 1)) *
            (∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
              ((1 - (1 - flipExpr (ε i) (v i)) * flipExpr (ε j) (v j)) *
               (1 - flipExpr (ε i) (v i) * (1 - flipExpr (ε j) (v j))) *
               (1 - (1 - flipExpr (ε i) (v i)) * (1 - flipExpr (ε j) (v j)))) /
              (flipExpr (ε j) (v j) + flipExpr (ε i) (v i) - 1))) =
            (∏ j : Fin m, ((1 - (1 - yr) * y' j) * (1 - (1 - yr) * (1 - y' j)) / yr) ^ 2) *
            evalZAt y' (polyL m) := by
          rw [evalZAt_polyL_sign_sum y' hy'1 hy'2, Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun δ _ => Fin.cons false (Fin.cons false δ)) ?_ ?_ ?_ ?_
          · intro δ _; simp [GoodE]
          · intro a _ b _ h; ext i; have := congrFun h i.succ.succ; simpa using this
          · intro ε hε
            simp only [GoodE, Finset.mem_filter, Finset.mem_univ, true_and] at hε
            refine ⟨fun j => ε j.succ.succ, Finset.mem_univ _, ?_⟩
            ext i; refine Fin.cases (by simp [hε.1]) (Fin.cases (by simp [hε.2]) (fun j => by simp)) i
          · intro δ _
            let ε : Fin (m + 2) → Bool := Fin.cons false (Fin.cons false δ)
            -- Subsubsublemma 1.5.1.2: the `(0, 1)` block equals `1`!
            have h1512 :
                (yr⁻¹ ^ 2 / (2 * yr⁻¹ - 1)) * (yr ^ 2 / (2 * yr - 1)) *
                (((1 - (1 - yr⁻¹) * yr) * (1 - yr⁻¹ * (1 - yr)) * (1 - (1 - yr⁻¹) * (1 - yr))) /
                  (yr + yr⁻¹ - 1)) = 1 := by
              have h2a : 2 * yr⁻¹ - 1 ≠ 0 := by
                intro h; have h1 := hv1 0; change 1 - 2 * yr⁻¹ ≠ 0 at h1
                apply h1; linear_combination -h
              have h2b : 2 * yr - 1 ≠ 0 := by
                intro h; have h1 := hv1 1; change 1 - 2 * yr ≠ 0 at h1
                apply h1; linear_combination -h
              have h2c : yr + yr⁻¹ - 1 ≠ 0 := by
                intro h; have h2 := hv2 0 1 (by simp)
                change yr⁻¹ * (1 - yr⁻¹) - yr * (1 - yr) ≠ 0 at h2
                apply h2
                have : yr⁻¹ * (1 - yr⁻¹) - yr * (1 - yr) = (yr - yr⁻¹) * (yr + yr⁻¹ - 1) := by ring
                rw [this, h, mul_zero]
              have hdiv : ((yr⁻¹ ^ 2) * (yr ^ 2) *
                  ((1 - (1 - yr⁻¹) * yr) * (1 - yr⁻¹ * (1 - yr)) * (1 - (1 - yr⁻¹) * (1 - yr)))) =
                  (2 * yr⁻¹ - 1) * (2 * yr - 1) * (yr + yr⁻¹ - 1) := by
                have hinv : yr * yr⁻¹ = 1 := mul_inv_cancel₀ hyr_nz
                have hinv' : yr⁻¹ * yr = 1 := inv_mul_cancel₀ hyr_nz
                have h1 : 1 - (1 - yr⁻¹) * yr = 2 - yr := by linear_combination hinv'
                have h2 : 1 - yr⁻¹ * (1 - yr) = 2 - yr⁻¹ := by linear_combination hinv'
                have h3 : 1 - (1 - yr⁻¹) * (1 - yr) = yr + yr⁻¹ - 1 := by linear_combination -hinv'
                have hsq : yr⁻¹ ^ 2 * yr ^ 2 = 1 := by rw [← mul_pow, hinv', one_pow]
                rw [hsq, one_mul, h1, h2, h3]
                have h12 : (2 - yr) * (2 - yr⁻¹) = (2 * yr⁻¹ - 1) * (2 * yr - 1) := by
                  linear_combination -3 * hinv
                rw [h12]
              rw [div_mul_div_comm, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero h2a h2b) h2c)]
              exact hdiv
            -- Subsubsublemma 1.5.1.1: for each `j : Fin m`, the `(0, j+2) * (1, j+2)` pair factor equals `((1-(1-yr)y_j)(1-(1-yr)(1-y_j))/yr)^2`!
            have h1511 : ∀ j : Fin m,
                let w := flipExpr (δ j) (y' j)
                (((1 - (1 - yr⁻¹) * w) * (1 - yr⁻¹ * (1 - w)) * (1 - (1 - yr⁻¹) * (1 - w))) /
                  (w + yr⁻¹ - 1)) *
                (((1 - (1 - yr) * w) * (1 - yr * (1 - w)) * (1 - (1 - yr) * (1 - w))) /
                  (w + yr - 1)) =
                ((1 - (1 - yr) * y' j) * (1 - (1 - yr) * (1 - y' j)) / yr) ^ 2 := by
              intro j w
              have hwa : w + yr⁻¹ - 1 ≠ 0 := by
                intro h; have h2 := hv2 0 j.succ.succ (by simp)
                change yr⁻¹ * (1 - yr⁻¹) - y' j * (1 - y' j) ≠ 0 at h2
                apply h2
                have hzw : y' j * (1 - y' j) = w * (1 - w) := by
                  cases hδ : δ j
                  · simp [w, hδ, flipExpr]
                  · simp [w, hδ, flipExpr]; ring
                rw [hzw]
                have : yr⁻¹ * (1 - yr⁻¹) - w * (1 - w) = (w - yr⁻¹) * (w + yr⁻¹ - 1) := by ring
                rw [this, h, mul_zero]
              have hwb : w + yr - 1 ≠ 0 := by
                intro h; have h2 := hv2 1 j.succ.succ (by simp [Fin.lt_def])
                change yr * (1 - yr) - y' j * (1 - y' j) ≠ 0 at h2
                apply h2
                have hzw : y' j * (1 - y' j) = w * (1 - w) := by
                  cases hδ : δ j
                  · simp [w, hδ, flipExpr]
                  · simp [w, hδ, flipExpr]; ring
                rw [hzw]
                have : yr * (1 - yr) - w * (1 - w) = (w - yr) * (w + yr - 1) := by ring
                rw [this, h, mul_zero]
              have hsym : (1 - (1 - yr) * y' j) * (1 - (1 - yr) * (1 - y' j)) =
                  (1 - (1 - yr) * w) * (1 - (1 - yr) * (1 - w)) := by
                cases hδ : δ j
                · simp [w, hδ, flipExpr]
                · simp [w, hδ, flipExpr]; ring
              rw [hsym, div_mul_div_comm, div_pow, div_eq_div_iff (mul_ne_zero hwa hwb) (pow_ne_zero 2 hyr_nz)]
              have hinv : yr * yr⁻¹ = 1 := mul_inv_cancel₀ hyr_nz
              have hf1 : yr * (1 - (1 - yr⁻¹) * w) = yr - (yr - 1) * w := by linear_combination w * hinv
              have hf2 : yr * (1 - yr⁻¹ * (1 - w)) = w + yr - 1 := by linear_combination -(1 - w) * hinv
              have hf3 : yr * (1 - (1 - yr⁻¹) * (1 - w)) = 1 - (1 - yr) * w := by linear_combination (1 - w) * hinv
              have hf1' : yr - (yr - 1) * w = 1 - (1 - yr) * (1 - w) := by ring
              have hyr_pow : yr ^ 2 = yr * yr * yr * yr⁻¹ := by
                rw [sq, mul_assoc, mul_assoc, mul_inv_cancel₀ hyr_nz, mul_one]
              calc ((1 - (1 - yr⁻¹) * w) * (1 - yr⁻¹ * (1 - w)) * (1 - (1 - yr⁻¹) * (1 - w))) *
                    ((1 - (1 - yr) * w) * (1 - yr * (1 - w)) * (1 - (1 - yr) * (1 - w))) * yr ^ 2
                  = ((1 - (1 - yr⁻¹) * w) * (1 - yr⁻¹ * (1 - w)) * (1 - (1 - yr⁻¹) * (1 - w))) *
                    ((1 - (1 - yr) * w) * (1 - yr * (1 - w)) * (1 - (1 - yr) * (1 - w))) *
                    (yr * yr * yr * yr⁻¹) := by rw [← hyr_pow]
                _ = (yr * (1 - (1 - yr⁻¹) * w)) * (yr * (1 - yr⁻¹ * (1 - w))) * (yr * (1 - (1 - yr⁻¹) * (1 - w))) *
                    ((1 - (1 - yr) * w) * (1 - (1 - yr) * (1 - w))) * ((1 - yr * (1 - w)) * yr⁻¹) := by ring
                _ = ((1 - (1 - yr) * (1 - w)) * (w + yr - 1) * (1 - (1 - yr) * w)) *
                    ((1 - (1 - yr) * w) * (1 - (1 - yr) * (1 - w))) * (w + yr⁻¹ - 1) := by
                      rw [hf1, hf1', hf2, hf3]
                      congr 1
                      linear_combination -(1 - w) * hinv
                _ = ((1 - (1 - yr) * w) * (1 - (1 - yr) * (1 - w))) ^ 2 * ((w + yr⁻¹ - 1) * (w + yr - 1)) := by ring
            -- Split the products over `Fin (m + 2)` at `0` and `1`
            change _ = (∏ i : Fin (m + 2), (flipExpr (ε i) (v i)) ^ 2 / (2 * flipExpr (ε i) (v i) - 1)) *
              (∏ i : Fin (m + 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i < j),
                ((1 - (1 - flipExpr (ε i) (v i)) * flipExpr (ε j) (v j)) *
                 (1 - flipExpr (ε i) (v i) * (1 - flipExpr (ε j) (v j))) *
                 (1 - (1 - flipExpr (ε i) (v i)) * (1 - flipExpr (ε j) (v j)))) /
                (flipExpr (ε j) (v j) + flipExpr (ε i) (v i) - 1))
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
            -- Split inner product at `i = 0` into `j = 1` and `j = r.succ.succ`
            have hp0 : (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (0 : Fin (m + 2)) < j),
                ((1 - (1 - flipExpr (ε 0) (v 0)) * flipExpr (ε j) (v j)) *
                 (1 - flipExpr (ε 0) (v 0) * (1 - flipExpr (ε j) (v j))) *
                 (1 - (1 - flipExpr (ε 0) (v 0)) * (1 - flipExpr (ε j) (v j)))) /
                (flipExpr (ε j) (v j) + flipExpr (ε 0) (v 0) - 1)) =
                (((1 - (1 - yr⁻¹) * yr) * (1 - yr⁻¹ * (1 - yr)) * (1 - (1 - yr⁻¹) * (1 - yr))) /
                  (yr + yr⁻¹ - 1)) *
                ∏ j : Fin m,
                  (((1 - (1 - yr⁻¹) * flipExpr (δ j) (y' j)) * (1 - yr⁻¹ * (1 - flipExpr (δ j) (y' j))) *
                    (1 - (1 - yr⁻¹) * (1 - flipExpr (δ j) (y' j)))) /
                   (flipExpr (δ j) (y' j) + yr⁻¹ - 1)) := by
              have hmem : (1 : Fin (m + 2)) ∈ Finset.univ.filter (fun j : Fin (m + 2) => (0 : Fin (m + 2)) < j) := by simp
              rw [← Finset.mul_prod_erase _ _ hmem]
              refine congrArg₂ (· * ·) (by simp [ε, v, flipExpr]) ?_
              refine Finset.prod_bij (fun j hj => (j.pred (ne_of_gt (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2)).pred (by
                    intro h0; exact (Finset.mem_erase.mp hj).1 (by have := congrArg Fin.succ h0; simpa using this))) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a ha b hb h
                have h1 := congrArg Fin.succ h; simp only [Fin.succ_pred] at h1
                have h2 := congrArg Fin.succ h1; simpa only [Fin.succ_pred] using h2
              · intro r _
                refine ⟨r.succ.succ, ?_, by simp⟩
                simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
                exact ⟨by intro h; have := congrArg Fin.val h; simp at this, by simp⟩
              · intro j hj
                have hj0 := ne_of_gt (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
                have hj1 := (Finset.mem_erase.mp hj).1
                have hjeq : j = ((j.pred hj0).pred (fun h0 => hj1 (by have := congrArg Fin.succ h0; simpa using this))).succ.succ := by simp
                have hεj : ε j = δ ((j.pred hj0).pred (fun h0 => hj1 (by have := congrArg Fin.succ h0; simpa using this))) := by
                  (conv_lhs => rw [hjeq]); rfl
                have hvj : v j = y' ((j.pred hj0).pred (fun h0 => hj1 (by have := congrArg Fin.succ h0; simpa using this))) := by
                  (conv_lhs => rw [hjeq]); rfl
                rw [hεj, hvj]
                simp [ε, v, flipExpr]
            have hp1 : (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => Fin.succ (0 : Fin (m + 1)) < j),
                ((1 - (1 - flipExpr (ε (Fin.succ 0)) (v (Fin.succ 0))) * flipExpr (ε j) (v j)) *
                 (1 - flipExpr (ε (Fin.succ 0)) (v (Fin.succ 0)) * (1 - flipExpr (ε j) (v j))) *
                 (1 - (1 - flipExpr (ε (Fin.succ 0)) (v (Fin.succ 0))) * (1 - flipExpr (ε j) (v j)))) /
                (flipExpr (ε j) (v j) + flipExpr (ε (Fin.succ 0)) (v (Fin.succ 0)) - 1)) =
                ∏ j : Fin m,
                  (((1 - (1 - yr) * flipExpr (δ j) (y' j)) * (1 - yr * (1 - flipExpr (δ j) (y' j))) *
                    (1 - (1 - yr) * (1 - flipExpr (δ j) (y' j)))) /
                   (flipExpr (δ j) (y' j) + yr - 1)) := by
              refine Finset.prod_bij (fun j hj => (j.pred (by
                  intro h0; subst h0; have := (Finset.mem_filter.mp hj).2; simp at this)).pred (by
                  intro h0; have hlt := (Finset.mem_filter.mp hj).2
                  have := congrArg Fin.succ h0; simp only [Fin.succ_pred] at this; subst this; exact lt_irrefl _ hlt))
                ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h
                have h1 := congrArg Fin.succ h; simp only [Fin.succ_pred] at h1
                have h2 := congrArg Fin.succ h1; simpa only [Fin.succ_pred] using h2
              · intro r _
                refine ⟨r.succ.succ, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; simp
              · intro j hj
                have hlt := (Finset.mem_filter.mp hj).2
                have hj0 : j ≠ 0 := fun h0 => by subst h0; simp at hlt
                have hj1 : j.pred hj0 ≠ 0 := fun h0 => by
                  have := congrArg Fin.succ h0; simp only [Fin.succ_pred] at this; subst this; exact lt_irrefl _ hlt
                have hjeq : j = ((j.pred hj0).pred hj1).succ.succ := by simp
                have hεj : ε j = δ ((j.pred hj0).pred hj1) := by (conv_lhs => rw [hjeq]); rfl
                have hvj : v j = y' ((j.pred hj0).pred hj1) := by (conv_lhs => rw [hjeq]); rfl
                rw [hεj, hvj]
                simp [ε, v, flipExpr]
            have hprest : (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i.succ.succ < j),
                ((1 - (1 - flipExpr (ε i.succ.succ) (v i.succ.succ)) * flipExpr (ε j) (v j)) *
                 (1 - flipExpr (ε i.succ.succ) (v i.succ.succ) * (1 - flipExpr (ε j) (v j))) *
                 (1 - (1 - flipExpr (ε i.succ.succ) (v i.succ.succ)) * (1 - flipExpr (ε j) (v j)))) /
                (flipExpr (ε j) (v j) + flipExpr (ε i.succ.succ) (v i.succ.succ) - 1)) =
                ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
                  ((1 - (1 - flipExpr (δ i) (y' i)) * flipExpr (δ j) (y' j)) *
                   (1 - flipExpr (δ i) (y' i) * (1 - flipExpr (δ j) (y' j))) *
                   (1 - (1 - flipExpr (δ i) (y' i)) * (1 - flipExpr (δ j) (y' j)))) /
                  (flipExpr (δ j) (y' j) + flipExpr (δ i) (y' i) - 1) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              refine Finset.prod_bij (fun j hj => (j.pred (by
                  intro h0; subst h0; have := (Finset.mem_filter.mp hj).2; simp at this)).pred (by
                  intro h0; have hlt := (Finset.mem_filter.mp hj).2
                  have := congrArg Fin.succ h0; simp only [Fin.succ_pred] at this; subst this
                  simp [Fin.lt_def] at hlt)) ?_ ?_ ?_ ?_
              · intro j hj
                have hlt := (Finset.mem_filter.mp hj).2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_pred, Fin.val_succ] at hlt ⊢
                omega
              · intro a _ b _ h
                have h1 := congrArg Fin.succ h; simp only [Fin.succ_pred] at h1
                have h2 := congrArg Fin.succ h1; simpa only [Fin.succ_pred] using h2
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                refine ⟨r.succ.succ, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hr)
              · intro j hj
                have hlt := (Finset.mem_filter.mp hj).2
                have hj0 : j ≠ 0 := fun h0 => by subst h0; simp at hlt
                have hj1 : j.pred hj0 ≠ 0 := fun h0 => by
                  have := congrArg Fin.succ h0; simp only [Fin.succ_pred] at this; subst this
                  simp [Fin.lt_def] at hlt
                have hjeq : j = ((j.pred hj0).pred hj1).succ.succ := by simp
                have hεj : ε j = δ ((j.pred hj0).pred hj1) := by (conv_lhs => rw [hjeq]); rfl
                have hvj : v j = y' ((j.pred hj0).pred hj1) := by (conv_lhs => rw [hjeq]); rfl
                rw [hεj, hvj]
                simp [ε, v]
            rw [hp0, hp1, hprest]
            simp only [ε, v, Fin.cons_zero, Fin.cons_succ, flipExpr, Bool.false_eq_true, ↓reduceIte]
            have hprod1511 :
                (∏ j : Fin m,
                  (((1 - (1 - yr⁻¹) * flipExpr (δ j) (y' j)) * (1 - yr⁻¹ * (1 - flipExpr (δ j) (y' j))) *
                    (1 - (1 - yr⁻¹) * (1 - flipExpr (δ j) (y' j)))) /
                   (flipExpr (δ j) (y' j) + yr⁻¹ - 1))) *
                (∏ j : Fin m,
                  (((1 - (1 - yr) * flipExpr (δ j) (y' j)) * (1 - yr * (1 - flipExpr (δ j) (y' j))) *
                    (1 - (1 - yr) * (1 - flipExpr (δ j) (y' j)))) /
                   (flipExpr (δ j) (y' j) + yr - 1))) =
                ∏ j : Fin m, ((1 - (1 - yr) * y' j) * (1 - (1 - yr) * (1 - y' j)) / yr) ^ 2 := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun j _ => h1511 j
            rw [← hprod1511]
            symm
            calc (yr⁻¹ ^ 2 / (2 * yr⁻¹ - 1) *
                    (yr ^ 2 / (2 * yr - 1) *
                      ∏ i : Fin m, flipExpr (δ i) (y' i) ^ 2 / (2 * flipExpr (δ i) (y' i) - 1))) *
                  (((1 - (1 - yr⁻¹) * yr) * (1 - yr⁻¹ * (1 - yr)) * (1 - (1 - yr⁻¹) * (1 - yr)) / (yr + yr⁻¹ - 1) *
                      ∏ j : Fin m,
                        (1 - (1 - yr⁻¹) * flipExpr (δ j) (y' j)) * (1 - yr⁻¹ * (1 - flipExpr (δ j) (y' j))) *
                          (1 - (1 - yr⁻¹) * (1 - flipExpr (δ j) (y' j))) / (flipExpr (δ j) (y' j) + yr⁻¹ - 1)) *
                    ((∏ j : Fin m,
                        (1 - (1 - yr) * flipExpr (δ j) (y' j)) * (1 - yr * (1 - flipExpr (δ j) (y' j))) *
                          (1 - (1 - yr) * (1 - flipExpr (δ j) (y' j))) / (flipExpr (δ j) (y' j) + yr - 1)) *
                      ∏ i : Fin m, ∏ j with i < j,
                        (1 - (1 - flipExpr (δ i) (y' i)) * flipExpr (δ j) (y' j)) *
                          (1 - flipExpr (δ i) (y' i) * (1 - flipExpr (δ j) (y' j))) *
                          (1 - (1 - flipExpr (δ i) (y' i)) * (1 - flipExpr (δ j) (y' j))) /
                          (flipExpr (δ j) (y' j) + flipExpr (δ i) (y' i) - 1)))
                = ((yr⁻¹ ^ 2 / (2 * yr⁻¹ - 1)) * (yr ^ 2 / (2 * yr - 1)) *
                    (((1 - (1 - yr⁻¹) * yr) * (1 - yr⁻¹ * (1 - yr)) * (1 - (1 - yr⁻¹) * (1 - yr))) /
                      (yr + yr⁻¹ - 1))) *
                  (((∏ j : Fin m,
                        (1 - (1 - yr⁻¹) * flipExpr (δ j) (y' j)) * (1 - yr⁻¹ * (1 - flipExpr (δ j) (y' j))) *
                          (1 - (1 - yr⁻¹) * (1 - flipExpr (δ j) (y' j))) / (flipExpr (δ j) (y' j) + yr⁻¹ - 1)) *
                    (∏ j : Fin m,
                        (1 - (1 - yr) * flipExpr (δ j) (y' j)) * (1 - yr * (1 - flipExpr (δ j) (y' j))) *
                          (1 - (1 - yr) * (1 - flipExpr (δ j) (y' j))) / (flipExpr (δ j) (y' j) + yr - 1))) *
                  ((∏ i : Fin m, flipExpr (δ i) (y' i) ^ 2 / (2 * flipExpr (δ i) (y' i) - 1)) *
                    ∏ i : Fin m, ∏ j with i < j,
                      (1 - (1 - flipExpr (δ i) (y' i)) * flipExpr (δ j) (y' j)) *
                        (1 - flipExpr (δ i) (y' i) * (1 - flipExpr (δ j) (y' j))) *
                        (1 - (1 - flipExpr (δ i) (y' i)) * (1 - flipExpr (δ j) (y' j))) /
                        (flipExpr (δ j) (y' j) + flipExpr (δ i) (y' i) - 1))) := by ring
              _ = _ := by rw [h1512, one_mul]; rfl
        rw [hL_eval, ih m (by omega)]
        -- Compare `(∏ ((...) / yr)^2) * (evalZAt y' (polyOmega m))^2` with `(evalZAt v (polyOmega (m+2)))^2` using `hRHS_O`!
        have hsq_O : (evalZAt v (polyOmega (m + 2))) ^ 2 =
            (∏ j : Fin m, ((1 - (1 - yr) * y' j) * (1 - (1 - yr) * (1 - y' j)) / yr) ^ 2) *
            (evalZAt y' (polyOmega m)) ^ 2 := by
          have hdiv : evalZAt v (polyOmega (m + 2)) =
              (∏ j : Fin m, ((1 - (1 - yr) * y' j) * (1 - (1 - yr) * (1 - y' j)) / yr)) *
              evalZAt y' (polyOmega m) := by
            apply mul_left_cancel₀ (pow_ne_zero m hyr_nz)
            rw [hRHS_O]
            have hprod_div : yr ^ m * ∏ j : Fin m, ((1 - (1 - yr) * y' j) * (1 - (1 - yr) * (1 - y' j)) / yr) =
                ∏ j : Fin m, (1 - (1 - yr) * y' j) * (1 - (1 - yr) * (1 - y' j)) := by
              have hpm : yr ^ m = ∏ _j : Fin m, yr := by simp
              rw [hpm, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun j _ => mul_div_cancel₀ _ hyr_nz
            rw [← mul_assoc, hprod_div, mul_comm]
          rw [hdiv, mul_pow, Finset.prod_pow]
        rw [hsq_O]
        unfold evalZAt; rw [eval₂_pow]
      -- Finally, collect the `2 * m + 3` distinct values of `z = t * (1 - t)` in `K`:
      -- `0` and `z((flipExpr b (y r))⁻¹) = -(1 - yr) / yr^2` for `(r, b) ∈ Fin (m + 1) × Bool`!
      let zpts : Fin (m + 1) × Bool → K := fun p =>
        let yr := flipExpr p.2 (y p.1)
        yr⁻¹ * (1 - yr⁻¹)
      have hzpts_inj : Function.Injective zpts := by
        intro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
        simp only [zpts] at h
        let a := flipExpr b₁ (y r₁)
        let c := flipExpr b₂ (y r₂)
        have ha : a ≠ 0 := by cases b₁ <;> simp [a, flipExpr, hy_nz, hy_bar_nz]
        have hc : c ≠ 0 := by cases b₂ <;> simp [c, flipExpr, hy_nz, hy_bar_nz]
        -- `a⁻¹ (1 - a⁻¹) = c⁻¹ (1 - c⁻¹) ⟹ (a - c)(a c - a - c) = 0`!
        have hfac : (a - c) * (a * c - a - c) = 0 := by
          have h1 : a⁻¹ * (1 - a⁻¹) - c⁻¹ * (1 - c⁻¹) = 0 := sub_eq_zero.mpr h
          have ha1 : a ^ 2 * a⁻¹ = a := by rw [sq, mul_assoc, mul_inv_cancel₀ ha, mul_one]
          have ha2 : a ^ 2 * (a⁻¹ * a⁻¹) = 1 := by rw [sq, mul_mul_mul_comm, mul_inv_cancel₀ ha, one_mul]
          have hc1 : c ^ 2 * c⁻¹ = c := by rw [sq, mul_assoc, mul_inv_cancel₀ hc, mul_one]
          have hc2 : c ^ 2 * (c⁻¹ * c⁻¹) = 1 := by rw [sq, mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]
          have h2 : -(a ^ 2 * c ^ 2 * (a⁻¹ * (1 - a⁻¹) - c⁻¹ * (1 - c⁻¹))) = (a - c) * (a * c - a - c) := by
            calc -(a ^ 2 * c ^ 2 * (a⁻¹ * (1 - a⁻¹) - c⁻¹ * (1 - c⁻¹)))
                = -(c ^ 2 * (a ^ 2 * a⁻¹ - a ^ 2 * (a⁻¹ * a⁻¹)) -
                    a ^ 2 * (c ^ 2 * c⁻¹ - c ^ 2 * (c⁻¹ * c⁻¹))) := by ring
              _ = -(c ^ 2 * (a - 1) - a ^ 2 * (c - 1)) := by rw [ha1, ha2, hc1, hc2]
              _ = (a - c) * (a * c - a - c) := by ring
          rw [← h2, h1, mul_zero, neg_zero]
        rcases mul_eq_zero.mp hfac with hsub | hprod
        · have heq : a = c := sub_eq_zero.mp hsub
          have hp_eq : flipExpr b₁ (X r₁ : MvPolynomial (Fin (m + 1)) ℤ) = flipExpr b₂ (X r₂) :=
            hinj (by cases b₁ <;> cases b₂ <;> simpa [a, c, flipExpr, y] using heq)
          by_cases hr : r₁ = r₂
          · subst hr
            cases b₁ <;> cases b₂
            · rfl
            · exfalso; have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) hp_eq; simp [flipExpr] at this
            · exfalso; have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) hp_eq; simp [flipExpr] at this
            · rfl
          · exfalso
            have h2 := congrArg (MvPolynomial.eval (fun i : Fin (m + 1) => if i = r₁ then (2 : ℤ) else 0)) hp_eq
            have h3 := congrArg (MvPolynomial.eval (fun i : Fin (m + 1) => if i = r₁ then (3 : ℤ) else 0)) hp_eq
            cases b₁ <;> cases b₂ <;> simp [flipExpr, Ne.symm hr] at h2 h3
        · -- `a * c - a - c = 0`, impossible for `a, c ∈ {y_i, 1 - y_i}`!
          exfalso
          let p : MvPolynomial (Fin (m + 1)) ℤ :=
            flipExpr b₁ (X r₁) * flipExpr b₂ (X r₂) - flipExpr b₁ (X r₁) - flipExpr b₂ (X r₂)
          have hp_alg : algebraMap (MvPolynomial (Fin (m + 1)) ℤ) K p = a * c - a - c := by
            cases b₁ <;> cases b₂ <;> simp [p, a, c, flipExpr, y]
          have hp0 : p = 0 := hinj (by rw [hp_alg, hprod, map_zero])
          -- Evaluate at `x_i = 3` for all `i`: gives `3` or `-3` or `8` depending on `(b₁, b₂)`!
          have hev := congrArg (MvPolynomial.eval (fun _ : Fin (m + 1) => (3 : ℤ))) hp0
          cases b₁ <;> cases b₂ <;>
            (simp only [p, flipExpr, Bool.false_eq_true, ↓reduceIte, map_sub, map_mul, map_one,
              eval_X, map_zero] at hev; norm_num at hev)
      have h0_not_mem : (0 : K) ∉ Finset.univ.image zpts := by
        intro hmem
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨⟨r, b⟩, h⟩
        simp only [zpts] at h
        have hyr_nz : flipExpr b (y r) ≠ 0 := by cases b <;> simp [flipExpr, hy_nz, hy_bar_nz]
        have h1 : 1 - (flipExpr b (y r))⁻¹ = 0 := (mul_eq_zero.mp h).resolve_left (inv_ne_zero hyr_nz)
        have heq1 : flipExpr b (y r) = 1 := by
          have h2 : flipExpr b (y r) * (1 - (flipExpr b (y r))⁻¹) = flipExpr b (y r) - 1 := by
            rw [mul_sub, mul_one, mul_inv_cancel₀ hyr_nz]
          rw [h1, mul_zero] at h2
          exact sub_eq_zero.mp h2.symm
        cases b
        · simp only [flipExpr, Bool.false_eq_true, ↓reduceIte] at heq1
          exact hy_bar_nz r (by rw [heq1, sub_self])
        · simp only [flipExpr, ↓reduceIte] at heq1
          exact hy_nz r (by linear_combination -heq1)
      let S : Finset K := insert 0 (Finset.univ.image zpts)
      have hScard : S.card = 2 * m + 3 := by
        rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective _ hzpts_inj,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        ring
      apply hψ_inj
      refine poly_eq_of_eval_eq_on_finset (S := S) (by omega) (by omega) (by omega) ?_
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ha
      rcases ha with rfl | ⟨⟨r, b⟩, rfl⟩
      · have h0 : (0 : K) = 0 * (1 - 0) := by ring
        rw [h0, hψ_eval, hψ_eval]
        have := h_at_zero
        unfold evalZAt at this ⊢
        rw [eval₂_pow]
        exact this
      · rw [hψ_eval, hψ_eval]
        have := h_at_inv r b
        unfold evalZAt at this ⊢
        rw [eval₂_pow]
        exact this

/-- **Zeilberger Sublemma 1.5 (`paper.tex` eq. (3.4)):**
`Δ_k * 𝒜(V_k) = (-1)^k * Φ_k^2 = (-1)^k * H_0^2` in `ℤ[x_1, ..., x_k]`. -/
theorem zeilberger_sublemma_1_5 (k : ℕ) :
    polyDelta k * antisym (polyV k) = ((-1 : ℤ) ^ k) • (polyH0 k) ^ 2 := by
  have h1 := antisym_polyV_eq_delta_mul_L k
  rw [polyL_eq_polyOmega_sq k, map_pow] at h1
  have h2 := congrArg (fun p => ((-1 : ℤ) ^ k) • (polyDelta k * p)) h1
  have hsign : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hLHS : ((-1 : ℤ) ^ k) • (polyDelta k * (((-1 : ℤ) ^ k) • antisym (polyV k))) =
      polyDelta k * antisym (polyV k) := by
    rw [mul_smul_comm, smul_smul, hsign, one_smul]
  have hRHS : ((-1 : ℤ) ^ k) • (polyDelta k * (polyDelta k * evalZ (polyOmega k) ^ 2)) =
      ((-1 : ℤ) ^ k) • (polyH0 k) ^ 2 := by
    congr 1
    have hphi := polyPhi_eq_delta_mul_omega k
    have hphi_sq : (polyPhi k) ^ 2 = (polyH0 k) ^ 2 := by
      unfold polyPhi
      rw [zsmul_eq_mul, mul_pow, ← eq_intCast C, ← map_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [← hphi_sq, hphi]; ring
  rw [hLHS, hRHS] at h2
  exact h2

/-- **Lemma 4.1 (Degree Bound, `paper.tex` eq. (4.2)):**
For every `k ≥ 1` and every variable `j : Fin (k + 1)`, `deg_{z_j} Ω_{k+1} ≤ k / 2`. -/
theorem lemma_4_1_omega_deg (k : ℕ) (j : Fin (k + 1)) :
    (polyOmega (k + 1)).degreeOf j ≤ k / 2 := by
  by_cases h0 : polyOmega (k + 1) = 0
  · simp [h0]
  · have hsq := polyL_eq_polyOmega_sq (k + 1)
    have hdegL := degreeOf_polyL_le_k_sub_one j
    rw [hsq, sq, degreeOf_mul_eq j h0 h0] at hdegL
    omega

end BehrendGogMagog

