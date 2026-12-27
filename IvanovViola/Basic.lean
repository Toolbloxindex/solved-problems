module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Boolean Cube, Multilinear F2-Polynomials, Mobius Inversion, and Mod-5 Correlation

This module defines the Boolean cube `Fin n -> Bool`, Hamming weight, bitwise complementation,
symmetry under coordinate permutations, multilinear F2-polynomial representation (ANF) via
Mobius inversion on the Boolean cube, polynomial degree (and its equivalence with
`MvPolynomial.totalDegree`), the truth-table parity characterization of degree `<= n - 1`,
and the complex mod-five exponential sum `Q(p)` and correlation `C(p)`.
-/

@[expose] public section


namespace IvanovViola

open scoped BigOperators

section BooleanCube

/-- Support of a Boolean vector `x : Fin n -> Bool` as a subset of `Fin n`. -/
def support {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

/-- Hamming weight `|x|` of a Boolean vector `x : Fin n -> Bool`. -/
def weight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (support x).card

/-- Indicator Boolean vector of a subset `S : Finset (Fin n)`. -/
def indicator {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

@[simp]
lemma mem_support {n : ℕ} {x : Fin n → Bool} {i : Fin n} :
    i ∈ support x ↔ x i = true := by
  simp [support]

@[simp]
lemma support_indicator {n : ℕ} (S : Finset (Fin n)) :
    support (indicator S) = S := by
  ext i
  simp [indicator]

@[simp]
lemma indicator_support {n : ℕ} (x : Fin n → Bool) :
    indicator (support x) = x := by
  funext i
  cases h : x i <;> simp [indicator, h]

/-- Bijection between Boolean vectors `Fin n -> Bool` and subsets `Finset (Fin n)`. -/
def supportEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := support
  invFun := indicator
  left_inv := indicator_support
  right_inv := support_indicator

lemma weight_le {n : ℕ} (x : Fin n → Bool) : weight x ≤ n := by
  simpa [weight] using (Finset.card_le_univ (support x))

lemma weight_indicator {n : ℕ} (S : Finset (Fin n)) :
    weight (indicator S) = S.card := by
  simp [weight]

/-- Complementing all input bits of a Boolean vector. -/
def compCube {n : ℕ} (x : Fin n → Bool) : Fin n → Bool :=
  fun i => !(x i)

@[simp]
lemma compCube_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    compCube x i = !(x i) := rfl

@[simp]
lemma compCube_compCube {n : ℕ} (x : Fin n → Bool) :
    compCube (compCube x) = x := by
  funext i
  simp [compCube]

/-- Bitwise complementation as an involution on the Boolean cube. -/
def compCubeEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := compCube
  invFun := compCube
  left_inv := compCube_compCube
  right_inv := compCube_compCube

lemma support_compCube {n : ℕ} (x : Fin n → Bool) :
    support (compCube x) = (support x)ᶜ := by
  ext i
  cases h : x i <;> simp [compCube, h]

lemma weight_compCube_add {n : ℕ} (x : Fin n → Bool) :
    weight (compCube x) + weight x = n := by
  rw [weight, weight, support_compCube, Finset.card_compl]
  have hle : (support x).card ≤ n := weight_le x
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  omega

lemma weight_compCube {n : ℕ} (x : Fin n → Bool) :
    weight (compCube x) = n - weight x := by
  have h := weight_compCube_add x
  omega

/-- A Boolean function is symmetric if it is invariant under all coordinate permutations. -/
def IsSymmetric {n : ℕ} (p : (Fin n → Bool) → ZMod 2) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), p (x ∘ σ) = p x

lemma support_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    support (x ∘ σ) = (support x).map σ.symm.toEmbedding := by
  ext i
  simp [Function.comp]

lemma weight_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    weight (x ∘ σ) = weight x := by
  simp [weight, support_comp_perm]

lemma compCube_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    compCube (x ∘ σ) = (compCube x) ∘ σ := by
  funext i
  rfl

lemma isSymmetric_of_weight {n : ℕ} {p : (Fin n → Bool) → ZMod 2}
    (f : ℕ → ZMod 2) (hf : ∀ x, p x = f (weight x)) : IsSymmetric p := by
  intro σ x
  rw [hf, hf, weight_comp_perm]

lemma isSymmetric_add_const_iff {n : ℕ} (p : (Fin n → Bool) → ZMod 2) (c : ZMod 2) :
    IsSymmetric (fun x => p x + c) ↔ IsSymmetric p := by
  constructor
  · intro h σ x
    have h1 := h σ x
    exact add_right_cancel h1
  · intro h σ x
    simp [h σ x]

lemma isSymmetric_compCube_iff {n : ℕ} (p : (Fin n → Bool) → ZMod 2) :
    IsSymmetric (fun x => p (compCube x)) ↔ IsSymmetric p := by
  constructor
  · intro h σ x
    have h1 := h σ (compCube x)
    simpa [compCube_comp_perm] using h1
  · intro h σ x
    dsimp only
    rw [compCube_comp_perm]
    exact h σ (compCube x)

end BooleanCube

section MobiusAndDegree

/-- Embed a Boolean vector into `Fin n -> ZMod 2`. -/
def boolToZMod2 {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i => if x i then 1 else 0

/-- Algebraic normal form (ANF) monomial coefficient of `p` at `S : Finset (Fin n)`:
the exclusive-or of `p(x)` over all inputs with `support x ⊆ S`. -/
def anfCoeff {n : ℕ} (p : (Fin n → Bool) → ZMod 2) (S : Finset (Fin n)) : ZMod 2 :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => support x ⊆ S), p x

/-- Evaluate a multilinear F2-polynomial given by its monomial coefficients `c`. -/
def evalMultilinear {n : ℕ} (c : Finset (Fin n) → ZMod 2) (x : Fin n → Bool) : ZMod 2 :=
  ∑ S : Finset (Fin n), c S * (if S ⊆ support x then 1 else 0)

/-- The canonical multilinear `MvPolynomial (Fin n) (ZMod 2)` representing `p`. -/
noncomputable def anfPoly {n : ℕ} (p : (Fin n → Bool) → ZMod 2) :
    MvPolynomial (Fin n) (ZMod 2) :=
  ∑ S : Finset (Fin n), MvPolynomial.C (anfCoeff p S) * ∏ i ∈ S, MvPolynomial.X i

/-- Multilinear polynomial degree of `p : (Fin n -> Bool) -> ZMod 2`. -/
def polyDeg {n : ℕ} (p : (Fin n → Bool) → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin n) => anfCoeff p S ≠ 0)).sup Finset.card

/-- Number of subsets `S` lying between `R` and `T` is `2 ^ (T \ R).card`. -/
lemma card_filter_subset_between {n : ℕ} {R T : Finset (Fin n)} (hRT : R ⊆ T) :
    (Finset.univ.filter (fun S : Finset (Fin n) => R ⊆ S ∧ S ⊆ T)).card =
      2 ^ (T \ R).card := by
  have hbij :
      (Finset.univ.filter (fun S : Finset (Fin n) => R ⊆ S ∧ S ⊆ T)).card =
        (T \ R).powerset.card := by
    refine Finset.card_bij (fun S _ => S \ R) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      simp only [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hS.2 (Finset.Subset.refl R)
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      have h1 : S₁ = (S₁ \ R) ∪ R := (Finset.sdiff_union_of_subset hS₁.1).symm
      have h2 : S₂ = (S₂ \ R) ∪ R := (Finset.sdiff_union_of_subset hS₂.1).symm
      rw [h1, h2, hEq]
    · intro U hU
      simp only [Finset.mem_powerset] at hU
      refine ⟨R ∪ U, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.subset_union_left, ?_⟩
        exact Finset.union_subset hRT (hU.trans Finset.sdiff_subset)
      · ext i
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hiR | hiU, hiNR⟩
          · exact False.elim (hiNR hiR)
          · exact hiU
        · intro hiU
          have hiTR := hU hiU
          exact ⟨Or.inr hiU, (Finset.mem_sdiff.mp hiTR).2⟩
  rw [hbij, Finset.card_powerset]

lemma card_filter_subset_between_zmod2 {n : ℕ} {R T : Finset (Fin n)} (hRT : R ⊆ T) :
    ((Finset.univ.filter (fun S : Finset (Fin n) => R ⊆ S ∧ S ⊆ T)).card : ZMod 2) =
      if R = T then 1 else 0 := by
  rw [card_filter_subset_between hRT]
  by_cases hEq : R = T
  · subst hEq
    simp
  · rw [ite_eq_right hEq]
    have hpos : 0 < (T \ R).card := by
      rw [Finset.card_pos, Finset.sdiff_nonempty]
      intro hTR
      exact hEq (Finset.Subset.antisymm hRT hTR)
    have hpow : (2 : ZMod 2) ^ (T \ R).card = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_pow (Nat.ne_of_gt hpos)]
    simpa using hpow

/-- Mobius inversion on the Boolean cube: `anfCoeff p` recovers `p`. -/
theorem evalMultilinear_anfCoeff {n : ℕ} (p : (Fin n → Bool) → ZMod 2) (x : Fin n → Bool) :
    evalMultilinear (anfCoeff p) x = p x := by
  unfold evalMultilinear anfCoeff
  trans ∑ S : Finset (Fin n),
      ∑ y : Fin n → Bool,
        if support y ⊆ S ∧ S ⊆ support x then p y else 0
  · refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hSx : S ⊆ support x
    · simp only [hSx, ↓reduceIte, mul_one, and_true]
      rw [Finset.sum_filter]
    · simp only [hSx, ↓reduceIte, mul_zero, and_false, Finset.sum_const_zero]
  · rw [Finset.sum_comm]
    have hinner : ∀ y : Fin n → Bool,
        (∑ S : Finset (Fin n), if support y ⊆ S ∧ S ⊆ support x then p y else 0) =
          if y = x then p y else 0 := by
      intro y
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hyx : support y ⊆ support x
      · rw [card_filter_subset_between_zmod2 hyx]
        have hiff : support y = support x ↔ y = x := (supportEquiv n).injective.eq_iff
        by_cases hEq : y = x
        · simp [hEq]
        · simp [hEq, mt hiff.mp hEq]
      · have hempty : Finset.univ.filter (fun S : Finset (Fin n) =>
            support y ⊆ S ∧ S ⊆ support x) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨h1, h2⟩
          exact hyx (h1.trans h2)
        have hne : y ≠ x := fun h => hyx (by simp [h])
        simp [hempty, hne]
    simp_rw [hinner]
    simp

/-- Uniqueness of multilinear coefficients: summing over the subcube `support x ⊆ S`
recovers the coefficient `c S` (Section 2 of PAPER.md). -/
theorem anfCoeff_evalMultilinear {n : ℕ} (c : Finset (Fin n) → ZMod 2) (S : Finset (Fin n)) :
    anfCoeff (evalMultilinear c) S = c S := by
  unfold anfCoeff evalMultilinear
  rw [Finset.sum_filter]
  trans ∑ x : Fin n → Bool,
      ∑ R : Finset (Fin n),
        if support x ⊆ S then c R * (if R ⊆ support x then 1 else 0) else 0
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : support x ⊆ S <;> simp [h]
  · rw [Finset.sum_comm]
    have hinner : ∀ R : Finset (Fin n),
        (∑ x : Fin n → Bool,
          if support x ⊆ S then c R * (if R ⊆ support x then 1 else 0) else 0) =
          if R = S then c R else 0 := by
      intro R
      have hrewrite :
          (∑ x : Fin n → Bool,
            if support x ⊆ S then c R * (if R ⊆ support x then 1 else 0) else 0) =
            ∑ T : Finset (Fin n), if R ⊆ T ∧ T ⊆ S then c R else 0 := by
        refine Fintype.sum_equiv (supportEquiv n) _ _ fun x => ?_
        change (if support x ⊆ S then c R * (if R ⊆ support x then 1 else 0) else 0) =
          if R ⊆ support x ∧ support x ⊆ S then c R else 0
        by_cases h1 : support x ⊆ S <;> by_cases h2 : R ⊆ support x <;> simp [h1, h2]
      rw [hrewrite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hRS : R ⊆ S
      · rw [card_filter_subset_between_zmod2 hRS]
        by_cases hEq : R = S <;> simp [hEq]
      · have hempty : Finset.univ.filter (fun T : Finset (Fin n) => R ⊆ T ∧ T ⊆ S) = ∅ := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨h1, h2⟩
          exact hRS (h1.trans h2)
        have hne : R ≠ S := fun h => hRS (by simp [h])
        simp [hempty, hne]
    simp_rw [hinner]
    simp

lemma eval_prod_X_boolToZMod2 {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    MvPolynomial.eval (boolToZMod2 x) (∏ i ∈ S, MvPolynomial.X i) =
      if S ⊆ support x then (1 : ZMod 2) else 0 := by
  rw [map_prod]
  simp only [MvPolynomial.eval_X, boolToZMod2]
  by_cases hS : S ⊆ support x
  · rw [ite_eq_left hS]
    refine Finset.prod_eq_one fun i hi => ?_
    have hx : x i = true := mem_support.mp (hS hi)
    simp [hx]
  · rw [ite_eq_right hS]
    rw [Finset.not_subset] at hS
    rcases hS with ⟨i, hiS, hiNot⟩
    have hx : x i = false := by
      cases h : x i
      · rfl
      · exact False.elim (hiNot (mem_support.mpr h))
    refine Finset.prod_eq_zero hiS ?_
    simp [hx]

/-- `anfPoly p` evaluates to `p` on every input of the Boolean cube. -/
theorem eval_anfPoly {n : ℕ} (p : (Fin n → Bool) → ZMod 2) (x : Fin n → Bool) :
    MvPolynomial.eval (boolToZMod2 x) (anfPoly p) = p x := by
  unfold anfPoly
  rw [map_sum]
  have hsum :
      (∑ S : Finset (Fin n),
        MvPolynomial.eval (boolToZMod2 x)
          (MvPolynomial.C (anfCoeff p S) * ∏ i ∈ S, MvPolynomial.X i)) =
        evalMultilinear (anfCoeff p) x := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_mul, MvPolynomial.eval_C, eval_prod_X_boolToZMod2]
  rw [hsum, evalMultilinear_anfCoeff]

lemma polyDeg_le_iff {n : ℕ} (p : (Fin n → Bool) → ZMod 2) (d : ℕ) :
    polyDeg p ≤ d ↔ ∀ S : Finset (Fin n), d < S.card → anfCoeff p S = 0 := by
  unfold polyDeg
  rw [Finset.sup_le_iff]
  constructor
  · intro h S hS
    by_contra hne
    have hle := h S (by simp [hne])
    omega
  · intro h S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    by_contra hlt
    exact hS (h S (Nat.lt_of_not_ge hlt))

lemma totalDegree_prod_X {n : ℕ} (S : Finset (Fin n)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc
      (MvPolynomial.X a * ∏ i ∈ s, MvPolynomial.X i).totalDegree
          ≤ (MvPolynomial.X a : MvPolynomial (Fin n) (ZMod 2)).totalDegree +
              (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + s.card := by
            have hx : (MvPolynomial.X a : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 := by
              rw [MvPolynomial.totalDegree_X]
            omega
      _ = s.card + 1 := by omega

lemma totalDegree_anfPoly_le {n : ℕ} (p : (Fin n → Bool) → ZMod 2) :
    (anfPoly p).totalDegree ≤ polyDeg p := by
  unfold anfPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro S _
  by_cases h0 : anfCoeff p S = 0
  · simp [h0]
  · calc
      (MvPolynomial.C (anfCoeff p S) * ∏ i ∈ S, MvPolynomial.X i).totalDegree
          ≤ (MvPolynomial.C (anfCoeff p S)).totalDegree +
              (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + S.card := by
            rw [MvPolynomial.totalDegree_C]
            exact Nat.add_le_add_left (totalDegree_prod_X S) 0
      _ = S.card := Nat.zero_add _
      _ ≤ polyDeg p := by
            unfold polyDeg
            exact Finset.le_sup (f := Finset.card) (by simp [h0])

lemma eval_monomial_boolToZMod2 {n : ℕ} (m : Fin n →₀ ℕ) (a : ZMod 2) (x : Fin n → Bool) :
    MvPolynomial.eval (boolToZMod2 x) (MvPolynomial.monomial m a) =
      a * (if m.support ⊆ support x then 1 else 0) := by
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod]
  by_cases hS : m.support ⊆ support x
  · rw [ite_eq_left hS]
    refine Finset.prod_eq_one fun i hi => ?_
    have hx : x i = true := mem_support.mp (hS hi)
    simp [boolToZMod2, hx]
  · rw [ite_eq_right hS]
    rw [Finset.not_subset] at hS
    rcases hS with ⟨i, hiS, hiNot⟩
    have hx : x i = false := by
      cases h : x i
      · rfl
      · exact False.elim (hiNot (mem_support.mpr h))
    have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hiS
    refine Finset.prod_eq_zero hiS ?_
    simp [boolToZMod2, hx, zero_pow hmi]

/-- Equivalence between multilinear degree `polyDeg p <= d` and representability by an arbitrary
multivariate polynomial over `ZMod 2` of `totalDegree <= d`. -/
theorem polyDeg_le_iff_exists_mvPolynomial {n : ℕ} (p : (Fin n → Bool) → ZMod 2) (d : ℕ) :
    polyDeg p ≤ d ↔
      ∃ f : MvPolynomial (Fin n) (ZMod 2),
        f.totalDegree ≤ d ∧ ∀ x : Fin n → Bool, MvPolynomial.eval (boolToZMod2 x) f = p x := by
  constructor
  · intro hdeg
    exact ⟨anfPoly p, (totalDegree_anfPoly_le p).trans hdeg, eval_anfPoly p⟩
  · rintro ⟨f, hdeg, heval⟩
    let c : Finset (Fin n) → ZMod 2 :=
      fun S => ∑ m ∈ f.support.filter (fun m => m.support = S), f.coeff m
    have hc_eval : ∀ x : Fin n → Bool, evalMultilinear c x = p x := by
      intro x
      rw [← heval x]
      conv_rhs => rw [f.as_sum]
      rw [map_sum]
      trans ∑ m ∈ f.support, f.coeff m * (if m.support ⊆ support x then 1 else 0)
      · unfold evalMultilinear c
        simp_rw [Finset.sum_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin n →₀ ℕ => m.support)
          (s := f.support) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun S _ => ?_
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_filter] at hm
        rw [hm.2]
      · refine Finset.sum_congr rfl fun m _ => ?_
        exact (eval_monomial_boolToZMod2 m (f.coeff m) x).symm
    have hcoeff : ∀ S : Finset (Fin n), anfCoeff p S = c S := by
      intro S
      have hp : p = evalMultilinear c := funext fun x => (hc_eval x).symm
      rw [hp, anfCoeff_evalMultilinear]
    rw [polyDeg_le_iff]
    intro S hS
    rw [hcoeff S]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_filter] at hm
    have hcard_le : m.support.card ≤ m.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      calc
        m.support.card = ∑ _i ∈ m.support, 1 := by simp
        _ ≤ ∑ i ∈ m.support, m i := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
              omega
    have hsum_le : m.sum (fun _ e => e) ≤ f.totalDegree :=
      MvPolynomial.le_totalDegree hm.1
    rw [hm.2] at hcard_le
    omega

/-- Truth-table parity predicate: an even number of inputs evaluate to `1`. -/
def IsEvenTable {n : ℕ} (p : (Fin n → Bool) → ZMod 2) : Prop :=
  Even (Finset.univ.filter (fun x : Fin n → Bool => p x = 1)).card

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma isEvenTable_iff_sum_eq_zero {n : ℕ} (p : (Fin n → Bool) → ZMod 2) :
    IsEvenTable p ↔ ∑ x : Fin n → Bool, p x = 0 := by
  have hsum : (∑ x : Fin n → Bool, p x) =
      ((Finset.univ.filter (fun x : Fin n → Bool => p x = 1)).card : ZMod 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => p x = 1)]
    have h0 : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬p x = 1), p x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases zmod2_eq_zero_or_one (p x) with h | h
      · exact h
      · exact False.elim (hx h)
    rw [h0, add_zero]
    trans ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool => p x = 1), (1 : ZMod 2)
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx
    · simp
  rw [hsum, IsEvenTable, ZMod.natCast_eq_zero_iff_even]

lemma anfCoeff_univ {n : ℕ} (p : (Fin n → Bool) → ZMod 2) :
    anfCoeff p Finset.univ = ∑ x : Fin n → Bool, p x := by
  unfold anfCoeff
  simp

lemma polyDeg_le_pred_iff_anfCoeff_univ {n : ℕ} (hn : 1 ≤ n) (p : (Fin n → Bool) → ZMod 2) :
    polyDeg p ≤ n - 1 ↔ anfCoeff p Finset.univ = 0 := by
  rw [polyDeg_le_iff]
  constructor
  · intro h
    apply h Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro h S hS
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hcard : S.card = n := by omega
    have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    simpa [hEq] using h

/-- Section 2 parity characterization: degree `<= n - 1` is equivalent to an even truth table. -/
theorem polyDeg_le_pred_iff_isEvenTable {n : ℕ} (hn : 1 ≤ n) (p : (Fin n → Bool) → ZMod 2) :
    polyDeg p ≤ n - 1 ↔ IsEvenTable p := by
  rw [polyDeg_le_pred_iff_anfCoeff_univ hn, anfCoeff_univ, isEvenTable_iff_sum_eq_zero]

lemma isEvenTable_add_const {n : ℕ} (hn : 1 ≤ n) (p : (Fin n → Bool) → ZMod 2) (b : ZMod 2) :
    IsEvenTable (fun x => p x + b) ↔ IsEvenTable p := by
  rw [isEvenTable_iff_sum_eq_zero, isEvenTable_iff_sum_eq_zero]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have h2pow : ((2 ^ n : ℕ) : ZMod 2) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    simpa [h2] using congrArg (fun t : ZMod 2 => t ^ n) h2 |>.trans (zero_pow (by omega))
  simp [h2pow]

lemma isEvenTable_compCube {n : ℕ} (p : (Fin n → Bool) → ZMod 2) :
    IsEvenTable (fun x => p (compCube x)) ↔ IsEvenTable p := by
  rw [isEvenTable_iff_sum_eq_zero, isEvenTable_iff_sum_eq_zero]
  have hsum : (∑ x : Fin n → Bool, p (compCube x)) = ∑ x : Fin n → Bool, p x :=
    Fintype.sum_equiv (compCubeEquiv n) _ _ fun _ => rfl
  rw [hsum]

lemma anfCoeff_add {n : ℕ} (p q : (Fin n → Bool) → ZMod 2) (S : Finset (Fin n)) :
    anfCoeff (fun x => p x + q x) S = anfCoeff p S + anfCoeff q S := by
  unfold anfCoeff
  rw [Finset.sum_add_distrib]

lemma anfCoeff_const {n : ℕ} (c : ZMod 2) (S : Finset (Fin n)) (hS : 1 ≤ S.card) :
    anfCoeff (fun _ => c) S = 0 := by
  unfold anfCoeff
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : Fin n → Bool => support x ⊆ S)).card = 2 ^ S.card := by
    have hbij :
        (Finset.univ.filter (fun x : Fin n → Bool => support x ⊆ S)).card = S.powerset.card := by
      refine Finset.card_bij (fun x _ => support x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_powerset.mpr hx
      · intro x₁ _ x₂ _ hEq
        exact (supportEquiv n).injective hEq
      · intro T hT
        exact ⟨indicator T, by simp [Finset.mem_powerset.mp hT], support_indicator T⟩
    rw [hbij, Finset.card_powerset]
  rw [hcard]
  have h2pow : ((2 ^ S.card : ℕ) : ZMod 2) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [h2, zero_pow (by omega)]
  rw [h2pow, zero_mul]

lemma anfCoeff_singleton {n : ℕ} (a : Fin n → Bool) (S : Finset (Fin n)) :
    anfCoeff (fun x => if x = a then 1 else 0) S = if support a ⊆ S then 1 else 0 := by
  unfold anfCoeff
  by_cases ha : support a ⊆ S
  · rw [ite_eq_left ha]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa
      simp [hxa]
    · intro hnot
      simp [ha] at hnot
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hne : x ≠ a := fun h => ha (h ▸ hx)
    simp [hne]

lemma anfCoeff_erase_of_isSymmetric {n : ℕ} {p : (Fin n → Bool) → ZMod 2}
    (hp : IsSymmetric p) (i j : Fin n) :
    anfCoeff p (Finset.univ.erase i) = anfCoeff p (Finset.univ.erase j) := by
  unfold anfCoeff
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  refine Finset.sum_bij (fun x _ => x ∘ σ) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro k hk
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ k⟩
    intro hkj
    rw [hkj] at hk
    have h1 : (x ∘ σ) j = true := mem_support.mp hk
    dsimp only [Function.comp] at h1
    have h2 : σ j = i := Equiv.swap_apply_right i j
    rw [h2] at h1
    have hmem : i ∈ Finset.univ.erase i := hx (mem_support.mpr h1)
    simp at hmem
  · intro x₁ _ x₂ _ hEq
    funext k
    have h := congrFun hEq (σ.symm k)
    simpa [Function.comp] using h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y ∘ σ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro k hk
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ k⟩
      intro hki
      rw [hki] at hk
      have h1 : (y ∘ σ) i = true := mem_support.mp hk
      dsimp only [Function.comp] at h1
      have h2 : σ i = j := Equiv.swap_apply_left i j
      rw [h2] at h1
      have hmem : j ∈ Finset.univ.erase j := hy (mem_support.mpr h1)
      simp at hmem
    · funext k
      simp [Function.comp, σ]
  · intro x _
    exact (hp σ x).symm

lemma polyDeg_eq_pred_of_anfCoeff_erase_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {p : (Fin n → Bool) → ZMod 2} (heven : IsEvenTable p)
    (i : Fin n) (hi : anfCoeff p (Finset.univ.erase i) ≠ 0) :
    polyDeg p = n - 1 := by
  apply le_antisymm
  · exact (polyDeg_le_pred_iff_isEvenTable hn p).mpr heven
  · have hle : (Finset.univ.erase i).card ≤ polyDeg p := by
      unfold polyDeg
      exact Finset.le_sup (f := Finset.card) (by simp [hi])
    have hcard : (Finset.univ.erase i).card = n - 1 := by
      simp [Finset.card_erase_of_mem]
    omega

end MobiusAndDegree

section Correlation

/-- The primitive fifth root of unity `z = exp(2 * pi * i / 5)`. -/
noncomputable def zeta5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

/-- The sign `(-1)^{b}` for `b : ZMod 2`. -/
def signZ2 (b : ZMod 2) : ℂ :=
  (-1 : ℂ) ^ b.val

@[simp]
lemma signZ2_zero : signZ2 0 = 1 := by
  simp [signZ2]

@[simp]
lemma signZ2_one : signZ2 1 = -1 := by
  have h : (1 : ZMod 2).val = 1 := rfl
  simp [signZ2, h]

lemma signZ2_add_one (b : ZMod 2) : signZ2 (b + 1) = -signZ2 b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11]

lemma norm_signZ2 (b : ZMod 2) : ‖signZ2 b‖ = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

lemma norm_zeta5 : ‖zeta5‖ = 1 := by
  unfold zeta5
  have h : (2 * Real.pi * Complex.I / 5 : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Exponential sum `Q(p) = sum_x (-1)^{p(x)} z^{|x|}`. -/
noncomputable def Qsum {n : ℕ} (p : (Fin n → Bool) → ZMod 2) : ℂ :=
  ∑ x : Fin n → Bool, signZ2 (p x) * zeta5 ^ weight x

/-- Complex mod-five correlation `C(p) = 2^{-n} |Q(p)|`. -/
noncomputable def correlation {n : ℕ} (p : (Fin n → Bool) → ZMod 2) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ‖Qsum p‖

lemma Qsum_add_one {n : ℕ} (p : (Fin n → Bool) → ZMod 2) :
    Qsum (fun x => p x + 1) = -Qsum p := by
  unfold Qsum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [signZ2_add_one, neg_mul]

lemma norm_Qsum_add_one {n : ℕ} (p : (Fin n → Bool) → ZMod 2) :
    ‖Qsum (fun x => p x + 1)‖ = ‖Qsum p‖ := by
  rw [Qsum_add_one, norm_neg]

lemma correlation_add_one {n : ℕ} (p : (Fin n → Bool) → ZMod 2) :
    correlation (fun x => p x + 1) = correlation p := by
  simp [correlation, norm_Qsum_add_one]

lemma correlation_le_iff_norm_Qsum_le {n : ℕ} (p q : (Fin n → Bool) → ZMod 2) :
    correlation p ≤ correlation q ↔ ‖Qsum p‖ ≤ ‖Qsum q‖ := by
  unfold correlation
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  exact mul_le_mul_iff_right₀ hpos

lemma correlation_lt_iff_norm_Qsum_lt {n : ℕ} (p q : (Fin n → Bool) → ZMod 2) :
    correlation p < correlation q ↔ ‖Qsum p‖ < ‖Qsum q‖ := by
  unfold correlation
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  exact mul_lt_mul_iff_right₀ hpos

lemma norm_Qsum_le {n : ℕ} (p : (Fin n → Bool) → ZMod 2) :
    ‖Qsum p‖ ≤ (2 : ℝ) ^ n := by
  unfold Qsum
  calc
    ‖∑ x : Fin n → Bool, signZ2 (p x) * zeta5 ^ weight x‖
        ≤ ∑ x : Fin n → Bool, ‖signZ2 (p x) * zeta5 ^ weight x‖ := norm_sum_le _ _
    _ = ∑ _x : Fin n → Bool, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [norm_mul, norm_signZ2, norm_pow, norm_zeta5, one_pow, mul_one]
    _ = (2 : ℝ) ^ n := by
          simp [Fintype.card_bool, Fintype.card_fin]

/-- Generic generating function identity `sum_{x in {0,1}^n} w^{|x|} = (1 + w)^n`. -/
lemma sum_pow_weight {n : ℕ} (w : ℂ) :
    (∑ x : Fin n → Bool, w ^ weight x) = (1 + w) ^ n := by
  have hprod :
      (1 + w) ^ n = ∏ _i : Fin n, (∑ b : Bool, if b then w else (1 : ℂ)) := by
    simp [add_comm]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : (∏ i : Fin n, if x i then w else (1 : ℂ)) =
      ∏ i ∈ support x, w := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => x i = true)]
    have htrue : (∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
        if x i then w else (1 : ℂ)) = ∏ _i ∈ support x, w := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hxi : x i = true := mem_support.mp hi
      simp [hxi]
    have hfalse : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬x i = true),
        if x i then w else (1 : ℂ)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h : x i
      · simp
      · exact False.elim (hi h)
    rw [htrue, hfalse, mul_one]
  rw [h1, Finset.prod_const, weight]

lemma Qsum_zero_eq_pow (n : ℕ) :
    Qsum (fun _ : Fin n → Bool => (0 : ZMod 2)) = (1 + zeta5) ^ n := by
  unfold Qsum
  simp [sum_pow_weight]

end Correlation

/-- The explicit asymmetric maximizer `p_a(x) = 1_{|x| mod 5 in {0, 1}} + 1_{x = a}` over `ZMod 2`. -/
def pWitness {n : ℕ} (a : Fin n → Bool) (x : Fin n → Bool) : ZMod 2 :=
  (if ((weight x : ℕ) : ZMod 5) ∈ ({0, 1} : Finset (ZMod 5)) then 1 else 0) +
    (if x = a then 1 else 0)

/-- The four exact maximizer forms generated by `p_a` (`|a| ≡ 2 (mod 5)`) under adding the
constant `1` and complementing all input bits. -/
def IsMaximizerForm {n : ℕ} (p : (Fin n → Bool) → ZMod 2) : Prop :=
  ∃ a : Fin n → Bool, ((weight a : ℕ) : ZMod 5) = 2 ∧
    (p = pWitness a ∨
     p = (fun x => pWitness a x + 1) ∨
     p = (fun x => pWitness a (compCube x)) ∨
     p = (fun x => pWitness a (compCube x) + 1))

end IvanovViola
