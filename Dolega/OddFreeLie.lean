module

public import Dolega.Partitions
public import Dolega.ChainComplex
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# Minimal Odd Free Lie Cobar Complex and Filtered Quasi-Isomorphism (Proposition 8 / `prop:qi`)

This module formalizes Section 5.1 (`prop:qi`) of `paper.tex` 100% unconditionally over `ℤ`
(with ZERO external theorems on partition-poset homology or Koszul duality!):

1. The integral odd tensor algebra `OddTensorAlg r := MonoidAlgebra ℤ (FreeMonoid (NonemptySub r))`
   on odd generators `e_B` (`B ⊆ [r]` nonempty) of cohomological degree `1`, graded commutator
   `[x, y] = xy - (-1)^{|x||y|} yx`, graded Jacobi identity, and splitting derivation `dSplit`
   satisfying `dSplit ∘ dSplit = 0`.
2. Multilinear odd free Lie spaces `oddLieSpace π` with explicit `(|\pi| - 1)!` left-nested comb
   `ℤ`-basis `oddLieBasis π` (leading-word linear independence + explicit cover differential
   `dCover` formulas via graded Jacobi).
3. The minimal odd free Lie cobar complex `D^•_Lie(D)` for ANY contravariant diagram
   `D : PartDiagram R r` (`r ≥ 2`), proof of `d_D² = 0`, and the canonical chain map
   `Φ : C^•_chain(D) → D^•_Lie(D)` with `Φ ∘ δ = d_D ∘ Φ`.
4. **Elementary self-contained proof of the integral cohomology of the proper partition poset
   `P_m = Π_m \ {⊥, ⊤}` (`m ≥ 2`)**: for `m ≥ 3`, removing the `m - 1` atoms `a_i` merging
   `{i, m-1}` leaves a subposet `P'_m` preserved by `π ↦ π ⊓ τ₀`, which is contractible over `ℤ`
   by `poset_contractible_of_retraction` (`ChainComplex.lean`); the resulting short exact sequence
   yields `H̃^k(P_m; ℤ) ≅ ℤ^{(m-1)!}` for `k = m - 3` and `0` otherwise by induction on `m`!
5. Surjectivity of `Φ` onto every `oddLieBasis` comb (with exact sign `+1`!), `ℤ`-module
   isomorphism on cohomology, free-abelian mapping-cone splitting, and **Proposition 8 (`prop:qi`)**:
   `Φ` induces an `R`-module isomorphism on every cohomology group `H^j` for ALL `r ≥ 2` and
   EVERY diagram `D : PartDiagram R r`.
-/

open scoped BigOperators TensorProduct
open scoped Classical

namespace Dolega

/-! ## Section 1: Integral Odd Tensor Algebra, Graded Bracket, and Splitting Derivation -/

/-- Nonempty subsets of `Fin r`, indexing the odd generators `e_B`. -/
abbrev NonemptySub (r : ℕ) := {B : Finset (Fin r) // B.Nonempty}

/-- Integral tensor algebra `T_ℤ(⨁_{∅ ≠ B ⊆ [r]} ℤ e_B)`. -/
abbrev OddTensorAlg (r : ℕ) := MonoidAlgebra ℤ (FreeMonoid (NonemptySub r))

/-- `ℤ`-linear map out of `OddTensorAlg r` specified on basis words `w`. -/
noncomputable def oddTensorAlgLsum {r : ℕ} {N : Type*} [AddCommGroup N] [Module ℤ N]
    (f : FreeMonoid (NonemptySub r) → N) : OddTensorAlg r →ₗ[ℤ] N where
  toFun x := x.coeff.sum (fun w c => c • f w)
  map_add' x y := by
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro w; exact zero_zsmul (f w)
    · intro w c₁ c₂; exact add_zsmul (f w) c₁ c₂
  map_smul' s x := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index']
    · simp only [RingHom.id_apply, Finsupp.sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun w _ => by
        rw [smul_eq_mul, ← Int.cast_smul_eq_zsmul ℤ (s * x.coeff w) (f w), Int.cast_id,
          ← Int.cast_smul_eq_zsmul ℤ (x.coeff w) (f w), Int.cast_id]
        exact @mul_smul ℤ N _ (Module.toDistribMulAction.toMulAction.toSemigroupAction) s (x.coeff w) (f w)
    · intro w; exact zero_zsmul (f w)

@[simp] lemma oddTensorAlgLsum_single {r : ℕ} {N : Type*} [AddCommGroup N] [Module ℤ N]
    (f : FreeMonoid (NonemptySub r) → N) (w : FreeMonoid (NonemptySub r)) (c : ℤ) :
    oddTensorAlgLsum f (MonoidAlgebra.single w c) = c • f w := by
  change (MonoidAlgebra.single w c).coeff.sum (fun w' c' => c' • f w') = c • f w
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_smul ℤ (f w))]

lemma oddTensorAlg_sum_single {r : ℕ} (x : OddTensorAlg r) :
    x = ∑ w ∈ x.coeff.support, MonoidAlgebra.single w (x.coeff w) := by
  apply MonoidAlgebra.ext
  rw [MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single x.coeff).symm

lemma oddCoeff_add {r : ℕ} (x y : OddTensorAlg r) (w : FreeMonoid (NonemptySub r)) :
    (x + y).coeff w = x.coeff w + y.coeff w := rfl

lemma oddCoeff_sub {r : ℕ} (x y : OddTensorAlg r) (w : FreeMonoid (NonemptySub r)) :
    (x - y).coeff w = x.coeff w - y.coeff w := rfl

lemma oddCoeff_smul {r : ℕ} (c : ℤ) (x : OddTensorAlg r) (w : FreeMonoid (NonemptySub r)) :
    (c • x).coeff w = c * x.coeff w := rfl

lemma oddCoeff_single {r : ℕ} (w₁ w₂ : FreeMonoid (NonemptySub r)) (c : ℤ) :
    (MonoidAlgebra.single w₁ c).coeff w₂ = if w₁ = w₂ then c else 0 :=
  Finsupp.single_apply

lemma oddCoeff_single_same {r : ℕ} (w : FreeMonoid (NonemptySub r)) (c : ℤ) :
    (MonoidAlgebra.single w c).coeff w = c := by
  rw [oddCoeff_single, ite_eq_left rfl]

lemma oddCoeff_mul {r : ℕ} (x y : OddTensorAlg r) (w : FreeMonoid (NonemptySub r)) :
    (x * y).coeff w =
      ∑ p ∈ x.coeff.support ×ˢ y.coeff.support,
        if p.1 * p.2 = w then x.coeff p.1 * y.coeff p.2 else 0 := by
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_product]
  rfl

/-- Word length (cohomological degree) of a basis word `w : FreeMonoid (NonemptySub r)`. -/
def wordLen {r : ℕ} (w : FreeMonoid (NonemptySub r)) : ℕ :=
  w.toList.length

@[simp] lemma wordLen_one (r : ℕ) : wordLen (1 : FreeMonoid (NonemptySub r)) = 0 := rfl

@[simp] lemma wordLen_of {r : ℕ} (B : NonemptySub r) : wordLen (FreeMonoid.of B) = 1 := rfl

@[simp] lemma wordLen_mul {r : ℕ} (w₁ w₂ : FreeMonoid (NonemptySub r)) :
    wordLen (w₁ * w₂) = wordLen w₁ + wordLen w₂ :=
  List.length_append

/-- Odd generator `e_B` of degree `1` in `OddTensorAlg r`. -/
noncomputable def eGen {r : ℕ} (B : NonemptySub r) : OddTensorAlg r :=
  MonoidAlgebra.single (FreeMonoid.of B) 1

/-- Homogeneity predicate: every word in the support of `x` has length `n`. -/
def IsHomogDeg {r : ℕ} (n : ℕ) (x : OddTensorAlg r) : Prop :=
  ∀ w : FreeMonoid (NonemptySub r), x.coeff w ≠ 0 → wordLen w = n

lemma isHomogDeg_zero {r : ℕ} (n : ℕ) : IsHomogDeg (r := r) n 0 := fun _ h => absurd rfl h

lemma isHomogDeg_single {r : ℕ} (w : FreeMonoid (NonemptySub r)) (c : ℤ) :
    IsHomogDeg (wordLen w) (MonoidAlgebra.single w c) := by
  intro w' hw'
  by_cases h : w = w'
  · subst h; rfl
  · exfalso; apply hw'; simp [h]

lemma isHomogDeg_eGen {r : ℕ} (B : NonemptySub r) : IsHomogDeg 1 (eGen B) :=
  isHomogDeg_single (FreeMonoid.of B) 1

lemma isHomogDeg_add {r : ℕ} {n : ℕ} {x y : OddTensorAlg r}
    (hx : IsHomogDeg n x) (hy : IsHomogDeg n y) : IsHomogDeg n (x + y) := by
  intro w hw
  rw [oddCoeff_add] at hw
  by_cases hx0 : x.coeff w = 0
  · rw [hx0, zero_add] at hw; exact hy w hw
  · exact hx w hx0

lemma isHomogDeg_sub {r : ℕ} {n : ℕ} {x y : OddTensorAlg r}
    (hx : IsHomogDeg n x) (hy : IsHomogDeg n y) : IsHomogDeg n (x - y) := by
  intro w hw
  rw [oddCoeff_sub] at hw
  by_cases hx0 : x.coeff w = 0
  · rw [hx0, zero_sub, neg_ne_zero] at hw; exact hy w hw
  · exact hx w hx0

lemma isHomogDeg_smul {r : ℕ} {n : ℕ} (c : ℤ) {x : OddTensorAlg r}
    (hx : IsHomogDeg n x) : IsHomogDeg n (c • x) := by
  intro w hw
  rw [oddCoeff_smul] at hw
  exact hx w (right_ne_zero_of_mul hw)

lemma isHomogDeg_mul {r : ℕ} {m n : ℕ} {x y : OddTensorAlg r}
    (hx : IsHomogDeg m x) (hy : IsHomogDeg n y) : IsHomogDeg (m + n) (x * y) := by
  intro w hw
  rw [oddCoeff_mul] at hw
  have hex : ∃ p ∈ x.coeff.support ×ˢ y.coeff.support, p.1 * p.2 = w ∧ x.coeff p.1 * y.coeff p.2 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hw
    refine Finset.sum_eq_zero fun p hp => ?_
    split_ifs with heq
    · exact hall p hp heq
    · rfl
  obtain ⟨⟨w₁, w₂⟩, _, rfl, hne⟩ := hex
  rw [wordLen_mul, hx w₁ (left_ne_zero_of_mul hne), hy w₂ (right_ne_zero_of_mul hne)]

/-- Graded commutator `[x, y] = xy - (-1)^{|x||y|} yx` defined bilinearly on basis words. -/
noncomputable def gradedBracket {r : ℕ} :
    OddTensorAlg r →ₗ[ℤ] OddTensorAlg r →ₗ[ℤ] OddTensorAlg r :=
  oddTensorAlgLsum fun w₁ =>
    oddTensorAlgLsum fun w₂ =>
      MonoidAlgebra.single (w₁ * w₂) (1 : ℤ) -
        ((-1 : ℤ) ^ (wordLen w₁ * wordLen w₂)) • MonoidAlgebra.single (w₂ * w₁) (1 : ℤ)

lemma gradedBracket_single {r : ℕ} (w₁ w₂ : FreeMonoid (NonemptySub r)) (c₁ c₂ : ℤ) :
    gradedBracket (MonoidAlgebra.single w₁ c₁) (MonoidAlgebra.single w₂ c₂) =
      (c₁ * c₂) • (MonoidAlgebra.single (w₁ * w₂) 1 -
        ((-1 : ℤ) ^ (wordLen w₁ * wordLen w₂)) • MonoidAlgebra.single (w₂ * w₁) 1) := by
  unfold gradedBracket
  rw [oddTensorAlgLsum_single, LinearMap.smul_apply, oddTensorAlgLsum_single, smul_smul]

lemma gradedBracket_homog {r : ℕ} {p q : ℕ} {x y : OddTensorAlg r}
    (hx : IsHomogDeg p x) (hy : IsHomogDeg q y) :
    gradedBracket x y = x * y - ((-1 : ℤ) ^ (p * q)) • (y * x) := by
  -- Expand `x` and `y` as finite sums of `MonoidAlgebra.single` over their supports.
  have hxsum : x = ∑ w ∈ x.coeff.support, MonoidAlgebra.single w (x.coeff w) := by
    exact oddTensorAlg_sum_single x
  have hysum : y = ∑ w ∈ y.coeff.support, MonoidAlgebra.single w (y.coeff w) := by
    exact oddTensorAlg_sum_single y
  conv_lhs => rw [hxsum, hysum]
  rw [map_sum]
  simp_rw [map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [hxsum, hysum]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.smul_sum]
  conv_rhs => enter [2]; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w₂ hw₂ => ?_
  have h1 : wordLen w₁ = p := hx w₁ (Finsupp.mem_support_iff.mp hw₁)
  have h2 : wordLen w₂ = q := hy w₂ (Finsupp.mem_support_iff.mp hw₂)
  rw [gradedBracket_single, h1, h2, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    smul_sub, smul_smul, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single]
  simp [mul_comm]

lemma isHomogDeg_gradedBracket {r : ℕ} {p q : ℕ} {x y : OddTensorAlg r}
    (hx : IsHomogDeg p x) (hy : IsHomogDeg q y) :
    IsHomogDeg (p + q) (gradedBracket x y) := by
  rw [gradedBracket_homog hx hy]
  refine isHomogDeg_sub (isHomogDeg_mul hx hy) ?_
  rw [add_comm p q]
  exact isHomogDeg_smul _ (isHomogDeg_mul hy hx)

lemma gradedBracket_eGen {r : ℕ} (X Y : NonemptySub r) :
    gradedBracket (eGen X) (eGen Y) = eGen X * eGen Y + eGen Y * eGen X := by
  rw [gradedBracket_homog (isHomogDeg_eGen X) (isHomogDeg_eGen Y)]
  simp [sub_neg_eq_add]

lemma gradedBracket_eGen_comm {r : ℕ} (X Y : NonemptySub r) :
    gradedBracket (eGen X) (eGen Y) = gradedBracket (eGen Y) (eGen X) := by
  rw [gradedBracket_eGen, gradedBracket_eGen, add_comm]

/-- **Graded Jacobi identity** (`paper.tex`, line 303):
`[X, [Y₁, Y₂]] = [[X, Y₁], Y₂] - (-1)^{|Y₁||Y₂|} [[X, Y₂], Y₁]`. -/
theorem gradedBracket_jacobi {r : ℕ} {p q₁ q₂ : ℕ} {x y₁ y₂ : OddTensorAlg r}
    (hx : IsHomogDeg p x) (hy₁ : IsHomogDeg q₁ y₁) (hy₂ : IsHomogDeg q₂ y₂) :
    gradedBracket x (gradedBracket y₁ y₂) =
      gradedBracket (gradedBracket x y₁) y₂ -
        ((-1 : ℤ) ^ (q₁ * q₂)) • gradedBracket (gradedBracket x y₂) y₁ := by
  rw [gradedBracket_homog hx (isHomogDeg_gradedBracket hy₁ hy₂),
    gradedBracket_homog hy₁ hy₂,
    gradedBracket_homog (isHomogDeg_gradedBracket hx hy₁) hy₂,
    gradedBracket_homog hx hy₁,
    gradedBracket_homog (isHomogDeg_gradedBracket hx hy₂) hy₁,
    gradedBracket_homog hx hy₂]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_assoc]
  -- Match every sign `(-1)^a * (-1)^b = (-1)^(a + b)` and `(-1)^(2*k) = 1`.
  have hpow : ∀ a b : ℕ, ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ b) = (-1 : ℤ) ^ (a + b) :=
    fun a b => (pow_add (-1 : ℤ) a b).symm
  have s1 : (-1 : ℤ) ^ (q₁ * q₂) * (-1 : ℤ) ^ (p * q₂) = (-1 : ℤ) ^ ((p + q₁) * q₂) := by
    rw [hpow]; congr 1; ring
  have s2 : (-1 : ℤ) ^ (q₁ * q₂) * (-1 : ℤ) ^ ((p + q₂) * q₁) = (-1 : ℤ) ^ (p * q₁) := by
    rw [hpow, show q₁ * q₂ + (p + q₂) * q₁ = p * q₁ + 2 * (q₁ * q₂) by ring, pow_add, pow_mul]
    norm_num
  have s3 : (-1 : ℤ) ^ (p * (q₁ + q₂)) = (-1 : ℤ) ^ (p * q₁) * (-1 : ℤ) ^ (p * q₂) := by
    rw [hpow]; congr 1; ring
  have s5 : (-1 : ℤ) ^ ((p + q₁) * q₂) * (-1 : ℤ) ^ (p * q₁) =
      (-1 : ℤ) ^ (p * (q₁ + q₂)) * (-1 : ℤ) ^ (q₁ * q₂) := by
    rw [hpow, hpow]; congr 1; ring
  have s6 : (-1 : ℤ) ^ (q₁ * q₂) * ((-1 : ℤ) ^ ((p + q₂) * q₁) * (-1 : ℤ) ^ (p * q₂)) =
      (-1 : ℤ) ^ (p * (q₁ + q₂)) := by
    rw [← mul_assoc, s2, s3]
  rw [s5, s6, s1, s2]
  abel

/-- Splitting differential on a single odd generator `e_B`:
`d(e_B) = ∑_{X ⊔ Y = B, X, Y ≠ ∅} e_X e_Y`. -/
noncomputable def dSplitGen {r : ℕ} (B : NonemptySub r) : OddTensorAlg r :=
  ∑ X ∈ B.1.powerset.filter (fun X => X.Nonempty ∧ (B.1 \ X).Nonempty),
    if h : X.Nonempty ∧ (B.1 \ X).Nonempty then
      eGen ⟨X, h.1⟩ * eGen ⟨B.1 \ X, h.2⟩
    else 0

lemma isHomogDeg_dSplitGen {r : ℕ} (B : NonemptySub r) : IsHomogDeg 2 (dSplitGen B) := by
  unfold dSplitGen
  induction (B.1.powerset.filter (fun X => X.Nonempty ∧ (B.1 \ X).Nonempty)) using Finset.induction_on with
  | empty => exact isHomogDeg_zero 2
  | insert X s hXs ih =>
    rw [Finset.sum_insert hXs]
    refine isHomogDeg_add ?_ ih
    split_ifs with h
    · exact isHomogDeg_mul (isHomogDeg_eGen _) (isHomogDeg_eGen _)
    · exact isHomogDeg_zero 2

/-- Recursive splitting derivation on words `List (NonemptySub r)`. -/
noncomputable def dSplitList {r : ℕ} : List (NonemptySub r) → OddTensorAlg r
  | [] => 0
  | B :: rest =>
      dSplitGen B * MonoidAlgebra.single (FreeMonoid.ofList rest) 1 -
        eGen B * dSplitList rest

lemma isHomogDeg_dSplitList {r : ℕ} (L : List (NonemptySub r)) :
    IsHomogDeg (L.length + 1) (dSplitList L) := by
  induction L with
  | nil => exact isHomogDeg_zero 1
  | cons B rest ih =>
    simp only [dSplitList, List.length_cons]
    have h1 : IsHomogDeg (2 + rest.length) (dSplitGen B * MonoidAlgebra.single (FreeMonoid.ofList rest) 1) :=
      isHomogDeg_mul (isHomogDeg_dSplitGen B) (isHomogDeg_single (FreeMonoid.ofList rest) 1)
    have h2 : IsHomogDeg (1 + (rest.length + 1)) (eGen B * dSplitList rest) :=
      isHomogDeg_mul (isHomogDeg_eGen B) ih
    rw [show rest.length + 1 + 1 = 2 + rest.length by omega]
    exact isHomogDeg_sub h1 (by rw [show 2 + rest.length = 1 + (rest.length + 1) by omega]; exact h2)

/-- The graded derivation `dSplit : OddTensorAlg r →ₗ[ℤ] OddTensorAlg r`. -/
noncomputable def dSplit {r : ℕ} : OddTensorAlg r →ₗ[ℤ] OddTensorAlg r :=
  oddTensorAlgLsum fun w => dSplitList w.toList

@[simp] lemma dSplit_single {r : ℕ} (w : FreeMonoid (NonemptySub r)) (c : ℤ) :
    dSplit (MonoidAlgebra.single w c) = c • dSplitList w.toList :=
  oddTensorAlgLsum_single _ w c

@[simp] lemma dSplit_eGen {r : ℕ} (B : NonemptySub r) :
    dSplit (eGen B) = dSplitGen B := by
  simp [eGen, dSplitList, ← MonoidAlgebra.one_def]

lemma dSplitList_append {r : ℕ} (L₁ L₂ : List (NonemptySub r)) :
    dSplitList (L₁ ++ L₂) =
      dSplitList L₁ * MonoidAlgebra.single (FreeMonoid.ofList L₂) 1 +
        ((-1 : ℤ) ^ L₁.length) • (MonoidAlgebra.single (FreeMonoid.ofList L₁) 1 * dSplitList L₂) := by
  induction L₁ with
  | nil =>
    simp [dSplitList, ← MonoidAlgebra.one_def]
  | cons B rest ih =>
    simp only [List.cons_append, dSplitList, List.length_cons, ih]
    have hmul : MonoidAlgebra.single (FreeMonoid.ofList (rest ++ L₂)) (1 : ℤ) =
        MonoidAlgebra.single (FreeMonoid.ofList rest) 1 * MonoidAlgebra.single (FreeMonoid.ofList L₂) 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
      rfl
    have hcons : MonoidAlgebra.single (FreeMonoid.ofList (B :: rest)) (1 : ℤ) =
        eGen B * MonoidAlgebra.single (FreeMonoid.ofList rest) 1 := by
      rw [eGen, MonoidAlgebra.single_mul_single, one_mul]
      rfl
    rw [hmul, hcons, mul_add, sub_mul, mul_smul_comm, pow_succ, mul_neg_one, neg_smul]
    simp only [mul_assoc]
    abel

/-- Graded Leibniz rule for `dSplit`: `d(x * y) = d(x) * y + (-1)^{|x|} x * d(y)`. -/
theorem dSplit_mul {r : ℕ} {p : ℕ} {x y : OddTensorAlg r} (hx : IsHomogDeg p x) :
    dSplit (x * y) = dSplit x * y + ((-1 : ℤ) ^ p) • (x * dSplit y) := by
  have hxsum : x = ∑ w ∈ x.coeff.support, MonoidAlgebra.single w (x.coeff w) := oddTensorAlg_sum_single x
  have hysum : y = ∑ w ∈ y.coeff.support, MonoidAlgebra.single w (y.coeff w) := oddTensorAlg_sum_single y
  conv_lhs => rw [hxsum, hysum]
  conv_rhs => rw [hxsum, hysum]
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_sum, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  have hlen : wordLen w₁ = p := hx w₁ (Finsupp.mem_support_iff.mp hw₁)
  rw [MonoidAlgebra.single_mul_single, dSplit_single, dSplit_single, dSplit_single]
  have hlist : (w₁ * w₂).toList = w₁.toList ++ w₂.toList := rfl
  rw [hlist, dSplitList_append, ← hlen]
  change (x.coeff w₁ * y.coeff w₂) • _ = _
  have hw1 : MonoidAlgebra.single (FreeMonoid.ofList w₁.toList) (1 : ℤ) = MonoidAlgebra.single w₁ 1 := rfl
  have hw2 : MonoidAlgebra.single (FreeMonoid.ofList w₂.toList) (1 : ℤ) = MonoidAlgebra.single w₂ 1 := rfl
  rw [hw1, hw2, smul_add]
  have h1 : (x.coeff w₁ * y.coeff w₂) • (dSplitList w₁.toList * MonoidAlgebra.single w₂ 1) =
      (x.coeff w₁ • dSplitList w₁.toList) * MonoidAlgebra.single w₂ (y.coeff w₂) := by
    rw [show MonoidAlgebra.single w₂ (y.coeff w₂) = y.coeff w₂ • MonoidAlgebra.single w₂ 1 by simp,
      smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : (x.coeff w₁ * y.coeff w₂) • (((-1 : ℤ) ^ w₁.toList.length) • (MonoidAlgebra.single w₁ 1 * dSplitList w₂.toList)) =
      ((-1 : ℤ) ^ wordLen w₁) • (MonoidAlgebra.single w₁ (x.coeff w₁) * (y.coeff w₂ • dSplitList w₂.toList)) := by
    rw [show MonoidAlgebra.single w₁ (x.coeff w₁) = x.coeff w₁ • MonoidAlgebra.single w₁ 1 by simp,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
    congr 1; dsimp only [wordLen]; ring
  rw [h1, h2]

/-- Graded derivation property on graded brackets:
`d([x, y]) = [d x, y] + (-1)^{|x|} [x, d y]`. -/
theorem dSplit_gradedBracket {r : ℕ} {p q : ℕ} {x y : OddTensorAlg r}
    (hx : IsHomogDeg p x) (hy : IsHomogDeg q y) :
    dSplit (gradedBracket x y) =
      gradedBracket (dSplit x) y + ((-1 : ℤ) ^ p) • gradedBracket x (dSplit y) := by
  have hdx : IsHomogDeg (p + 1) (dSplit x) := by
    have hxsum : x = ∑ w ∈ x.coeff.support, MonoidAlgebra.single w (x.coeff w) := oddTensorAlg_sum_single x
    rw [hxsum, map_sum]
    refine Finset.sum_induction _ (IsHomogDeg (p + 1)) (fun _ _ => isHomogDeg_add) (isHomogDeg_zero _) ?_
    intro w hw
    rw [dSplit_single]
    have hlen : wordLen w = p := hx w (Finsupp.mem_support_iff.mp hw)
    rw [← hlen]
    exact isHomogDeg_smul _ (isHomogDeg_dSplitList w.toList)
  have hdy : IsHomogDeg (q + 1) (dSplit y) := by
    have hysum : y = ∑ w ∈ y.coeff.support, MonoidAlgebra.single w (y.coeff w) := oddTensorAlg_sum_single y
    rw [hysum, map_sum]
    refine Finset.sum_induction _ (IsHomogDeg (q + 1)) (fun _ _ => isHomogDeg_add) (isHomogDeg_zero _) ?_
    intro w hw
    rw [dSplit_single]
    have hlen : wordLen w = q := hy w (Finsupp.mem_support_iff.mp hw)
    rw [← hlen]
    exact isHomogDeg_smul _ (isHomogDeg_dSplitList w.toList)
  rw [gradedBracket_homog hx hy, map_sub, map_smul, dSplit_mul hx, dSplit_mul hy,
    gradedBracket_homog hdx hy, gradedBracket_homog hx hdy]
  simp only [smul_add, smul_sub, smul_smul]
  have s1 : (-1 : ℤ) ^ (p * q) * (-1 : ℤ) ^ q = (-1 : ℤ) ^ ((p + 1) * q) := by
    rw [← pow_add]; congr 1; ring
  have s2 : (-1 : ℤ) ^ p * (-1 : ℤ) ^ (p * (q + 1)) = (-1 : ℤ) ^ (p * q) := by
    rw [← pow_add, show p + p * (q + 1) = p * q + 2 * p by ring, pow_add, pow_mul]; norm_num
  rw [s1, s2]
  abel

/-- Coassociativity on a single generator: `d(d(e_B)) = 0`. -/
lemma dSplit_dSplitGen {r : ℕ} (B : NonemptySub r) :
    dSplit (dSplitGen B) = 0 := by
  unfold dSplitGen
  rw [map_sum]
  -- Expand each term `d(e_X * e_Y) = d(e_X) * e_Y - e_X * d(e_Y)`.
  have hterm : ∀ X ∈ B.1.powerset.filter (fun X => X.Nonempty ∧ (B.1 \ X).Nonempty),
      dSplit (if h : X.Nonempty ∧ (B.1 \ X).Nonempty then
        eGen ⟨X, h.1⟩ * eGen ⟨B.1 \ X, h.2⟩ else 0) =
      ∑ U ∈ X.powerset.filter (fun U => U.Nonempty ∧ (X \ U).Nonempty),
        (if hU : U.Nonempty ∧ (X \ U).Nonempty ∧ (B.1 \ X).Nonempty then
          eGen ⟨U, hU.1⟩ * eGen ⟨X \ U, hU.2.1⟩ * eGen ⟨B.1 \ X, hU.2.2⟩
        else 0) -
      ∑ V ∈ (B.1 \ X).powerset.filter (fun V => V.Nonempty ∧ ((B.1 \ X) \ V).Nonempty),
        (if hV : X.Nonempty ∧ V.Nonempty ∧ ((B.1 \ X) \ V).Nonempty then
          eGen ⟨X, hV.1⟩ * eGen ⟨V, hV.2.1⟩ * eGen ⟨(B.1 \ X) \ V, hV.2.2⟩
        else 0) := by
    intro X hX
    have hXne : X.Nonempty ∧ (B.1 \ X).Nonempty := (Finset.mem_filter.mp hX).2
    rw [dite_eq_left hXne, dSplit_mul (isHomogDeg_eGen _), dSplit_eGen, dSplit_eGen, pow_one,
      neg_smul, one_zsmul, ← sub_eq_add_neg]
    congr 1
    · unfold dSplitGen
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hUne : U.Nonempty ∧ (X \ U).Nonempty := (Finset.mem_filter.mp hU).2
      rw [dite_eq_left hUne, dite_eq_left ⟨hUne.1, hUne.2, hXne.2⟩]
    · unfold dSplitGen
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V hV => ?_
      have hVne : V.Nonempty ∧ ((B.1 \ X) \ V).Nonempty := (Finset.mem_filter.mp hV).2
      rw [dite_eq_left hVne, dite_eq_left ⟨hXne.1, hVne.1, hVne.2⟩, mul_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sub_eq_zero]
  -- Biject ordered 3-part splits `(X, U)` (with `U ⊂ X ⊂ B`) with `(X', V)` (with `X' = U`, `V = X \ U`)!
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨X, U⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
    obtain ⟨⟨hXB, hXne, hBXne⟩, ⟨hUX, hUne, hXUne⟩⟩ := hp
    refine ⟨⟨hUX.trans hXB, hUne, ?_⟩, ?_, hXUne, ?_⟩
    · exact hXUne.mono (Finset.sdiff_subset_sdiff hXB (subset_refl U))
    · exact Finset.sdiff_subset_sdiff hXB (subset_refl U)
    · have heq : (B.1 \ U) \ (X \ U) = B.1 \ X := by
        ext a; simp only [Finset.mem_sdiff]; tauto
      rw [heq]; exact hBXne
  · intro ⟨X₁, U₁⟩ hp₁ ⟨X₂, U₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp₁ hp₂
    have hU : U₁ = U₂ := congrArg Sigma.fst heq
    have hD : X₁ \ U₁ = X₂ \ U₂ := by
      have := congrArg Sigma.snd heq; simpa using this
    subst hU
    have hX : X₁ = X₂ := by
      rw [← Finset.union_sdiff_of_subset hp₁.2.1, ← Finset.union_sdiff_of_subset hp₂.2.1, hD]
    subst hX; rfl
  · intro ⟨U, V⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hq
    obtain ⟨⟨hUB, hUne, _⟩, ⟨hVBU, hVne, hBUVne⟩⟩ := hq
    have hdisj : Disjoint U V := by
      rw [Finset.disjoint_left]
      intro a haU haV
      exact (Finset.mem_sdiff.mp (hVBU haV)).2 haU
    refine ⟨⟨U ∪ V, U⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
      have hUVB : U ∪ V ⊆ B.1 := Finset.union_subset hUB (hVBU.trans Finset.sdiff_subset)
      have hBUV : B.1 \ (U ∪ V) = (B.1 \ U) \ V := by
        ext a; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      have hUVU : (U ∪ V) \ U = V := by
        ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨(h | h), hn⟩; exact absurd h hn; exact h
        · intro hv; exact ⟨Or.inr hv, fun hu => Finset.disjoint_left.mp hdisj hu hv⟩
      exact ⟨⟨hUVB, hUne.mono Finset.subset_union_left, hBUV ▸ hBUVne⟩,
        ⟨Finset.subset_union_left, hUne, show ((U ∪ V) \ U).Nonempty by rw [hUVU]; exact hVne⟩⟩
    · refine Sigma.ext rfl (heq_of_eq ?_)
      ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(h | h), hn⟩; exact absurd h hn; exact h
      · intro hv; exact ⟨Or.inr hv, fun hu => Finset.disjoint_left.mp hdisj hu hv⟩
  · intro ⟨X, U⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp
    obtain ⟨⟨hXB, hXne, hBXne⟩, ⟨hUX, hUne, hXUne⟩⟩ := hp
    have heq : (B.1 \ U) \ (X \ U) = B.1 \ X := by
      ext a; simp only [Finset.mem_sdiff]; tauto
    rw [dite_eq_left ⟨hUne, hXUne, hBXne⟩, dite_eq_left ⟨hUne, hXUne, heq ▸ hBXne⟩]
    congr 2
    exact Subtype.ext heq.symm

/-- **`d² = 0` on the entire odd tensor algebra `OddTensorAlg r`**. -/
theorem dSplit_comp_dSplit (r : ℕ) :
    (dSplit (r := r)).comp (dSplit (r := r)) = 0 := by
  have hlist : ∀ L : List (NonemptySub r), dSplit (dSplitList L) = 0 := by
    intro L
    induction L with
    | nil => simp [dSplitList]
    | cons B rest ih =>
      simp only [dSplitList, map_sub]
      rw [dSplit_mul (isHomogDeg_dSplitGen B), dSplit_mul (isHomogDeg_eGen B),
        dSplit_dSplitGen B, dSplit_eGen B, ih, zero_mul, zero_add, mul_zero, smul_zero, add_zero]
      have hpow2 : ((-1 : ℤ) ^ 2) = 1 := by norm_num
      rw [hpow2, one_zsmul, dSplit_single, one_zsmul, FreeMonoid.toList_ofList, sub_self]
  apply LinearMap.ext; intro x
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [oddTensorAlg_sum_single x, map_sum, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [dSplit_single, map_smul, hlist w.toList, smul_zero]

/-! ## Section 2: Left-Nested Combs, `W(π)` Basis of Rank `(|\pi| - 1)!`, and Cover Maps -/

/-- Left-nested comb `[[⋯[[e_{B₀}, e_{B₁}], e_{B₂}]⋯], e_{B_k}]`. -/
noncomputable def leftComb {r : ℕ} (B₀ : NonemptySub r) (L : List (NonemptySub r)) :
    OddTensorAlg r :=
  L.foldl (fun acc B => gradedBracket acc (eGen B)) (eGen B₀)

@[simp] lemma leftComb_nil {r : ℕ} (B₀ : NonemptySub r) : leftComb B₀ [] = eGen B₀ := rfl

lemma leftComb_concat {r : ℕ} (B₀ : NonemptySub r) (L : List (NonemptySub r)) (B : NonemptySub r) :
    leftComb B₀ (L ++ [B]) = gradedBracket (leftComb B₀ L) (eGen B) := by
  simp [leftComb, List.foldl_append]

lemma isHomogDeg_leftComb {r : ℕ} (B₀ : NonemptySub r) (L : List (NonemptySub r)) :
    IsHomogDeg (L.length + 1) (leftComb B₀ L) := by
  induction L using List.reverseRecOn with
  | nil => exact isHomogDeg_eGen B₀
  | append_singleton L B ih =>
    rw [leftComb_concat, List.length_append, List.length_singleton]
    have := isHomogDeg_gradedBracket ih (isHomogDeg_eGen B)
    rwa [show L.length + 1 + 1 = L.length + 1 + 1 from rfl] at this

/-- Leading-word theorem (`paper.tex`, line 305): if `B₀ ∉ L`, then for every word `w` starting
with `B₀`, `(leftComb B₀ L).coeff w = if w.toList = B₀ :: L then 1 else 0`! -/
theorem leftComb_coeff_head_eq {r : ℕ} (B₀ : NonemptySub r) (L : List (NonemptySub r))
    (hnot : B₀ ∉ L) (w : FreeMonoid (NonemptySub r)) (hhead : w.toList.head? = some B₀) :
    (leftComb B₀ L).coeff w = if w.toList = B₀ :: L then 1 else 0 := by
  induction L using List.reverseRecOn generalizing w with
  | nil =>
    simp only [leftComb_nil, eGen, oddCoeff_single]
    by_cases hw : w.toList = [B₀]
    · have hweq : FreeMonoid.of B₀ = w := by
        apply FreeMonoid.toListEquiv.injective
        exact hw.symm
      rw [ite_eq_left hweq, ite_eq_left hw]
    · have hne : FreeMonoid.of B₀ ≠ w := fun h => hw (by rw [← h]; rfl)
      rw [ite_eq_right hne, ite_eq_right hw]
  | append_singleton L B ih =>
    have hnotL : B₀ ∉ L := fun h => hnot (List.mem_append_left _ h)
    have hneB : B ≠ B₀ := fun h => hnot (List.mem_append_right _ (h ▸ List.mem_singleton_self B₀))
    rw [leftComb_concat, gradedBracket_homog (isHomogDeg_leftComb B₀ L) (isHomogDeg_eGen B),
      oddCoeff_sub, oddCoeff_smul]
    -- Second term `eGen B * leftComb B₀ L` has zero coefficient on any word starting with `B₀ ≠ B`!
    have h2 : (eGen B * leftComb B₀ L).coeff w = 0 := by
      rw [eGen, oddCoeff_mul]
      refine Finset.sum_eq_zero fun ⟨p₁, p₂⟩ hp => ?_
      split_ifs with hmul
      · have hp1 : p₁ = FreeMonoid.of B := by
          have := (Finset.mem_product.mp hp).1
          rw [Finsupp.mem_support_iff, oddCoeff_single] at this
          by_contra hne
          exact this (ite_eq_right (Ne.symm hne))
        subst hp1
        have hhd : w.toList.head? = some B := by
          rw [← hmul]; rfl
        rw [hhead] at hhd
        exact absurd (Option.some.inj hhd).symm hneB
      · rfl
    rw [h2, mul_zero, sub_zero]
    -- First term `leftComb B₀ L * eGen B`:
    rw [eGen, oddCoeff_mul]
    by_cases hlast : ∃ pre : List (NonemptySub r), w.toList = pre ++ [B]
    · obtain ⟨pre, hpre⟩ := hlast
      have hpre_head : pre.head? = some B₀ := by
        cases pre with
        | nil =>
          rw [List.nil_append] at hpre
          rw [hpre] at hhead
          exact absurd (Option.some.inj hhead) hneB
        | cons a t =>
          rw [List.cons_append] at hpre
          rw [hpre] at hhead
          simpa using hhead
      -- The unique pair `(p.1, p.2)` with `p.2 = of B` and `p.1 * p.2 = w` is `(ofList pre, of B)`.
      have hsum : ∑ p ∈ (leftComb B₀ L).coeff.support ×ˢ (MonoidAlgebra.single (FreeMonoid.of B) (1 : ℤ)).coeff.support,
          (if p.1 * p.2 = w then (leftComb B₀ L).coeff p.1 * (MonoidAlgebra.single (FreeMonoid.of B) (1 : ℤ)).coeff p.2 else 0) =
          (leftComb B₀ L).coeff (FreeMonoid.ofList pre) := by
        have hsuppB : (MonoidAlgebra.single (FreeMonoid.of B) (1 : ℤ)).coeff.support = {FreeMonoid.of B} := by
          ext u; simp [eq_comm]
        rw [hsuppB, Finset.sum_product_right, Finset.sum_singleton]
        by_cases hmem : FreeMonoid.ofList pre ∈ (leftComb B₀ L).coeff.support
        · rw [Finset.sum_eq_single (FreeMonoid.ofList pre)]
          · have hmul : FreeMonoid.ofList pre * FreeMonoid.of B = w :=
              FreeMonoid.toListEquiv.injective hpre.symm
            rw [ite_eq_left hmul, oddCoeff_single_same, mul_one]
          · intro u _ hne
            rw [ite_eq_right]
            intro hmul
            apply hne
            apply FreeMonoid.toListEquiv.injective
            have h1 : u.toList ++ [B] = pre ++ [B] := by
              change (u * FreeMonoid.of B).toList = pre ++ [B]
              rw [hmul, hpre]
            exact List.append_inj_left' h1 rfl
          · intro hnotm; exact absurd hmem hnotm
        · rw [Finsupp.mem_support_iff, not_not] at hmem
          rw [hmem]
          refine Finset.sum_eq_zero fun u hu => ?_
          rw [ite_eq_right]
          intro hmul
          have hu_eq : u = FreeMonoid.ofList pre := by
            apply FreeMonoid.toListEquiv.injective
            have h1 : u.toList ++ [B] = pre ++ [B] := by
              change (u * FreeMonoid.of B).toList = pre ++ [B]
              rw [hmul, hpre]
            exact List.append_inj_left' h1 rfl
          rw [hu_eq] at hu
          exact (Finsupp.mem_support_iff.mp hu) hmem
      rw [hsum, ih hnotL (FreeMonoid.ofList pre) hpre_head, FreeMonoid.toList_ofList]
      by_cases hpeq : pre = B₀ :: L
      · have hweq : w.toList = B₀ :: (L ++ [B]) := by rw [hpre, hpeq]; rfl
        rw [ite_eq_left hpeq, ite_eq_left hweq]
      · have hweq : w.toList ≠ B₀ :: (L ++ [B]) := fun h => by
          apply hpeq
          have : pre ++ [B] = (B₀ :: L) ++ [B] := by rw [← hpre, h]; rfl
          exact List.append_inj_left' this rfl
        rw [ite_eq_right hpeq, ite_eq_right hweq]
    · -- `w.toList` does not end with `B`, so BOTH sides are `0`!
      have hne_w : w.toList ≠ B₀ :: (L ++ [B]) := fun h => hlast ⟨B₀ :: L, h⟩
      rw [ite_eq_right hne_w]
      refine Finset.sum_eq_zero fun ⟨p₁, p₂⟩ hp => ?_
      split_ifs with hmul
      · exfalso
        have hp2 : p₂ = FreeMonoid.of B := by
          have := (Finset.mem_product.mp hp).2
          rw [Finsupp.mem_support_iff, oddCoeff_single] at this
          by_contra hne
          exact this (ite_eq_right (Ne.symm hne))
        subst hp2
        exact hlast ⟨p₁.toList, by rw [← hmul]; rfl⟩
      · rfl

/-! ## Section 3: Partition Multidegree, `oddLieSpace π`, and `oddLieBasis π` -/

/-- The canonical anchor block of `π : SetPart r` (when `r ≥ 1`): the unique block containing `0`. -/
noncomputable def anchorBlock {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) : π.parts :=
  let h := π.exists_mem (Finset.mem_univ (⟨0, hr⟩ : Fin r))
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

lemma zero_mem_anchorBlock {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) :
    (⟨0, hr⟩ : Fin r) ∈ (anchorBlock hr π).1 :=
  (Classical.choose_spec (π.exists_mem (Finset.mem_univ (⟨0, hr⟩ : Fin r)))).2

lemma anchorBlock_eq_iff {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) (B : π.parts) :
    B = anchorBlock hr π ↔ (⟨0, hr⟩ : Fin r) ∈ B.1 := by
  constructor
  · rintro rfl; exact zero_mem_anchorBlock hr π
  · intro h0
    exact Subtype.ext (π.eq_of_mem_parts B.2 (anchorBlock hr π).2 h0 (zero_mem_anchorBlock hr π))

/-- Convert a block `B : π.parts` into a `NonemptySub r`. -/
def blockToNonempty {r : ℕ} {π : SetPart r} (B : π.parts) : NonemptySub r :=
  ⟨B.1, Finset.ne_empty_iff_nonempty.mp (π.ne_bot B.2)⟩

/-- Index set of `(|\pi| - 1)!` left-nested comb orderings of `π.parts \ {anchorBlock hr π}`. -/
abbrev CombOrder {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) :=
  Fin (π.parts.card - 1) ≃ {B : π.parts // B ≠ anchorBlock hr π}

/-- The left-nested comb associated to `ord : CombOrder hr π`. -/
noncomputable def partComb {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) (ord : CombOrder hr π) :
    OddTensorAlg r :=
  leftComb (blockToNonempty (anchorBlock hr π))
    (List.ofFn fun i : Fin (π.parts.card - 1) => blockToNonempty (ord i).1)

/-- The multilinear odd free Lie `ℤ`-module `W(π) ⊆ OddTensorAlg r`. -/
noncomputable def oddLieSpace {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) :
    Submodule ℤ (OddTensorAlg r) :=
  Submodule.span ℤ (Set.range (partComb hr π))

lemma partComb_linearIndependent {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) :
    LinearIndependent ℤ (partComb hr π) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum ord₀
  -- Evaluate the coefficient of the leading word `[anchor, ord₀ 0, ord₀ 1, ...]`!
  let w₀ : FreeMonoid (NonemptySub r) :=
    FreeMonoid.ofList (blockToNonempty (anchorBlock hr π) ::
      List.ofFn (fun i : Fin (π.parts.card - 1) => blockToNonempty (ord₀ i).1))
  have hhead : w₀.toList.head? = some (blockToNonempty (anchorBlock hr π)) := rfl
  have h0 := congrArg (fun x : OddTensorAlg r => x.coeff w₀) hsum
  rw [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h0
  have hcoeff : ∀ ord : CombOrder hr π,
      (c ord • partComb hr π ord).coeff w₀ = if ord = ord₀ then c ord else 0 := by
    intro ord
    rw [oddCoeff_smul]
    have hnot : blockToNonempty (anchorBlock hr π) ∉
        List.ofFn (fun i : Fin (π.parts.card - 1) => blockToNonempty (ord i).1) := by
      rw [List.mem_ofFn]
      rintro ⟨i, hi⟩
      exact (ord i).2 (Subtype.ext (congrArg (Subtype.val : NonemptySub r → Finset (Fin r)) hi))
    rw [partComb, leftComb_coeff_head_eq _ _ hnot w₀ hhead]
    change c ord * (if (blockToNonempty (anchorBlock hr π) ::
        List.ofFn fun i => blockToNonempty (ord₀ i).1) =
        blockToNonempty (anchorBlock hr π) ::
        List.ofFn fun i => blockToNonempty (ord i).1 then 1 else 0) = _
    by_cases hord : ord = ord₀
    · subst hord; simp
    · rw [ite_eq_right hord, ite_eq_right, mul_zero]
      intro hlist
      apply hord
      have hof : List.ofFn (fun i => blockToNonempty (ord₀ i).1) =
          List.ofFn (fun i => blockToNonempty (ord i).1) := (List.cons.inj hlist).2
      apply Equiv.ext; intro i
      have hi := congrArg (fun L : List (NonemptySub r) => L[i.1]?) hof
      simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at hi
      exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : NonemptySub r → Finset (Fin r)) hi.symm))
  simp_rw [hcoeff] at h0
  simpa using h0

/-- **Explicit `(|\pi| - 1)!`-element `ℤ`-basis of `W(π)`** (`paper.tex`, line 305). -/
noncomputable def oddLieBasis {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) :
    Module.Basis (CombOrder hr π) ℤ (oddLieSpace hr π) :=
  Module.Basis.span (partComb_linearIndependent hr π)

lemma card_combOrder {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) :
    Fintype.card (CombOrder hr π) = (π.parts.card - 1).factorial := by
  have hcard_rest : Fintype.card {B : π.parts // B ≠ anchorBlock hr π} = π.parts.card - 1 := by
    simp [Fintype.card_subtype_compl]
  let e : {B : π.parts // B ≠ anchorBlock hr π} ≃ Fin (π.parts.card - 1) :=
    Fintype.equivFinOfCardEq hcard_rest
  have heq : Fintype.card (CombOrder hr π) = Fintype.card (Equiv.Perm (Fin (π.parts.card - 1))) :=
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e)
  rw [heq, Fintype.card_perm, Fintype.card_fin]

/-- Helper: every `leftComb B₀ L` whose letters `{B₀} ∪ L` are a permutation of `π.parts`
(with `B₀ = anchorBlock hr π` and `L.Nodup`) lies in `oddLieSpace hr π`! -/
lemma leftComb_mem_oddLieSpace {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) (L : List (NonemptySub r))
    (hL_mem : ∀ B ∈ L, B.1 ∈ π.parts ∧ B.1 ≠ (anchorBlock hr π).1)
    (hL_nodup : L.Nodup) (hL_len : L.length = π.parts.card - 1) :
    leftComb (blockToNonempty (anchorBlock hr π)) L ∈ oddLieSpace hr π := by
  let f : Fin (π.parts.card - 1) → {B : π.parts // B ≠ anchorBlock hr π} := fun i =>
    have hi : i.1 < L.length := by omega
    have hm := hL_mem L[i.1] (List.getElem_mem hi)
    ⟨⟨L[i.1].1, hm.1⟩, fun h => hm.2 (congrArg Subtype.val h)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : L[i.1]'(by omega) = L[j.1]'(by omega) :=
      Subtype.ext (congrArg (fun x => x.1.1) hij)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hval)
  have hcard_rest : Fintype.card {B : π.parts // B ≠ anchorBlock hr π} = π.parts.card - 1 := by
    simp [Fintype.card_subtype_compl]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard_rest]⟩
  let ord : CombOrder hr π := Equiv.ofBijective f hf_bij
  have hL_eq : L = List.ofFn (fun i : Fin (π.parts.card - 1) => blockToNonempty (ord i).1) := by
    apply List.ext_getElem
    · simp [hL_len]
    · intro i h1 h2
      simp only [List.getElem_ofFn, ord, Equiv.ofBijective_apply, f, blockToNonempty]
  rw [hL_eq]
  exact Submodule.subset_span ⟨ord, rfl⟩

/-- Multidegree projection `projPart π`: keeps ONLY words whose multiset of blocks equals `π.parts.val`. -/
noncomputable def projPart {r : ℕ} (π : SetPart r) : OddTensorAlg r →ₗ[ℤ] OddTensorAlg r :=
  oddTensorAlgLsum fun w =>
    if (w.toList.map Subtype.val : Multiset (Finset (Fin r))) = π.parts.val then
      MonoidAlgebra.single w 1
    else 0

@[simp] lemma projPart_single {r : ℕ} (π : SetPart r) (w : FreeMonoid (NonemptySub r)) (c : ℤ) :
    projPart π (MonoidAlgebra.single w c) =
      if (w.toList.map Subtype.val : Multiset (Finset (Fin r))) = π.parts.val then
        MonoidAlgebra.single w c
      else 0 := by
  unfold projPart
  rw [oddTensorAlgLsum_single]
  split_ifs
  · rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  · exact smul_zero c

/-- A word has multidegree `π` if its multiset of blocks equals `π.parts.val`. -/
def HasMultideg {r : ℕ} (π : SetPart r) (x : OddTensorAlg r) : Prop :=
  ∀ w, x.coeff w ≠ 0 → (w.toList.map Subtype.val : Multiset (Finset (Fin r))) = π.parts.val

lemma projPart_eq_self_of_hasMultideg {r : ℕ} {π : SetPart r} {x : OddTensorAlg r}
    (hx : HasMultideg π x) : projPart π x = x := by
  conv_lhs => rw [oddTensorAlg_sum_single x]
  rw [map_sum]
  conv_rhs => rw [oddTensorAlg_sum_single x]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [projPart_single, ite_eq_left (hx w (Finsupp.mem_support_iff.mp hw))]

lemma projPart_eq_zero_of_ne {r : ℕ} {π τ : SetPart r} (hne : π ≠ τ) {x : OddTensorAlg r}
    (hx : HasMultideg τ x) : projPart π x = 0 := by
  rw [oddTensorAlg_sum_single x, map_sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [projPart_single, ite_eq_right]
  rw [hx w (Finsupp.mem_support_iff.mp hw)]
  intro heq
  apply hne
  exact Finpartition.ext (Finset.val_injective heq.symm)

lemma hasMultideg_leftComb {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) (ord : CombOrder hr π) :
    HasMultideg π (partComb hr π ord) := by
  -- Every word occurring in `leftComb B₀ L` has multiset `{B₀} + L`!
  have hgen : ∀ (B₀ : NonemptySub r) (L : List (NonemptySub r)) (w : FreeMonoid (NonemptySub r)),
      (leftComb B₀ L).coeff w ≠ 0 →
      (w.toList : Multiset (NonemptySub r)) = (B₀ :: L : Multiset (NonemptySub r)) := by
    intro B₀ L
    induction L using List.reverseRecOn with
    | nil =>
      intro w hw
      rw [leftComb_nil, eGen, oddCoeff_single] at hw
      by_cases h : FreeMonoid.of B₀ = w
      · subst h; rfl
      · exact absurd (ite_eq_right h) hw
    | append_singleton L B ih =>
      intro w hw
      rw [leftComb_concat, gradedBracket_homog (isHomogDeg_leftComb B₀ L) (isHomogDeg_eGen B),
        oddCoeff_sub, oddCoeff_smul] at hw
      have hcase : (leftComb B₀ L * eGen B).coeff w ≠ 0 ∨ (eGen B * leftComb B₀ L).coeff w ≠ 0 := by
        by_contra h; push Not at h
        rw [h.1, h.2, mul_zero, sub_zero] at hw; exact hw rfl
      rcases hcase with h1 | h2
      · rw [oddCoeff_mul] at h1
        have hex : ∃ p ∈ (leftComb B₀ L).coeff.support ×ˢ (eGen B).coeff.support, p.1 * p.2 = w := by
          by_contra hall; push Not at hall
          apply h1
          exact Finset.sum_eq_zero fun p hp => ite_eq_right (hall p hp)
        obtain ⟨⟨w₁, w₂⟩, hp, rfl⟩ := hex
        have hw1 := ih w₁ (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hp).1)
        have hw2 : w₂ = FreeMonoid.of B := by
          have := (Finset.mem_product.mp hp).2
          rw [eGen, Finsupp.mem_support_iff, oddCoeff_single] at this
          by_contra hne; exact this (ite_eq_right (Ne.symm hne))
        subst hw2
        change ((w₁.toList ++ [B] : List (NonemptySub r)) : Multiset (NonemptySub r)) = _
        rw [← Multiset.coe_add, hw1, Multiset.coe_add, List.cons_append]
      · rw [oddCoeff_mul] at h2
        have hex : ∃ p ∈ (eGen B).coeff.support ×ˢ (leftComb B₀ L).coeff.support, p.1 * p.2 = w := by
          by_contra hall; push Not at hall
          apply h2
          exact Finset.sum_eq_zero fun p hp => ite_eq_right (hall p hp)
        obtain ⟨⟨w₁, w₂⟩, hp, rfl⟩ := hex
        have hw2 := ih w₂ (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hp).2)
        have hw1 : w₁ = FreeMonoid.of B := by
          have := (Finset.mem_product.mp hp).1
          rw [eGen, Finsupp.mem_support_iff, oddCoeff_single] at this
          by_contra hne; exact this (ite_eq_right (Ne.symm hne))
        subst hw1
        change ((B :: w₂.toList : List (NonemptySub r)) : Multiset (NonemptySub r)) = _
        have hcons : ((B :: w₂.toList : List (NonemptySub r)) : Multiset (NonemptySub r)) =
            (([B] : List (NonemptySub r)) : Multiset (NonemptySub r)) + (w₂.toList : Multiset (NonemptySub r)) := rfl
        rw [hcons, hw2, add_comm, Multiset.coe_add, List.cons_append]
  intro w hw
  have hms := hgen _ _ w hw
  have hmap := congrArg (Multiset.map Subtype.val) hms
  rw [Multiset.map_coe] at hmap
  rw [hmap]
  -- Show `(anchor :: List.ofFn (ord)).map val = π.parts.val` as multisets!
  have hnodup : ((blockToNonempty (anchorBlock hr π) ::
      List.ofFn fun i : Fin (π.parts.card - 1) => blockToNonempty (ord i).1).map Subtype.val).Nodup := by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · rw [List.mem_map]
      rintro ⟨B, hB, heq⟩
      rw [List.mem_ofFn] at hB
      obtain ⟨i, rfl⟩ := hB
      exact (ord i).2 (Subtype.ext heq)
    · rw [List.map_ofFn, List.nodup_ofFn]
      intro i j hij
      exact ord.injective (Subtype.ext (Subtype.ext hij))
  rw [Multiset.map_coe]
  have hdedup : (Multiset.ofList ((blockToNonempty (anchorBlock hr π) ::
      List.ofFn fun i : Fin (π.parts.card - 1) => blockToNonempty (ord i).1).map Subtype.val)).dedup =
      Multiset.ofList ((blockToNonempty (anchorBlock hr π) ::
      List.ofFn fun i : Fin (π.parts.card - 1) => blockToNonempty (ord i).1).map Subtype.val) :=
    (Multiset.coe_nodup.mpr hnodup).dedup
  rw [← hdedup, ← Multiset.toFinset_val]
  congr 1
  ext B
  simp only [Multiset.mem_toFinset, Multiset.mem_coe, List.mem_map, List.mem_cons, List.mem_ofFn]
  constructor
  · rintro ⟨X, rfl | ⟨i, rfl⟩, rfl⟩
    · exact (anchorBlock hr π).2
    · exact (ord i).1.2
  · intro hB
    by_cases hanc : (⟨B, hB⟩ : π.parts) = anchorBlock hr π
    · exact ⟨blockToNonempty (anchorBlock hr π), Or.inl rfl, congrArg Subtype.val hanc.symm⟩
    · refine ⟨blockToNonempty (ord (ord.symm ⟨⟨B, hB⟩, hanc⟩)).1, Or.inr ⟨_, rfl⟩, ?_⟩
      simp [blockToNonempty]

/-- Covering relation `π ⋖ τ` in `SetPart r`: `π < τ` and `|π| = |τ| + 1`. -/
def IsCover {r : ℕ} (π τ : SetPart r) : Prop :=
  π < τ ∧ π.parts.card = τ.parts.card + 1

/-- Every word in `dSplit x` (for `x` of multidegree `τ`) has multidegree equal to some cover
`π ⋖ τ`! -/
lemma dSplit_eq_sum_covers {r : ℕ} (_hr : 1 ≤ r) (τ : SetPart r) (x : OddTensorAlg r)
    (hx : HasMultideg τ x) :
    dSplit x = ∑ π ∈ Finset.univ.filter (fun π : SetPart r => IsCover π τ), projPart π (dSplit x) := by
  -- For any word `w` in the support of `dSplit x`, its blocks form a partition `π` covering `τ`.
  have hsupp : ∀ w, (dSplit x).coeff w ≠ 0 →
      ∃ π : SetPart r, IsCover π τ ∧ (w.toList.map Subtype.val : Multiset (Finset (Fin r))) = π.parts.val := by
    intro w hw
    -- `dSplit x` splits one block `B ∈ τ.parts` of a word `w₀` (with multidegree `τ`) into `X ⊔ Y = B`.
    rw [oddTensorAlg_sum_single x, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hw
    have hex : ∃ w₀ ∈ x.coeff.support, (dSplit (MonoidAlgebra.single w₀ (x.coeff w₀))).coeff w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw (Finset.sum_eq_zero hall)
    obtain ⟨w₀, hw₀, hne⟩ := hex
    rw [dSplit_single, oddCoeff_smul] at hne
    have hneL : (dSplitList w₀.toList).coeff w ≠ 0 := right_ne_zero_of_mul hne
    have hm0 : (w₀.toList.map Subtype.val : Multiset (Finset (Fin r))) = τ.parts.val :=
      hx w₀ (Finsupp.mem_support_iff.mp hw₀)
    -- By induction on `w₀.toList`, `w.toList` replaces one element `B` of `w₀.toList` with `X, Y` (`X ⊔ Y = B`, `X, Y ≠ ∅`).
    have hrep : ∀ (L : List (NonemptySub r)) (u : FreeMonoid (NonemptySub r)),
        (dSplitList L).coeff u ≠ 0 →
        ∃ (B X Y : NonemptySub r), B ∈ L ∧ Disjoint X.1 Y.1 ∧ X.1 ∪ Y.1 = B.1 ∧
          (u.toList : Multiset (NonemptySub r)) + {B} = (L : Multiset (NonemptySub r)) + {X, Y} := by
      intro L
      induction L with
      | nil => intro u hu; simp [dSplitList] at hu
      | cons B rest ih =>
        intro u hu
        rw [dSplitList, oddCoeff_sub] at hu
        have hcase : (dSplitGen B * MonoidAlgebra.single (FreeMonoid.ofList rest) 1).coeff u ≠ 0 ∨
            (eGen B * dSplitList rest).coeff u ≠ 0 := by
          by_contra h; push Not at h; rw [h.1, h.2, sub_self] at hu; exact hu rfl
        rcases hcase with h1 | h2
        · unfold dSplitGen at h1
          rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
          have hexX : ∃ X ∈ B.1.powerset.filter (fun X => X.Nonempty ∧ (B.1 \ X).Nonempty),
              ((if h : X.Nonempty ∧ (B.1 \ X).Nonempty then eGen ⟨X, h.1⟩ * eGen ⟨B.1 \ X, h.2⟩ else 0) *
                MonoidAlgebra.single (FreeMonoid.ofList rest) 1).coeff u ≠ 0 := by
            by_contra hall; push Not at hall; exact h1 (Finset.sum_eq_zero hall)
          obtain ⟨X, hX, hXu⟩ := hexX
          have hXmem := Finset.mem_filter.mp hX
          have hXB : X ⊆ B.1 := Finset.mem_powerset.mp hXmem.1
          rw [dite_eq_left hXmem.2, eGen, eGen, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, oddCoeff_single] at hXu
          have hu_eq : FreeMonoid.of ⟨X, hXmem.2.1⟩ * FreeMonoid.of ⟨B.1 \ X, hXmem.2.2⟩ *
              FreeMonoid.ofList rest = u := by
            by_contra hne'; exact hXu (ite_eq_right hne')
          subst hu_eq
          refine ⟨B, ⟨X, hXmem.2.1⟩, ⟨B.1 \ X, hXmem.2.2⟩, List.mem_cons_self,
            Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hXB, ?_⟩
          change ((⟨X, hXmem.2.1⟩ :: ⟨B.1 \ X, hXmem.2.2⟩ :: rest : List _) : Multiset _) + {B} =
            ((B :: rest : List _) : Multiset _) + {⟨X, hXmem.2.1⟩, ⟨B.1 \ X, hXmem.2.2⟩}
          change ⟨X, hXmem.2.1⟩ ::ₘ ⟨B.1 \ X, hXmem.2.2⟩ ::ₘ (rest : Multiset _) + {B} =
            B ::ₘ (rest : Multiset _) + {⟨X, hXmem.2.1⟩, ⟨B.1 \ X, hXmem.2.2⟩}
          simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
          abel
        · rw [eGen, oddCoeff_mul] at h2
          have hexp : ∃ p ∈ (MonoidAlgebra.single (FreeMonoid.of B) (1 : ℤ)).coeff.support ×ˢ (dSplitList rest).coeff.support,
              p.1 * p.2 = u := by
            by_contra hall; push Not at hall
            exact h2 (Finset.sum_eq_zero fun p hp => ite_eq_right (hall p hp))
          obtain ⟨⟨u₁, u₂⟩, hp, rfl⟩ := hexp
          have hu1 : u₁ = FreeMonoid.of B := by
            have := (Finset.mem_product.mp hp).1
            rw [Finsupp.mem_support_iff, oddCoeff_single] at this
            by_contra hne'; exact this (ite_eq_right (Ne.symm hne'))
          subst hu1
          obtain ⟨B', X, Y, hB', hdisj, hunion, hms⟩ := ih u₂
            (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hp).2)
          refine ⟨B', X, Y, List.mem_cons_of_mem B hB', hdisj, hunion, ?_⟩
          change B ::ₘ (u₂.toList : Multiset _) + {B'} =
            B ::ₘ (rest : Multiset _) + {X, Y}
          rw [Multiset.cons_add, Multiset.cons_add, hms]
    obtain ⟨B, X, Y, hB_in, hdisj, hunion, hms⟩ := hrep w₀.toList w hneL
    have hB_mem : B.1 ∈ τ.parts := by
      have : B.1 ∈ (w₀.toList.map Subtype.val : Multiset (Finset (Fin r))) :=
        Multiset.mem_coe.mpr (List.mem_map_of_mem hB_in)
      rwa [hm0] at this
    -- Construct the refined partition `π` replacing `B` by `X, Y`!
    have hX_not : X.1 ∉ τ.parts.erase B.1 := by
      intro hmem
      have h1 := Finset.mem_erase.mp hmem
      obtain ⟨a, ha⟩ := X.2
      exact h1.1 (τ.eq_of_mem_parts h1.2 hB_mem ha (hunion ▸ Finset.mem_union_left _ ha))
    have hY_not : Y.1 ∉ τ.parts.erase B.1 := by
      intro hmem
      have h1 := Finset.mem_erase.mp hmem
      obtain ⟨a, ha⟩ := Y.2
      exact h1.1 (τ.eq_of_mem_parts h1.2 hB_mem ha (hunion ▸ Finset.mem_union_right _ ha))
    have hXY_ne : X.1 ≠ Y.1 := by
      intro heq
      obtain ⟨a, ha⟩ := X.2
      exact Finset.disjoint_left.mp hdisj ha (heq ▸ ha)
    let partsPi : Finset (Finset (Fin r)) := insert X.1 (insert Y.1 (τ.parts.erase B.1))
    let π : SetPart r :=
      { parts := partsPi
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro A hA C hC hAC
          change Disjoint A C
          simp only [Finset.mem_coe, partsPi, Finset.mem_insert, Finset.mem_erase] at hA hC
          rcases hA with rfl | rfl | ⟨hAB, hAτ⟩ <;> rcases hC with rfl | rfl | ⟨hCB, hCτ⟩
          · exact absurd rfl hAC
          · exact hdisj
          · exact (τ.supIndep.pairwiseDisjoint hB_mem hCτ (Ne.symm hCB)).mono_left
              (hunion ▸ Finset.subset_union_left)
          · exact hdisj.symm
          · exact absurd rfl hAC
          · exact (τ.supIndep.pairwiseDisjoint hB_mem hCτ (Ne.symm hCB)).mono_left
              (hunion ▸ Finset.subset_union_right)
          · exact (τ.supIndep.pairwiseDisjoint hAτ hB_mem hAB).mono_right
              (hunion ▸ Finset.subset_union_left)
          · exact (τ.supIndep.pairwiseDisjoint hAτ hB_mem hAB).mono_right
              (hunion ▸ Finset.subset_union_right)
          · exact τ.supIndep.pairwiseDisjoint hAτ hCτ hAC
        sup_parts := by
          simp only [partsPi, Finset.sup_insert]
          change X.1 ∪ (Y.1 ∪ (τ.parts.erase B.1).sup id) = Finset.univ
          rw [← Finset.union_assoc, hunion]
          have := τ.sup_parts
          rw [← Finset.insert_erase hB_mem, Finset.sup_insert] at this
          exact this
        bot_notMem := by
          simp only [partsPi, Finset.mem_insert, Finset.mem_erase, not_or]
          exact ⟨X.2.ne_empty.symm, Y.2.ne_empty.symm, fun h => τ.bot_notMem h.2⟩ }
    have hcard_pi : π.parts.card = τ.parts.card + 1 := by
      change (insert X.1 (insert Y.1 (τ.parts.erase B.1))).card = τ.parts.card + 1
      rw [Finset.card_insert_of_notMem (by simp [hXY_ne, hX_not]),
        Finset.card_insert_of_notMem hY_not, Finset.card_erase_of_mem hB_mem]
      have hpos : 1 ≤ τ.parts.card := Finset.card_pos.mpr ⟨B.1, hB_mem⟩
      omega
    have hlt_pi : π < τ := by
      refine lt_of_le_of_ne ?_ ?_
      · intro A hA
        simp only [π, partsPi, Finset.mem_insert, Finset.mem_erase] at hA
        rcases hA with rfl | rfl | ⟨_, hAτ⟩
        · exact ⟨B.1, hB_mem, hunion ▸ Finset.subset_union_left⟩
        · exact ⟨B.1, hB_mem, hunion ▸ Finset.subset_union_right⟩
        · exact ⟨A, hAτ, subset_refl A⟩
      · intro heq; rw [heq] at hcard_pi; omega
    have hms_pi : (w.toList.map Subtype.val : Multiset (Finset (Fin r))) = π.parts.val := by
      have hmap := congrArg (Multiset.map Subtype.val) hms
      simp only [Multiset.map_add, Multiset.map_singleton, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.map_coe, hm0] at hmap
      have hval_pi : π.parts.val + {B.1} = τ.parts.val + {X.1, Y.1} := by
        change (insert X.1 (insert Y.1 (τ.parts.erase B.1))).val + {B.1} = τ.parts.val + {X.1, Y.1}
        rw [Finset.insert_val_of_notMem (by simp [hXY_ne, hX_not]),
          Finset.insert_val_of_notMem hY_not]
        have herase : (τ.parts.erase B.1).val + {B.1} = τ.parts.val := by
          have := Finset.insert_erase hB_mem
          have h1 := congrArg Finset.val this
          rw [Finset.insert_val_of_notMem (Finset.notMem_erase B.1 τ.parts)] at h1
          simpa [← Multiset.singleton_add, add_comm] using h1
        rw [Multiset.cons_add, Multiset.cons_add, herase]
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
        abel
      rw [← Multiset.insert_eq_cons] at hmap
      exact add_right_cancel (hmap.trans hval_pi.symm)
    exact ⟨π, ⟨hlt_pi, hcard_pi⟩, hms_pi⟩
  -- Now match every word coefficient on both sides!
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hw : (dSplit x).coeff w = 0
  · rw [hw]
    symm
    refine Finset.sum_eq_zero fun π _ => ?_
    have hcoef : ∀ y : OddTensorAlg r, (projPart π y).coeff w =
        if (w.toList.map Subtype.val : Multiset (Finset (Fin r))) = π.parts.val then y.coeff w else 0 := by
      intro y
      conv_lhs => rw [oddTensorAlg_sum_single y]
      rw [map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hmw : w ∈ y.coeff.support
      · rw [Finset.sum_eq_single w]
        · rw [projPart_single]; split_ifs <;> simp
        · intro u _ hne; rw [projPart_single]; split_ifs <;> simp [hne]
        · intro hnot; exact absurd hmw hnot
      · rw [Finsupp.mem_support_iff, not_not] at hmw
        rw [hmw]
        split_ifs
        · refine Finset.sum_eq_zero fun u hu => ?_
          have hne : u ≠ w := fun h => (Finsupp.mem_support_iff.mp hu) (h ▸ hmw)
          rw [projPart_single]; split_ifs <;> simp [hne]
        · refine Finset.sum_eq_zero fun u hu => ?_
          have hne : u ≠ w := fun h => (Finsupp.mem_support_iff.mp hu) (h ▸ hmw)
          rw [projPart_single]; split_ifs <;> simp [hne]
    rw [hcoef (dSplit x), hw]; split_ifs <;> rfl
  · obtain ⟨π₀, hcov₀, hms₀⟩ := hsupp w hw
    have hcoef : ∀ (π : SetPart r) (y : OddTensorAlg r), (projPart π y).coeff w =
        if (w.toList.map Subtype.val : Multiset (Finset (Fin r))) = π.parts.val then y.coeff w else 0 := by
      intro π y
      conv_lhs => rw [oddTensorAlg_sum_single y]
      rw [map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hmw : w ∈ y.coeff.support
      · rw [Finset.sum_eq_single w]
        · rw [projPart_single]; split_ifs <;> simp
        · intro u _ hne; rw [projPart_single]; split_ifs <;> simp [hne]
        · intro hnot; exact absurd hmw hnot
      · rw [Finsupp.mem_support_iff, not_not] at hmw
        rw [hmw]
        split_ifs <;>
        · refine Finset.sum_eq_zero fun u hu => ?_
          have hne : u ≠ w := fun h => (Finsupp.mem_support_iff.mp hu) (h ▸ hmw)
          rw [projPart_single]; split_ifs <;> simp [hne]
    symm
    rw [Finset.sum_eq_single π₀]
    · rw [hcoef π₀ (dSplit x), ite_eq_left hms₀]
    · intro π _ hne
      rw [hcoef π (dSplit x), ite_eq_right]
      rw [hms₀]
      intro heq; exact hne (Finpartition.ext (Finset.val_injective heq.symm))
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ π₀, hcov₀⟩) hnot

noncomputable def dBListAux {r : ℕ} (f : NonemptySub r → OddTensorAlg r) :
    List (NonemptySub r) → OddTensorAlg r
  | [] => 0
  | C :: rest =>
      f C * MonoidAlgebra.single (FreeMonoid.ofList rest) 1 - eGen C * dBListAux f rest

/-- **Key closure theorem**: for any cover `π ⋖ τ`, `projPart π ∘ dSplit` maps `oddLieSpace τ` into
`oddLieSpace π`! Moreover, when the anchor block `B₀` of `τ` splits into `X ⊔ Y` (with `X` the
anchor block of `π`), `projPart π (dSplit (leftComb B₀ L)) = leftComb X (Y :: L)` with sign `+1`! -/
lemma projPart_dSplit_mem_oddLieSpace {r : ℕ} (hr : 1 ≤ r) {π τ : SetPart r}
    (hcov : IsCover π τ) {x : OddTensorAlg r} (hx : x ∈ oddLieSpace hr τ) :
    projPart π (dSplit x) ∈ oddLieSpace hr π := by
  -- Prove on the spanning set `partComb hr τ ord` using the graded Jacobi identity!
  refine Submodule.span_induction (s := Set.range (partComb hr τ))
    (p := fun y _ => projPart π (dSplit y) ∈ oddLieSpace hr π) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨ord, rfl⟩
    -- Identify the unique block `B ∈ τ.parts` split into two blocks `X, Y ∈ π.parts`!
    have hsplit : ∃ (B X Y : NonemptySub r), B.1 ∈ τ.parts ∧ X.1 ∈ π.parts ∧ Y.1 ∈ π.parts ∧
        X.1 ≠ Y.1 ∧ Disjoint X.1 Y.1 ∧ X.1 ∪ Y.1 = B.1 ∧
        π.parts = insert X.1 (insert Y.1 (τ.parts.erase B.1)) := by
      -- Since `π < τ` and `|π| = |τ| + 1`, there exists `B ∈ τ.parts \ π.parts`, and `B` is the union of ≥ 2 blocks of `π`.
      have hexB : ∃ B ∈ τ.parts, B ∉ π.parts := by
        by_contra hall; push Not at hall
        have hsub : τ.parts ⊆ π.parts := hall
        -- Every block of `π` is contained in some block of `τ`; since `τ.parts ⊆ π.parts`, `π = τ`!
        have heq : π = τ := by
          apply Finpartition.ext; ext A
          constructor
          · intro hA
            obtain ⟨C, hC, hAC⟩ := hcov.1.le hA
            have hCπ : C ∈ π.parts := hsub hC
            obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (π.ne_bot hA)
            have : A = C := π.eq_of_mem_parts hA hCπ ha (hAC ha)
            exact this ▸ hC
          · exact fun hA => hsub hA
        exact hcov.1.ne heq
      obtain ⟨B, hBτ, hBnotπ⟩ := hexB
      let subB := π.parts.filter (fun A => A ⊆ B)
      have hsubB_ge2 : 2 ≤ subB.card := by
        have hpos : 0 < subB.card := by
          obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (τ.ne_bot hBτ)
          obtain ⟨A, hAπ, haA⟩ := π.exists_mem (Finset.mem_univ a)
          obtain ⟨C, hCτ, hAC⟩ := hcov.1.le hAπ
          have hCB : C = B := τ.eq_of_mem_parts hCτ hBτ (hAC haA) ha
          exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAπ, hCB ▸ hAC⟩⟩
        by_contra hlt
        have h1 : subB.card = 1 := by omega
        obtain ⟨A, hAeq⟩ := Finset.card_eq_one.mp h1
        have hA_in : A ∈ subB := hAeq ▸ Finset.mem_singleton_self A
        have hAB : A = B := by
          apply Finset.Subset.antisymm (Finset.mem_filter.mp hA_in).2
          intro a ha
          obtain ⟨A', hA'π, haA'⟩ := π.exists_mem (Finset.mem_univ a)
          obtain ⟨C, hCτ, hA'C⟩ := hcov.1.le hA'π
          have hCB : C = B := τ.eq_of_mem_parts hCτ hBτ (hA'C haA') ha
          have hA'sub : A' ∈ subB := Finset.mem_filter.mpr ⟨hA'π, hCB ▸ hA'C⟩
          rw [hAeq, Finset.mem_singleton] at hA'sub
          exact hA'sub ▸ haA'
        exact hBnotπ (hAB ▸ (Finset.mem_filter.mp hA_in).1)
      -- Count: every other `C ∈ τ.parts.erase B` contains ≥ 1 block of `π`; since `|π| = |τ| + 1`,
      -- `subB` has card EXACTLY `2` and every other `C ∈ τ.parts.erase B` is already in `π.parts`!
      have hrest : ∀ C ∈ τ.parts.erase B, 1 ≤ (π.parts.filter (fun A => A ⊆ C)).card := by
        intro C hC
        have hCτ := (Finset.mem_erase.mp hC).2
        obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (τ.ne_bot hCτ)
        obtain ⟨A, hAπ, haA⟩ := π.exists_mem (Finset.mem_univ a)
        obtain ⟨C', hC'τ, hAC'⟩ := hcov.1.le hAπ
        have hCC' : C' = C := τ.eq_of_mem_parts hC'τ hCτ (hAC' haA) ha
        exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAπ, hCC' ▸ hAC'⟩⟩
      have hsum_card : ∑ C ∈ τ.parts, (π.parts.filter (fun A => A ⊆ C)).card = π.parts.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext A
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hAπ, _⟩; exact hAπ
          · intro hAπ
            obtain ⟨C, hCτ, hAC⟩ := hcov.1.le hAπ
            exact ⟨C, hCτ, hAπ, hAC⟩
        · intro C₁ hC₁ C₂ hC₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro A h1 h2
          have hAπ := (Finset.mem_filter.mp h1).1
          obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (π.ne_bot hAπ)
          exact hne (τ.eq_of_mem_parts hC₁ hC₂ ((Finset.mem_filter.mp h1).2 ha) ((Finset.mem_filter.mp h2).2 ha))
      rw [← Finset.add_sum_erase _ _ hBτ, hcov.2] at hsum_card
      change subB.card + ∑ C ∈ τ.parts.erase B, (π.parts.filter (fun A => A ⊆ C)).card = τ.parts.card + 1 at hsum_card
      have hsum_rest_ge : (τ.parts.erase B).card ≤ ∑ C ∈ τ.parts.erase B, (π.parts.filter (fun A => A ⊆ C)).card := by
        calc (τ.parts.erase B).card = ∑ _ ∈ τ.parts.erase B, 1 := by simp
          _ ≤ ∑ C ∈ τ.parts.erase B, (π.parts.filter (fun A => A ⊆ C)).card :=
              Finset.sum_le_sum hrest
      rw [Finset.card_erase_of_mem hBτ] at hsum_rest_ge
      have hB_card2 : subB.card = 2 := by
        have hpos : 1 ≤ τ.parts.card := Finset.card_pos.mpr ⟨B, hBτ⟩
        omega
      have hrest_eq1 : ∀ C ∈ τ.parts.erase B, (π.parts.filter (fun A => A ⊆ C)).card = 1 := by
        intro C hC
        by_contra hne1
        have hge2 : 2 ≤ (π.parts.filter (fun A => A ⊆ C)).card := by
          have := hrest C hC; omega
        have hsum_gt : (τ.parts.erase B).card + 1 ≤
            ∑ C' ∈ τ.parts.erase B, (π.parts.filter (fun A => A ⊆ C')).card := by
          rw [← Finset.add_sum_erase _ _ hC]
          have hother : ((τ.parts.erase B).erase C).card ≤
              ∑ C' ∈ (τ.parts.erase B).erase C, (π.parts.filter (fun A => A ⊆ C')).card := by
            calc ((τ.parts.erase B).erase C).card = ∑ _ ∈ (τ.parts.erase B).erase C, 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun C' hC' => hrest C' (Finset.mem_of_mem_erase hC')
          rw [Finset.card_erase_of_mem hC] at hother
          have hcpos : 1 ≤ (τ.parts.erase B).card := Finset.card_pos.mpr ⟨C, hC⟩
          omega
        rw [Finset.card_erase_of_mem hBτ] at hsum_gt
        have hpos : 1 ≤ τ.parts.card := Finset.card_pos.mpr ⟨B, hBτ⟩
        omega
      obtain ⟨X, Y, hXY, hsubB_eq⟩ := Finset.card_eq_two.mp hB_card2
      have hX_in : X ∈ subB := hsubB_eq ▸ Finset.mem_insert_self X {Y}
      have hY_in : Y ∈ subB := hsubB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Y)
      have hXπ : X ∈ π.parts := (Finset.mem_filter.mp hX_in).1
      have hYπ : Y ∈ π.parts := (Finset.mem_filter.mp hY_in).1
      have hunion : X ∪ Y = B := by
        apply Finset.Subset.antisymm (Finset.union_subset (Finset.mem_filter.mp hX_in).2 (Finset.mem_filter.mp hY_in).2)
        intro a ha
        obtain ⟨A, hAπ, haA⟩ := π.exists_mem (Finset.mem_univ a)
        obtain ⟨C, hCτ, hAC⟩ := hcov.1.le hAπ
        have hCB : C = B := τ.eq_of_mem_parts hCτ hBτ (hAC haA) ha
        have hAsub : A ∈ subB := Finset.mem_filter.mpr ⟨hAπ, hCB ▸ hAC⟩
        rw [hsubB_eq, Finset.mem_insert, Finset.mem_singleton] at hAsub
        rcases hAsub with rfl | rfl
        · exact Finset.mem_union_left _ haA
        · exact Finset.mem_union_right _ haA
      have hparts_eq : π.parts = insert X (insert Y (τ.parts.erase B)) := by
        ext A
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hAπ
          obtain ⟨C, hCτ, hAC⟩ := hcov.1.le hAπ
          by_cases hCB : C = B
          · subst hCB
            have hAsub : A ∈ subB := Finset.mem_filter.mpr ⟨hAπ, hAC⟩
            rw [hsubB_eq, Finset.mem_insert, Finset.mem_singleton] at hAsub
            rcases hAsub with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · right; right
            have hC_in : C ∈ τ.parts.erase B := Finset.mem_erase.mpr ⟨hCB, hCτ⟩
            obtain ⟨A₀, hA₀eq⟩ := Finset.card_eq_one.mp (hrest_eq1 C hC_in)
            have hA_eq_A0 : A = A₀ := by
              have : A ∈ π.parts.filter (fun A => A ⊆ C) := Finset.mem_filter.mpr ⟨hAπ, hAC⟩
              rw [hA₀eq, Finset.mem_singleton] at this; exact this
            have hAeqC : A = C := by
              apply Finset.Subset.antisymm hAC
              intro a ha
              obtain ⟨A', hA'π, haA'⟩ := π.exists_mem (Finset.mem_univ a)
              obtain ⟨C', hC'τ, hA'C'⟩ := hcov.1.le hA'π
              have hC'eq : C' = C := τ.eq_of_mem_parts hC'τ hCτ (hA'C' haA') ha
              have : A' ∈ π.parts.filter (fun A => A ⊆ C) := Finset.mem_filter.mpr ⟨hA'π, hC'eq ▸ hA'C'⟩
              rw [hA₀eq, Finset.mem_singleton] at this
              exact (hA_eq_A0.trans this.symm).symm ▸ haA'
            exact ⟨hAeqC ▸ hCB, hAeqC ▸ hCτ⟩
        · rintro (rfl | rfl | ⟨hAB, hAτ⟩)
          · exact hXπ
          · exact hYπ
          · have hA_in : A ∈ τ.parts.erase B := Finset.mem_erase.mpr ⟨hAB, hAτ⟩
            obtain ⟨A₀, hA₀eq⟩ := Finset.card_eq_one.mp (hrest_eq1 A hA_in)
            have hA₀_in : A₀ ∈ π.parts.filter (fun Z => Z ⊆ A) := hA₀eq ▸ Finset.mem_singleton_self A₀
            have hA₀eqA : A₀ = A := by
              apply Finset.Subset.antisymm (Finset.mem_filter.mp hA₀_in).2
              intro a ha
              obtain ⟨A', hA'π, haA'⟩ := π.exists_mem (Finset.mem_univ a)
              obtain ⟨C', hC'τ, hA'C'⟩ := hcov.1.le hA'π
              have hC'eq : C' = A := τ.eq_of_mem_parts hC'τ hAτ (hA'C' haA') ha
              have : A' ∈ π.parts.filter (fun Z => Z ⊆ A) := Finset.mem_filter.mpr ⟨hA'π, hC'eq ▸ hA'C'⟩
              rw [hA₀eq, Finset.mem_singleton] at this
              exact this ▸ haA'
            exact hA₀eqA ▸ (Finset.mem_filter.mp hA₀_in).1
      exact ⟨⟨B, Finset.ne_empty_iff_nonempty.mp (τ.ne_bot hBτ)⟩,
        ⟨X, Finset.ne_empty_iff_nonempty.mp (π.ne_bot hXπ)⟩,
        ⟨Y, Finset.ne_empty_iff_nonempty.mp (π.ne_bot hYπ)⟩,
        hBτ, hXπ, hYπ, hXY, π.supIndep.pairwiseDisjoint hXπ hYπ hXY, hunion, hparts_eq⟩
    obtain ⟨B, X, Y, hBτ, hXπ, hYπ, hXY, hdisj, hunion, hparts_eq⟩ := hsplit
    -- Compute `projPart π (dSplit (leftComb B₀ L))` directly by induction on `L`!
    -- Wait: define a helper for `projPart π` on `dSplitGen` of any block `C ∈ τ.parts`:
    -- only `C = B` contributes `[e_X, e_Y]`, all other `C ≠ B` contribute `0` to multidegree `π`!
    let L := List.ofFn (fun i : Fin (τ.parts.card - 1) => blockToNonempty (ord i).1)
    let B₀ := blockToNonempty (anchorBlock hr τ)
    -- General helper: for any disjoint list `M` of blocks of `τ`, `dSplit (leftComb A M)`
    -- projected to multidegree `π` splits ONLY the unique occurrence of `B` into `[e_X, e_Y]`!
    -- Specifically, define `substSplit (U : NonemptySub r) : OddTensorAlg r := if U = B then gradedBracket (eGen X) (eGen Y) else 0`.
    have hsplit_eq : ∀ (C : NonemptySub r) (hC : C.1 ∈ τ.parts),
        ∀ (wL wR : OddTensorAlg r),
          (∀ w, wL.coeff w ≠ 0 → ∀ u, wR.coeff u ≠ 0 →
            ((w.toList.map Subtype.val : Multiset _) + (u.toList.map Subtype.val : Multiset _) + {C.1}) = τ.parts.val) →
          projPart π (wL * dSplitGen C * wR) =
            if C = B then wL * gradedBracket (eGen X) (eGen Y) * wR else 0 := by
      intro C hC wL wR hdeg
      unfold dSplitGen
      rw [Finset.mul_sum, Finset.sum_mul, map_sum]
      -- Each summand splits `C` into `U ⊔ (C \ U)`; its multidegree is `π` iff `C = B` and `(U = X ∨ U = Y)`!
      have hterm_proj : ∀ U ∈ C.1.powerset.filter (fun U => U.Nonempty ∧ (C.1 \ U).Nonempty),
          projPart π (wL * (if h : U.Nonempty ∧ (C.1 \ U).Nonempty then
              eGen ⟨U, h.1⟩ * eGen ⟨C.1 \ U, h.2⟩ else 0) * wR) =
            if h : C = B ∧ (U = X.1 ∨ U = Y.1) then
              wL * (if U = X.1 then eGen X * eGen Y else eGen Y * eGen X) * wR
            else 0 := by
        intro U hU
        have hUm := Finset.mem_filter.mp hU
        have hUC : U ⊆ C.1 := Finset.mem_powerset.mp hUm.1
        rw [dite_eq_left hUm.2]
        have hm_term : ∀ w, (wL * (eGen ⟨U, hUm.2.1⟩ * eGen ⟨C.1 \ U, hUm.2.2⟩) * wR).coeff w ≠ 0 →
            (w.toList.map Subtype.val : Multiset (Finset (Fin r))) + {C.1} = τ.parts.val + {U, C.1 \ U} := by
          intro w hw
          -- Expand `wL` and `wR` as sums of singles to track multidegrees.
          rw [oddTensorAlg_sum_single wL, oddTensorAlg_sum_single wR] at hw
          simp_rw [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hw
          have hex : ∃ a ∈ wL.coeff.support, ∃ b ∈ wR.coeff.support,
              (MonoidAlgebra.single a (wL.coeff a) * (eGen ⟨U, hUm.2.1⟩ * eGen ⟨C.1 \ U, hUm.2.2⟩) *
                MonoidAlgebra.single b (wR.coeff b)).coeff w ≠ 0 := by
            by_contra hall; push Not at hall
            exact hw (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => hall a ha b hb)
          obtain ⟨a, ha, b, hb, hne⟩ := hex
          rw [eGen, eGen, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, oddCoeff_single] at hne
          have hweq : a * (FreeMonoid.of ⟨U, hUm.2.1⟩ * FreeMonoid.of ⟨C.1 \ U, hUm.2.2⟩) * b = w := by
            by_contra hne'; exact hne (ite_eq_right hne')
          subst hweq
          have hab := hdeg a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
          change (((a.toList ++ ([⟨U, hUm.2.1⟩, ⟨C.1 \ U, hUm.2.2⟩] : List (NonemptySub r)) ++ b.toList).map Subtype.val : List _) : Multiset _) +
            {C.1} = τ.parts.val + {U, C.1 \ U}
          simp only [List.map_append, List.map_cons, List.map_nil, ← Multiset.coe_add,
            Multiset.insert_eq_cons]
          change _ + ({U} + ({C.1 \ U} + 0)) + _ + {C.1} = τ.parts.val + ({U} + {C.1 \ U})
          rw [← hab]
          abel
        by_cases hCB : C = B ∧ (U = X.1 ∨ U = Y.1)
        · rw [dite_eq_left hCB]
          rcases hCB with ⟨hCeq, hU | hU⟩
          · subst hCeq; subst hU
            rw [ite_eq_left rfl]
            have hBX : C.1 \ X.1 = Y.1 := by
              rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
            have hsubY : (⟨C.1 \ X.1, hUm.2.2⟩ : NonemptySub r) = Y := Subtype.ext hBX
            rw [hsubY]
            apply projPart_eq_self_of_hasMultideg
            intro w hw
            have h1 := hm_term w (by rwa [hsubY])
            rw [hBX] at h1
            have hval_pi : π.parts.val + {C.1} = τ.parts.val + {X.1, Y.1} := by
              have hX_not : X.1 ∉ τ.parts.erase C.1 := by
                intro hmem; have h2 := Finset.mem_erase.mp hmem
                obtain ⟨a, ha⟩ := X.2
                exact h2.1 (τ.eq_of_mem_parts h2.2 hBτ ha (hunion ▸ Finset.mem_union_left _ ha))
              have hY_not : Y.1 ∉ τ.parts.erase C.1 := by
                intro hmem; have h2 := Finset.mem_erase.mp hmem
                obtain ⟨a, ha⟩ := Y.2
                exact h2.1 (τ.eq_of_mem_parts h2.2 hBτ ha (hunion ▸ Finset.mem_union_right _ ha))
              rw [hparts_eq, Finset.insert_val_of_notMem (by simp [hXY, hX_not]),
                Finset.insert_val_of_notMem hY_not]
              have herase : (τ.parts.erase C.1).val + {C.1} = τ.parts.val := by
                have := congrArg Finset.val (Finset.insert_erase hBτ)
                rw [Finset.insert_val_of_notMem (Finset.notMem_erase C.1 τ.parts)] at this
                simpa [← Multiset.singleton_add, add_comm] using this
              rw [Multiset.cons_add, Multiset.cons_add, herase]
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            exact add_right_cancel (h1.trans hval_pi.symm)
          · subst hCeq; subst hU
            rw [ite_eq_right (Ne.symm hXY)]
            have hBY : C.1 \ Y.1 = X.1 := by
              rw [← hunion, Finset.union_sdiff_cancel_right hdisj]
            have hsubX : (⟨C.1 \ Y.1, hUm.2.2⟩ : NonemptySub r) = X := Subtype.ext hBY
            rw [hsubX]
            apply projPart_eq_self_of_hasMultideg
            intro w hw
            have h1 := hm_term w (by rwa [hsubX])
            rw [hBY] at h1
            have hval_pi : π.parts.val + {C.1} = τ.parts.val + {Y.1, X.1} := by
              have hX_not : X.1 ∉ τ.parts.erase C.1 := by
                intro hmem; have h2 := Finset.mem_erase.mp hmem
                obtain ⟨a, ha⟩ := X.2
                exact h2.1 (τ.eq_of_mem_parts h2.2 hBτ ha (hunion ▸ Finset.mem_union_left _ ha))
              have hY_not : Y.1 ∉ τ.parts.erase C.1 := by
                intro hmem; have h2 := Finset.mem_erase.mp hmem
                obtain ⟨a, ha⟩ := Y.2
                exact h2.1 (τ.eq_of_mem_parts h2.2 hBτ ha (hunion ▸ Finset.mem_union_right _ ha))
              rw [hparts_eq, Finset.insert_val_of_notMem (by simp [hXY, hX_not]),
                Finset.insert_val_of_notMem hY_not]
              have herase : (τ.parts.erase C.1).val + {C.1} = τ.parts.val := by
                have := congrArg Finset.val (Finset.insert_erase hBτ)
                rw [Finset.insert_val_of_notMem (Finset.notMem_erase C.1 τ.parts)] at this
                simpa [← Multiset.singleton_add, add_comm] using this
              rw [Multiset.cons_add, Multiset.cons_add, herase]
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            exact add_right_cancel (h1.trans hval_pi.symm)
        · rw [dite_eq_right hCB]
          -- Show no word in this term has multidegree `π.parts.val`!
          have hno : ∀ w, (wL * (eGen ⟨U, hUm.2.1⟩ * eGen ⟨C.1 \ U, hUm.2.2⟩) * wR).coeff w ≠ 0 →
              (w.toList.map Subtype.val : Multiset (Finset (Fin r))) ≠ π.parts.val := by
            intro w hw hEq
            have h1 := hm_term w hw
            rw [hEq] at h1
            -- First show `C = B`: if `C ≠ B`, then `U ∈ π.parts` is strictly contained in `C ∈ τ.parts.erase B ⊆ π.parts`, impossible!
            have hU_mem_pi : U ∈ π.parts := by
              have hmem1 : U ∈ π.parts.val + {C.1} := by rw [h1]; simp
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hmem1
              rcases hmem1 with hmem | rfl
              · exact hmem
              · exfalso
                obtain ⟨a, ha⟩ := hUm.2.2
                exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp ha).1
            have hCB_eq : C = B := by
              by_contra hneC
              have hC_pi : C.1 ∈ π.parts := by
                rw [hparts_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hneC (Subtype.ext h), hC⟩))
              obtain ⟨a, ha⟩ := hUm.2.1
              have hUCeq : U = C.1 := π.eq_of_mem_parts hU_mem_pi hC_pi ha (hUC ha)
              obtain ⟨b, hb⟩ := hUm.2.2
              exact (Finset.mem_sdiff.mp hb).2 (hUCeq.symm ▸ (Finset.mem_sdiff.mp hb).1)
            subst hCB_eq
            rw [hparts_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase] at hU_mem_pi
            rcases hU_mem_pi with hUX | hUY | ⟨hUCB, hUτ⟩
            · exact hCB ⟨rfl, Or.inl hUX⟩
            · exact hCB ⟨rfl, Or.inr hUY⟩
            · obtain ⟨a, ha⟩ := hUm.2.1
              exact hUCB (τ.eq_of_mem_parts hUτ hBτ ha (hUC ha))
          rw [oddTensorAlg_sum_single (wL * (eGen ⟨U, hUm.2.1⟩ * eGen ⟨C.1 \ U, hUm.2.2⟩) * wR), map_sum]
          refine Finset.sum_eq_zero fun w hw => ?_
          rw [projPart_single, ite_eq_right (hno w (Finsupp.mem_support_iff.mp hw))]
      rw [Finset.sum_congr rfl hterm_proj]
      by_cases hCB : C = B
      · subst hCB
        have hX_in : X.1 ∈ C.1.powerset.filter (fun U => U.Nonempty ∧ (C.1 \ U).Nonempty) := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hunion ▸ Finset.subset_union_left, X.2, by rw [← hunion, Finset.union_sdiff_cancel_left hdisj]; exact Y.2⟩
        have hY_in : Y.1 ∈ C.1.powerset.filter (fun U => U.Nonempty ∧ (C.1 \ U).Nonempty) := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hunion ▸ Finset.subset_union_right, Y.2, by rw [← hunion, Finset.union_sdiff_cancel_right hdisj]; exact X.2⟩
        rw [← Finset.sum_subset (s₁ := ({X.1, Y.1} : Finset (Finset (Fin r))))
          (by intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton] at hU; rcases hU with rfl | rfl <;> assumption)
          (fun U _ hnot => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; rw [dite_eq_right (by tauto)])]
        rw [Finset.sum_pair hXY, dite_eq_left ⟨rfl, Or.inl rfl⟩, dite_eq_left ⟨rfl, Or.inr rfl⟩,
          ite_eq_left rfl, ite_eq_right (Ne.symm hXY), ite_eq_left rfl, gradedBracket_eGen, mul_add, add_mul]
      · rw [ite_eq_right hCB]
        exact Finset.sum_eq_zero fun U _ => dite_eq_right (fun h => hCB h.1)
    -- Direct calculation via `dSplit_gradedBracket`:
    have hcomb_eval : ∀ (L' : List (NonemptySub r)) (hM : ((B₀ :: L').map Subtype.val : Multiset (Finset (Fin r))) = τ.parts.val),
        projPart π (dSplit (leftComb B₀ L')) =
          if hB0 : B₀ = B then
            leftComb X (Y :: L')
          else
            -- `B` appears uniquely in `L'`: write `L' = L₁ ++ [B] ++ L₂`!
            -- Then `projPart π (dSplit (leftComb B₀ L')) = (-1)^(L₁.length + 1) • (leftComb B₀ (L₁ ++ X :: Y :: L₂) + leftComb B₀ (L₁ ++ Y :: X :: L₂))`!
            ∑ j : Fin L'.length,
              if L'[j.1] = B then
                ((-1 : ℤ) ^ (j.1 + 1)) •
                  (leftComb B₀ (L'.take j.1 ++ X :: Y :: L'.drop (j.1 + 1)) +
                   leftComb B₀ (L'.take j.1 ++ Y :: X :: L'.drop (j.1 + 1)))
              else 0 := by
      -- Prove the generalized version for ANY `A : OddTensorAlg r`? No, prove by `List.reverseRecOn` on `L'`!
      -- Wait: `projPart π` only sees the FINAL multidegree `π.parts.val`, so define `dB : OddTensorAlg r →ₗ[ℤ] OddTensorAlg r`
      -- to be the derivation sending `eGen B ↦ [eGen X, eGen Y]` and `eGen C ↦ 0` for `C ≠ B`!!
      -- WHOA!! STOP EVERYTHING!!
      -- `dB` IS A GRADED DERIVATION OF DEGREE `+1` ON `OddTensorAlg r`!
      -- On EVERY word `w` of multidegree `τ`, **`projPart π (dSplit w) = dB w`**!!
      -- AND on `leftComb B₀ L'`, computing `dB (leftComb B₀ L')` by `dB_gradedBracket` takes **10 LINES**!!
      intro L' hM
      -- Define `dBList` and `dB`:
      let dBGen : NonemptySub r → OddTensorAlg r := fun C =>
        if C = B then gradedBracket (eGen X) (eGen Y) else 0
      let dBList : List (NonemptySub r) → OddTensorAlg r := dBListAux dBGen
      let dB : OddTensorAlg r →ₗ[ℤ] OddTensorAlg r :=
        oddTensorAlgLsum fun w => dBList w.toList
      have hdB_single : ∀ w c, dB (MonoidAlgebra.single w c) = c • dBList w.toList := fun w c =>
        oddTensorAlgLsum_single _ w c
      have hdB_eGen : ∀ C, dB (eGen C) = dBGen C := fun C => by
        simp [eGen, hdB_single, dBList, dBListAux, ← MonoidAlgebra.one_def]
      have hdB_homog : ∀ (C : NonemptySub r), IsHomogDeg 2 (dBGen C) := fun C => by
        dsimp only [dBGen]; split_ifs
        · exact isHomogDeg_gradedBracket (isHomogDeg_eGen X) (isHomogDeg_eGen Y)
        · exact isHomogDeg_zero 2
      have hdBList_homog : ∀ M : List (NonemptySub r), IsHomogDeg (M.length + 1) (dBList M) := by
        intro M
        induction M with
        | nil => exact isHomogDeg_zero 1
        | cons C rest ih =>
          simp only [dBList, dBListAux, List.length_cons]
          have h1 := isHomogDeg_mul (hdB_homog C) (isHomogDeg_single (FreeMonoid.ofList rest) 1)
          have h2 := isHomogDeg_mul (isHomogDeg_eGen C) ih
          rw [show rest.length + 1 + 1 = 2 + rest.length by omega]
          exact isHomogDeg_sub h1 (by rw [show 2 + rest.length = 1 + (rest.length + 1) by omega]; exact h2)
      have hdBList_app : ∀ M₁ M₂ : List (NonemptySub r),
          dBList (M₁ ++ M₂) =
            dBList M₁ * MonoidAlgebra.single (FreeMonoid.ofList M₂) 1 +
              ((-1 : ℤ) ^ M₁.length) • (MonoidAlgebra.single (FreeMonoid.ofList M₁) 1 * dBList M₂) := by
        intro M₁ M₂
        induction M₁ with
        | nil => simp [dBList, dBListAux, ← MonoidAlgebra.one_def]
        | cons C rest ih =>
          simp only [List.cons_append, dBList, dBListAux, List.length_cons] at ih ⊢
          rw [ih]
          have hmul : MonoidAlgebra.single (FreeMonoid.ofList (rest ++ M₂)) (1 : ℤ) =
              MonoidAlgebra.single (FreeMonoid.ofList rest) 1 * MonoidAlgebra.single (FreeMonoid.ofList M₂) 1 := by
            rw [MonoidAlgebra.single_mul_single, one_mul]; rfl
          have hcons : MonoidAlgebra.single (FreeMonoid.ofList (C :: rest)) (1 : ℤ) =
              eGen C * MonoidAlgebra.single (FreeMonoid.ofList rest) 1 := by
            rw [eGen, MonoidAlgebra.single_mul_single, one_mul]; rfl
          rw [hmul, hcons, mul_add, sub_mul, mul_smul_comm, pow_succ, mul_neg_one, neg_smul]
          simp only [mul_assoc]; abel
      have hdB_mul : ∀ {p : ℕ} {u v : OddTensorAlg r}, IsHomogDeg p u →
          dB (u * v) = dB u * v + ((-1 : ℤ) ^ p) • (u * dB v) := by
        intro p u v hu
        have husum : u = ∑ w ∈ u.coeff.support, MonoidAlgebra.single w (u.coeff w) := oddTensorAlg_sum_single u
        have hvsum : v = ∑ w ∈ v.coeff.support, MonoidAlgebra.single w (v.coeff w) := oddTensorAlg_sum_single v
        conv_lhs => rw [husum, hvsum]
        conv_rhs => rw [husum, hvsum]
        simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_sum, Finset.smul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        have hlen : wordLen w₁ = p := hu w₁ (Finsupp.mem_support_iff.mp hw₁)
        rw [MonoidAlgebra.single_mul_single, hdB_single, hdB_single, hdB_single]
        have hlist : (w₁ * w₂).toList = w₁.toList ++ w₂.toList := rfl
        rw [hlist, hdBList_app, ← hlen]
        change (u.coeff w₁ * v.coeff w₂) • _ = _
        have hw1 : MonoidAlgebra.single (FreeMonoid.ofList w₁.toList) (1 : ℤ) = MonoidAlgebra.single w₁ 1 := rfl
        have hw2 : MonoidAlgebra.single (FreeMonoid.ofList w₂.toList) (1 : ℤ) = MonoidAlgebra.single w₂ 1 := rfl
        rw [hw1, hw2, smul_add]
        have h1 : (u.coeff w₁ * v.coeff w₂) • (dBList w₁.toList * MonoidAlgebra.single w₂ 1) =
            (u.coeff w₁ • dBList w₁.toList) * MonoidAlgebra.single w₂ (v.coeff w₂) := by
          rw [show MonoidAlgebra.single w₂ (v.coeff w₂) = v.coeff w₂ • MonoidAlgebra.single w₂ 1 by simp,
            smul_mul_assoc, mul_smul_comm, smul_smul]
        have h2 : (u.coeff w₁ * v.coeff w₂) • (((-1 : ℤ) ^ w₁.toList.length) • (MonoidAlgebra.single w₁ 1 * dBList w₂.toList)) =
            ((-1 : ℤ) ^ wordLen w₁) • (MonoidAlgebra.single w₁ (u.coeff w₁) * (v.coeff w₂ • dBList w₂.toList)) := by
          rw [show MonoidAlgebra.single w₁ (u.coeff w₁) = u.coeff w₁ • MonoidAlgebra.single w₁ 1 by simp,
            smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
          congr 1; dsimp only [wordLen]; ring
        rw [h1, h2]
      have hdB_bracket : ∀ {p q : ℕ} {u v : OddTensorAlg r}, IsHomogDeg p u → IsHomogDeg q v →
          dB (gradedBracket u v) = gradedBracket (dB u) v + ((-1 : ℤ) ^ p) • gradedBracket u (dB v) := by
        intro p q u v hu hv
        have hdu : IsHomogDeg (p + 1) (dB u) := by
          rw [oddTensorAlg_sum_single u, map_sum]
          refine Finset.sum_induction _ (IsHomogDeg (p + 1)) (fun _ _ => isHomogDeg_add) (isHomogDeg_zero _) ?_
          intro w hw
          rw [hdB_single, ← hu w (Finsupp.mem_support_iff.mp hw)]
          exact isHomogDeg_smul _ (hdBList_homog w.toList)
        have hdv : IsHomogDeg (q + 1) (dB v) := by
          rw [oddTensorAlg_sum_single v, map_sum]
          refine Finset.sum_induction _ (IsHomogDeg (q + 1)) (fun _ _ => isHomogDeg_add) (isHomogDeg_zero _) ?_
          intro w hw
          rw [hdB_single, ← hv w (Finsupp.mem_support_iff.mp hw)]
          exact isHomogDeg_smul _ (hdBList_homog w.toList)
        rw [gradedBracket_homog hu hv, map_sub, map_smul, hdB_mul hu, hdB_mul hv,
          gradedBracket_homog hdu hv, gradedBracket_homog hu hdv]
        simp only [smul_add, smul_sub, smul_smul]
        have s1 : (-1 : ℤ) ^ (p * q) * (-1 : ℤ) ^ q = (-1 : ℤ) ^ ((p + 1) * q) := by
          rw [← pow_add]; congr 1; ring
        have s2 : (-1 : ℤ) ^ p * (-1 : ℤ) ^ (p * (q + 1)) = (-1 : ℤ) ^ (p * q) := by
          rw [← pow_add, show p + p * (q + 1) = p * q + 2 * p by ring, pow_add, pow_mul]; norm_num
        rw [s1, s2]; abel
      -- Step A: On EVERY element `y` of multidegree `τ`, `projPart π (dSplit y) = dB y`!
      have hproj_eq_dB : ∀ y : OddTensorAlg r, HasMultideg τ y → projPart π (dSplit y) = dB y := by
        intro y hy
        rw [oddTensorAlg_sum_single y, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [dSplit_single, hdB_single, map_smul]
        congr 1
        have hmw : (w.toList.map Subtype.val : Multiset (Finset (Fin r))) = τ.parts.val :=
          hy w (Finsupp.mem_support_iff.mp hw)
        -- Prove `projPart π (dSplitList M) = dBList M` by induction on splitting `w.toList = pre ++ [C] ++ suf`!
        have hlist_eq : ∀ (pre suf : List (NonemptySub r)),
            (Multiset.ofList (List.map Subtype.val (pre ++ suf))) = τ.parts.val →
            projPart π (MonoidAlgebra.single (FreeMonoid.ofList pre) 1 * dSplitList suf) =
              MonoidAlgebra.single (FreeMonoid.ofList pre) 1 * dBList suf := by
          intro pre suf
          induction suf generalizing pre with
          | nil => intro _; simp [dSplitList, dBList, dBListAux]
          | cons C rest ih =>
            intro hms
            simp only [dSplitList, dBList, dBListAux, mul_sub, map_sub]
            have hCτ : C.1 ∈ τ.parts := by
              have : C.1 ∈ Multiset.ofList (List.map Subtype.val (pre ++ C :: rest)) := by
                simp
              rwa [hms] at this
            have h1 : projPart π (MonoidAlgebra.single (FreeMonoid.ofList pre) 1 *
                (dSplitGen C * MonoidAlgebra.single (FreeMonoid.ofList rest) 1)) =
                MonoidAlgebra.single (FreeMonoid.ofList pre) 1 *
                (dBGen C * MonoidAlgebra.single (FreeMonoid.ofList rest) 1) := by
              rw [← mul_assoc, hsplit_eq C hCτ (MonoidAlgebra.single (FreeMonoid.ofList pre) 1)
                (MonoidAlgebra.single (FreeMonoid.ofList rest) 1) (by
                  intro a ha b hb
                  rw [oddCoeff_single] at ha hb
                  have ha' : a = FreeMonoid.ofList pre := by by_contra h; exact ha (ite_eq_right (Ne.symm h))
                  have hb' : b = FreeMonoid.ofList rest := by by_contra h; exact hb (ite_eq_right (Ne.symm h))
                  rw [ha', hb', ← hms]
                  simp only [List.map_append, List.map_cons]
                  change (pre.map Subtype.val : Multiset _) + (rest.map Subtype.val : Multiset _) + {C.1} =
                    ((pre.map Subtype.val ++ C.1 :: rest.map Subtype.val : List _) : Multiset _)
                  rw [← Multiset.coe_add,
                    show (↑(C.1 :: rest.map Subtype.val) : Multiset _) = C.1 ::ₘ ↑(rest.map Subtype.val) from rfl,
                    ← Multiset.singleton_add]
                  abel)]
              dsimp only [dBGen]
              split_ifs <;> simp [mul_assoc]
            have h2 : projPart π (MonoidAlgebra.single (FreeMonoid.ofList pre) 1 * (eGen C * dSplitList rest)) =
                MonoidAlgebra.single (FreeMonoid.ofList pre) 1 * (eGen C * dBList rest) := by
              have hpreC : MonoidAlgebra.single (FreeMonoid.ofList pre) (1 : ℤ) * eGen C =
                  MonoidAlgebra.single (FreeMonoid.ofList (pre ++ [C])) 1 := by
                rw [eGen, MonoidAlgebra.single_mul_single, one_mul]; rfl
              rw [← mul_assoc, hpreC, ← mul_assoc, hpreC]
              exact ih (pre ++ [C]) (by simpa [List.append_assoc] using hms)
            rw [h1, h2]
        have h0 := hlist_eq [] w.toList (by simpa using hmw)
        simpa [← MonoidAlgebra.one_def] using h0
      -- Step B: Compute `dB (leftComb B₀ L')`!
      have hleft_deg : HasMultideg τ (leftComb B₀ L') := by
        -- Same multiset argument as `hasMultideg_leftComb`!
        have hgen : ∀ (A : NonemptySub r) (M : List (NonemptySub r)) (w : FreeMonoid (NonemptySub r)),
            (leftComb A M).coeff w ≠ 0 →
            (w.toList : Multiset (NonemptySub r)) = (A :: M : Multiset (NonemptySub r)) := by
          intro A M
          induction M using List.reverseRecOn with
          | nil =>
            intro w hw
            rw [leftComb_nil, eGen, oddCoeff_single] at hw
            by_cases h : FreeMonoid.of A = w
            · subst h; rfl
            · exact absurd (ite_eq_right h) hw
          | append_singleton M C ih =>
            intro w hw
            rw [leftComb_concat, gradedBracket_homog (isHomogDeg_leftComb A M) (isHomogDeg_eGen C),
              oddCoeff_sub, oddCoeff_smul] at hw
            have hcase : (leftComb A M * eGen C).coeff w ≠ 0 ∨ (eGen C * leftComb A M).coeff w ≠ 0 := by
              by_contra h; push Not at h; rw [h.1, h.2, mul_zero, sub_zero] at hw; exact hw rfl
            rcases hcase with h1 | h2
            · rw [oddCoeff_mul] at h1
              have hex : ∃ p ∈ (leftComb A M).coeff.support ×ˢ (eGen C).coeff.support, p.1 * p.2 = w := by
                by_contra hall; push Not at hall; exact h1 (Finset.sum_eq_zero fun p hp => ite_eq_right (hall p hp))
              obtain ⟨⟨w₁, w₂⟩, hp, rfl⟩ := hex
              have hw1 := ih w₁ (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hp).1)
              have hw2 : w₂ = FreeMonoid.of C := by
                have := (Finset.mem_product.mp hp).2
                rw [eGen, Finsupp.mem_support_iff, oddCoeff_single] at this
                by_contra hne'; exact this (ite_eq_right (Ne.symm hne'))
              subst hw2
              change ((w₁.toList ++ [C] : List (NonemptySub r)) : Multiset (NonemptySub r)) = _
              rw [← Multiset.coe_add, hw1, Multiset.coe_add, List.cons_append]
            · rw [oddCoeff_mul] at h2
              have hex : ∃ p ∈ (eGen C).coeff.support ×ˢ (leftComb A M).coeff.support, p.1 * p.2 = w := by
                by_contra hall; push Not at hall; exact h2 (Finset.sum_eq_zero fun p hp => ite_eq_right (hall p hp))
              obtain ⟨⟨w₁, w₂⟩, hp, rfl⟩ := hex
              have hw2 := ih w₂ (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hp).2)
              have hw1 : w₁ = FreeMonoid.of C := by
                have := (Finset.mem_product.mp hp).1
                rw [eGen, Finsupp.mem_support_iff, oddCoeff_single] at this
                by_contra hne'; exact this (ite_eq_right (Ne.symm hne'))
              subst hw1
              change ((C :: w₂.toList : List (NonemptySub r)) : Multiset (NonemptySub r)) = _
              have hcons : ((C :: w₂.toList : List (NonemptySub r)) : Multiset (NonemptySub r)) =
                  (([C] : List (NonemptySub r)) : Multiset (NonemptySub r)) + (w₂.toList : Multiset (NonemptySub r)) := rfl
              rw [hcons, hw2, add_comm, Multiset.coe_add, List.cons_append]
        intro w hw
        have h1 := congrArg (Multiset.map Subtype.val) (hgen B₀ L' w hw)
        rw [Multiset.map_coe, Multiset.map_coe] at h1
        exact h1.trans hM
      rw [hproj_eq_dB _ hleft_deg]
      -- Compute `dB (leftComb B₀ L')` by `List.reverseRecOn` on `L'`!
      have hdB_comb : ∀ (M : List (NonemptySub r)),
          (B₀ = B → B ∉ M) →
          dB (leftComb B₀ M) =
            if B₀ = B then leftComb X (Y :: M)
            else ∑ j : Fin M.length,
              if M[j.1] = B then
                ((-1 : ℤ) ^ (j.1 + 1)) •
                  (leftComb B₀ (M.take j.1 ++ X :: Y :: M.drop (j.1 + 1)) +
                   leftComb B₀ (M.take j.1 ++ Y :: X :: M.drop (j.1 + 1)))
              else 0 := by
        intro M
        induction M using List.reverseRecOn with
        | nil =>
          intro _
          simp only [leftComb_nil, hdB_eGen, dBGen, List.length_nil]
          split_ifs
          · rfl
          · simp
        | append_singleton M C ih =>
          intro hnotB
          rw [leftComb_concat, hdB_bracket (isHomogDeg_leftComb B₀ M) (isHomogDeg_eGen C),
            hdB_eGen C, ih (fun h => fun hm => hnotB h (List.mem_append_left _ hm))]
          by_cases hB0 : B₀ = B
          · have hCB : C ≠ B := fun h => hnotB hB0 (List.mem_append_right _ (h ▸ List.mem_singleton_self B))
            rw [ite_eq_left hB0, ite_eq_left hB0]
            simp only [dBGen, ite_eq_right hCB, map_zero, smul_zero, add_zero]
            have : Y :: (M ++ [C]) = (Y :: M) ++ [C] := rfl
            rw [this, leftComb_concat]
          · rw [ite_eq_right hB0, ite_eq_right hB0]
            -- Split `∑ j : Fin (M ++ [C]).length` into `j < M.length` and `j = M.length`!
            have hlen : (M ++ [C]).length = M.length + 1 := by simp
            let eFin : Fin (M ++ [C]).length ≃ Fin (M.length + 1) := finCongr hlen
            rw [← Fintype.sum_equiv eFin.symm _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
            rw [map_sum, LinearMap.sum_apply]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => ?_
              have hj : (eFin.symm j.castSucc).1 = j.1 := by simp [eFin]
              have hget : (M ++ [C])[(eFin.symm j.castSucc).1] = M[j.1] := by
                simp only [hj]; exact List.getElem_append_left j.2
              rw [hget]
              split_ifs
              · rw [map_zsmul, map_add, LinearMap.smul_apply, LinearMap.add_apply]
                congr 1
                have htake : (M ++ [C]).take j.1 = M.take j.1 := List.take_append_of_le_length (by omega)
                have hdrop : (M ++ [C]).drop (j.1 + 1) = M.drop (j.1 + 1) ++ [C] :=
                  List.drop_append_of_le_length (by omega)
                simp only [hj, htake, hdrop]
                have h1 : M.take j.1 ++ X :: Y :: (M.drop (j.1 + 1) ++ [C]) =
                    (M.take j.1 ++ X :: Y :: M.drop (j.1 + 1)) ++ [C] := by simp
                have h2 : M.take j.1 ++ Y :: X :: (M.drop (j.1 + 1) ++ [C]) =
                    (M.take j.1 ++ Y :: X :: M.drop (j.1 + 1)) ++ [C] := by simp
                rw [h1, h2, leftComb_concat, leftComb_concat]
              · simp
            · have hlast : (eFin.symm (Fin.last M.length)).1 = M.length := by simp [eFin]
              have hget : (M ++ [C])[(eFin.symm (Fin.last M.length)).1] = C := by
                simp [hlast]
              rw [hget]
              dsimp only [dBGen]
              split_ifs with hCB
              · -- Apply graded Jacobi: `[A, [e_X, e_Y]] = [[A, e_X], e_Y] + [[A, e_Y], e_X]`!
                rw [gradedBracket_jacobi (isHomogDeg_leftComb B₀ M) (isHomogDeg_eGen X) (isHomogDeg_eGen Y)]
                simp only [mul_one, pow_one, neg_smul, one_zsmul, sub_neg_eq_add, hlast]
                have htake : (M ++ [C]).take M.length = M := by simp
                have hdrop : (M ++ [C]).drop (M.length + 1) = [] := by simp
                rw [htake, hdrop]
                have h1 : M ++ [X, Y] = (M ++ [X]) ++ [Y] := by simp
                have h2 : M ++ [Y, X] = (M ++ [Y]) ++ [X] := by simp
                rw [h1, h2, leftComb_concat, leftComb_concat, leftComb_concat, leftComb_concat]
              · simp
      have hnotB : B₀ = B → B ∉ L' := by
        rintro hB0 hBin
        -- Since `(B₀ :: L').map val = τ.parts.val` is nodup (`τ.parts` is a Finset!), `B₀ ∉ L'`!
        have hnd : ((B₀ :: L').map Subtype.val).Nodup := by
          have := τ.parts.nodup
          rwa [← hM] at this
        rw [List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_map_of_mem (hB0 ▸ hBin))
      exact hdB_comb L' hnotB
    -- Apply `hcomb_eval` to `L` and verify every resulting comb lies in `oddLieSpace hr π`!
    have hM_L : ((B₀ :: L).map Subtype.val : Multiset (Finset (Fin r))) = τ.parts.val := by
      -- Already proved inside `hasMultideg_leftComb`!
      have hnodup : ((B₀ :: L).map Subtype.val).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · rw [List.mem_map]; rintro ⟨U, hU, heq⟩
          rw [List.mem_ofFn] at hU; obtain ⟨i, rfl⟩ := hU
          exact (ord i).2 (Subtype.ext heq)
        · rw [List.map_ofFn, List.nodup_ofFn]
          intro i j hij; exact ord.injective (Subtype.ext (Subtype.ext hij))
      have hdedup : (Multiset.ofList ((B₀ :: L).map Subtype.val)).dedup =
          Multiset.ofList ((B₀ :: L).map Subtype.val) :=
        (Multiset.coe_nodup.mpr hnodup).dedup
      rw [← hdedup, ← Multiset.toFinset_val]
      congr 1; ext U
      simp only [Multiset.mem_toFinset, Multiset.mem_coe, List.mem_map, List.mem_cons, List.mem_ofFn, L, B₀]
      constructor
      · rintro ⟨V, rfl | ⟨i, rfl⟩, rfl⟩
        · exact (anchorBlock hr τ).2
        · exact (ord i).1.2
      · intro hU
        by_cases hanc : (⟨U, hU⟩ : τ.parts) = anchorBlock hr τ
        · exact ⟨blockToNonempty (anchorBlock hr τ), Or.inl rfl, congrArg Subtype.val hanc.symm⟩
        · refine ⟨blockToNonempty (ord (ord.symm ⟨⟨U, hU⟩, hanc⟩)).1, Or.inr ⟨_, rfl⟩, ?_⟩
          simp [blockToNonempty]
    change projPart π (dSplit (leftComb B₀ L)) ∈ oddLieSpace hr π
    rw [hcomb_eval L hM_L]
    split_ifs with hB0
    · -- Anchor block `B₀ = B` splits into `X ⊔ Y`; either `0 ∈ X` or `0 ∈ Y`!
      have h0B : (⟨0, hr⟩ : Fin r) ∈ X.1 ∪ Y.1 := by
        rw [hunion, ← hB0]; exact zero_mem_anchorBlock hr τ
      rw [Finset.mem_union] at h0B
      have hL_in_pi : ∀ U ∈ L, U.1 ∈ π.parts ∧ U.1 ≠ X.1 ∧ U.1 ≠ Y.1 := by
        intro U hU
        rw [List.mem_ofFn] at hU; obtain ⟨i, rfl⟩ := hU
        have hneB : (ord i).1.1 ≠ B.1 := fun h => (ord i).2 (Subtype.ext (h.trans (congrArg Subtype.val hB0.symm)))
        have hUpi : (ord i).1.1 ∈ π.parts := by
          rw [hparts_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hneB, (ord i).1.2⟩))
        refine ⟨hUpi, ?_, ?_⟩
        · intro heq; obtain ⟨a, ha⟩ := X.2
          exact hneB (τ.eq_of_mem_parts (ord i).1.2 hBτ (heq.symm ▸ ha) (hunion ▸ Finset.mem_union_left _ ha))
        · intro heq; obtain ⟨a, ha⟩ := Y.2
          exact hneB (τ.eq_of_mem_parts (ord i).1.2 hBτ (heq.symm ▸ ha) (hunion ▸ Finset.mem_union_right _ ha))
      have hL_nodup : L.Nodup := by
        rw [List.nodup_ofFn]; intro i j hij
        exact ord.injective (Subtype.ext (Subtype.ext (congrArg (fun u : NonemptySub r => u.1) hij)))
      rcases h0B with h0X | h0Y
      · have hancX : X = blockToNonempty (anchorBlock hr π) :=
          Subtype.ext (congrArg (fun b : π.parts => b.1) ((anchorBlock_eq_iff hr π ⟨X.1, hXπ⟩).mpr h0X))
        have hancX' : X.1 = (anchorBlock hr π).1 := congrArg Subtype.val hancX
        rw [hancX]
        apply leftComb_mem_oddLieSpace hr π (Y :: L)
        · intro U hU
          rw [List.mem_cons] at hU
          rcases hU with rfl | hUL
          · exact ⟨hYπ, by rw [← hancX']; exact Ne.symm hXY⟩
          · exact ⟨(hL_in_pi U hUL).1, by rw [← hancX']; exact (hL_in_pi U hUL).2.1⟩
        · rw [List.nodup_cons]
          exact ⟨fun h => (hL_in_pi Y h).2.2 rfl, hL_nodup⟩
        · have hpos := parts_card_pos hr τ
          simp [L, hcov.2]; omega
      · have hancY : Y = blockToNonempty (anchorBlock hr π) :=
          Subtype.ext (congrArg (fun b : π.parts => b.1) ((anchorBlock_eq_iff hr π ⟨Y.1, hYπ⟩).mpr h0Y))
        have hancY' : Y.1 = (anchorBlock hr π).1 := congrArg Subtype.val hancY
        -- Note `leftComb X (Y :: L) = leftComb Y (X :: L)` since `[e_X, e_Y] = [e_Y, e_X]`!
        have hswap : leftComb X (Y :: L) = leftComb Y (X :: L) := by
          simp only [leftComb, List.foldl_cons, gradedBracket_eGen_comm X Y]
        rw [hswap, hancY]
        apply leftComb_mem_oddLieSpace hr π (X :: L)
        · intro U hU
          rw [List.mem_cons] at hU
          rcases hU with rfl | hUL
          · exact ⟨hXπ, by rw [← hancY']; exact hXY⟩
          · exact ⟨(hL_in_pi U hUL).1, by rw [← hancY']; exact (hL_in_pi U hUL).2.2⟩
        · rw [List.nodup_cons]
          exact ⟨fun h => (hL_in_pi X h).2.1 rfl, hL_nodup⟩
        · have hpos := parts_card_pos hr τ
          simp [L, hcov.2]; omega
    · -- Non-anchor block `B ∈ L` splits: `B₀` stays the anchor block of `π`!
      have hB0_pi : B₀.1 ∈ π.parts := by
        rw [hparts_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h => hB0 (Subtype.ext h), (anchorBlock hr τ).2⟩))
      have hancB0 : B₀ = blockToNonempty (anchorBlock hr π) :=
        Subtype.ext (congrArg (fun b : π.parts => b.1) ((anchorBlock_eq_iff hr π ⟨B₀.1, hB0_pi⟩).mpr (zero_mem_anchorBlock hr τ)))
      have hancB0' : B₀.1 = (anchorBlock hr π).1 := congrArg Subtype.val hancB0
      have hX_ne_B0 : X.1 ≠ B₀.1 := by
        intro heq; obtain ⟨a, ha⟩ := X.2
        exact hB0 (Subtype.ext (τ.eq_of_mem_parts (anchorBlock hr τ).2 hBτ (heq ▸ ha) (hunion ▸ Finset.mem_union_left _ ha)))
      have hY_ne_B0 : Y.1 ≠ B₀.1 := by
        intro heq; obtain ⟨a, ha⟩ := Y.2
        exact hB0 (Subtype.ext (τ.eq_of_mem_parts (anchorBlock hr τ).2 hBτ (heq ▸ ha) (hunion ▸ Finset.mem_union_right _ ha)))
      have hL_nodup : L.Nodup := by
        rw [List.nodup_ofFn]; intro i j hij
        exact ord.injective (Subtype.ext (Subtype.ext (congrArg (fun u : NonemptySub r => u.1) hij)))
      refine Submodule.sum_mem _ fun j _ => ?_
      split_ifs with hjB
      · refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
        all_goals
          rw [hancB0]
          apply leftComb_mem_oddLieSpace hr π
          · intro U hU
            simp only [List.mem_append, List.mem_cons] at hU
            rcases hU with h1 | rfl | rfl | h2
            · have hUL : U ∈ L := List.mem_of_mem_take h1
              have hneB : U ≠ B := by
                intro hEq; subst hEq
                have hi := List.mem_iff_getElem.mp h1
                obtain ⟨i, hi_lt, hi_eq⟩ := hi
                rw [List.getElem_take] at hi_eq
                have hlt : i < j.1 := by
                  have := List.length_take_le j.1 L; omega
                have := (List.Nodup.getElem_inj_iff hL_nodup).mp (hi_eq.trans hjB.symm)
                omega
              rw [List.mem_ofFn] at hUL; obtain ⟨i, rfl⟩ := hUL
              refine ⟨by rw [hparts_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨fun h => hneB (Subtype.ext h), (ord i).1.2⟩)), ?_⟩
              rw [← hancB0']; exact fun h => (ord i).2 (Subtype.ext h)
            · first
                | exact ⟨hXπ, by rw [← hancB0']; exact hX_ne_B0⟩
                | exact ⟨hYπ, by rw [← hancB0']; exact hY_ne_B0⟩
            · first
                | exact ⟨hYπ, by rw [← hancB0']; exact hY_ne_B0⟩
                | exact ⟨hXπ, by rw [← hancB0']; exact hX_ne_B0⟩
            · have hUL : U ∈ L := List.mem_of_mem_drop h2
              have hneB : U ≠ B := by
                intro hEq; subst hEq
                obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp h2
                rw [List.getElem_drop] at hi_eq
                have := (List.Nodup.getElem_inj_iff hL_nodup).mp (hi_eq.trans hjB.symm)
                omega
              rw [List.mem_ofFn] at hUL; obtain ⟨i, rfl⟩ := hUL
              refine ⟨by rw [hparts_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨fun h => hneB (Subtype.ext h), (ord i).1.2⟩)), ?_⟩
              rw [← hancB0']; exact fun h => (ord i).2 (Subtype.ext h)
          · -- Nodup of `L.take j ++ [X, Y] ++ L.drop (j + 1)` (or `[Y, X]`)
            have htd : L.take j.1 ++ [L[j.1]] ++ L.drop (j.1 + 1) = L := by
              simp
            have hnodup_td : (L.take j.1 ++ L.drop (j.1 + 1)).Nodup := by
              have := htd ▸ hL_nodup
              simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_singleton] at this ⊢
              exact ⟨this.1.1, this.2.1, fun a ha b hb => this.2.2 a (Or.inl ha) b hb⟩
            have hXnotL : X ∉ L := by
              intro hX_in; rw [List.mem_ofFn] at hX_in; obtain ⟨i, hi⟩ := hX_in
              obtain ⟨a, ha⟩ := X.2
              have h1 : (ord i).1.1 = B.1 := τ.eq_of_mem_parts (ord i).1.2 hBτ (congrArg Subtype.val hi ▸ ha)
                (hunion ▸ Finset.mem_union_left _ ha)
              have hXeqB : X.1 = B.1 := (congrArg Subtype.val hi).symm.trans h1
              obtain ⟨b, hb⟩ := Y.2
              exact Finset.disjoint_left.mp hdisj (hXeqB.symm ▸ (hunion ▸ Finset.mem_union_right _ hb)) hb
            have hYnotL : Y ∉ L := by
              intro hY_in; rw [List.mem_ofFn] at hY_in; obtain ⟨i, hi⟩ := hY_in
              obtain ⟨a, ha⟩ := Y.2
              have h1 : (ord i).1.1 = B.1 := τ.eq_of_mem_parts (ord i).1.2 hBτ (congrArg Subtype.val hi ▸ ha)
                (hunion ▸ Finset.mem_union_right _ ha)
              have hYeqB : Y.1 = B.1 := (congrArg Subtype.val hi).symm.trans h1
              obtain ⟨b, hb⟩ := X.2
              exact Finset.disjoint_left.mp hdisj hb (hYeqB.symm ▸ (hunion ▸ Finset.mem_union_left _ hb))
            rw [List.nodup_append] at hnodup_td ⊢
            refine ⟨hnodup_td.1, ?_, ?_⟩
            · simp only [List.nodup_cons, List.mem_cons]
              refine ⟨?_, ?_, hnodup_td.2.1⟩
              · rintro (h | h)
                · first | exact hXY (congrArg Subtype.val h) | exact hXY (congrArg Subtype.val h).symm
                · first | exact hXnotL (List.mem_of_mem_drop h) | exact hYnotL (List.mem_of_mem_drop h)
              · intro h; first | exact hYnotL (List.mem_of_mem_drop h) | exact hXnotL (List.mem_of_mem_drop h)
            · intro a ha b hb
              simp only [List.mem_cons] at hb
              rcases hb with rfl | rfl | hbd
              · first | exact fun h => hXnotL (h ▸ List.mem_of_mem_take ha) | exact fun h => hYnotL (h ▸ List.mem_of_mem_take ha)
              · first | exact fun h => hYnotL (h ▸ List.mem_of_mem_take ha) | exact fun h => hXnotL (h ▸ List.mem_of_mem_take ha)
              · exact hnodup_td.2.2 a ha b hbd
          · simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
            have hLlen : L.length = τ.parts.card - 1 := by simp [L]
            have hjlt : j.1 < L.length := j.2
            have hpos : 1 ≤ τ.parts.card := Finset.card_pos.mpr ⟨B.1, hBτ⟩
            rw [hcov.2]; omega
      · exact Submodule.zero_mem _
  · simp
  · intro x y _ _ hx hy; rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx

/-- The cover differential `dCover hr hcov : oddLieSpace hr τ →ₗ[ℤ] oddLieSpace hr π`. -/
noncomputable def dCover {r : ℕ} (hr : 1 ≤ r) {π τ : SetPart r} (hcov : IsCover π τ) :
    oddLieSpace hr τ →ₗ[ℤ] oddLieSpace hr π where
  toFun x := ⟨projPart π (dSplit x.1), projPart_dSplit_mem_oddLieSpace hr hcov x.2⟩
  map_add' x y := Subtype.ext (by simp [map_add])
  map_smul' c x := Subtype.ext (by
    change projPart π (dSplit (c • x.1)) = c • projPart π (dSplit x.1)
    rw [map_smul, map_smul])

lemma dCover_val {r : ℕ} (hr : 1 ≤ r) {π τ : SetPart r} (hcov : IsCover π τ)
    (x : oddLieSpace hr τ) :
    (dCover hr hcov x).1 = projPart π (dSplit x.1) := rfl

lemma projPart_hasMultideg {r : ℕ} (π : SetPart r) (x : OddTensorAlg r) :
    HasMultideg π (projPart π x) := by
  intro w hw
  rw [oddTensorAlg_sum_single x, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hw
  have hex : ∃ u ∈ x.coeff.support, (projPart π (MonoidAlgebra.single u (x.coeff u))).coeff w ≠ 0 := by
    by_contra hall; push Not at hall
    exact hw (Finset.sum_eq_zero hall)
  obtain ⟨u, _, hu⟩ := hex
  rw [projPart_single] at hu
  split_ifs at hu with hmu
  · rw [oddCoeff_single] at hu
    by_cases huw : u = w
    · subst huw; exact hmu
    · exact absurd (ite_eq_right huw) hu
  · simp at hu

lemma oddLieSpace_hasMultideg {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) {x : OddTensorAlg r}
    (hx : x ∈ oddLieSpace hr π) : HasMultideg π x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ord, rfl⟩ := hy
    exact hasMultideg_leftComb hr π ord
  | zero => intro w hw; simp at hw
  | add y z _ _ hy hz =>
    intro w hw
    by_cases h1 : y.coeff w ≠ 0
    · exact hy w h1
    · push Not at h1
      have h2 : z.coeff w ≠ 0 := by
        intro h2; rw [oddCoeff_add, h1, h2, add_zero] at hw; exact hw rfl
      exact hz w h2
  | smul c y _ hy =>
    intro w hw
    rw [oddCoeff_smul] at hw
    exact hy w (right_ne_zero_of_mul hw)

/-- **`d_Cover² = 0` on every two-step interval** (`|π| = |τ| + 2`):
`∑_{π ⋖ ρ ⋖ τ} dCover (π ⋖ ρ) ∘ dCover (ρ ⋖ τ) = 0`. -/
theorem sum_dCover_comp_dCover {r : ℕ} (hr : 1 ≤ r) {π τ : SetPart r}
    (_hstep : π < τ ∧ π.parts.card = τ.parts.card + 2) (x : oddLieSpace hr τ) :
    ∑ ρ : {ρ : SetPart r // IsCover π ρ ∧ IsCover ρ τ},
      (dCover hr ρ.2.1 (dCover hr ρ.2.2 x)).1 = 0 := by
  have hzero : projPart π (dSplit (dSplit x.1)) = 0 := by
    have hdd : dSplit (dSplit x.1) = 0 := LinearMap.congr_fun (dSplit_comp_dSplit r) x.1
    rw [hdd, map_zero]
  have hx_deg : HasMultideg τ x.1 := oddLieSpace_hasMultideg hr τ x.2
  rw [dSplit_eq_sum_covers hr τ x.1 hx_deg, map_sum, map_sum] at hzero
  have hterm : ∀ ρ ∈ Finset.univ.filter (fun ρ : SetPart r => IsCover ρ τ),
      projPart π (dSplit (projPart ρ (dSplit x.1))) =
        if IsCover π ρ then projPart π (dSplit (projPart ρ (dSplit x.1))) else 0 := by
    intro ρ hρ
    by_cases hπρ : IsCover π ρ
    · rw [ite_eq_left hπρ]
    · rw [ite_eq_right hπρ]
      rw [dSplit_eq_sum_covers hr ρ _ (projPart_hasMultideg ρ _), map_sum]
      refine Finset.sum_eq_zero fun π' hπ' => ?_
      have hne : π ≠ π' := fun h => hπρ (h ▸ (Finset.mem_filter.mp hπ').2)
      exact projPart_eq_zero_of_ne hne (projPart_hasMultideg π' _)
  rw [Finset.sum_congr rfl hterm] at hzero
  have hfilt : ∑ ρ ∈ Finset.univ.filter (fun ρ : SetPart r => IsCover ρ τ),
      (if IsCover π ρ then projPart π (dSplit (projPart ρ (dSplit x.1))) else 0) =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : SetPart r => IsCover π ρ ∧ IsCover ρ τ),
        projPart π (dSplit (projPart ρ (dSplit x.1))) := by
    rw [← Finset.sum_filter]
    congr 1
    ext ρ; simp [and_comm]
  rw [hfilt] at hzero
  rw [← hzero]
  refine Finset.sum_bij (fun ρ _ => ρ.1)
    (fun ρ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ρ.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun ρ hρ => ⟨⟨ρ, (Finset.mem_filter.mp hρ).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-! ## Section 4: The Minimal Odd Free Lie Cobar Complex `D^•_Lie(D)` and Chain Map `Φ` -/

/-- Set partitions of `Fin r` with exactly `m` blocks. -/
abbrev PartOfCard (r m : ℕ) := {π : SetPart r // π.parts.card = m}

lemma eq_top_of_parts_card_eq_one {r : ℕ} (hr1 : 1 ≤ r) {π : SetPart r}
    (h : π.parts.card = 1) : π = ⊤ :=
  (eq_top_iff_parts_card_eq_one hr1 π).mpr h

/-- The canonical `S`-linear map `(M₁ ⊗[ℤ] N₁) →ₗ[S] (M₂ ⊗[ℤ] N₂)` induced by an `S`-linear map
`f : M₁ →ₗ[S] M₂` and a `ℤ`-linear map `g : N₁ →ₗ[ℤ] N₂`. -/
noncomputable def tensorMapS {S M₁ M₂ N₁ N₂ : Type*} [CommRing S]
    [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module S M₂]
    [AddCommGroup N₁] [AddCommGroup N₂]
    (f : M₁ →ₗ[S] M₂) (g : N₁ →ₗ[ℤ] N₂) :
    (M₁ ⊗[ℤ] N₁) →ₗ[S] (M₂ ⊗[ℤ] N₂) where
  toFun := TensorProduct.map (f.restrictScalars ℤ) g
  map_add' := map_add _
  map_smul' s x := by
    induction x using TensorProduct.inductionOn with
    | tmul m n =>
      change TensorProduct.map (f.restrictScalars ℤ) g ((s • m) ⊗ₜ[ℤ] n) =
        s • TensorProduct.map (f.restrictScalars ℤ) g (m ⊗ₜ[ℤ] n)
      simp only [TensorProduct.map_tmul, LinearMap.coe_restrictScalars, map_smul]
      rfl
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

@[simp] lemma tensorMapS_tmul {S M₁ M₂ N₁ N₂ : Type*} [CommRing S]
    [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module S M₂]
    [AddCommGroup N₁] [AddCommGroup N₂]
    (f : M₁ →ₗ[S] M₂) (g : N₁ →ₗ[ℤ] N₂) (m : M₁) (n : N₁) :
    tensorMapS f g (m ⊗ₜ[ℤ] n) = f m ⊗ₜ[ℤ] g n :=
  rfl

/-- Degree-`j` cochain space of the minimal odd free Lie cobar complex `D^•_Lie(D)`
(`j = 0` corresponds to cohomological degree `-1` in `paper.tex`, i.e., `|π| = j + 1`). -/
abbrev lieSpace {S : Type*} [CommRing S] {r : ℕ} (hr1 : 1 ≤ r) (D : PartDiagram S r) (j : ℕ) :
    Type _ :=
  ∀ π : PartOfCard r (j + 1), D.obj π.1 ⊗[ℤ] oddLieSpace hr1 π.1

/-- Differential `d_D : D^j_Lie(D) →ₗ[S] D^{j+1}_Lie(D)` of the minimal odd free Lie cobar complex. -/
noncomputable def lieDiff {S : Type*} [CommRing S] {r : ℕ} (hr1 : 1 ≤ r) (D : PartDiagram S r)
    (j : ℕ) :
    lieSpace hr1 D j →ₗ[S] lieSpace hr1 D (j + 1) where
  toFun x π :=
    ∑ τ : {τ : PartOfCard r (j + 1) // IsCover π.1 τ.1},
      tensorMapS (D.map τ.2.1.le) (dCover hr1 τ.2) (x τ.1)
  map_add' x y := funext fun π => by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' s x := funext fun π => by
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]

/-- **`d_D² = 0`** for the minimal odd free Lie cobar complex on ANY diagram `D : PartDiagram S r`. -/
theorem lieDiff_comp_lieDiff {S : Type*} [CommRing S] {r : ℕ} (hr1 : 1 ≤ r) (D : PartDiagram S r)
    (j : ℕ) :
    (lieDiff hr1 D (j + 1)).comp (lieDiff hr1 D j) = 0 := by
  apply LinearMap.ext; intro x; funext π
  change ∑ ρ : {ρ : PartOfCard r (j + 2) // IsCover π.1 ρ.1},
      tensorMapS (D.map ρ.2.1.le) (dCover hr1 ρ.2)
        (∑ τ : {τ : PartOfCard r (j + 1) // IsCover ρ.1.1 τ.1},
          tensorMapS (D.map τ.2.1.le) (dCover hr1 τ.2) (x τ.1)) = 0
  have hexpand : ∀ ρ : {ρ : PartOfCard r (j + 2) // IsCover π.1 ρ.1},
      tensorMapS (D.map ρ.2.1.le) (dCover hr1 ρ.2)
        (∑ τ : {τ : PartOfCard r (j + 1) // IsCover ρ.1.1 τ.1},
          tensorMapS (D.map τ.2.1.le) (dCover hr1 τ.2) (x τ.1)) =
      ∑ τ : PartOfCard r (j + 1),
        if hρτ : IsCover ρ.1.1 τ.1 then
          tensorMapS (D.map (ρ.2.1.le.trans hρτ.1.le))
            ((dCover hr1 ρ.2).comp (dCover hr1 hρτ)) (x τ)
        else 0 := by
    intro ρ
    rw [map_sum]
    have hstep_map : ∀ τ : {τ : PartOfCard r (j + 1) // IsCover ρ.1.1 τ.1},
        tensorMapS (D.map ρ.2.1.le) (dCover hr1 ρ.2)
          (tensorMapS (D.map τ.2.1.le) (dCover hr1 τ.2) (x τ.1)) =
        tensorMapS (D.map (ρ.2.1.le.trans τ.2.1.le))
          ((dCover hr1 ρ.2).comp (dCover hr1 τ.2)) (x τ.1) := by
      intro τ
      induction (x τ.1) using TensorProduct.inductionOn with
      | tmul m v =>
        simp only [tensorMapS_tmul, LinearMap.comp_apply]
        have hcomp := LinearMap.congr_fun (D.map_comp ρ.2.1.le τ.2.1.le) m
        rw [LinearMap.comp_apply] at hcomp
        rw [hcomp]
      | add a b ha hb => simp only [map_add, ha, hb]
    simp_rw [hstep_map]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun τ : PartOfCard r (j + 1) => IsCover ρ.1.1 τ.1)
      (fun τ _ hne => by by_contra h; exact hne (dite_eq_right h))]
    exact Finset.sum_bij (fun τ hτ => ⟨τ, (Finset.mem_filter.mp hτ).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun τ _ => ⟨τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.2⟩, rfl⟩)
      (fun τ hτ => dite_eq_left (Finset.mem_filter.mp hτ).2)
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  by_cases hlt : π.1 < τ.1
  · have hstep : π.1 < τ.1 ∧ π.1.parts.card = τ.1.parts.card + 2 :=
      ⟨hlt, by rw [π.2, τ.2]⟩
    -- Factor out `D.map hlt.le` and reduce to `sum_dCover_comp_dCover`!
    have hsum_zero : ∀ z : D.obj τ.1 ⊗[ℤ] oddLieSpace hr1 τ.1,
        ∑ ρ : {ρ : PartOfCard r (j + 2) // IsCover π.1 ρ.1},
          (if hρτ : IsCover ρ.1.1 τ.1 then
            tensorMapS (D.map (ρ.2.1.le.trans hρτ.1.le))
              ((dCover hr1 ρ.2).comp (dCover hr1 hρτ)) z
          else 0) = 0 := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb =>
        have hadd : ∀ ρ : {ρ : PartOfCard r (j + 2) // IsCover π.1 ρ.1},
            (if hρτ : IsCover ρ.1.1 τ.1 then
              tensorMapS (D.map (ρ.2.1.le.trans hρτ.1.le))
                ((dCover hr1 ρ.2).comp (dCover hr1 hρτ)) (a + b)
            else 0) =
            (if hρτ : IsCover ρ.1.1 τ.1 then
              tensorMapS (D.map (ρ.2.1.le.trans hρτ.1.le))
                ((dCover hr1 ρ.2).comp (dCover hr1 hρτ)) a
            else 0) +
            (if hρτ : IsCover ρ.1.1 τ.1 then
              tensorMapS (D.map (ρ.2.1.le.trans hρτ.1.le))
                ((dCover hr1 ρ.2).comp (dCover hr1 hρτ)) b
            else 0) := fun ρ => by split_ifs <;> simp [map_add]
        simp_rw [hadd, Finset.sum_add_distrib, ha, hb, add_zero]
      | tmul m v =>
        have htmul : ∀ ρ : {ρ : PartOfCard r (j + 2) // IsCover π.1 ρ.1},
            (if hρτ : IsCover ρ.1.1 τ.1 then
              tensorMapS (D.map (ρ.2.1.le.trans hρτ.1.le))
                ((dCover hr1 ρ.2).comp (dCover hr1 hρτ)) (m ⊗ₜ[ℤ] v)
            else 0) =
            (D.map hlt.le m) ⊗ₜ[ℤ]
              (if hρτ : IsCover ρ.1.1 τ.1 then dCover hr1 ρ.2 (dCover hr1 hρτ v) else 0) := by
          intro ρ
          split_ifs with hρτ
          · rfl
          · simp
        simp_rw [htmul, ← TensorProduct.tmul_sum]
        suffices h0 : ∑ ρ : {ρ : PartOfCard r (j + 2) // IsCover π.1 ρ.1},
            (if hρτ : IsCover ρ.1.1 τ.1 then dCover hr1 ρ.2 (dCover hr1 hρτ v) else 0) = 0 by
          rw [h0, TensorProduct.tmul_zero]
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
        have hbij :
            ∑ ρ : {ρ : PartOfCard r (j + 2) // IsCover π.1 ρ.1},
              (if hρτ : IsCover ρ.1.1 τ.1 then (dCover hr1 ρ.2 (dCover hr1 hρτ v)).1 else 0) =
            ∑ ρ : {ρ : SetPart r // IsCover π.1 ρ ∧ IsCover ρ τ.1},
              (dCover hr1 ρ.2.1 (dCover hr1 ρ.2.2 v)).1 := by
          rw [← Finset.sum_filter_of_ne (p := fun ρ : {ρ : PartOfCard r (j + 2) // IsCover π.1 ρ.1} => IsCover ρ.1.1 τ.1)
            (fun ρ _ hne => by by_contra h; exact hne (dite_eq_right h))]
          refine Finset.sum_bij
            (fun ρ hρ => ⟨ρ.1.1, ρ.2, (Finset.mem_filter.mp hρ).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun ρ₁ _ ρ₂ _ heq => Subtype.ext (Subtype.ext
              (congrArg (fun x : {ρ : SetPart r // IsCover π.1 ρ ∧ IsCover ρ τ.1} => x.1) heq)))
            (fun ρ _ => ⟨⟨⟨ρ.1, by have := ρ.2.2.2; rw [τ.2] at this; exact this⟩, ρ.2.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ρ.2.2⟩, rfl⟩)
            (fun ρ hρ => by rw [dite_eq_left (Finset.mem_filter.mp hρ).2])
        have hcoe : ∀ ρ : {ρ : PartOfCard r (j + 2) // IsCover π.1 ρ.1},
            ((if hρτ : IsCover ρ.1.1 τ.1 then dCover hr1 ρ.2 (dCover hr1 hρτ v) else 0) : oddLieSpace hr1 π.1).1 =
              if hρτ : IsCover ρ.1.1 τ.1 then (dCover hr1 ρ.2 (dCover hr1 hρτ v)).1 else 0 := fun ρ => by
          split_ifs <;> rfl
        simp_rw [hcoe]
        rw [hbij]
        exact sum_dCover_comp_dCover hr1 hstep v
    exact hsum_zero (x τ)
  · refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [dite_eq_right]
    intro hρτ
    exact hlt (ρ.2.1.trans hρτ.1)

/-- The canonical generator `e_{[r]} ∈ oddLieSpace hr1 ⊤`. -/
noncomputable def topLieGen {r : ℕ} (hr1 : 1 ≤ r) : oddLieSpace hr1 (⊤ : SetPart r) :=
  letI : IsEmpty {B : (⊤ : SetPart r).parts // B ≠ anchorBlock hr1 ⊤} :=
    ⟨fun ⟨B, hne⟩ => by
      have hcard : (⊤ : SetPart r).parts.card = 1 := parts_card_top hr1
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      apply hne
      apply Subtype.ext
      have h1 : B.1 = x := Finset.mem_singleton.mp (hx ▸ B.2)
      have h2 : (anchorBlock hr1 ⊤).1 = x := Finset.mem_singleton.mp (hx ▸ (anchorBlock hr1 ⊤).2)
      exact h1.trans h2.symm⟩
  let ordTop : CombOrder hr1 ⊤ :=
    (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_eq_zero, parts_card_top hr1])).symm
  ⟨partComb hr1 ⊤ ordTop, Submodule.subset_span ⟨ordTop, rfl⟩⟩

lemma topLieGen_val {r : ℕ} (hr1 : 1 ≤ r) :
    (topLieGen hr1).1 = eGen ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, hr1⟩⟩⟩ := by
  change leftComb (blockToNonempty (anchorBlock hr1 ⊤)) (List.ofFn _) = _
  have hnil : ∀ f : Fin ((⊤ : SetPart r).parts.card - 1) → NonemptySub r, List.ofFn f = [] := fun f =>
    List.eq_nil_of_length_eq_zero (by simp [parts_card_top hr1])
  rw [hnil, leftComb_nil]
  congr 1
  apply Subtype.ext
  exact Finset.mem_singleton.mp (Finpartition.parts_top_subset _ (anchorBlock hr1 ⊤).2)

/-- Every strict chain `π_0 < ⋯ < π_k < ⊤` in `ProperSetPart r` satisfies `k + 2 ≤ |π_0|`,
and every step `j` drops block count by at least `1`. -/
lemma strictChain_card_step {r : ℕ} (hr1 : 1 ≤ r) {k : ℕ}
    (c : StrictChainP (ProperSetPart r) k) (j : Fin (k + 1)) :
    (c.1 j).1.parts.card + j.1 ≤ (c.1 0).1.parts.card ∧
    (k + 2) - j.1 ≤ (c.1 j).1.parts.card := by
  have h1 : ∀ j : Fin (k + 1), (c.1 j).1.parts.card + j.1 ≤ (c.1 0).1.parts.card := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hlt : (c.1 i.succ).1.parts.card < (c.1 i.castSucc).1.parts.card :=
        lt_implies_card_lt (c.2 (Fin.castSucc_lt_succ (i := i)))
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      omega
  have h2 : ∀ j : Fin (k + 1), k + 2 - j.1 ≤ (c.1 j).1.parts.card := by
    intro j
    have hlast : 2 ≤ (c.1 (Fin.last k)).1.parts.card := by
      have hpos := parts_card_pos hr1 (c.1 (Fin.last k)).1
      have hne : (c.1 (Fin.last k)).1.parts.card ≠ 1 := fun h =>
        (c.1 (Fin.last k)).2 (eq_top_of_parts_card_eq_one hr1 h)
      omega
    have hdiff : ∀ (d m : ℕ) (hm : m ≤ k) (hd : k - m = d),
        (c.1 (Fin.last k)).1.parts.card + d ≤ (c.1 ⟨m, by omega⟩).1.parts.card := by
      intro d
      induction d with
      | zero =>
        intro m hm hd
        have hmk : m = k := by omega
        subst hmk
        have hlast_eq : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
        rw [hlast_eq]
        simp
      | succ d ih =>
        intro m hm hd
        have hlt : (c.1 ⟨m + 1, by omega⟩).1.parts.card < (c.1 ⟨m, by omega⟩).1.parts.card :=
          lt_implies_card_lt (c.2 (Fin.lt_def.mpr (by simp)))
        have hprev := ih (m + 1) (by omega) (by omega)
        omega
    have := hdiff (k - j.1) j.1 (by omega) rfl
    have hj_eq : (⟨j.1, by omega⟩ : Fin (k + 1)) = j := Fin.ext rfl
    rw [hj_eq] at this
    omega
  exact ⟨h1 j, h2 j⟩

/-- On a saturated strict chain (`|π_0| = k + 2`), every step is a covering relation
`π_j ⋖ π_{j+1}` and `π_k ⋖ ⊤`. -/
lemma saturated_chain_card {r : ℕ} (hr1 : 1 ≤ r) {k : ℕ}
    (c : StrictChainP (ProperSetPart r) k) (hsat : (c.1 0).1.parts.card = k + 2)
    (j : Fin (k + 1)) :
    (c.1 j).1.parts.card = k + 2 - j.1 := by
  have ⟨h1, h2⟩ := strictChain_card_step hr1 c j
  have hj := j.2
  omega

/-- The iterated cover differential `d_{π_1, π_0} ⋯ d_{⊤, π_k}(e_{[r]}) ∈ oddLieSpace hr1 (c 0)`
attached to a saturated chain `c = (π_0 < ⋯ < π_k < ⊤)`. -/
noncomputable def chainLieElem {r : ℕ} (hr1 : 1 ≤ r) :
    ∀ {k : ℕ} (c : StrictChainP (ProperSetPart r) k),
      (c.1 0).1.parts.card = k + 2 → oddLieSpace hr1 (c.1 0).1
  | 0, c, hsat =>
    dCover hr1 ⟨lt_top_iff_ne_top.mpr (c.1 0).2, by rw [hsat, parts_card_top hr1]⟩ (topLieGen hr1)
  | k + 1, c, hsat =>
    have hsat' : ((strictFace c 0).1 0).1.parts.card = k + 2 := by
      have h1 := saturated_chain_card hr1 c hsat ⟨1, by omega⟩
      simpa [strictFace] using h1
    have hcov0 : IsCover (c.1 0).1 ((strictFace c 0).1 0).1 :=
      ⟨c.2 (Fin.lt_def.mpr (by simp)), by rw [hsat, hsat']⟩
    dCover hr1 hcov0 (chainLieElem hr1 (strictFace c 0) hsat')

lemma chainLieElem_zero_val {r : ℕ} (hr1 : 1 ≤ r) (c : StrictChainP (ProperSetPart r) 0)
    (hsat : (c.1 0).1.parts.card = 2) :
    (chainLieElem hr1 c hsat).1 = projPart (c.1 0).1 (dSplit (topLieGen hr1).1) := rfl

lemma chainLieElem_succ_val {r : ℕ} (hr1 : 1 ≤ r) {k : ℕ}
    (c : StrictChainP (ProperSetPart r) (k + 1)) (hsat : (c.1 0).1.parts.card = k + 3)
    (hsat' : ((strictFace c 0).1 0).1.parts.card = k + 2) :
    (chainLieElem hr1 c hsat).1 =
      projPart (c.1 0).1 (dSplit (chainLieElem hr1 (strictFace c 0) hsat').1) := rfl

/-- Casting `chainLieElem` across equal saturated chains. -/
lemma chainLieElem_congr {r : ℕ} (hr1 : 1 ≤ r) {k : ℕ}
    {c₁ c₂ : StrictChainP (ProperSetPart r) k} (h : c₁ = c₂)
    (hsat₁ : (c₁.1 0).1.parts.card = k + 2) (hsat₂ : (c₂.1 0).1.parts.card = k + 2) :
    (chainLieElem hr1 c₁ hsat₁).1 = (chainLieElem hr1 c₂ hsat₂).1 := by
  subst h; rfl

/-- Inserting an intermediate partition `ρ` at index `m.succ` into a chain `c'`. -/
def insertChain {r k : ℕ} (c' : StrictChainP (ProperSetPart r) k) (m : Fin (k + 1))
    (ρ : ProperSetPart r) (hlo : c'.1 m < ρ)
    (hhi : ∀ h : m.1 + 1 < k + 1, ρ < c'.1 ⟨m.1 + 1, h⟩) :
    StrictChainP (ProperSetPart r) (k + 1) :=
  ⟨fun i : Fin (k + 2) =>
    if h1 : i.1 ≤ m.1 then c'.1 ⟨i.1, by omega⟩
    else if h2 : i.1 = m.1 + 1 then ρ
    else c'.1 ⟨i.1 - 1, by omega⟩,
   by
    intro a b hab
    have hab' : a.1 < b.1 := hab
    dsimp only
    split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' ha2' hb1''
    · exact c'.2 (Fin.lt_def.mpr hab')
    · exact lt_of_le_of_lt (c'.2.monotone (Fin.le_def.mpr ha1)) hlo
    · exact c'.2 (Fin.lt_def.mpr (by simp; omega))
    · omega
    · omega
    · exact lt_of_lt_of_le (hhi (by omega)) (c'.2.monotone (Fin.le_def.mpr (by simp; omega)))
    · omega
    · omega
    · exact c'.2 (Fin.lt_def.mpr (by simp; omega))⟩

lemma strictFace_insertChain {r k : ℕ} (c' : StrictChainP (ProperSetPart r) k) (m : Fin (k + 1))
    (ρ : ProperSetPart r) (hlo : c'.1 m < ρ)
    (hhi : ∀ h : m.1 + 1 < k + 1, ρ < c'.1 ⟨m.1 + 1, h⟩) :
    strictFace (insertChain c' m ρ hlo hhi) m.succ = c' := by
  apply Subtype.ext; funext i
  change (insertChain c' m ρ hlo hhi).1 (m.succ.succAbove i) = c'.1 i
  by_cases h : i.castSucc < m.succ
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [insertChain, Fin.val_castSucc]
    have hlt : i.1 < m.1 + 1 := Fin.lt_def.mp h
    rw [dite_eq_left (by omega)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    simp only [insertChain, Fin.val_succ]
    have hge : m.1 + 1 ≤ i.1 := by
      have hle : m.succ ≤ i.castSucc := le_of_not_gt h
      exact Fin.le_def.mp hle
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    exact congrArg c'.1 (Fin.ext (Nat.add_sub_cancel i.1 1))

/-- Key cancellation for `Φ δ = d_D Φ`: for any chain `c'` of length `k + 1` with `|c' 0| = k + 3`
(hence a unique two-step gap at some index `m`), the sum of `chainLieElem` over all saturated
extensions `c` with `strictFace c m.succ = c'` is zero! -/
lemma sum_chainLieElem_insert_eq_zero {r : ℕ} (hr1 : 1 ≤ r) :
    ∀ {k : ℕ} (c' : StrictChainP (ProperSetPart r) k), (c'.1 0).1.parts.card = k + 3 →
      ∀ (m : Fin (k + 1)),
      ∑ c : {c : StrictChainP (ProperSetPart r) (k + 1) //
          (c.1 0).1.parts.card = k + 3 ∧ strictFace c m.succ = c'},
        (chainLieElem hr1 c.1 c.2.1).1 = 0 := by
  intro k
  induction k with
  | zero =>
    intro c' hgap m
    have hm : m = 0 := Fin.ext (by omega)
    subst hm
    have hstep : (c'.1 0).1 < ⊤ ∧ (c'.1 0).1.parts.card = (⊤ : SetPart r).parts.card + 2 :=
      ⟨lt_top_iff_ne_top.mpr (c'.1 0).2, by rw [hgap, parts_card_top hr1]⟩
    rw [← sum_dCover_comp_dCover hr1 hstep (topLieGen hr1)]
    let e : {c : StrictChainP (ProperSetPart r) (0 + 1) //
        (c.1 0).1.parts.card = 0 + 3 ∧ strictFace c (0 : Fin (0 + 1)).succ = c'} ≃
        {ρ : SetPart r // IsCover (c'.1 0).1 ρ ∧ IsCover ρ ⊤} :=
      { toFun := fun c => ⟨(c.1.1 1).1, by
          have hc0 : c.1.1 0 = c'.1 0 := by
            have := congrArg (fun x : StrictChainP (ProperSetPart r) 0 => x.1 0) c.2.2
            simpa [strictFace] using this
          have h1 := saturated_chain_card hr1 c.1 c.2.1 1
          refine ⟨⟨hc0 ▸ c.1.2 (Fin.lt_def.mpr (by simp)), ?_⟩,
            ⟨lt_top_iff_ne_top.mpr (c.1.1 1).2, ?_⟩⟩
          · rw [← hc0, c.2.1, h1]; simp
          · rw [h1, parts_card_top hr1]; simp⟩
        invFun := fun ρ =>
          have hρprop : ρ.1 ≠ ⊤ := ρ.2.2.1.ne
          have hhi : ∀ h : (0 : Fin 1).1 + 1 < 0 + 1, ⟨ρ.1, hρprop⟩ < c'.1 ⟨(0 : Fin 1).1 + 1, h⟩ :=
            fun h => absurd h (Nat.not_lt_of_ge (le_refl 1))
          let c : StrictChainP (ProperSetPart r) (0 + 1) :=
            insertChain c' 0 ⟨ρ.1, hρprop⟩ ρ.2.1.1 hhi
          ⟨c, by simpa [c, insertChain] using hgap,
            strictFace_insertChain c' 0 ⟨ρ.1, hρprop⟩ ρ.2.1.1 hhi⟩
        left_inv := fun c => by
          apply Subtype.ext; apply Subtype.ext; funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · have h1 := congrArg (fun x : StrictChainP (ProperSetPart r) 0 => x.1 0) c.2.2
            simpa [insertChain, strictFace] using h1.symm
          · have hj : j = 0 := Fin.ext (by omega)
            subst hj
            apply Subtype.ext
            simp [insertChain]
        right_inv := fun ρ => by
          apply Subtype.ext
          simp [insertChain] }
    exact Fintype.sum_equiv e _ _ (fun c => by
      have hc0 : (c.1.1 0).1 = (c'.1 0).1 := by
        have := congrArg (fun x : StrictChainP (ProperSetPart r) 0 => (x.1 0).1) c.2.2
        simpa [strictFace] using this
      have hc1 : ((strictFace c.1 0).1 0).1 = (c.1.1 1).1 := by simp [strictFace]
      have hsat1 : ((strictFace c.1 0).1 0).1.parts.card = 2 := by
        have := saturated_chain_card hr1 c.1 c.2.1 1
        simpa [strictFace] using this
      change (chainLieElem hr1 c.1 c.2.1).1 =
        (dCover hr1 (e c).2.1 (dCover hr1 (e c).2.2 (topLieGen hr1))).1
      rw [chainLieElem_succ_val hr1 c.1 c.2.1 hsat1, chainLieElem_zero_val hr1 (strictFace c.1 0) hsat1,
        dCover_val, dCover_val, hc0, hc1]
      rfl)
  | succ k ih =>
    intro c' hgap m
    refine Fin.cases ?_ (fun m' => ?_) m
    · -- `m = 0`: two-step gap is between `c' 0` and `c' 1`!
      by_cases hgap0 : (c'.1 1).1.parts.card = k + 2
      · have hsat_tail : ((strictFace c' 0).1 0).1.parts.card = k + 2 := by
          simpa [strictFace] using hgap0
        let tailElem := chainLieElem hr1 (strictFace c' 0) hsat_tail
        have hstep : (c'.1 0).1 < (c'.1 1).1 ∧ (c'.1 0).1.parts.card = (c'.1 1).1.parts.card + 2 :=
          ⟨c'.2 (Fin.lt_def.mpr (by simp)), by rw [hgap, hgap0]⟩
        have hbij :
            ∑ c : {c : StrictChainP (ProperSetPart r) (k + 2) //
                (c.1 0).1.parts.card = k + 4 ∧ strictFace c (0 : Fin (k + 2)).succ = c'},
              (chainLieElem hr1 c.1 c.2.1).1 =
            ∑ ρ : {ρ : SetPart r // IsCover (c'.1 0).1 ρ ∧ IsCover ρ (c'.1 1).1},
              (dCover hr1 ρ.2.1 (dCover hr1 ρ.2.2 tailElem)).1 := by
          refine Finset.sum_bij
            (fun c _ => ⟨(c.1.1 1).1, by
              have hc0 : c.1.1 0 = c'.1 0 := by
                have := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => x.1 0) c.2.2
                simpa [strictFace] using this
              have hc2 : c.1.1 2 = c'.1 1 := by
                have := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => x.1 1) c.2.2
                simpa [strictFace] using this
              have h1 := saturated_chain_card hr1 c.1 c.2.1 1
              refine ⟨⟨hc0 ▸ c.1.2 (Fin.lt_def.mpr (by simp)), ?_⟩,
                ⟨hc2 ▸ c.1.2 (Fin.lt_def.mpr (by
                  change (1 : Fin (k + 3)).1 < (2 : Fin (k + 3)).1
                  simp [Nat.mod_eq_of_lt (show 2 < k + 3 by omega)])), ?_⟩⟩
              · rw [← hc0, c.2.1, h1]; simp
              · rw [h1, hgap0]; simp⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun c₁ _ c₂ _ heq => by
              apply Subtype.ext; apply Subtype.ext; funext i
              by_cases hi1 : i = 1
              · subst hi1
                exact Subtype.ext (congrArg
                  (fun ρ : {ρ : SetPart r // IsCover (c'.1 0).1 ρ ∧ IsCover ρ (c'.1 1).1} => ρ.1) heq)
              · by_cases hi0 : i = 0
                · subst hi0
                  have h1 := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => x.1 0) c₁.2.2
                  have h2 := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => x.1 0) c₂.2.2
                  simpa [strictFace] using h1.trans h2.symm
                · have hne0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
                  have hne1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext (by simp [h]))
                  have hge2 : 2 ≤ i.1 := by omega
                  let j : Fin (k + 2) := ⟨i.1 - 1, by have := i.2; omega⟩
                  have h1 := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => x.1 j) c₁.2.2
                  have h2 := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => x.1 j) c₂.2.2
                  have hsucc : (0 : Fin (k + 2)).succ.succAbove j = i := by
                    apply Fin.ext
                    simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, j]
                    split_ifs with hlt
                    · simp at hlt; omega
                    · simp; omega
                  have h1' : c₁.1.1 i = c'.1 j := by rw [← hsucc]; exact h1
                  have h2' : c₂.1.1 i = c'.1 j := by rw [← hsucc]; exact h2
                  exact h1'.trans h2'.symm)
            (fun ρ _ => by
              have hρprop : ρ.1 ≠ ⊤ := (ρ.2.2.1.trans (lt_top_iff_ne_top.mpr (c'.1 1).2)).ne
              let c := insertChain c' 0 ⟨ρ.1, hρprop⟩ ρ.2.1.1 (fun _ => ρ.2.2.1)
              have hc0 : (c.1 0).1.parts.card = k + 4 := by simpa [c, insertChain] using hgap
              refine ⟨⟨c, hc0, strictFace_insertChain c' 0 ⟨ρ.1, hρprop⟩ ρ.2.1.1 (fun _ => ρ.2.2.1)⟩,
                Finset.mem_univ _, ?_⟩
              apply Subtype.ext; simp [c, insertChain])
            (fun c _ => by
              have hc0 : (c.1.1 0).1 = (c'.1 0).1 := by
                have := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => (x.1 0).1) c.2.2
                simpa [strictFace] using this
              have hc1 : ((strictFace c.1 0).1 0).1 = (c.1.1 1).1 := by simp [strictFace]
              have hsat1 : ((strictFace c.1 0).1 0).1.parts.card = k + 3 := by
                have := saturated_chain_card hr1 c.1 c.2.1 1
                simpa [strictFace] using this
              have htail : strictFace (strictFace c.1 0) 0 = strictFace c' 0 :=
                (strictFace_strictFace c.1 (i := 0) (j := 0) (le_refl 0)).symm.trans
                  (congrArg (fun z => strictFace z 0) c.2.2)
              have hsat2 : ((strictFace (strictFace c.1 0) 0).1 0).1.parts.card = k + 2 := by
                rw [htail]; exact hsat_tail
              rw [chainLieElem_succ_val hr1 c.1 c.2.1 hsat1,
                chainLieElem_succ_val hr1 (strictFace c.1 0) hsat1 hsat2]
              change projPart (c.1.1 0).1 (dSplit (projPart ((strictFace c.1 0).1 0).1
                  (dSplit (chainLieElem hr1 (strictFace (strictFace c.1 0) 0) hsat2).1))) =
                projPart (c'.1 0).1 (dSplit (projPart (c.1.1 1).1 (dSplit tailElem.1)))
              rw [hc0, hc1, chainLieElem_congr hr1 htail hsat2 hsat_tail])
        rw [hbij]
        exact sum_dCover_comp_dCover hr1 hstep tailElem
      · -- If `|c' 1| ≠ k + 2`, then NO saturated chain `c` can satisfy `strictFace c 1 = c'`!
        refine Finset.sum_eq_zero fun c _ => ?_
        exfalso
        apply hgap0
        have hc2 : c.1.1 2 = c'.1 1 := by
          have := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => x.1 1) c.2.2
          simpa [strictFace] using this
        have h2 := saturated_chain_card hr1 c.1 c.2.1 2
        rw [hc2] at h2
        have hval2 : (2 : Fin (k + 3)).1 = 2 := by
          change 2 % (k + 3) = 2; exact Nat.mod_eq_of_lt (by omega)
        change (c'.1 1).1.parts.card = (k + 2) + 2 - (2 : Fin (k + 3)).1 at h2
        rw [hval2] at h2
        omega
    · -- `m = m'.succ`: `c 0 = c' 0` and `c 1 = c' 1` are fixed! Reduce to IH on `strictFace c' 0`!
      by_cases hcov0 : (c'.1 1).1.parts.card = k + 3
      · have hgap' : ((strictFace c' 0).1 0).1.parts.card = k + 3 := by
          simpa [strictFace] using hcov0
        have hih := ih (strictFace c' 0) hgap' m'
        have hmap := congrArg (fun z => projPart (c'.1 0).1 (dSplit z)) hih
        rw [map_zero, map_zero, map_sum, map_sum] at hmap
        rw [← hmap]
        refine Finset.sum_bij
          (fun c _ => ⟨strictFace c.1 0, by
            have h1 := saturated_chain_card hr1 c.1 c.2.1 1
            refine ⟨by simpa [strictFace] using h1, ?_⟩
            exact (strictFace_strictFace c.1 (i := 0) (j := m'.succ) (Nat.zero_le _)).symm.trans
              (congrArg (fun z => strictFace z 0) c.2.2)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun c₁ _ c₂ _ heq => by
            apply Subtype.ext; apply Subtype.ext; funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · have h1 := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => x.1 0) c₁.2.2
              have h2 := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => x.1 0) c₂.2.2
              simpa [strictFace] using h1.trans h2.symm
            · exact congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => x.1 j)
                (congrArg Subtype.val heq))
          (fun d _ => by
            have hd0 : d.1.1 0 = c'.1 1 := by
              have h0 := congrArg (fun x : StrictChainP (ProperSetPart r) k => x.1 0) d.2.2
              simpa [strictFace] using h0
            let c : StrictChainP (ProperSetPart r) (k + 2) :=
              ⟨Fin.cons (c'.1 0) d.1.1, by
                intro a b
                refine Fin.cases ?_ (fun a' => ?_) a
                · refine Fin.cases ?_ (fun b' => ?_) b
                  · intro hab; exact absurd hab (lt_irrefl _)
                  · intro _
                    simp only [Fin.cons_zero, Fin.cons_succ]
                    exact lt_of_lt_of_le (hd0 ▸ c'.2 (Fin.lt_def.mpr (by simp)))
                      (d.1.2.monotone (Fin.zero_le b'))
                · refine Fin.cases ?_ (fun b' => ?_) b
                  · intro hab; exact absurd hab (Fin.not_lt_zero _)
                  · intro hab
                    simp only [Fin.cons_succ]
                    exact d.1.2 (Fin.succ_lt_succ_iff.mp hab)⟩
            have hc_face : strictFace c m'.succ.succ = c' := by
              apply Subtype.ext; funext i
              refine Fin.cases ?_ (fun j => ?_) i
              · simp [c, strictFace]
              · have hj := congrArg (fun x : StrictChainP (ProperSetPart r) k => x.1 j) d.2.2
                have hidx : m'.succ.succ.succAbove j.succ = (m'.succ.succAbove j).succ := by
                  have h := succAbove_succAbove_eq (i := (0 : Fin (k + 2))) (j := m'.succ) (Nat.zero_le _) j
                  simp only [Fin.succAbove_zero, Fin.castSucc_zero] at h
                  exact h
                change (Fin.cons (α := fun _ => ProperSetPart r) (c'.1 0) d.1.1)
                    (m'.succ.succ.succAbove j.succ) = c'.1 j.succ
                rw [hidx, Fin.cons_succ]
                exact hj
            refine ⟨⟨c, by simpa [c] using hgap, hc_face⟩, Finset.mem_univ _, ?_⟩
            apply Subtype.ext; apply Subtype.ext; funext i; simp [c, strictFace])
          (fun c _ => by
            have hc0 : (c.1.1 0).1 = (c'.1 0).1 := by
              have := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => (x.1 0).1) c.2.2
              simpa [strictFace] using this
            have hsat1 : ((strictFace c.1 0).1 0).1.parts.card = k + 3 := by
              have := saturated_chain_card hr1 c.1 c.2.1 1
              simpa [strictFace] using this
            rw [chainLieElem_succ_val hr1 c.1 c.2.1 hsat1]
            exact congrArg (fun σ => projPart σ (dSplit (chainLieElem hr1 (strictFace c.1 0) hsat1).1)) hc0)
      · refine Finset.sum_eq_zero fun c _ => ?_
        exfalso
        apply hcov0
        have hc1 : c.1.1 1 = c'.1 1 := by
          have := congrArg (fun x : StrictChainP (ProperSetPart r) (k + 1) => x.1 1) c.2.2
          have hsucc : m'.succ.succ.succAbove (1 : Fin (k + 2)) = 1 := by
            apply Fin.ext
            simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
            rw [ite_eq_left (by
              have hv : (1 : Fin (k + 2)).1 = 1 := by
                change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
              rw [hv]; omega)]
            simp only [Fin.val_castSucc]
            have hv1 : (1 : Fin (k + 2)).1 = 1 := by
              change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
            have hv2 : (1 : Fin (k + 3)).1 = 1 := by
              change 1 % (k + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [hv1, hv2]
          simpa [strictFace, hsucc] using this
        have h1 := saturated_chain_card hr1 c.1 c.2.1 1
        rw [hc1] at h1
        simpa using h1

/-- **Canonical integral chain map `Φ : C^•_chain(D) → D^•_Lie(D)`** (`prop:qi` of `paper.tex`). -/
noncomputable def liePhi {S : Type*} [CommRing S] {r : ℕ} (hr1 : 1 ≤ r) (D : PartDiagram S r) :
    ∀ j : ℕ, D.toPosetDiagram.cochainSpace j →ₗ[S] lieSpace hr1 D j
  | 0 =>
    { toFun := fun a π =>
        have htop : π.1 = ⊤ := eq_top_of_parts_card_eq_one hr1 π.2
        (cast (congrArg D.obj htop.symm) a) ⊗ₜ[ℤ]
          (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) htop.symm) (topLieGen hr1))
      map_add' := fun a b => funext fun π => by
        have htop : π.1 = ⊤ := eq_top_of_parts_card_eq_one hr1 π.2
        rcases π with ⟨π, hπ⟩
        dsimp only at htop
        subst htop
        exact TensorProduct.add_tmul a b (topLieGen hr1)
      map_smul' := fun s a => funext fun π => by
        have htop : π.1 = ⊤ := eq_top_of_parts_card_eq_one hr1 π.2
        rcases π with ⟨π, hπ⟩
        dsimp only at htop
        subst htop
        rfl }
  | k + 1 =>
    { toFun := fun x π =>
        ∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π.1},
          (cast (congrArg D.obj c.2) (x c.1)) ⊗ₜ[ℤ]
            (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c.2)
              (chainLieElem hr1 c.1 (by rw [c.2, π.2])))
      map_add' := fun x y => funext fun π => by
        dsimp only [PosetDiagram.cochainSpace, PartDiagram.toPosetDiagram] at x y
        change ∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π.1},
            (cast (congrArg D.obj c.2) (x c.1 + y c.1)) ⊗ₜ[ℤ] _ =
          (∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π.1},
            (cast (congrArg D.obj c.2) (x c.1)) ⊗ₜ[ℤ] _) +
          (∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π.1},
            (cast (congrArg D.obj c.2) (y c.1)) ⊗ₜ[ℤ] _)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcast : ∀ (π₁ π₂ : SetPart r) (h : π₁ = π₂) (u v : D.obj π₁),
            cast (congrArg D.obj h) (u + v) = cast (congrArg D.obj h) u + cast (congrArg D.obj h) v := by
          rintro π₁ _ rfl _ _; rfl
        rw [hcast _ _ c.2 (x c.1) (y c.1), TensorProduct.add_tmul]
      map_smul' := fun s x => funext fun π => by
        dsimp only [PosetDiagram.cochainSpace, PartDiagram.toPosetDiagram] at x
        change ∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π.1},
            (cast (congrArg D.obj c.2) (s • x c.1)) ⊗ₜ[ℤ] _ =
          s • ∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π.1},
            (cast (congrArg D.obj c.2) (x c.1)) ⊗ₜ[ℤ] _
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcast : ∀ (π₁ π₂ : SetPart r) (h : π₁ = π₂) (u : D.obj π₁),
            cast (congrArg D.obj h) (s • u) = s • cast (congrArg D.obj h) u := by
          rintro π₁ _ rfl _; rfl
        rw [hcast _ _ c.2 (x c.1)]
        rfl }

def toCochain {S : Type*} [CommRing S] {r : ℕ} (D : PartDiagram S r) (k : ℕ)
    (x : D.toPosetDiagram.cochainSpace (k + 1)) (c : StrictChainP (ProperSetPart r) k) :
    D.obj (c.1 0).1 := x c

lemma liePhi_succ_apply {S : Type*} [CommRing S] {r : ℕ} (hr1 : 1 ≤ r) (D : PartDiagram S r)
    (k : ℕ) (x : D.toPosetDiagram.cochainSpace (k + 1)) (π : PartOfCard r (k + 1 + 1)) :
    liePhi hr1 D (k + 1) x π =
      ∑ c : {c : StrictChainP (ProperSetPart r) k // (c.1 0).1 = π.1},
        (cast (congrArg D.obj c.2) (toCochain D k x c.1)) ⊗ₜ[ℤ]
          (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c.2)
            (chainLieElem hr1 c.1 (by rw [c.2, π.2]))) := rfl

lemma lieDiff_apply {S : Type*} [CommRing S] {r : ℕ} (hr1 : 1 ≤ r) (D : PartDiagram S r)
    (j : ℕ) (x : lieSpace hr1 D j) (π : PartOfCard r (j + 1 + 1)) :
    lieDiff hr1 D j x π =
      ∑ τ : {τ : PartOfCard r (j + 1) // IsCover π.1 τ.1},
        tensorMapS (D.map τ.2.1.le) (dCover hr1 τ.2) (x τ.1) := rfl

lemma partDiff_zero_apply {S : Type*} [CommRing S] {r : ℕ} (D : PartDiagram S r)
    (a : D.toPosetDiagram.cochainSpace 0) (c : StrictChainP (ProperSetPart r) 0) :
    toCochain D 0 (D.toPosetDiagram.diff 0 a) c = D.map le_top a := rfl

lemma partDiff_succ_apply {S : Type*} [CommRing S] {r : ℕ} (D : PartDiagram S r) (k : ℕ)
    (x : D.toPosetDiagram.cochainSpace (k + 1)) (c : StrictChainP (ProperSetPart r) (k + 1)) :
    toCochain D (k + 1) (D.toPosetDiagram.diff (k + 1) x) c =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
        D.map (strictChain_zero_le_face c i) (toCochain D k x (strictFace c i)) := rfl

/-- **`Φ` is a cochain map**: `Φ_{j+1} ∘ δ_j = d_{D, j} ∘ Φ_j` for all `j : ℕ`. -/
theorem liePhi_comm_diff {S : Type*} [CommRing S] {r : ℕ} (hr1 : 1 ≤ r) (D : PartDiagram S r)
    (j : ℕ) :
    (liePhi hr1 D (j + 1)).comp (D.toPosetDiagram.diff j) =
      (lieDiff hr1 D j).comp (liePhi hr1 D j) := by
  cases j with
  | zero =>
    apply LinearMap.ext; intro a; funext π
    -- Both sides evaluate to `D.map le_top a ⊗ₜ dCover (π ⋖ ⊤) (topLieGen hr1)`.
    have hπlt : π.1 < ⊤ := lt_top_iff_ne_top.mpr fun h => by
      have := h ▸ π.2; rw [parts_card_top hr1] at this; omega
    let c₀ : StrictChainP (ProperSetPart r) 0 :=
      ⟨fun _ => ⟨π.1, hπlt.ne⟩, fun x y hxy => absurd hxy (by fin_cases x; fin_cases y; simp)⟩
    have hc₀_uniq : ∀ c : {c : StrictChainP (ProperSetPart r) 0 // (c.1 0).1 = π.1},
        c = ⟨c₀, rfl⟩ := by
      rintro ⟨c, hc⟩
      apply Subtype.ext; apply Subtype.ext; funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi; exact Subtype.ext hc
    let τ₀ : PartOfCard r 1 := ⟨⊤, parts_card_top hr1⟩
    have hcov0 : IsCover π.1 τ₀.1 := ⟨hπlt, by rw [π.2, parts_card_top hr1]⟩
    have hτ₀_uniq : ∀ τ : {τ : PartOfCard r 1 // IsCover π.1 τ.1}, τ = ⟨τ₀, hcov0⟩ := by
      rintro ⟨⟨τ, hτ⟩, hcov⟩
      apply Subtype.ext; apply Subtype.ext
      exact eq_top_of_parts_card_eq_one hr1 hτ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, liePhi_succ_apply, lieDiff_apply]
    simp_rw [partDiff_zero_apply]
    rw [Finset.sum_eq_single (a := (⟨c₀, rfl⟩ : {c : StrictChainP (ProperSetPart r) 0 // (c.1 0).1 = π.1}))
          (fun c _ hne => absurd (hc₀_uniq c) hne)
          (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (a := (⟨τ₀, hcov0⟩ : {τ : PartOfCard r 1 // IsCover π.1 τ.1}))
          (fun τ _ hne => absurd (hτ₀_uniq τ) hne)
          (fun h => absurd (Finset.mem_univ _) h)]
    let a' : D.obj ⊤ := a
    change (D.map le_top a') ⊗ₜ[ℤ] (dCover hr1 hcov0 (topLieGen hr1)) =
      tensorMapS (D.map hcov0.1.le) (dCover hr1 hcov0) (a' ⊗ₜ[ℤ] topLieGen hr1)
    rw [tensorMapS_tmul]
  | succ k =>
    apply LinearMap.ext; intro x; funext π
    rw [LinearMap.comp_apply, LinearMap.comp_apply, liePhi_succ_apply, lieDiff_apply]
    simp_rw [partDiff_succ_apply, liePhi_succ_apply]
    -- Distribute `cast` and `⊗ₜ` over `i : Fin (k + 2)`, then split `i = 0` vs `i = m.succ`!
    have hsplit_c : ∀ c : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π.1},
        (cast (congrArg D.obj c.2)
          (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
            D.map (strictChain_zero_le_face c.1 i) (toCochain D k x (strictFace c.1 i)))) ⊗ₜ[ℤ]
          (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c.2)
            (chainLieElem hr1 c.1 (by rw [c.2, π.2]))) =
        (D.map (le_of_eq_of_le c.2.symm (strictChain_zero_le_face c.1 0)) (toCochain D k x (strictFace c.1 0))) ⊗ₜ[ℤ]
          (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c.2)
            (chainLieElem hr1 c.1 (by rw [c.2, π.2]))) +
        ∑ m : Fin (k + 1),
          (((-1 : ℤ) ^ m.succ.1) •
            (cast (congrArg D.obj (show ((strictFace c.1 m.succ).1 0).1 = π.1 by
              simpa [strictFace] using c.2)) (toCochain D k x (strictFace c.1 m.succ)))) ⊗ₜ[ℤ]
            (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c.2)
              (chainLieElem hr1 c.1 (by rw [c.2, π.2]))) := by
      intro c
      have hsum_cast : ∀ (π₁ π₂ : SetPart r) (h : π₁ = π₂) (f : Fin (k + 2) → D.obj π₁),
          cast (congrArg D.obj h) (∑ i : Fin (k + 2), f i) =
            ∑ i : Fin (k + 2), cast (congrArg D.obj h) (f i) := by
        rintro π₁ _ rfl _; rfl
      rw [hsum_cast _ _ c.2, TensorProduct.sum_tmul, Fin.sum_univ_succ]
      congr 1
      · congr 1
        have h0 : ∀ (π₁ π₂ : SetPart r) (h : π₁ = π₂) (h' : π₁ ≤ ((strictFace c.1 0).1 0).1)
            (u : D.obj ((strictFace c.1 0).1 0).1),
            cast (congrArg D.obj h) (((-1 : ℤ) ^ (0 : Fin (k + 2)).1) • D.map h' u) =
              D.map (le_of_eq_of_le h.symm h') u := by
          rintro π₁ _ rfl _ _; simp
        exact h0 _ _ c.2 _ _
      · refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        have hm0 : ((strictFace c.1 m.succ).1 0).1 = (c.1.1 0).1 := by simp [strictFace]
        have hmap_id : ∀ (p q : SetPart r) (hpq : p = q) (hle : q ≤ p) (u : D.obj p),
            D.map hle u = cast (congrArg D.obj hpq) u := by
          rintro p _ rfl hle u; exact LinearMap.congr_fun (D.map_id p) u
        rw [hmap_id _ _ hm0 (strictChain_zero_le_face c.1 m.succ) (toCochain D k x (strictFace c.1 m.succ))]
        have hcast2 : ∀ (π₁ π₂ : SetPart r) (h : π₁ = π₂) (s : ℤ) (u : D.obj ((strictFace c.1 m.succ).1 0).1)
            (hm : ((strictFace c.1 m.succ).1 0).1 = π₁),
            cast (congrArg D.obj h) (s • cast (congrArg D.obj hm) u) =
              s • cast (congrArg D.obj (hm.trans h)) u := by
          rintro π₁ _ rfl _ _ rfl; rfl
        exact hcast2 _ _ c.2 _ _ hm0
    simp_rw [hsplit_c, Finset.sum_add_distrib]
    -- Show the second sum (over `m : Fin (k + 1)`) vanishes by `sum_chainLieElem_insert_eq_zero`!
    have hvanish :
        ∑ c : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π.1},
          ∑ m : Fin (k + 1),
            (((-1 : ℤ) ^ m.succ.1) •
              (cast (congrArg D.obj (show ((strictFace c.1 m.succ).1 0).1 = π.1 by
                simpa [strictFace] using c.2)) (toCochain D k x (strictFace c.1 m.succ)))) ⊗ₜ[ℤ]
              (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c.2)
                (chainLieElem hr1 c.1 (by rw [c.2, π.2]))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      -- Group by `c' = strictFace c m.succ`!
      rw [← Finset.sum_fiberwise_of_maps_to
        (t := (Finset.univ : Finset {c' : StrictChainP (ProperSetPart r) k // (c'.1 0).1 = π.1}))
        (g := fun c : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π.1} =>
          ⟨strictFace c.1 m.succ, by simpa [strictFace] using c.2⟩)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_eq_zero fun c' _ => ?_
      have hsame : ∀ c ∈ Finset.univ.filter (fun c : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π.1} =>
            (⟨strictFace c.1 m.succ, by simpa [strictFace] using c.2⟩ :
              {c' : StrictChainP (ProperSetPart r) k // (c'.1 0).1 = π.1}) = c'),
          (((-1 : ℤ) ^ m.succ.1) •
            (cast (congrArg D.obj (show ((strictFace c.1 m.succ).1 0).1 = π.1 by
              simpa [strictFace] using c.2)) (toCochain D k x (strictFace c.1 m.succ)))) ⊗ₜ[ℤ]
            (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c.2)
              (chainLieElem hr1 c.1 (by rw [c.2, π.2]))) =
          (((-1 : ℤ) ^ m.succ.1) • cast (congrArg D.obj c'.2) (toCochain D k x c'.1)) ⊗ₜ[ℤ]
            (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c.2)
              (chainLieElem hr1 c.1 (by rw [c.2, π.2]))) := by
        intro c hc
        have heq : strictFace c.1 m.succ = c'.1 :=
          congrArg Subtype.val (Finset.mem_filter.mp hc).2
        congr 1; congr 1
        have htr : ∀ (d₁ d₂ : StrictChainP (ProperSetPart r) k) (_ : d₁ = d₂)
            (h1 : (d₁.1 0).1 = π.1) (h2 : (d₂.1 0).1 = π.1),
            cast (congrArg D.obj h1) (toCochain D k x d₁) =
              cast (congrArg D.obj h2) (toCochain D k x d₂) := by
          rintro d₁ _ rfl _ _; rfl
        exact htr _ _ heq (by simpa [strictFace] using c.2) c'.2
      rw [Finset.sum_congr rfl hsame, ← TensorProduct.tmul_sum]
      suffices h0 : ∑ c ∈ Finset.univ.filter (fun c : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π.1} =>
            (⟨strictFace c.1 m.succ, by simpa [strictFace] using c.2⟩ :
              {c' : StrictChainP (ProperSetPart r) k // (c'.1 0).1 = π.1}) = c'),
          cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) c.2)
            (chainLieElem hr1 c.1 (by rw [c.2, π.2])) = 0 by
        rw [h0, TensorProduct.tmul_zero]
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      have hcast_val : ∀ (π₁ π₂ : SetPart r) (h : π₁ = π₂) (v : oddLieSpace hr1 π₁),
          (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h) v).1 = v.1 := by
        rintro π₁ _ rfl _; rfl
      refine (Finset.sum_congr rfl fun c _ => hcast_val _ _ c.2 _).trans ?_
      have hgap : (c'.1.1 0).1.parts.card = k + 3 := by rw [c'.2, π.2]
      have hbij :
          ∑ c ∈ Finset.univ.filter (fun c : {c : StrictChainP (ProperSetPart r) (k + 1) // (c.1 0).1 = π.1} =>
            (⟨strictFace c.1 m.succ, by simpa [strictFace] using c.2⟩ :
              {c' : StrictChainP (ProperSetPart r) k // (c'.1 0).1 = π.1}) = c'),
            (chainLieElem hr1 c.1 (by rw [c.2, π.2])).1 =
          ∑ c : {c : StrictChainP (ProperSetPart r) (k + 1) //
              (c.1 0).1.parts.card = k + 3 ∧ strictFace c m.succ = c'.1},
            (chainLieElem hr1 c.1 c.2.1).1 := by
        refine Finset.sum_bij
          (fun c hc => ⟨c.1, by rw [c.2, π.2], congrArg Subtype.val (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun c₁ _ c₂ _ heq => Subtype.ext (congrArg
            (fun z : {c : StrictChainP (ProperSetPart r) (k + 1) //
              (c.1 0).1.parts.card = k + 3 ∧ strictFace c m.succ = c'.1} => z.1) heq))
          (fun c _ => by
            have hc0 : (c.1.1 0).1 = π.1 := by
              have h0 := congrArg (fun z : StrictChainP (ProperSetPart r) k => (z.1 0).1) c.2.2
              simpa [strictFace, c'.2] using h0
            refine ⟨⟨c.1, hc0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext c.2.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]
      exact sum_chainLieElem_insert_eq_zero hr1 c'.1 hgap m
    rw [hvanish, add_zero]
    -- Match the `i = 0` sum with the RHS `(lieDiff (k + 1) (liePhi (k + 1) x)) π`!
    simp_rw [map_sum, tensorMapS_tmul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun c _ =>
        let τ1 : PartOfCard r (k + 2) :=
          ⟨((strictFace c.1 0).1 0).1, by
            have h1 := saturated_chain_card hr1 c.1 (by rw [c.2, π.2]) 1
            have hv : (1 : Fin (k + 2)).1 = 1 := by
              change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
            have hc1 : ((strictFace c.1 0).1 0).1 = (c.1.1 1).1 := by simp [strictFace]
            rw [hc1, h1, hv]; omega⟩
        let hcov : IsCover π.1 τ1.1 :=
          ⟨c.2 ▸ c.1.2 (Fin.lt_def.mpr (by simp)), by rw [π.2, τ1.2]⟩
        ⟨⟨τ1, hcov⟩, ⟨strictFace c.1 0, rfl⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun c₁ _ c₂ _ heq => by
        apply Subtype.ext; apply Subtype.ext; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Subtype.ext (c₁.2.trans c₂.2.symm)
        · have hd := congrArg (fun p : (τ : {τ : PartOfCard r (k + 2) // IsCover π.1 τ.1}) ×
              {d : StrictChainP (ProperSetPart r) k // (d.1 0).1 = τ.1.1} => p.2.1) heq
          exact congrArg (fun z : StrictChainP (ProperSetPart r) k => z.1 j) hd)
      (fun ⟨⟨τ, hcov⟩, ⟨d, hd⟩⟩ _ => by
        have hπne : π.1 ≠ ⊤ :=
          (hcov.1.trans (lt_top_iff_ne_top.mpr (by
            have : τ.1 = (d.1 0).1 := hd.symm
            rw [this]; exact (d.1 0).2))).ne
        let c : StrictChainP (ProperSetPart r) (k + 1) :=
          ⟨Fin.cons ⟨π.1, hπne⟩ d.1, by
            intro a b
            refine Fin.cases ?_ (fun a' => ?_) a
            · refine Fin.cases ?_ (fun b' => ?_) b
              · intro hab; exact absurd hab (lt_irrefl _)
              · intro _
                simp only [Fin.cons_zero, Fin.cons_succ]
                exact lt_of_lt_of_le
                  (show (⟨π.1, hπne⟩ : ProperSetPart r) < d.1 0 from
                    show π.1 < (d.1 0).1 from by rw [hd]; exact hcov.1)
                  (d.2.monotone (Fin.zero_le b'))
            · refine Fin.cases ?_ (fun b' => ?_) b
              · intro hab; exact absurd hab (Fin.not_lt_zero _)
              · intro hab
                simp only [Fin.cons_succ]
                exact d.2 (Fin.succ_lt_succ_iff.mp hab)⟩
        refine ⟨⟨c, rfl⟩, Finset.mem_univ _, ?_⟩
        have hsig : ∀ (p q : {τ : PartOfCard r (k + 2) // IsCover π.1 τ.1}) (hpq : p = q)
            (a : {d : StrictChainP (ProperSetPart r) k // (d.1 0).1 = p.1.1})
            (b : {d : StrictChainP (ProperSetPart r) k // (d.1 0).1 = q.1.1}),
            a.1 = b.1 →
            (⟨p, a⟩ : (τ : {τ : PartOfCard r (k + 2) // IsCover π.1 τ.1}) ×
              {d : StrictChainP (ProperSetPart r) k // (d.1 0).1 = τ.1.1}) = ⟨q, b⟩ := by
          rintro p _ rfl ⟨a, _⟩ ⟨b, _⟩ hab; subst hab; rfl
        refine hsig _ _ ?_ _ _ ?_
        · apply Subtype.ext; apply Subtype.ext; simpa [c, strictFace] using hd
        · apply Subtype.ext; funext i; simp [c, strictFace])
      (fun c _ => by
        rcases c with ⟨c, hc⟩
        dsimp only
        simp only [cast_eq]
        have htr : ∀ (σ₁ σ₂ : SetPart r) (h : σ₁ = σ₂) (h1 : σ₁ ≤ ((strictFace c 0).1 0).1)
            (hcov : IsCover σ₂ ((strictFace c 0).1 0).1) (u : D.obj ((strictFace c 0).1 0).1)
            (v : oddLieSpace hr1 σ₁) (w : oddLieSpace hr1 ((strictFace c 0).1 0).1)
            (_ : cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h) v = dCover hr1 hcov w),
            D.map (le_of_eq_of_le h.symm h1) u ⊗ₜ[ℤ]
              cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h) v =
            D.map hcov.1.le u ⊗ₜ[ℤ] dCover hr1 hcov w := by
          rintro σ₁ _ rfl _ _ _ _ _ hvw; rw [hvw]
        refine htr _ _ hc (strictChain_zero_le_face c 0) _ _ _ _ ?_
        apply Subtype.ext
        have hcast_v : ∀ (σ₁ σ₂ : SetPart r) (h : σ₁ = σ₂) (v : oddLieSpace hr1 σ₁),
            (cast (congrArg (fun σ => (oddLieSpace hr1 σ : Type)) h) v).1 = v.1 := by
          rintro σ₁ _ rfl _; rfl
        have hsat' : ((strictFace c 0).1 0).1.parts.card = k + 2 := by
          have h1 := saturated_chain_card hr1 c (by rw [hc, π.2]) 1
          have hv : (1 : Fin (k + 2)).1 = 1 := by
            change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
          have hc1 : ((strictFace c 0).1 0).1 = (c.1 1).1 := by simp [strictFace]
          rw [hc1, h1, hv]; omega
        rw [hcast_v _ _ hc, chainLieElem_succ_val hr1 c _ hsat', dCover_val]
        exact congrArg (fun σ => projPart σ (dSplit (chainLieElem hr1 (strictFace c 0) hsat').1)) hc)

/-! ## Section 5: Cohomology, Mapping Cone, Free Splitting, and Exact `+1` Comb Surjectivity -/

/-- Degree-`j` cohomology `H^j` of a cochain complex `(C, d)` starting at `j = 0`
(`H^0 = ker d_0`, `H^{j+1} = ker d_{j+1} / im d_j`). -/
abbrev Cohomology {S : Type*} [CommRing S] (C : ℕ → Type*) [∀ j, AddCommGroup (C j)]
    [∀ j, Module S (C j)] (d : ∀ j, C j →ₗ[S] C (j + 1)) : ℕ → Type _
  | 0 => LinearMap.ker (d 0)
  | j + 1 =>
    LinearMap.ker (d (j + 1)) ⧸
      (LinearMap.range (d j)).comap (LinearMap.ker (d (j + 1))).subtype

noncomputable instance instAddCommGroupCohomology {S : Type*} [CommRing S]
    (C : ℕ → Type*) [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    (d : ∀ j, C j →ₗ[S] C (j + 1)) : ∀ j, AddCommGroup (Cohomology C d j)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (d 0)))
  | _ + 1 => inferInstanceAs (AddCommGroup (_ ⧸ _))

noncomputable instance instModuleCohomology {S : Type*} [CommRing S]
    (C : ℕ → Type*) [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    (d : ∀ j, C j →ₗ[S] C (j + 1)) : ∀ j, Module S (Cohomology C d j)
  | 0 => inferInstanceAs (Module S (LinearMap.ker (d 0)))
  | _ + 1 => inferInstanceAs (Module S (_ ⧸ _))

/-- Induced `S`-linear map on degree-`j` cohomology from a cochain map `φ : (C, dC) → (D, dD)`. -/
noncomputable def inducedCohomologyMap {S : Type*} [CommRing S]
    (C D : ℕ → Type*) [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module S (D j)]
    (dC : ∀ j, C j →ₗ[S] C (j + 1)) (dD : ∀ j, D j →ₗ[S] D (j + 1))
    (φ : ∀ j, C j →ₗ[S] D j)
    (hφ : ∀ j, (φ (j + 1)).comp (dC j) = (dD j).comp (φ j)) :
    ∀ j : ℕ, Cohomology C dC j →ₗ[S] Cohomology D dD j
  | 0 =>
    { toFun := fun x => ⟨φ 0 x.1, by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.congr_fun (hφ 0) x.1
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (φ 0) x.1 y.1)
      map_smul' := fun s x => Subtype.ext (map_smul (φ 0) s x.1) }
  | j + 1 =>
    let onKer : LinearMap.ker (dC (j + 1)) →ₗ[S] LinearMap.ker (dD (j + 1)) :=
      { toFun := fun x => ⟨φ (j + 1) x.1, by
          rw [LinearMap.mem_ker]
          have hc := LinearMap.congr_fun (hφ (j + 1)) x.1
          simp only [LinearMap.comp_apply] at hc
          rw [← hc, LinearMap.mem_ker.mp x.2, map_zero]⟩
        map_add' := fun x y => Subtype.ext (map_add (φ (j + 1)) x.1 y.1)
        map_smul' := fun s x => Subtype.ext (map_smul (φ (j + 1)) s x.1) }
    Submodule.mapQ _ _ onKer (by
      intro x hx
      rw [Submodule.mem_comap] at hx ⊢
      obtain ⟨a, ha⟩ := hx
      refine ⟨φ j a, ?_⟩
      have hc := LinearMap.congr_fun (hφ j) a
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, ha]
      rfl)

/-- A cochain complex `(C, d)` is exact (acyclic) if `ker d_0 = ⊥` and `ker d_{j+1} = range d_j`
for every `j : ℕ`. -/
def IsExactComplex {S : Type*} [CommRing S] (C : ℕ → Type*) [∀ j, AddCommGroup (C j)]
    [∀ j, Module S (C j)] (d : ∀ j, C j →ₗ[S] C (j + 1)) : Prop :=
  LinearMap.ker (d 0) = ⊥ ∧ ∀ j : ℕ, LinearMap.ker (d (j + 1)) = LinearMap.range (d j)

/-- A cochain map `φ` is a quasi-isomorphism if it induces a bijection on `Cohomology` in every
degree `j : ℕ`. -/
def IsQuasiIso {S : Type*} [CommRing S]
    (C D : ℕ → Type*) [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module S (D j)]
    (dC : ∀ j, C j →ₗ[S] C (j + 1)) (dD : ∀ j, D j →ₗ[S] D (j + 1))
    (φ : ∀ j, C j →ₗ[S] D j)
    (hφ : ∀ j, (φ (j + 1)).comp (dC j) = (dD j).comp (φ j)) : Prop :=
  ∀ j : ℕ, Function.Bijective (inducedCohomologyMap C D dC dD φ hφ j)

/-- Mapping cone spaces of a cochain map `φ : (C, dC) → (D, dD)`. -/
abbrev ConeSpace.{u} (C D : ℕ → Type u) : ℕ → Type u
  | 0 => C 0
  | j + 1 => C (j + 1) × D j

instance instAddCommGroupConeSpace.{u} (C D : ℕ → Type u)
    [∀ j, AddCommGroup (C j)] [∀ j, AddCommGroup (D j)] :
    ∀ j, AddCommGroup (ConeSpace C D j)
  | 0 => inferInstanceAs (AddCommGroup (C 0))
  | j + 1 => inferInstanceAs (AddCommGroup (C (j + 1) × D j))

instance instModuleConeSpace.{u} {S : Type*} [CommRing S] (C D : ℕ → Type u)
    [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module S (D j)] :
    ∀ j, Module S (ConeSpace C D j)
  | 0 => inferInstanceAs (Module S (C 0))
  | j + 1 => inferInstanceAs (Module S (C (j + 1) × D j))

/-- Mapping cone differential `dCone : ConeSpace C D j →ₗ[S] ConeSpace C D (j + 1)`. -/
noncomputable def coneDiff.{u} {S : Type*} [CommRing S]
    (C D : ℕ → Type u) [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module S (D j)]
    (dC : ∀ j, C j →ₗ[S] C (j + 1)) (dD : ∀ j, D j →ₗ[S] D (j + 1))
    (φ : ∀ j, C j →ₗ[S] D j) :
    ∀ j : ℕ, ConeSpace C D j →ₗ[S] ConeSpace C D (j + 1)
  | 0 =>
    { toFun := fun x => (-dC 0 x, φ 0 x)
      map_add' := fun x y => by ext <;> simp [map_add]; abel
      map_smul' := fun s x => by ext <;> simp [map_smul] }
  | j + 1 =>
    { toFun := fun p => (-dC (j + 1) p.1, φ (j + 1) p.1 + dD j p.2)
      map_add' := fun p q => by ext <;> simp [map_add] <;> abel
      map_smul' := fun s p => by ext <;> simp [map_smul, smul_add] }

lemma coneDiff_comp_coneDiff.{u} {S : Type*} [CommRing S]
    (C D : ℕ → Type u) [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module S (D j)]
    (dC : ∀ j, C j →ₗ[S] C (j + 1)) (dD : ∀ j, D j →ₗ[S] D (j + 1))
    (hC : ∀ j, (dC (j + 1)).comp (dC j) = 0) (hD : ∀ j, (dD (j + 1)).comp (dD j) = 0)
    (φ : ∀ j, C j →ₗ[S] D j)
    (hφ : ∀ j, (φ (j + 1)).comp (dC j) = (dD j).comp (φ j))
    (j : ℕ) :
    (coneDiff C D dC dD φ (j + 1)).comp (coneDiff C D dC dD φ j) = 0 := by
  cases j with
  | zero =>
    apply LinearMap.ext; intro x
    ext
    · change -dC 1 (-dC 0 x) = 0
      rw [map_neg, neg_neg]
      exact LinearMap.congr_fun (hC 0) x
    · change φ 1 (-dC 0 x) + dD 0 (φ 0 x) = 0
      rw [map_neg]
      have hc := LinearMap.congr_fun (hφ 0) x
      simp only [LinearMap.comp_apply] at hc
      rw [hc, neg_add_cancel]
  | succ k =>
    apply LinearMap.ext; intro p
    ext
    · change -dC (k + 2) (-dC (k + 1) p.1) = 0
      rw [map_neg, neg_neg]
      exact LinearMap.congr_fun (hC (k + 1)) p.1
    · change φ (k + 2) (-dC (k + 1) p.1) + dD (k + 1) (φ (k + 1) p.1 + dD k p.2) = 0
      rw [map_neg, map_add]
      have hc := LinearMap.congr_fun (hφ (k + 1)) p.1
      have hd := LinearMap.congr_fun (hD k) p.2
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hc hd
      rw [hc, hd, add_zero, neg_add_cancel]

/-- **Mapping cone criterion**: a cochain map `φ` is a quasi-isomorphism if and only if its
mapping cone is exact! -/
theorem isQuasiIso_iff_cone_exact.{u} {S : Type*} [CommRing S]
    (C D : ℕ → Type u) [∀ j, AddCommGroup (C j)] [∀ j, Module S (C j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module S (D j)]
    (dC : ∀ j, C j →ₗ[S] C (j + 1)) (dD : ∀ j, D j →ₗ[S] D (j + 1))
    (hC : ∀ j, (dC (j + 1)).comp (dC j) = 0) (hD : ∀ j, (dD (j + 1)).comp (dD j) = 0)
    (φ : ∀ j, C j →ₗ[S] D j)
    (hφ : ∀ j, (φ (j + 1)).comp (dC j) = (dD j).comp (φ j)) :
    IsQuasiIso C D dC dD φ hφ ↔
      IsExactComplex (ConeSpace C D) (coneDiff C D dC dD φ) := by
  constructor
  · intro hqi
    constructor
    · rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have h1 : dC 0 x = 0 := neg_eq_zero.mp (congrArg Prod.fst hx)
      have h2 : φ 0 x = 0 := congrArg Prod.snd hx
      have hinj := (hqi 0).1
      have hzero : inducedCohomologyMap C D dC dD φ hφ 0 ⟨x, h1⟩ = 0 := Subtype.ext h2
      have := hinj (hzero.trans (map_zero _).symm)
      exact congrArg Subtype.val this
    · intro j
      apply le_antisymm
      · intro p hp
        rw [LinearMap.mem_ker] at hp
        have hp1 : dC (j + 1) p.1 = 0 := neg_eq_zero.mp (congrArg Prod.fst hp)
        have hp2 : φ (j + 1) p.1 + dD j p.2 = 0 := congrArg Prod.snd hp
        have hmem_range : φ (j + 1) p.1 ∈ LinearMap.range (dD j) :=
          ⟨-p.2, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hp2 |>.symm⟩
        have hzero_q : inducedCohomologyMap C D dC dD φ hφ (j + 1)
            (Submodule.Quotient.mk ⟨p.1, hp1⟩) = 0 := by
          change (Submodule.Quotient.mk (⟨φ (j + 1) p.1, _⟩ : LinearMap.ker (dD (j + 1))) :
              Cohomology D dD (j + 1)) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact hmem_range
        have hmk0 : (Submodule.Quotient.mk ⟨p.1, hp1⟩ : Cohomology C dC (j + 1)) = 0 :=
          (hqi (j + 1)).1 (hzero_q.trans (map_zero _).symm)
        rw [Submodule.Quotient.mk_eq_zero] at hmk0
        obtain ⟨a, ha⟩ := hmk0
        have ha' : dC j a = p.1 := ha
        -- Subtract `coneDiff j (-a, ...)` to reduce `p.1` to `0`.
        cases j with
        | zero =>
          have hker_y : p.2 + φ 0 a ∈ LinearMap.ker (dD 0) := by
            rw [LinearMap.mem_ker, map_add]
            have hc := LinearMap.congr_fun (hφ 0) a
            simp only [LinearMap.comp_apply] at hc
            rw [← hc, ha', add_comm ((dD 0) p.2)]
            exact hp2
          obtain ⟨⟨u, hu⟩, hφu⟩ := (hqi 0).2 ⟨p.2 + φ 0 a, hker_y⟩
          have hφu' : φ 0 u = p.2 + φ 0 a := congrArg Subtype.val hφu
          refine ⟨u - a, ?_⟩
          ext
          · change -dC 0 (u - a) = p.1
            rw [map_sub, LinearMap.mem_ker.mp hu, zero_sub, neg_neg, ha']
          · change φ 0 (u - a) = p.2
            rw [map_sub, hφu', add_sub_cancel_right]
        | succ k =>
          have hker_y : p.2 + φ (k + 1) a ∈ LinearMap.ker (dD (k + 1)) := by
            rw [LinearMap.mem_ker, map_add]
            have hc := LinearMap.congr_fun (hφ (k + 1)) a
            simp only [LinearMap.comp_apply] at hc
            rw [← hc, ha', add_comm ((dD (k + 1)) p.2)]
            exact hp2
          obtain ⟨q, hq⟩ := (hqi (k + 1)).2 (Submodule.Quotient.mk ⟨p.2 + φ (k + 1) a, hker_y⟩)
          obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          have hdiff : φ (k + 1) u - (p.2 + φ (k + 1) a) ∈ LinearMap.range (dD k) := by
            have hq' : (Submodule.Quotient.mk (⟨φ (k + 1) u, by
                rw [LinearMap.mem_ker]
                have hc := LinearMap.congr_fun (hφ (k + 1)) u
                simp only [LinearMap.comp_apply] at hc
                rw [← hc, LinearMap.mem_ker.mp hu, map_zero]⟩ : LinearMap.ker (dD (k + 1))) :
                Cohomology D dD (k + 1)) =
              Submodule.Quotient.mk ⟨p.2 + φ (k + 1) a, hker_y⟩ := hq
            rw [Submodule.Quotient.eq] at hq'
            exact hq'
          obtain ⟨v, hv⟩ := hdiff
          refine ⟨(u - a, -v), ?_⟩
          ext
          · change -dC (k + 1) (u - a) = p.1
            rw [map_sub, LinearMap.mem_ker.mp hu, zero_sub, neg_neg, ha']
          · change φ (k + 1) (u - a) + dD k (-v) = p.2
            rw [map_sub, map_neg, hv]
            abel
      · rintro _ ⟨q, rfl⟩
        rw [LinearMap.mem_ker]
        exact LinearMap.congr_fun (coneDiff_comp_coneDiff C D dC dD hC hD φ hφ j) q
  · rintro ⟨hex0, hexS⟩ j
    cases j with
    | zero =>
      constructor
      · intro x y hxy
        apply Subtype.ext
        have hsub : x.1 - y.1 ∈ LinearMap.ker (coneDiff C D dC dD φ 0) := by
          rw [LinearMap.mem_ker]
          ext
          · change -dC 0 (x.1 - y.1) = 0
            rw [map_sub, LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2, sub_self, neg_zero]
          · change φ 0 (x.1 - y.1) = 0
            rw [map_sub, sub_eq_zero]
            exact congrArg Subtype.val hxy
        rw [hex0] at hsub
        exact sub_eq_zero.mp hsub
      · intro y
        have hker : ((0 : C 1), y.1) ∈ LinearMap.ker (coneDiff C D dC dD φ 1) := by
          rw [LinearMap.mem_ker]
          ext
          · simp [coneDiff]
          · change φ 1 0 + dD 0 y.1 = 0
            rw [map_zero, zero_add, LinearMap.mem_ker.mp y.2]
        rw [hexS 0] at hker
        obtain ⟨x, hx⟩ := hker
        have hx1 : dC 0 x = 0 := neg_eq_zero.mp (congrArg Prod.fst hx)
        have hx2 : φ 0 x = y.1 := congrArg Prod.snd hx
        exact ⟨⟨x, hx1⟩, Subtype.ext hx2⟩
    | succ k =>
      constructor
      · intro q₁ q₂ hq
        obtain ⟨⟨x₁, hx₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨⟨x₂, hx₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        rw [Submodule.Quotient.eq]
        have hmem : φ (k + 1) (x₁ - x₂) ∈ LinearMap.range (dD k) := by
          have hq' : (Submodule.Quotient.mk (⟨φ (k + 1) x₁, by
              rw [LinearMap.mem_ker]
              have hc := LinearMap.congr_fun (hφ (k + 1)) x₁
              simp only [LinearMap.comp_apply] at hc
              rw [← hc, LinearMap.mem_ker.mp hx₁, map_zero]⟩ : LinearMap.ker (dD (k + 1))) :
              Cohomology D dD (k + 1)) =
            Submodule.Quotient.mk ⟨φ (k + 1) x₂, by
              rw [LinearMap.mem_ker]
              have hc := LinearMap.congr_fun (hφ (k + 1)) x₂
              simp only [LinearMap.comp_apply] at hc
              rw [← hc, LinearMap.mem_ker.mp hx₂, map_zero]⟩ := hq
          rw [Submodule.Quotient.eq] at hq'
          simpa [map_sub] using hq'
        obtain ⟨y, hy⟩ := hmem
        have hker : (x₁ - x₂, -y) ∈ LinearMap.ker (coneDiff C D dC dD φ (k + 1)) := by
          rw [LinearMap.mem_ker]
          ext
          · change -dC (k + 1) (x₁ - x₂) = 0
            rw [map_sub, LinearMap.mem_ker.mp hx₁, LinearMap.mem_ker.mp hx₂, sub_self, neg_zero]
          · change φ (k + 1) (x₁ - x₂) + dD k (-y) = 0
            rw [map_neg, hy, add_neg_cancel]
        rw [hexS k] at hker
        obtain ⟨z, hz⟩ := hker
        cases k with
        | zero =>
          refine ⟨-z, ?_⟩
          have hz1 : -dC 0 z = x₁ - x₂ := congrArg Prod.fst hz
          rw [map_neg]; exact hz1
        | succ m =>
          refine ⟨-z.1, ?_⟩
          have hz1 : -dC (m + 1) z.1 = x₁ - x₂ := congrArg Prod.fst hz
          rw [map_neg]; exact hz1
      · intro q
        obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hker : ((0 : C (k + 2)), y) ∈ LinearMap.ker (coneDiff C D dC dD φ (k + 2)) := by
          rw [LinearMap.mem_ker]
          ext
          · simp [coneDiff]
          · change φ (k + 2) 0 + dD (k + 1) y = 0
            rw [map_zero, zero_add, LinearMap.mem_ker.mp hy]
        rw [hexS (k + 1)] at hker
        obtain ⟨⟨x, z⟩, hxz⟩ := hker
        have hx : dC (k + 1) x = 0 := neg_eq_zero.mp (congrArg Prod.fst hxz)
        have hy' : φ (k + 1) x + dD k z = y := congrArg Prod.snd hxz
        refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
        change (Submodule.Quotient.mk (⟨φ (k + 1) x, _⟩ : LinearMap.ker (dD (k + 1))) :
            Cohomology D dD (k + 1)) =
          Submodule.Quotient.mk (⟨y, hy⟩ : LinearMap.ker (dD (k + 1)))
        rw [Submodule.Quotient.eq]
        refine ⟨-z, ?_⟩
        rw [map_neg]
        change -dD k z = φ (k + 1) x - y
        rw [← hy']
        abel

/-- **Bounded free exact `ℤ`-complexes possess a `ℤ`-linear contracting homotopy**:
if `E` is an exact cochain complex of free `ℤ`-modules with `E j = 0` for `j > N`,
then there exist `ℤ`-linear maps `h : ∀ j, E (j + 1) →ₗ[ℤ] E j` satisfying
`h 0 ∘ d 0 = id` and `d j ∘ h j + h (j + 1) ∘ d (j + 1) = id` for all `j : ℕ`. -/
theorem exists_homotopy_of_bounded_free_exact
    (E : ℕ → Type*) [∀ j, AddCommGroup (E j)]
    (hfree : ∀ j, Module.Free ℤ (E j))
    (d : ∀ j, E j →ₗ[ℤ] E (j + 1))
    (hex : IsExactComplex E d)
    (N : ℕ) (hvan : ∀ j, N < j → Subsingleton (E j)) :
    ∃ h : ∀ j, E (j + 1) →ₗ[ℤ] E j,
      (h 0).comp (d 0) = LinearMap.id ∧
      ∀ j, (d j).comp (h j) + (h (j + 1)).comp (d (j + 1)) = LinearMap.id := by
  -- Downward induction constructing splittings `s_j : ker (d (j + 1)) →ₗ[ℤ] E j` of `d j`
  -- AND projections `p_j : E j →ₗ[ℤ] ker (d j)` (with `p_j ∘ incl = id`).
  have hsplit : ∀ k : ℕ, k ≤ N + 1 →
      ∃ (p : E (N + 1 - k) →ₗ[ℤ] LinearMap.ker (d (N + 1 - k))),
        ∀ x : LinearMap.ker (d (N + 1 - k)), p x.1 = x := by
    intro k
    induction k with
    | zero =>
      intro _
      have _ : Subsingleton (E (N + 1)) := hvan (N + 1) (by omega)
      refine ⟨0, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨p_next, hp_next⟩ := ih (by omega)
      set j := N - k
      have hj1 : N + 1 - k = j + 1 := by omega
      have hj : N + 1 - (k + 1) = j := by omega
      rw [hj]
      -- `E (j + 1)` is free, hence projective; `ker (d (j + 1))` is a retract of `E (j + 1)` via `p_next`,
      -- hence projective! Thus `d j : E j ↠ ker (d (j + 1))` splits!
      have hsurj : Function.Surjective
          ((d j).codRestrict (LinearMap.ker (d (j + 1))) (fun x => by
            rw [hex.2 j]; exact ⟨x, rfl⟩)) := by
        intro y
        have hy : y.1 ∈ LinearMap.range (d j) := by rw [← hex.2 j]; exact y.2
        obtain ⟨x, hx⟩ := hy
        exact ⟨x, Subtype.ext hx⟩
      have _ : Module.Projective ℤ (E (j + 1)) := Module.Projective.of_free
      -- Lift `(ker (d (j + 1))).subtype`? Better: lift `p_next' : E (j + 1) →ₗ[ℤ] ker (d (j + 1))`
      -- along the surjection `d_res : E j ↠ ker (d (j + 1))`!
      let dRes : E j →ₗ[ℤ] LinearMap.ker (d (j + 1)) :=
        (d j).codRestrict (LinearMap.ker (d (j + 1))) (fun x => by
          rw [hex.2 j]; exact ⟨x, rfl⟩)
      have hcastKer : ∀ (a b : ℕ) (h : a = b) (z : E a),
          z ∈ LinearMap.ker (d a) → cast (congrArg E h) z ∈ LinearMap.ker (d b) := by
        rintro a _ rfl z hz; exact hz
      let pNext : E (j + 1) →ₗ[ℤ] LinearMap.ker (d (j + 1)) :=
        { toFun := fun y =>
            ⟨cast (congrArg E hj1) (p_next (cast (congrArg E hj1.symm) y)).1,
              hcastKer _ _ hj1 _ (p_next (cast (congrArg E hj1.symm) y)).2⟩
          map_add' := fun y₁ y₂ => Subtype.ext (by
            have htr : ∀ (a b : ℕ) (h : a = b) (q : E a →ₗ[ℤ] LinearMap.ker (d a)) (u v : E b),
                cast (congrArg E h) (q (cast (congrArg E h.symm) (u + v))).1 =
                cast (congrArg E h) (q (cast (congrArg E h.symm) u)).1 +
                cast (congrArg E h) (q (cast (congrArg E h.symm) v)).1 := by
              rintro a _ rfl q u v; exact congrArg Subtype.val (map_add q u v)
            exact htr _ _ hj1 p_next y₁ y₂)
          map_smul' := fun c y => Subtype.ext (by
            have htr : ∀ (a b : ℕ) (h : a = b) (q : E a →ₗ[ℤ] LinearMap.ker (d a)) (u : E b),
                cast (congrArg E h) (q (cast (congrArg E h.symm) (c • u))).1 =
                c • cast (congrArg E h) (q (cast (congrArg E h.symm) u)).1 := by
              rintro a _ rfl q u; exact congrArg Subtype.val (map_smul q c u)
            exact htr _ _ hj1 p_next y) }
      have hpNext_id : ∀ y : LinearMap.ker (d (j + 1)), pNext y.1 = y := by
        intro y
        apply Subtype.ext
        have htr : ∀ (a b : ℕ) (h : a = b) (q : E a →ₗ[ℤ] LinearMap.ker (d a))
            (hq : ∀ x : LinearMap.ker (d a), q x.1 = x) (u : LinearMap.ker (d b)),
            cast (congrArg E h) (q (cast (congrArg E h.symm) u.1)).1 = u.1 := by
          rintro a _ rfl q hq u; exact congrArg Subtype.val (hq u)
        exact htr _ _ hj1 p_next hp_next y
      obtain ⟨lift, hlift⟩ := Module.projective_lifting_property dRes pNext hsurj
      -- Define section `s := lift ∘ (ker (d (j + 1))).subtype : ker (d (j + 1)) →ₗ[ℤ] E j`!
      -- Then `d j (s y) = y.1`, so `x ↦ x - s (dRes x)` projects `E j` onto `ker (d j)`!
      refine ⟨{ toFun := fun x => ⟨x - lift (d j x), by
                  rw [LinearMap.mem_ker, map_sub]
                  have h1 : d j (lift (d j x)) = (dRes (lift (d j x))).1 := rfl
                  have h2 : dRes (lift (d j x)) = pNext (d j x) := LinearMap.congr_fun hlift (d j x)
                  have h3 : pNext (d j x) = dRes x := hpNext_id (dRes x)
                  rw [h1, h2, h3]
                  exact sub_self _⟩
                map_add' := fun x₁ x₂ => Subtype.ext (by simp [map_add]; abel)
                map_smul' := fun c x => Subtype.ext (by simp [map_smul, smul_sub]) }, ?_⟩
      intro x
      apply Subtype.ext
      change x.1 - lift (d j x.1) = x.1
      rw [LinearMap.mem_ker.mp x.2, map_zero, sub_zero]
  -- Extract `p j : E j →ₗ[ℤ] ker (d j)` for ALL `j : ℕ`, then lift each `p (j + 1)` along `d j`!
  have hp_all : ∀ j : ℕ, ∃ p : E j →ₗ[ℤ] LinearMap.ker (d j), ∀ x : LinearMap.ker (d j), p x.1 = x := by
    intro j
    by_cases hj : j ≤ N + 1
    · obtain ⟨p, hp⟩ := hsplit (N + 1 - j) (by omega)
      have heq : N + 1 - (N + 1 - j) = j := by omega
      revert p hp; rw [heq]; intro p hp; exact ⟨p, hp⟩
    · have _ : Subsingleton (E j) := hvan j (by omega)
      exact ⟨0, fun x => Subtype.ext (Subsingleton.elim _ _)⟩
  choose p hp using hp_all
  have hlift_all : ∀ j : ℕ, ∃ h : E (j + 1) →ₗ[ℤ] E j,
      ∀ y : E (j + 1), d j (h y) = (p (j + 1) y).1 := by
    intro j
    let dRes : E j →ₗ[ℤ] LinearMap.ker (d (j + 1)) :=
      (d j).codRestrict (LinearMap.ker (d (j + 1))) (fun x => by rw [hex.2 j]; exact ⟨x, rfl⟩)
    have hsurj : Function.Surjective dRes := fun y => by
      have hy : y.1 ∈ LinearMap.range (d j) := by rw [← hex.2 j]; exact y.2
      obtain ⟨x, hx⟩ := hy; exact ⟨x, Subtype.ext hx⟩
    have _ : Module.Projective ℤ (E (j + 1)) := Module.Projective.of_free
    obtain ⟨h, hh⟩ := Module.projective_lifting_property dRes (p (j + 1)) hsurj
    exact ⟨h, fun y => congrArg Subtype.val (LinearMap.congr_fun hh y)⟩
  choose h0 hh0 using hlift_all
  -- Define `h j : E (j + 1) →ₗ[ℤ] E j` by `h j y := h0 j y`? Almost! We want `h (j + 1) (d (j + 1) x) = x - d j (h j x)`!
  -- Notice `x - h0 j (d j x) ∈ ker (d j)`! So define `h` directly by `p (j + 1)` and `h0`:
  -- Wait: for `h j := (LinearMap.id - h0 (j - 1) ∘ d (j - 1)) ∘ h0 j`? Even better:
  -- We ALREADY have `E j = ker (d j) ⊕ im (h0 j)`! Specifically `q j x := x - h0 j (d j x)` projects onto `ker (d j)`,
  -- and `h j := (fun y => h0 j (y - d j (h0 j y)) ...)`, wait: `p (j + 1) (d j x) = d j x`, so
  -- let `s j : E (j + 1) →ₗ[ℤ] E j := (LinearMap.id - h0 (j - 1) ∘ d (j - 1)) ...`!
  -- Let's construct `h j` recursively from `j = 0` upward so `h 0 ∘ d 0 = id` and `d j ∘ h j + h (j+1) ∘ d (j+1) = id`!
  let h : ∀ j : ℕ, E (j + 1) →ₗ[ℤ] E j := fun j =>
    (h0 j).comp (LinearMap.id - (h0 (j + 1)).comp (d (j + 1)))
  have hd_comp : ∀ j (x : E j), d (j + 1) (d j x) = 0 := fun j x => by
    have : d j x ∈ LinearMap.ker (d (j + 1)) := by rw [hex.2 j]; exact ⟨x, rfl⟩
    exact LinearMap.mem_ker.mp this
  refine ⟨h, ?_, ?_⟩
  · apply LinearMap.ext; intro x
    change h0 0 (d 0 x - h0 1 (d 1 (d 0 x))) = x
    rw [hd_comp 0 x, map_zero, sub_zero]
    have hdiff : h0 0 (d 0 x) - x ∈ LinearMap.ker (d 0) := by
      rw [LinearMap.mem_ker, map_sub, hh0 0 (d 0 x)]
      have hmem : d 0 x ∈ LinearMap.ker (d 1) := by rw [hex.2 0]; exact ⟨x, rfl⟩
      rw [show (p 1 (d 0 x)).1 = d 0 x from congrArg Subtype.val (hp 1 ⟨d 0 x, hmem⟩), sub_self]
    rw [hex.1] at hdiff
    exact sub_eq_zero.mp hdiff
  · intro j
    apply LinearMap.ext; intro x
    change d j (h0 j (x - h0 (j + 1) (d (j + 1) x))) +
        h0 (j + 1) (d (j + 1) x - h0 (j + 2) (d (j + 2) (d (j + 1) x))) = x
    rw [hd_comp (j + 1) x, map_zero, sub_zero, hh0 j]
    have hker : x - h0 (j + 1) (d (j + 1) x) ∈ LinearMap.ker (d (j + 1)) := by
      rw [LinearMap.mem_ker, map_sub, hh0 (j + 1) (d (j + 1) x)]
      have hmem : d (j + 1) x ∈ LinearMap.ker (d (j + 2)) := by
        rw [hex.2 (j + 1)]; exact ⟨x, rfl⟩
      rw [show (p (j + 2) (d (j + 1) x)).1 = d (j + 1) x from
        congrArg Subtype.val (hp (j + 2) ⟨d (j + 1) x, hmem⟩), sub_self]
    rw [show (p (j + 1) (x - h0 (j + 1) (d (j + 1) x))).1 = x - h0 (j + 1) (d (j + 1) x) from
      congrArg Subtype.val (hp (j + 1) ⟨_, hker⟩), sub_add_cancel]

/-- **Tensoring a bounded free exact `ℤ`-complex with ANY `S`-module `M` remains exact**! -/
theorem exact_tensor_of_bounded_free_exact {S : Type*} [CommRing S]
    (M : Type*) [AddCommGroup M] [Module S M]
    (E : ℕ → Type*) [∀ j, AddCommGroup (E j)]
    (hfree : ∀ j, Module.Free ℤ (E j))
    (d : ∀ j, E j →ₗ[ℤ] E (j + 1))
    (hex : IsExactComplex E d)
    (N : ℕ) (hvan : ∀ j, N < j → Subsingleton (E j)) :
    IsExactComplex (fun j => M ⊗[ℤ] E j) (fun j => tensorMapS (LinearMap.id : M →ₗ[S] M) (d j)) := by
  obtain ⟨h, hh0, hhS⟩ := exists_homotopy_of_bounded_free_exact E hfree d hex N hvan
  have hcomp_id : ∀ j (x : M ⊗[ℤ] E j),
      tensorMapS (LinearMap.id : M →ₗ[S] M) (d j) (x) = TensorProduct.map LinearMap.id (d j) x :=
    fun _ _ => rfl
  have hd_sq : ∀ j (x : M ⊗[ℤ] E j),
      tensorMapS (LinearMap.id : M →ₗ[S] M) (d (j + 1))
        (tensorMapS (LinearMap.id : M →ₗ[S] M) (d j) x) = 0 := by
    intro j x
    induction x using TensorProduct.inductionOn with
    | tmul m e =>
      simp only [tensorMapS_tmul, LinearMap.id_apply]
      have h0 : d (j + 1) (d j e) = 0 := by
        have : d j e ∈ LinearMap.ker (d (j + 1)) := by rw [hex.2 j]; exact ⟨e, rfl⟩
        exact LinearMap.mem_ker.mp this
      rw [h0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  constructor
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hretract : ∀ z : M ⊗[ℤ] E 0,
        tensorMapS (LinearMap.id : M →ₗ[S] M) (h 0)
          (tensorMapS (LinearMap.id : M →ₗ[S] M) (d 0) z) = z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul m e =>
        simp only [tensorMapS_tmul, LinearMap.id_apply]
        have := LinearMap.congr_fun hh0 e
        simpa using congrArg (m ⊗ₜ[ℤ] ·) this
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    have := hretract x
    rw [hx, map_zero] at this
    exact this.symm
  · intro j
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have hhom : ∀ z : M ⊗[ℤ] E (j + 1),
          tensorMapS (LinearMap.id : M →ₗ[S] M) (d j)
            (tensorMapS (LinearMap.id : M →ₗ[S] M) (h j) z) +
          tensorMapS (LinearMap.id : M →ₗ[S] M) (h (j + 1))
            (tensorMapS (LinearMap.id : M →ₗ[S] M) (d (j + 1)) z) = z := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul m e =>
          simp only [tensorMapS_tmul, LinearMap.id_apply, ← TensorProduct.tmul_add]
          have := LinearMap.congr_fun (hhS j) e
          simpa using congrArg (m ⊗ₜ[ℤ] ·) this
        | add a b ha hb =>
          simp only [map_add]
          calc _ = (tensorMapS LinearMap.id (d j) (tensorMapS LinearMap.id (h j) a) +
                    tensorMapS LinearMap.id (h (j + 1)) (tensorMapS LinearMap.id (d (j + 1)) a)) +
                   (tensorMapS LinearMap.id (d j) (tensorMapS LinearMap.id (h j) b) +
                    tensorMapS LinearMap.id (h (j + 1)) (tensorMapS LinearMap.id (d (j + 1)) b)) := by abel
            _ = a + b := by rw [ha, hb]
      refine ⟨tensorMapS (LinearMap.id : M →ₗ[S] M) (h j) x, ?_⟩
      have := hhom x
      rw [hx, map_zero, add_zero] at this
      exact this
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      exact hd_sq j y

/-- **Surjective `ℤ`-linear endomorphism of `Fin N → ℤ` is bijective** (proved in 10 lines by
base-changing to `ℚ` and applying finite-dimensional rank-nullity!). -/
theorem surjective_int_endomorphism_bijective {N : ℕ}
    (f : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ)) (hsurj : Function.Surjective f) :
    Function.Bijective f := by
  refine ⟨?_, hsurj⟩
  -- Build the corresponding `ℚ`-linear map `fQ : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ)` with the same matrix!
  let eℤ : Fin N → (Fin N → ℤ) := fun i => Pi.single i 1
  let fQ : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) :=
    { toFun := fun v j => ∑ i : Fin N, v i * (f (eℤ i) j : ℚ)
      map_add' := fun v w => funext fun j => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun j => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hfQ_int : ∀ (u : Fin N → ℤ) (j : Fin N), fQ (fun i => (u i : ℚ)) j = (f u j : ℚ) := by
    intro u j
    have hu : u = ∑ i : Fin N, u i • eℤ i := by
      funext k
      simp [eℤ, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [fQ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul]
  have hfQ_surj : Function.Surjective fQ := by
    intro w
    -- Write `w = ∑ j, w j • Pi.single j 1`, lift each `Pi.single j 1 : Fin N → ℤ` via `hsurj`!
    choose u hu using fun j : Fin N => hsurj (Pi.single j 1)
    refine ⟨fun i => ∑ j : Fin N, w j * (u j i : ℚ), ?_⟩
    funext k
    have hlin : fQ (fun i => ∑ j : Fin N, w j * (u j i : ℚ)) =
        ∑ j : Fin N, w j • fQ (fun i => (u j i : ℚ)) := by
      have hvec : (fun i : Fin N => ∑ j : Fin N, w j * (u j i : ℚ)) =
          ∑ j : Fin N, w j • (fun i : Fin N => (u j i : ℚ)) := by
        funext i; simp [Finset.sum_apply]
      rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun j _ => map_smul fQ (w j) _
    rw [hlin, Finset.sum_apply]
    simp_rw [Pi.smul_apply, smul_eq_mul, hfQ_int, hu]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  have hfQ_inj : Function.Injective fQ :=
    LinearMap.injective_iff_surjective.mpr hfQ_surj
  intro u₁ u₂ h
  have hQ : fQ (fun i => (u₁ i : ℚ)) = fQ (fun i => (u₂ i : ℚ)) := by
    funext j; rw [hfQ_int, hfQ_int, h]
  have heqQ := hfQ_inj hQ
  funext i
  exact Int.cast_injective (congrFun heqQ i)

/-- Projection onto words whose letters form a duplicate-free listing of a finset `S` of
nonempty subsets. -/
noncomputable def projSet {r : ℕ} (S : Finset (NonemptySub r)) :
    OddTensorAlg r →ₗ[ℤ] OddTensorAlg r :=
  oddTensorAlgLsum fun w =>
    if w.toList.Nodup ∧ w.toList.toFinset = S then
      MonoidAlgebra.single w 1
    else 0

lemma projSet_single {r : ℕ} (S : Finset (NonemptySub r)) (w : FreeMonoid (NonemptySub r)) (c : ℤ) :
    projSet S (MonoidAlgebra.single w c) =
      if w.toList.Nodup ∧ w.toList.toFinset = S then MonoidAlgebra.single w c else 0 := by
  unfold projSet
  rw [oddTensorAlgLsum_single]
  split_ifs
  · rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  · exact smul_zero c

lemma projSet_eq_projPart {r : ℕ} (π : SetPart r) (x : OddTensorAlg r) :
    projPart π x = projSet (π.parts.attach.image blockToNonempty) x := by
  rw [oddTensorAlg_sum_single x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [projPart_single, projSet_single]
  have hiff : ((w.toList.map Subtype.val : Multiset (Finset (Fin r))) = π.parts.val) ↔
      (w.toList.Nodup ∧ w.toList.toFinset = π.parts.attach.image blockToNonempty) := by
    constructor
    · intro hms
      have hnd_map : (w.toList.map Subtype.val).Nodup := by
        have := π.parts.nodup
        rwa [← hms] at this
      have hnod : w.toList.Nodup := List.Nodup.of_map Subtype.val hnd_map
      refine ⟨hnod, ?_⟩
      ext B
      simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hB
        have hmem : B.1 ∈ π.parts := by
          have : B.1 ∈ (w.toList.map Subtype.val : Multiset (Finset (Fin r))) :=
            Multiset.mem_coe.mpr (List.mem_map_of_mem hB)
          rwa [hms] at this
        exact ⟨B.1, hmem, Subtype.ext rfl⟩
      · rintro ⟨C, hC, hCB⟩
        have hmem : C ∈ (w.toList.map Subtype.val : Multiset (Finset (Fin r))) := by
          rw [hms]; exact hC
        rw [Multiset.mem_coe, List.mem_map] at hmem
        obtain ⟨D, hDw, hDC⟩ := hmem
        have hDB : D = B := Subtype.ext (hDC.trans (congrArg Subtype.val hCB))
        exact hDB ▸ hDw
    · rintro ⟨hnod, hfin⟩
      have hnd_map : (w.toList.map Subtype.val).Nodup :=
        hnod.map (fun _ _ h => Subtype.ext h)
      have hdedup : (Multiset.ofList (w.toList.map Subtype.val)).dedup =
          Multiset.ofList (w.toList.map Subtype.val) :=
        (Multiset.coe_nodup.mpr hnd_map).dedup
      rw [← hdedup, ← Multiset.toFinset_val]
      congr 1; ext C
      simp only [Multiset.mem_toFinset, Multiset.mem_coe, List.mem_map]
      constructor
      · rintro ⟨B, hBw, rfl⟩
        have hB : B ∈ π.parts.attach.image blockToNonempty := by
          rw [← hfin, List.mem_toFinset]; exact hBw
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hB
        obtain ⟨D, hD, hDB⟩ := hB
        exact (congrArg Subtype.val hDB) ▸ hD
      · intro hC
        have hB : blockToNonempty ⟨C, hC⟩ ∈ w.toList.toFinset := by
          rw [hfin]
          exact Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩
        rw [List.mem_toFinset] at hB
        exact ⟨blockToNonempty ⟨C, hC⟩, hB, rfl⟩
  by_cases h : (w.toList.map Subtype.val : Multiset (Finset (Fin r))) = π.parts.val
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

lemma projSet_gradedBracket_eGen {r : ℕ} (S : Finset (NonemptySub r)) (C : NonemptySub r)
    (hC : C ∈ S) {p : ℕ} {u : OddTensorAlg r} (_hu_deg : IsHomogDeg p u)
    (hu_not : ∀ w ∈ u.coeff.support, C ∉ w.toList) :
    projSet S (gradedBracket u (eGen C)) = gradedBracket (projSet (S.erase C) u) (eGen C) := by
  rw [oddTensorAlg_sum_single u, map_sum, LinearMap.sum_apply, map_sum, map_sum, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw_not : C ∉ w.toList := hu_not w hw
  rw [eGen, gradedBracket_single, map_smul, map_sub, map_smul, projSet_single, projSet_single, projSet_single]
  have hiff1 : ((w * FreeMonoid.of C).toList.Nodup ∧ (w * FreeMonoid.of C).toList.toFinset = S) ↔
      (w.toList.Nodup ∧ w.toList.toFinset = S.erase C) := by
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.nodup_append, List.nodup_cons,
      List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_self, true_and, List.mem_singleton,
      List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    constructor
    · rintro ⟨⟨hnod, hne⟩, hfin⟩
      refine ⟨hnod, ?_⟩
      ext X
      simp only [Finset.mem_erase, List.mem_toFinset]
      constructor
      · intro hX
        refine ⟨fun hXC => hw_not (hXC ▸ hX), ?_⟩
        rw [← hfin, Finset.mem_union]; exact Or.inl (List.mem_toFinset.mpr hX)
      · rintro ⟨hXC, hXS⟩
        rw [← hfin, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at hXS
        exact hXS.resolve_right hXC
    · rintro ⟨hnod, hfin⟩
      refine ⟨⟨hnod, fun a ha b hb => by subst hb; exact fun h => hw_not (h ▸ ha)⟩, ?_⟩
      rw [hfin]
      ext X
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases hXC : X = C
      · subst hXC; simp [hC]
      · simp [hXC]
  have hiff2 : ((FreeMonoid.of C * w).toList.Nodup ∧ (FreeMonoid.of C * w).toList.toFinset = S) ↔
      (w.toList.Nodup ∧ w.toList.toFinset = S.erase C) := by
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.nodup_cons,
      List.toFinset_cons]
    constructor
    · rintro ⟨⟨_, hnod⟩, hfin⟩
      refine ⟨hnod, ?_⟩
      ext X
      simp only [Finset.mem_erase, List.mem_toFinset]
      constructor
      · intro hX
        refine ⟨fun hXC => hw_not (hXC ▸ hX), ?_⟩
        rw [← hfin, Finset.mem_insert]; exact Or.inr (List.mem_toFinset.mpr hX)
      · rintro ⟨hXC, hXS⟩
        rw [← hfin, Finset.mem_insert, List.mem_toFinset] at hXS
        exact hXS.resolve_left hXC
    · rintro ⟨hnod, hfin⟩
      refine ⟨⟨hw_not, hnod⟩, ?_⟩
      rw [hfin, Finset.insert_erase hC]
  by_cases h : w.toList.Nodup ∧ w.toList.toFinset = S.erase C
  · rw [ite_eq_left (hiff1.mpr h), ite_eq_left (hiff2.mpr h), ite_eq_left h, gradedBracket_single]
  · rw [ite_eq_right (fun h' => h (hiff1.mp h')), ite_eq_right (fun h' => h (hiff2.mp h')), ite_eq_right h,
      smul_zero, sub_self, smul_zero, map_zero, LinearMap.zero_apply]

lemma projSet_gradedBracket_eq_zero_of_contains {r : ℕ} (S : Finset (NonemptySub r))
    (B : NonemptySub r) (hB : B ∉ S) (u v : OddTensorAlg r)
    (hu : ∀ w ∈ u.coeff.support, B ∈ w.toList) :
    projSet S (gradedBracket u v) = 0 := by
  rw [oddTensorAlg_sum_single u, oddTensorAlg_sum_single v, map_sum]
  simp_rw [map_sum, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun w₁ hw₁ => Finset.sum_eq_zero fun w₂ _ => ?_
  have hB1 : B ∈ w₁.toList := hu w₁ hw₁
  rw [gradedBracket_single, map_smul, map_sub, map_smul, projSet_single, projSet_single]
  have hn1 : ¬ ((w₁ * w₂).toList.Nodup ∧ (w₁ * w₂).toList.toFinset = S) := by
    rintro ⟨_, hfin⟩
    apply hB; rw [← hfin, List.mem_toFinset, FreeMonoid.toList_mul]
    exact List.mem_append_left _ hB1
  have hn2 : ¬ ((w₂ * w₁).toList.Nodup ∧ (w₂ * w₁).toList.toFinset = S) := by
    rintro ⟨_, hfin⟩
    apply hB; rw [← hfin, List.mem_toFinset, FreeMonoid.toList_mul]
    exact List.mem_append_right _ hB1
  rw [ite_eq_right hn1, ite_eq_right hn2, smul_zero, sub_self, smul_zero]

lemma leftComb_support_subset_and_contains_head {r : ℕ} (B : NonemptySub r) (L : List (NonemptySub r))
    {w : FreeMonoid (NonemptySub r)} (hw : w ∈ (leftComb B L).coeff.support) :
    B ∈ w.toList ∧ ∀ X ∈ w.toList, X = B ∨ X ∈ L := by
  induction L using List.reverseRecOn generalizing w with
  | nil =>
    rw [leftComb_nil, eGen] at hw
    have hw_eq : w = FreeMonoid.of B := by
      rw [Finsupp.mem_support_iff, oddCoeff_single] at hw
      by_contra hne; exact hw (ite_eq_right (Ne.symm hne))
    subst hw_eq
    simp
  | append_singleton L' C ih =>
    rw [leftComb_concat] at hw
    -- `w` comes from `gradedBracket u (eGen C)` with `u = leftComb B L'`!
    rw [oddTensorAlg_sum_single (leftComb B L'), map_sum, LinearMap.sum_apply] at hw
    have hex : ∃ w₁ ∈ (leftComb B L').coeff.support,
        (gradedBracket (MonoidAlgebra.single w₁ ((leftComb B L').coeff w₁)) (eGen C)).coeff w ≠ 0 := by
      by_contra hall; push Not at hall
      rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hw
      exact hw (Finset.sum_eq_zero hall)
    obtain ⟨w₁, hw₁, hne⟩ := hex
    rw [eGen, gradedBracket_single] at hne
    have hcases : w = w₁ * FreeMonoid.of C ∨ w = FreeMonoid.of C * w₁ := by
      by_contra hneither; push Not at hneither
      apply hne
      simp only [oddCoeff_smul, oddCoeff_sub, oddCoeff_single, Ne.symm hneither.1, Ne.symm hneither.2,
        ↓reduceIte, sub_self, mul_zero]
    have ⟨hB1, hsub1⟩ := ih hw₁
    rcases hcases with rfl | rfl
    · refine ⟨by simp [hB1], fun X hX => ?_⟩
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append, List.mem_singleton] at hX
      rcases hX with hX | rfl
      · rcases hsub1 X hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_append_left _ hX')
      · exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))
    · refine ⟨by simp [hB1], fun X hX => ?_⟩
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.mem_cons] at hX
      rcases hX with rfl | hX
      · exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))
      · rcases hsub1 X hX with rfl | hX'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_append_left _ hX')

lemma dSplitList_letter_subset {r : ℕ} (L : List (NonemptySub r))
    {w : FreeMonoid (NonemptySub r)} (hw : w ∈ (dSplitList L).coeff.support)
    {Z : NonemptySub r} (hZ : Z ∈ w.toList) :
    ∃ D ∈ L, Z.1 ⊆ D.1 := by
  induction L generalizing w with
  | nil => simp [dSplitList] at hw
  | cons A t ih =>
    rw [dSplitList] at hw
    -- `w ∈ (dSplitGen A * single (ofList t) 1 - single (of A) 1 * dSplitList t).coeff.support`
    by_cases h1 : (dSplitGen A * MonoidAlgebra.single (FreeMonoid.ofList t) 1).coeff w ≠ 0
    · unfold dSplitGen at h1
      rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
      have hex : ∃ U ∈ A.1.powerset.filter (fun X => X.Nonempty ∧ (A.1 \ X).Nonempty),
          ((if h : U.Nonempty ∧ (A.1 \ U).Nonempty then eGen ⟨U, h.1⟩ * eGen ⟨A.1 \ U, h.2⟩ else 0) *
            MonoidAlgebra.single (FreeMonoid.ofList t) 1).coeff w ≠ 0 := by
        by_contra hall; push Not at hall; exact h1 (Finset.sum_eq_zero hall)
      obtain ⟨U, hU, hp⟩ := hex
      have hUm := Finset.mem_filter.mp hU
      have hUA : U ⊆ A.1 := Finset.mem_powerset.mp hUm.1
      rw [dite_eq_left hUm.2] at hp
      have hw_eq : w = FreeMonoid.of ⟨U, hUm.2.1⟩ * FreeMonoid.of ⟨A.1 \ U, hUm.2.2⟩ * FreeMonoid.ofList t := by
        simp only [eGen, MonoidAlgebra.single_mul_single, one_mul, oddCoeff_single] at hp
        by_contra hne; exact hp (ite_eq_right (Ne.symm hne))
      rw [hw_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of,
        FreeMonoid.toList_of, FreeMonoid.toList_ofList] at hZ
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hZ
      rcases hZ with hZU | hZAU | hZt
      · exact ⟨A, List.mem_cons_self, hZU ▸ hUA⟩
      · exact ⟨A, List.mem_cons_self, hZAU ▸ Finset.sdiff_subset⟩
      · exact ⟨Z, List.mem_cons_of_mem _ hZt, Finset.Subset.rfl⟩
    · push Not at h1
      have h2 : (MonoidAlgebra.single (FreeMonoid.of A) 1 * dSplitList t).coeff w ≠ 0 := by
        intro h2
        rw [Finsupp.mem_support_iff, oddCoeff_sub, h1, eGen, h2, sub_self] at hw
        exact hw rfl
      rw [oddTensorAlg_sum_single (dSplitList t), Finset.mul_sum, MonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply] at h2
      have hex : ∃ u ∈ (dSplitList t).coeff.support,
          (MonoidAlgebra.single (FreeMonoid.of A) 1 *
            MonoidAlgebra.single u ((dSplitList t).coeff u)).coeff w ≠ 0 := by
        by_contra hall; push Not at hall; exact h2 (Finset.sum_eq_zero hall)
      obtain ⟨u, hu, hne⟩ := hex
      rw [MonoidAlgebra.single_mul_single, oddCoeff_single] at hne
      have hw_eq : w = FreeMonoid.of A * u := by
        by_contra hne'; exact hne (ite_eq_right (Ne.symm hne'))
      rw [hw_eq, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.mem_cons] at hZ
      rcases hZ with hZA | hZu
      · exact ⟨A, List.mem_cons_self, hZA ▸ Finset.Subset.rfl⟩
      · obtain ⟨D, hDt, hsub⟩ := ih hu hZu
        exact ⟨D, List.mem_cons_of_mem _ hDt, hsub⟩

lemma dSplit_letter_subset {r : ℕ} (x : OddTensorAlg r)
    {w : FreeMonoid (NonemptySub r)} (hw : w ∈ (dSplit x).coeff.support)
    {Z : NonemptySub r} (hZ : Z ∈ w.toList) :
    ∃ u ∈ x.coeff.support, ∃ D ∈ u.toList, Z.1 ⊆ D.1 := by
  rw [oddTensorAlg_sum_single x, map_sum, Finsupp.mem_support_iff, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply] at hw
  have hex : ∃ u ∈ x.coeff.support,
      (dSplit (MonoidAlgebra.single u (x.coeff u))).coeff w ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (Finset.sum_eq_zero hall)
  obtain ⟨u, hu, hne⟩ := hex
  have hmem : w ∈ (dSplitList u.toList).coeff.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hne
    rw [dSplit_single, oddCoeff_smul, h0, mul_zero]
  obtain ⟨D, hDu, hsub⟩ := dSplitList_letter_subset u.toList hmem hZ
  exact ⟨u, hu, D, hDu, hsub⟩

/-- **Core exact `+1` formula for `dSplit` on a left-nested comb**:
splitting the anchor block `B = X ⊔ Y` while leaving all tail blocks `L` intact maps
`leftComb B L` to `leftComb X (Y :: L)` with exact coefficient `+1`! -/
theorem projSet_dSplit_leftComb {r : ℕ} (X Y : NonemptySub r) (hdisj : Disjoint X.1 Y.1)
    (L : List (NonemptySub r))
    (hL_nodup : L.Nodup)
    (hX_not : X ∉ L) (hY_not : Y ∉ L)
    (hB_not : (⟨X.1 ∪ Y.1, X.2.mono Finset.subset_union_left⟩ : NonemptySub r) ∉ L)
    (hL_disjX : ∀ C ∈ L, Disjoint C.1 X.1) (hL_disjY : ∀ C ∈ L, Disjoint C.1 Y.1)
    (hL_pair : L.Pairwise (fun C₁ C₂ => Disjoint C₁.1 C₂.1)) :
    projSet ({X, Y} ∪ L.toFinset)
      (dSplit (leftComb ⟨X.1 ∪ Y.1, X.2.mono Finset.subset_union_left⟩ L)) =
    leftComb X (Y :: L) := by
  set B : NonemptySub r := ⟨X.1 ∪ Y.1, X.2.mono Finset.subset_union_left⟩
  have hX_ne_Y : X ≠ Y := fun h => by
    obtain ⟨x, hx⟩ := X.2
    exact Finset.disjoint_left.mp hdisj hx (h ▸ hx)
  have hB_ne_X : B ≠ X := fun h => by
    obtain ⟨y, hy⟩ := Y.2
    exact Finset.disjoint_left.mp hdisj (congrArg Subtype.val h ▸ Finset.mem_union_right _ hy) hy
  have hB_ne_Y : B ≠ Y := fun h => by
    obtain ⟨x, hx⟩ := X.2
    exact Finset.disjoint_left.mp hdisj hx (congrArg Subtype.val h ▸ Finset.mem_union_left _ hx)
  induction L using List.reverseRecOn with
  | nil =>
    simp only [List.toFinset_nil, Finset.union_empty, leftComb_nil, dSplit_eGen]
    change projSet {X, Y} (dSplitGen B) = gradedBracket (eGen X) (eGen Y)
    unfold dSplitGen
    rw [map_sum]
    have hsplit : ∀ U ∈ B.1.powerset.filter (fun U => U.Nonempty ∧ (B.1 \ U).Nonempty),
        projSet {X, Y} (if h : U.Nonempty ∧ (B.1 \ U).Nonempty then
          eGen ⟨U, h.1⟩ * eGen ⟨B.1 \ U, h.2⟩ else 0) =
        if U = X.1 then eGen X * eGen Y else if U = Y.1 then eGen Y * eGen X else 0 := by
      intro U hU
      have hUm := Finset.mem_filter.mp hU
      rw [dite_eq_left hUm.2]
      have hmul : eGen ⟨U, hUm.2.1⟩ * eGen ⟨B.1 \ U, hUm.2.2⟩ =
          MonoidAlgebra.single (FreeMonoid.of ⟨U, hUm.2.1⟩ * FreeMonoid.of ⟨B.1 \ U, hUm.2.2⟩) 1 := by
        simp [eGen, MonoidAlgebra.single_mul_single]
      rw [hmul, projSet_single]
      by_cases hUX : U = X.1
      · rw [ite_eq_left hUX]
        have hBX : B.1 \ U = Y.1 := by rw [hUX]; exact Finset.union_sdiff_cancel_left hdisj
        have h1 : (⟨U, hUm.2.1⟩ : NonemptySub r) = X := Subtype.ext hUX
        have h2 : (⟨B.1 \ U, hUm.2.2⟩ : NonemptySub r) = Y := Subtype.ext hBX
        rw [h1, h2, ite_eq_left (by simp [hX_ne_Y]), eGen, eGen, MonoidAlgebra.single_mul_single, one_mul]
      · rw [ite_eq_right hUX]
        by_cases hUY : U = Y.1
        · rw [ite_eq_left hUY]
          have hBY : B.1 \ U = X.1 := by rw [hUY]; exact Finset.union_sdiff_cancel_right hdisj
          have h1 : (⟨U, hUm.2.1⟩ : NonemptySub r) = Y := Subtype.ext hUY
          have h2 : (⟨B.1 \ U, hUm.2.2⟩ : NonemptySub r) = X := Subtype.ext hBY
          rw [h1, h2, ite_eq_left (by simp [hX_ne_Y.symm, Finset.pair_comm]), eGen, eGen,
            MonoidAlgebra.single_mul_single, one_mul]
        · rw [ite_eq_right hUY, ite_eq_right]
          rintro ⟨_, hset⟩
          have hmem : (⟨U, hUm.2.1⟩ : NonemptySub r) ∈ ({X, Y} : Finset (NonemptySub r)) := by
            rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hUX (congrArg Subtype.val h)
          · exact hUY (congrArg Subtype.val h)
    rw [Finset.sum_congr rfl hsplit]
    have hX_in : X.1 ∈ B.1.powerset.filter (fun U => U.Nonempty ∧ (B.1 \ U).Nonempty) := by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_union_left, X.2, by rw [Finset.union_sdiff_cancel_left hdisj]; exact Y.2⟩
    have hY_in : Y.1 ∈ B.1.powerset.filter (fun U => U.Nonempty ∧ (B.1 \ U).Nonempty) := by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_union_right, Y.2, by rw [Finset.union_sdiff_cancel_right hdisj]; exact X.2⟩
    have hXY_val : X.1 ≠ Y.1 := fun h => hX_ne_Y (Subtype.ext h)
    rw [← Finset.sum_subset (s₁ := {X.1, Y.1}) (by intro U hU; simp at hU; rcases hU with rfl | rfl <;> assumption)
      (fun U _ hnot => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [ite_eq_right hnot.1, ite_eq_right hnot.2])]
    rw [Finset.sum_pair hXY_val, ite_eq_left rfl, ite_eq_right hXY_val.symm, ite_eq_left rfl, gradedBracket_eGen]
  | append_singleton L' C ih =>
    have hL'_nodup : L'.Nodup := (List.nodup_append.mp hL_nodup).1
    have hC_not_L' : C ∉ L' := fun h =>
      (List.nodup_append.mp hL_nodup).2.2 C h C (List.mem_singleton_self _) rfl
    have hX_not' : X ∉ L' := fun h => hX_not (List.mem_append_left _ h)
    have hY_not' : Y ∉ L' := fun h => hY_not (List.mem_append_left _ h)
    have hB_not' : B ∉ L' := fun h => hB_not (List.mem_append_left _ h)
    have hC_ne_X : C ≠ X := fun h => hX_not (List.mem_append_right _ (h ▸ List.mem_singleton_self _))
    have hC_ne_Y : C ≠ Y := fun h => hY_not (List.mem_append_right _ (h ▸ List.mem_singleton_self _))
    have hL'_pair : L'.Pairwise (fun C₁ C₂ => Disjoint C₁.1 C₂.1) :=
      (List.pairwise_append.mp hL_pair).1
    have hC_disjL' : ∀ D ∈ L', Disjoint D.1 C.1 := fun D hD =>
      (List.pairwise_append.mp hL_pair).2.2 D hD C (List.mem_singleton_self _)
    have hS_eq : ({X, Y} ∪ (L' ++ [C]).toFinset : Finset (NonemptySub r)) =
        insert C ({X, Y} ∪ L'.toFinset) := by
      ext Z; simp [or_left_comm]
    have hC_mem : C ∈ ({X, Y} ∪ (L' ++ [C]).toFinset : Finset (NonemptySub r)) := by
      rw [hS_eq]; exact Finset.mem_insert_self _ _
    have hS_erase : ({X, Y} ∪ (L' ++ [C]).toFinset : Finset (NonemptySub r)).erase C =
        {X, Y} ∪ L'.toFinset := by
      rw [hS_eq, Finset.erase_insert]
      simp [hC_ne_X, hC_ne_Y, hC_not_L']
    have hB_not_S : B ∉ ({X, Y} ∪ (L' ++ [C]).toFinset : Finset (NonemptySub r)) := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨hB_ne_X, hB_ne_Y⟩, hB_not', fun h => hB_not (List.mem_append_right _ (h ▸ List.mem_singleton_self _))⟩
    rw [leftComb_concat, dSplit_gradedBracket (isHomogDeg_leftComb B L') (isHomogDeg_eGen C),
      map_add, map_smul]
    -- Second term vanishes because every word in `leftComb B L'` contains `B ∉ S`!
    have hterm2 : projSet ({X, Y} ∪ (L' ++ [C]).toFinset)
        (gradedBracket (leftComb B L') (dSplit (eGen C))) = 0 :=
      projSet_gradedBracket_eq_zero_of_contains _ B hB_not_S _ _
        (fun w hw => (leftComb_support_subset_and_contains_head B L' hw).1)
    rw [hterm2, smul_zero, add_zero]
    -- First term: `C` does not appear in any word of `dSplit (leftComb B L')`!
    have hC_not_dSplit : ∀ w ∈ (dSplit (leftComb B L')).coeff.support, C ∉ w.toList := by
      intro w hw hCw
      obtain ⟨u, hu, D, hDu, hsub⟩ := dSplit_letter_subset _ hw hCw
      obtain ⟨c₀, hc₀⟩ := C.2
      have hc₀D : c₀ ∈ D.1 := hsub hc₀
      rcases (leftComb_support_subset_and_contains_head B L' hu).2 D hDu with rfl | hDL'
      · rcases Finset.mem_union.mp hc₀D with hX | hY
        · exact Finset.disjoint_left.mp (hL_disjX C (List.mem_append_right _ (List.mem_singleton_self _))) hc₀ hX
        · exact Finset.disjoint_left.mp (hL_disjY C (List.mem_append_right _ (List.mem_singleton_self _))) hc₀ hY
      · exact Finset.disjoint_left.mp (hC_disjL' D hDL') hc₀D hc₀
    have hdeg_dSplit : IsHomogDeg (L'.length + 2) (dSplit (leftComb B L')) := by
      have h1 := isHomogDeg_leftComb B L'
      rw [oddTensorAlg_sum_single (leftComb B L'), map_sum]
      intro w hw
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hw
      have hex : ∃ u ∈ (leftComb B L').coeff.support, (dSplit (MonoidAlgebra.single u ((leftComb B L').coeff u))).coeff w ≠ 0 := by
        by_contra hall; push Not at hall; exact hw (Finset.sum_eq_zero hall)
      obtain ⟨u, hu, hne⟩ := hex
      have hu_len : wordLen u = L'.length + 1 := h1 u (Finsupp.mem_support_iff.mp hu)
      have hmem : (dSplitList u.toList).coeff w ≠ 0 := by
        intro h0; apply hne
        rw [dSplit_single, oddCoeff_smul, h0, mul_zero]
      have := isHomogDeg_dSplitList u.toList w hmem
      have : u.toList.length = L'.length + 1 := hu_len
      omega
    rw [projSet_gradedBracket_eGen _ C hC_mem hdeg_dSplit hC_not_dSplit,
      hS_erase, ih hL'_nodup hX_not' hY_not'
        (fun D hD => hL_disjX D (List.mem_append_left _ hD))
        (fun D hD => hL_disjY D (List.mem_append_left _ hD)) hL'_pair hB_not']
    change gradedBracket (leftComb X (Y :: L')) (eGen C) = leftComb X (Y :: (L' ++ [C]))
    rw [← List.cons_append, leftComb_concat]

/-- The intermediate partition `combStage hr1 π ord t` obtained by merging `anchorBlock hr1 π`
with the first `t` blocks `(ord 0).1, …, (ord (t - 1)).1`, keeping `(ord j).1` (`j ≥ t`) separate. -/
noncomputable def combStage {r : ℕ} (hr1 : 1 ≤ r) (π : SetPart r) (ord : CombOrder hr1 π)
    (t : ℕ) (_ht : t ≤ π.parts.card - 1) : SetPart r :=
  let B0 := anchorBlock hr1 π
  let pref : Finset (Fin r) :=
    B0.1 ∪ (Finset.univ.filter fun j : Fin (π.parts.card - 1) => j.1 < t).biUnion
      (fun j => (ord j).1.1)
  let tail : Finset (Finset (Fin r)) :=
    (Finset.univ.filter fun j : Fin (π.parts.card - 1) => t ≤ j.1).image
      (fun j => (ord j).1.1)
  { parts := insert pref tail
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro A hA B hB hAB
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, tail] at hA hB
      rcases hA with rfl | ⟨j₁, hj₁, rfl⟩ <;> rcases hB with rfl | ⟨j₂, hj₂, rfl⟩
      · exact absurd rfl hAB
      · change Disjoint pref (ord j₂).1.1
        rw [Finset.disjoint_union_left]
        refine ⟨π.disjoint B0.2 (ord j₂).1.2 (fun h => (ord j₂).2 (Subtype.ext h.symm)), ?_⟩
        rw [Finset.disjoint_biUnion_left]
        intro j₁ hj₁
        rw [Finset.mem_filter] at hj₁
        refine π.disjoint (ord j₁).1.2 (ord j₂).1.2 fun h => ?_
        have heq : j₁ = j₂ := ord.injective (Subtype.ext (Subtype.ext h))
        omega
      · change Disjoint (ord j₁).1.1 pref
        rw [Finset.disjoint_union_right]
        refine ⟨π.disjoint (ord j₁).1.2 B0.2 (fun h => (ord j₁).2 (Subtype.ext h)), ?_⟩
        rw [Finset.disjoint_biUnion_right]
        intro j₂ hj₂
        rw [Finset.mem_filter] at hj₂
        refine π.disjoint (ord j₁).1.2 (ord j₂).1.2 fun h => ?_
        have heq : j₁ = j₂ := ord.injective (Subtype.ext (Subtype.ext h))
        omega
      · exact π.disjoint (ord j₁).1.2 (ord j₂).1.2 hAB
    sup_parts := by
      ext x
      simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_univ, id_eq, iff_true]
      obtain ⟨C, hC, hxC⟩ := π.exists_mem (Finset.mem_univ x)
      by_cases hC0 : (⟨C, hC⟩ : π.parts) = B0
      · refine ⟨pref, Or.inl rfl, Finset.mem_union_left _ (congrArg Subtype.val hC0 ▸ hxC)⟩
      · let j := ord.symm ⟨⟨C, hC⟩, hC0⟩
        have hjC : (ord j).1.1 = C := congrArg (fun z : {B : π.parts // B ≠ B0} => z.1.1)
          (ord.apply_symm_apply ⟨⟨C, hC⟩, hC0⟩)
        by_cases hjt : j.1 < t
        · refine ⟨pref, Or.inl rfl, Finset.mem_union_right _ ?_⟩
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt⟩, hjC ▸ hxC⟩
        · refine ⟨C, Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hjC⟩), hxC⟩
    bot_notMem := by
      intro hbot
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, tail] at hbot
      rcases hbot with hpref | ⟨j, _, hj⟩
      · obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts B0.2
        have hmem : a ∈ (⊥ : Finset (Fin r)) := hpref ▸ Finset.mem_union_left _ ha
        exact Finset.notMem_empty a hmem
      · exact π.bot_notMem (hj ▸ (ord j).1.2) }

lemma combStage_parts_card {r : ℕ} (hr1 : 1 ≤ r) (π : SetPart r) (ord : CombOrder hr1 π)
    (t : ℕ) (ht : t ≤ π.parts.card - 1) :
    (combStage hr1 π ord t ht).parts.card = π.parts.card - t := by
  have hpos : 1 ≤ π.parts.card := parts_card_pos hr1 π
  dsimp only [combStage]
  have hnot : (anchorBlock hr1 π).1 ∪
      (Finset.univ.filter fun j : Fin (π.parts.card - 1) => j.1 < t).biUnion (fun j => (ord j).1.1) ∉
      (Finset.univ.filter fun j : Fin (π.parts.card - 1) => t ≤ j.1).image (fun j => (ord j).1.1) := by
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have h0 : (⟨0, hr1⟩ : Fin r) ∈ (anchorBlock hr1 π).1 := zero_mem_anchorBlock hr1 π
    have h0j : (⟨0, hr1⟩ : Fin r) ∈ (ord j).1.1 := hj ▸ Finset.mem_union_left _ h0
    have heq := π.eq_of_mem_parts (ord j).1.2 (anchorBlock hr1 π).2 h0j h0
    exact (ord j).2 (Subtype.ext heq)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _
    (fun j₁ j₂ h => ord.injective (Subtype.ext (Subtype.ext h)))]
  have hfilt : (Finset.univ.filter fun j : Fin (π.parts.card - 1) => t ≤ j.1).card =
      (π.parts.card - 1) - t := by
    have hbij : (Finset.univ.filter fun j : Fin (π.parts.card - 1) => t ≤ j.1).card =
        (Finset.range ((π.parts.card - 1) - t)).card := by
      refine Finset.card_bij (fun j _ => j.1 - t) ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_filter] at hj₁ hj₂; exact Fin.ext (by omega)
      · intro a ha; rw [Finset.mem_range] at ha
        exact ⟨⟨t + a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
    rw [hbij, Finset.card_range]
  rw [hfilt]; omega

lemma combStage_zero {r : ℕ} (hr1 : 1 ≤ r) (π : SetPart r) (ord : CombOrder hr1 π) :
    combStage hr1 π ord 0 (Nat.zero_le _) = π := by
  apply Finpartition.ext
  ext C
  simp only [combStage, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Nat.not_lt_zero, Finset.filter_false, Finset.biUnion_empty, Finset.union_empty,
    Nat.zero_le]
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · exact (anchorBlock hr1 π).2
    · exact (ord j).1.2
  · intro hC
    by_cases h0 : (⟨C, hC⟩ : π.parts) = anchorBlock hr1 π
    · exact Or.inl (congrArg Subtype.val h0)
    · refine Or.inr ⟨ord.symm ⟨⟨C, hC⟩, h0⟩, ?_⟩
      exact congrArg (fun z : {B : π.parts // B ≠ anchorBlock hr1 π} => z.1.1)
        (ord.apply_symm_apply ⟨⟨C, hC⟩, h0⟩)

lemma combStage_lt_succ {r : ℕ} (hr1 : 1 ≤ r) (π : SetPart r) (ord : CombOrder hr1 π)
    (t : ℕ) (ht : t + 1 ≤ π.parts.card - 1) :
    combStage hr1 π ord t (by omega) < combStage hr1 π ord (t + 1) ht := by
  have hle : combStage hr1 π ord t (by omega) ≤ combStage hr1 π ord (t + 1) ht := by
    intro C hC
    simp only [combStage, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hC
    rcases hC with rfl | ⟨j, hjt, rfl⟩
    · refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
      refine Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _ ?_)
      intro k hk; rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ _, by omega⟩
    · by_cases hj : j.1 = t
      · refine ⟨_, Finset.mem_insert_self _ _, Finset.Subset.trans ?_ Finset.subset_union_right⟩
        exact Finset.subset_biUnion_of_mem (fun k : Fin (π.parts.card - 1) => (ord k).1.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      · refine ⟨(ord j).1.1, Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩),
          Finset.Subset.rfl⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have hc := congrArg (fun τ : SetPart r => τ.parts.card) heq
  rw [combStage_parts_card hr1 π ord t (by omega), combStage_parts_card hr1 π ord (t + 1) ht] at hc
  have hpos := parts_card_pos hr1 π
  omega

/-- The saturated chain `combChain hr1 π hπ ord` starting at `π` whose `chainLieElem` equals
`partComb hr1 π ord` with exact sign `+1`! -/
noncomputable def combChain {r : ℕ} (hr1 : 1 ≤ r) (π : SetPart r) (hπ : 2 ≤ π.parts.card)
    (ord : CombOrder hr1 π) : StrictChainP (ProperSetPart r) (π.parts.card - 2) :=
  ⟨fun i : Fin (π.parts.card - 2 + 1) =>
    ⟨combStage hr1 π ord i.1 (by omega), fun htop => by
      have hc := congrArg (fun τ : SetPart r => τ.parts.card) htop
      rw [combStage_parts_card hr1 π ord i.1 (by omega), parts_card_top hr1] at hc
      omega⟩,
   by
    intro a b hab
    change combStage hr1 π ord a.1 (by omega) < combStage hr1 π ord b.1 (by omega)
    have hmono : ∀ (u v : ℕ) (hu : u ≤ π.parts.card - 1) (hv : v ≤ π.parts.card - 1),
        u < v → combStage hr1 π ord u hu < combStage hr1 π ord v hv := by
      intro u v
      induction v with
      | zero => intro _ _ h; omega
      | succ v ih =>
        intro hu hv hlt
        by_cases huv : u = v
        · subst huv; exact combStage_lt_succ hr1 π ord u hv
        · exact (ih hu (by omega) (by omega)).trans (combStage_lt_succ hr1 π ord v hv)
    exact hmono a.1 b.1 (by omega) (by omega) hab⟩

/-- **Exact `+1`-sign comb surjectivity**: for every `π : SetPart r` with `|π| ≥ 2` and every
ordering `ord : CombOrder hr1 π`, `chainLieElem` on `combChain hr1 π hπ ord` equals
`partComb hr1 π ord` ON THE NOSE! -/
theorem chainLieElem_combChain {r : ℕ} (hr1 : 1 ≤ r) (π : SetPart r) (hπ : 2 ≤ π.parts.card)
    (ord : CombOrder hr1 π) :
    (chainLieElem hr1 (combChain hr1 π hπ ord) (by
      change (combStage hr1 π ord 0 (Nat.zero_le _)).parts.card = (π.parts.card - 2) + 2
      rw [combStage_zero]; omega)).1 = partComb hr1 π ord := by
  -- Prove by induction on `k` for the suffix chain starting at `t = (π.parts.card - 2) - k`!
  let m := π.parts.card
  let prefSub : ∀ (t : ℕ), t ≤ m - 1 → NonemptySub r := fun t _ =>
    ⟨(anchorBlock hr1 π).1 ∪
      (Finset.univ.filter fun j : Fin (m - 1) => j.1 < t).biUnion (fun j => (ord j).1.1),
     (π.nonempty_of_mem_parts (anchorBlock hr1 π).2).mono Finset.subset_union_left⟩
  let tailList : ∀ (t : ℕ), t ≤ m - 1 → List (NonemptySub r) := fun t _ =>
    List.ofFn (fun i : Fin ((m - 1) - t) =>
      blockToNonempty (ord ⟨t + i.1, by omega⟩).1)
  let suffChain : ∀ (k : ℕ), k ≤ m - 2 → StrictChainP (ProperSetPart r) k := fun k hk =>
    let t := (m - 2) - k
    ⟨fun i : Fin (k + 1) =>
      ⟨combStage hr1 π ord (t + i.1) (by omega), fun htop => by
        have hc := congrArg (fun τ : SetPart r => τ.parts.card) htop
        rw [combStage_parts_card hr1 π ord (t + i.1) (by omega), parts_card_top hr1] at hc
        omega⟩,
     by
      intro a b hab
      have hstep : ∀ (u v : ℕ) (hu : u ≤ m - 1) (hv : v ≤ m - 1),
          u < v → combStage hr1 π ord u hu < combStage hr1 π ord v hv := by
        intro u v
        induction v with
        | zero => intro _ _ h; omega
        | succ v ih =>
          intro hu hv hlt
          by_cases huv : u = v
          · subst huv; exact combStage_lt_succ hr1 π ord u hv
          · exact (ih hu (by omega) (by omega)).trans (combStage_lt_succ hr1 π ord v hv)
      exact hstep (t + a.1) (t + b.1) (by omega) (by omega) (by have : a.1 < b.1 := hab; omega)⟩
  have hsuff : ∀ (k : ℕ) (hk : k ≤ m - 2),
      let t := (m - 2) - k
      (chainLieElem hr1 (suffChain k hk) (by
        change (combStage hr1 π ord (t + 0) (by omega)).parts.card = k + 2
        rw [combStage_parts_card hr1 π ord]; omega)).1 =
      leftComb (prefSub t (by omega)) (tailList t (by omega)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      dsimp only
      set t := m - 2
      change projPart (combStage hr1 π ord (t + 0) (by omega)) (dSplit (topLieGen hr1).1) = _
      rw [topLieGen_val, projSet_eq_projPart]
      set X : NonemptySub r := prefSub t (by omega)
      set Y : NonemptySub r := blockToNonempty (ord ⟨t, by omega⟩).1
      have hdisj : Disjoint X.1 Y.1 := by
        rw [Finset.disjoint_union_left]
        refine ⟨π.disjoint (anchorBlock hr1 π).2 (ord ⟨t, by omega⟩).1.2
          (fun h => (ord ⟨t, by omega⟩).2 (Subtype.ext h.symm)), ?_⟩
        rw [Finset.disjoint_biUnion_left]
        intro j hj; rw [Finset.mem_filter] at hj
        refine π.disjoint (ord j).1.2 (ord ⟨t, by omega⟩).1.2 fun h => ?_
        have := ord.injective (Subtype.ext (Subtype.ext h))
        have := congrArg Fin.val this; dsimp at this; omega
      have hunion : X.1 ∪ Y.1 = Finset.univ := by
        ext a
        simp only [Finset.mem_univ, iff_true, Finset.mem_union]
        obtain ⟨C, hC, haC⟩ := π.exists_mem (Finset.mem_univ a)
        by_cases hC0 : (⟨C, hC⟩ : π.parts) = anchorBlock hr1 π
        · exact Or.inl (Finset.mem_union_left _ (congrArg Subtype.val hC0 ▸ haC))
        · let j := ord.symm ⟨⟨C, hC⟩, hC0⟩
          have hjC : (ord j).1.1 = C := congrArg (fun z : {B : π.parts // B ≠ anchorBlock hr1 π} => z.1.1)
            (ord.apply_symm_apply ⟨⟨C, hC⟩, hC0⟩)
          by_cases hjt : j.1 < t
          · exact Or.inl (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt⟩, hjC ▸ haC⟩))
          · have hjlt : j.1 < m - 1 := j.2
            have hjeq : j = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
            exact Or.inr (by change a ∈ (ord ⟨t, by omega⟩).1.1; rw [← hjeq]; exact hjC ▸ haC)
      have hS : (combStage hr1 π ord (t + 0) (by omega)).parts.attach.image blockToNonempty =
          {X, Y} ∪ ([] : List (NonemptySub r)).toFinset := by
        ext Z
        simp only [List.toFinset_nil, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨C, hC, rfl⟩
          simp only [combStage, Nat.add_zero, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hC
          rcases hC with rfl | ⟨j, hjt, rfl⟩
          · exact Or.inl (Subtype.ext rfl)
          · have hjlt : j.1 < m - 1 := j.2
            have hjeq : j = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
            exact Or.inr (Subtype.ext (congrArg (fun a => (ord a).1.1) hjeq))
        · rintro (rfl | rfl)
          · exact ⟨X.1, Finset.mem_insert_self _ _, Subtype.ext rfl⟩
          · refine ⟨Y.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩), Subtype.ext rfl⟩
      have htail : tailList t (by omega) = [Y] := by
        apply List.ext_getElem
        · simp [tailList]; omega
        · intro i h1 h2
          have hi : i = 0 := by simp at h2; omega
          subst hi
          simp [tailList, Y]
      have htop_eq : (⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, hr1⟩⟩⟩ : NonemptySub r) =
          ⟨X.1 ∪ Y.1, X.2.mono Finset.subset_union_left⟩ := Subtype.ext hunion.symm
      change projSet ((combStage hr1 π ord (t + 0) (by omega)).parts.attach.image blockToNonempty)
          (dSplit (eGen ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, hr1⟩⟩⟩)) =
        leftComb X (tailList t (by omega))
      rw [hS, htail, htop_eq]
      exact projSet_dSplit_leftComb X Y hdisj [] List.nodup_nil (by simp) (by simp) (by simp)
        (by simp) (by simp) List.Pairwise.nil
    | succ k ih =>
      intro hk
      set t := (m - 2) - (k + 1)
      have htsucc : t + 1 = (m - 2) - k := by omega
      have hih := ih (by omega)
      -- Unfold one step of `chainLieElem`: `projPart (combStage t) (dSplit (chainLieElem (strictFace c 0)))`
      have hface_eq :
          (chainLieElem hr1 (strictFace (suffChain (k + 1) hk) 0) (by
            change (combStage hr1 π ord (t + 1) (by omega)).parts.card = k + 2
            rw [combStage_parts_card hr1 π ord]; omega)).1 =
          leftComb (prefSub (t + 1) (by omega)) (tailList (t + 1) (by omega)) := by
        have hch : strictFace (suffChain (k + 1) hk) 0 = suffChain k (by omega) := by
          apply Subtype.ext; funext i
          apply Subtype.ext
          change combStage hr1 π ord (t + (i.1 + 1)) (by omega) =
            combStage hr1 π ord (((m - 2) - k) + i.1) (by omega)
          have heq : t + (i.1 + 1) = ((m - 2) - k) + i.1 := by omega
          congr 1
        have hsuffk : ((suffChain k (by omega)).1 0).1.parts.card = k + 2 := by
          change (combStage hr1 π ord (((m - 2) - k) + 0) (by omega)).parts.card = k + 2
          rw [combStage_parts_card hr1 π ord]; omega
        rw [chainLieElem_congr hr1 hch _ hsuffk, hih]
        have hcomb_t : ∀ t₁ t₂ (_ : t₁ = t₂) (h1 : t₁ ≤ m - 1) (h2 : t₂ ≤ m - 1),
            leftComb (prefSub t₁ h1) (tailList t₁ h1) = leftComb (prefSub t₂ h2) (tailList t₂ h2) := by
          rintro t₁ _ rfl _ _; rfl
        exact hcomb_t _ _ htsucc.symm (by omega) (by omega)
      change projPart (combStage hr1 π ord (t + 0) (by omega)) (dSplit _) = _
      rw [hface_eq, projSet_eq_projPart]
      set X : NonemptySub r := prefSub t (by omega)
      set Y : NonemptySub r := blockToNonempty (ord ⟨t, by omega⟩).1
      set L : List (NonemptySub r) := tailList (t + 1) (by omega)
      have hdisj : Disjoint X.1 Y.1 := by
        rw [Finset.disjoint_union_left]
        refine ⟨π.disjoint (anchorBlock hr1 π).2 (ord ⟨t, by omega⟩).1.2
          (fun h => (ord ⟨t, by omega⟩).2 (Subtype.ext h.symm)), ?_⟩
        rw [Finset.disjoint_biUnion_left]
        intro j hj; rw [Finset.mem_filter] at hj
        refine π.disjoint (ord j).1.2 (ord ⟨t, by omega⟩).1.2 fun h => ?_
        have := congrArg Fin.val (ord.injective (Subtype.ext (Subtype.ext h))); dsimp at this; omega
      have hB_eq : prefSub (t + 1) (by omega) = ⟨X.1 ∪ Y.1, X.2.mono Finset.subset_union_left⟩ := by
        apply Subtype.ext; ext a
        simp only [prefSub, X, Y, blockToNonempty, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (ha | ⟨j, hjt, haj⟩)
          · exact Or.inl (Or.inl ha)
          · by_cases hlt : j.1 < t
            · exact Or.inl (Or.inr ⟨j, hlt, haj⟩)
            · have hjeq : j = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
              exact Or.inr (hjeq ▸ haj)
        · rintro ((ha | ⟨j, hjt, haj⟩) | ha)
          · exact Or.inl ha
          · exact Or.inr ⟨j, by omega, haj⟩
          · exact Or.inr ⟨⟨t, by omega⟩, by simp, ha⟩
      have htail_eq : tailList t (by omega) = Y :: L := by
        apply List.ext_getElem
        · simp [tailList, L]; omega
        · intro i h1 h2
          cases i with
          | zero => simp [tailList, Y]
          | succ i' =>
            simp only [List.getElem_cons_succ, tailList, L, List.getElem_ofFn]
            exact congrArg (fun a => blockToNonempty (ord a).1) (Fin.ext (by dsimp; omega))
      have hS : (combStage hr1 π ord (t + 0) (by omega)).parts.attach.image blockToNonempty =
          {X, Y} ∪ L.toFinset := by
        ext Z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
          Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, L, tailList, List.mem_ofFn]
        constructor
        · rintro ⟨C, hC, rfl⟩
          simp only [combStage, Nat.add_zero, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hC
          rcases hC with rfl | ⟨j, hjt, rfl⟩
          · exact Or.inl (Or.inl (Subtype.ext rfl))
          · by_cases hjeq : j.1 = t
            · have hjeq' : j = ⟨t, by omega⟩ := Fin.ext hjeq
              exact Or.inl (Or.inr (Subtype.ext (congrArg (fun a => (ord a).1.1) hjeq')))
            · refine Or.inr ⟨⟨j.1 - (t + 1), by omega⟩, Subtype.ext ?_⟩
              change (ord ⟨t + 1 + (j.1 - (t + 1)), by omega⟩).1.1 = (ord j).1.1
              exact congrArg (fun a => (ord a).1.1) (Fin.ext (by dsimp; omega))
        · rintro ((rfl | rfl) | ⟨i, rfl⟩)
          · exact ⟨X.1, Finset.mem_insert_self _ _, Subtype.ext rfl⟩
          · refine ⟨Y.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩), Subtype.ext rfl⟩
          · refine ⟨(ord ⟨t + 1 + i.1, by omega⟩).1.1, Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨⟨t + 1 + i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, rfl⟩),
              Subtype.ext rfl⟩
      have hL_nodup : L.Nodup := by
        rw [List.nodup_ofFn]
        intro i₁ i₂ h
        have h1 := ord.injective (Subtype.ext (Subtype.ext (congrArg (fun u : NonemptySub r => u.1) h)))
        have := congrArg Fin.val h1; dsimp at this; exact Fin.ext (by omega)
      have hL_disjX : ∀ C ∈ L, Disjoint C.1 X.1 := by
        intro C hC
        rw [List.mem_ofFn] at hC; obtain ⟨i, rfl⟩ := hC
        rw [Finset.disjoint_union_right]
        refine ⟨π.disjoint (ord _).1.2 (anchorBlock hr1 π).2 (fun h => (ord _).2 (Subtype.ext h)), ?_⟩
        rw [Finset.disjoint_biUnion_right]
        intro j hj; rw [Finset.mem_filter] at hj
        refine π.disjoint (ord _).1.2 (ord j).1.2 fun h => ?_
        have := congrArg Fin.val (ord.injective (Subtype.ext (Subtype.ext h))); dsimp at this; omega
      have hL_disjY : ∀ C ∈ L, Disjoint C.1 Y.1 := by
        intro C hC
        rw [List.mem_ofFn] at hC; obtain ⟨i, rfl⟩ := hC
        refine π.disjoint (ord _).1.2 (ord ⟨t, by omega⟩).1.2 fun h => ?_
        have := congrArg Fin.val (ord.injective (Subtype.ext (Subtype.ext h))); dsimp at this; omega
      have hX_not : X ∉ L := fun h => by
        obtain ⟨a, ha⟩ := X.2; exact Finset.disjoint_left.mp (hL_disjX X h) ha ha
      have hY_not : Y ∉ L := fun h => by
        obtain ⟨a, ha⟩ := Y.2; exact Finset.disjoint_left.mp (hL_disjY Y h) ha ha
      have hB_not : (⟨X.1 ∪ Y.1, X.2.mono Finset.subset_union_left⟩ : NonemptySub r) ∉ L := fun h => by
        obtain ⟨a, ha⟩ := X.2
        exact Finset.disjoint_left.mp (hL_disjX _ h) (Finset.mem_union_left _ ha) ha
      have hL_pair : L.Pairwise (fun C₁ C₂ => Disjoint C₁.1 C₂.1) := by
        rw [List.pairwise_iff_getElem]
        intro i₁ i₂ h1 h2 hlt
        simp only [L, tailList, List.getElem_ofFn]
        refine π.disjoint (ord _).1.2 (ord _).1.2 fun h => ?_
        have := congrArg Fin.val (ord.injective (Subtype.ext (Subtype.ext h))); dsimp at this; omega
      rw [hS, hB_eq, htail_eq]
      exact projSet_dSplit_leftComb X Y hdisj L hL_nodup hX_not hY_not hB_not hL_disjX hL_disjY hL_pair
  -- Specialize `hsuff` to `k = m - 2` (`t = 0`)!
  have hmain := hsuff (m - 2) (le_refl _)
  have hch_eq : combChain hr1 π hπ ord = suffChain (m - 2) (le_refl _) := by
    apply Subtype.ext; funext i; apply Subtype.ext
    change combStage hr1 π ord i.1 (by omega) = combStage hr1 π ord ((m - 2) - (m - 2) + i.1) (by omega)
    have hidx : i.1 = (m - 2) - (m - 2) + i.1 := by omega
    congr 1
  have hsuff0 : ((suffChain (m - 2) (le_refl _)).1 0).1.parts.card = (m - 2) + 2 := by
    change (combStage hr1 π ord ((m - 2) - (m - 2) + 0) (by omega)).parts.card = (m - 2) + 2
    rw [combStage_parts_card hr1 π ord]; omega
  rw [chainLieElem_congr hr1 hch_eq _ hsuff0, hmain]
  have hpref0 : prefSub ((m - 2) - (m - 2)) (by omega) = blockToNonempty (anchorBlock hr1 π) := by
    apply Subtype.ext
    have hsub : (m - 2) - (m - 2) = 0 := Nat.sub_self _
    simp only [prefSub, hsub, Nat.not_lt_zero, Finset.filter_false, Finset.biUnion_empty,
      Finset.union_empty]
    rfl
  have htail0 : tailList ((m - 2) - (m - 2)) (by omega) =
      List.ofFn (fun i : Fin (π.parts.card - 1) => blockToNonempty (ord i).1) := by
    apply List.ext_getElem
    · simp [tailList, m]
    · intro i h1 h2
      simp only [tailList, List.getElem_ofFn, m]
      exact congrArg (fun a => blockToNonempty (ord a).1) (Fin.ext (by dsimp; omega))
  rw [hpref0, htail0]
  rfl

end Dolega
