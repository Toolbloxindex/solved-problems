import ConradiErk.MainTheorem
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stability: Unconditional At-Most-Two Exponentially Stable Steady States Bound

This module proves the sharp stability assertion of Theorem 2 (`full_erk_no_kon_at_most_two_stable`,
plus `minimal_erk_at_most_two_stable` and `full_erk_no_lon_at_most_two_stable`) completely
unconditionally from the literal 12-species mass-action ODE Jacobian, without invoking 9D
Brouwer degree theory:

1. Explicit `12 × 12` Jacobian `erkJacobian` verified to be the literal Fréchet derivative of
   `erkVectorField` (`hasFDerivAt_erkVectorField`).
2. Coordinate-free exponential stability `IsExpStable` relative to the 9D stoichiometric
   subspace `ker W` (OSTT §2.1), invariant under the kinase-phosphatase involution
   (`isExpStable_swap`).
3. Proof that `IsExpStable` implies `(erkReducedJacobian R x).det < 0`, via the monic real
   Hurwitz polynomial sign lemma (`eval_zero_pos_of_monic_roots_re_neg`) on the degree-9
   characteristic polynomial.
4. Exact block-triangular determinant `det_erkJacR_eq` proving `(erkJacR R x).det < 0` on
   the positive orthant using even permutations and block sizes `1, 3, 1, 2, 2`.
5. Exact Schur-complement factorization `(erkReducedJacobian R x).det * z = det(M_3) * det(J_R)`
   reducing stability sign to `0 < det(M_3)`.
6. Exact `3 × 3` determinant identities for both regular (`r ≠ E/F`) and exceptional (`r = E/F`)
   fibers, plus `m = 1` sign-alternation exclusion at `ncard = 3`.
-/

namespace ConradiErk

open Polynomial Matrix

/-! ## 1. Literal 12 × 12 Mass-Action Jacobian and Fréchet Derivative Verification -/

/-- Exact `12 × 12` Jacobian matrix `∂f_i / ∂x_j` of the literal ERK mass-action ODE vector
field `erkVectorField R` at state `x` (nested row-first `match` for O(1) definitional reduction). -/
def erkJacobian (R : ErkRates) (x : Fin 12 → ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  fun i j =>
  match i.val with
  | 0 => match j.val with
    | 0 => -R.k1 * x 1 | 1 => -R.k1 * x 0 | 4 => R.lc | 5 => R.n3 | 10 => R.k2 | _ => 0
  | 1 => match j.val with
    | 0 => -R.k1 * x 1 | 1 => -R.k1 * x 0 - R.kon * x 8 - R.m2 * x 9
    | 6 => R.kc + R.koff | 7 => R.m1 + R.m3 | 8 => -R.kon * x 1 | 9 => -R.m2 * x 1
    | 10 => R.k2 | _ => 0
  | 2 => match j.val with
    | 2 => -R.l1 * x 11 - R.lon * x 9 - R.n1 * x 8 | 3 => R.l2 | 4 => R.lc + R.loff
    | 5 => R.n2 + R.n3 | 8 => -R.n1 * x 2 | 9 => -R.lon * x 2 | 11 => -R.l1 * x 2 | _ => 0
  | 3 => match j.val with
    | 2 => R.l1 * x 11 | 3 => -(R.l2 + R.l3) | 11 => R.l1 * x 2 | _ => 0
  | 4 => match j.val with
    | 2 => R.lon * x 9 | 3 => R.l3 | 4 => -(R.lc + R.loff) | 9 => R.lon * x 2 | _ => 0
  | 5 => match j.val with
    | 2 => R.n1 * x 8 | 5 => -(R.n2 + R.n3) | 8 => R.n1 * x 2 | _ => 0
  | 6 => match j.val with
    | 1 => R.kon * x 8 | 6 => -(R.kc + R.koff) | 8 => R.kon * x 1 | 10 => R.k3 | _ => 0
  | 7 => match j.val with
    | 1 => R.m2 * x 9 | 7 => -(R.m1 + R.m3) | 9 => R.m2 * x 1 | _ => 0
  | 8 => match j.val with
    | 1 => -R.kon * x 8 | 2 => -R.n1 * x 8 | 5 => R.n2 | 6 => R.koff
    | 8 => -R.kon * x 1 - R.n1 * x 2 | _ => 0
  | 9 => match j.val with
    | 1 => -R.m2 * x 9 | 2 => -R.lon * x 9 | 4 => R.loff | 7 => R.m1
    | 9 => -R.lon * x 2 - R.m2 * x 1 | _ => 0
  | 10 => match j.val with
    | 0 => R.k1 * x 1 | 1 => R.k1 * x 0 | 10 => -(R.k2 + R.k3) | _ => 0
  | _ => match j.val with
    | 2 => -R.l1 * x 11 | 3 => R.l2 | 6 => R.kc | 7 => R.m3 | 11 => -R.l1 * x 2 | _ => 0

private lemma val12_eq :
    (0 : Fin 12).val = 0 ∧ (1 : Fin 12).val = 1 ∧ (2 : Fin 12).val = 2 ∧
    (3 : Fin 12).val = 3 ∧ (4 : Fin 12).val = 4 ∧ (5 : Fin 12).val = 5 ∧
    (6 : Fin 12).val = 6 ∧ (7 : Fin 12).val = 7 ∧ (8 : Fin 12).val = 8 ∧
    (9 : Fin 12).val = 9 ∧ (10 : Fin 12).val = 10 ∧ (11 : Fin 12).val = 11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma val9_eq :
    (0 : Fin 9).val = 0 ∧ (1 : Fin 9).val = 1 ∧ (2 : Fin 9).val = 2 ∧
    (3 : Fin 9).val = 3 ∧ (4 : Fin 9).val = 4 ∧ (5 : Fin 9).val = 5 ∧
    (6 : Fin 9).val = 6 ∧ (7 : Fin 9).val = 7 ∧ (8 : Fin 9).val = 8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma val3_eq :
    (0 : Fin 3).val = 0 ∧ (1 : Fin 3).val = 1 ∧ (2 : Fin 3).val = 2 :=
  ⟨rfl, rfl, rfl⟩

private lemma fin12_sum {α : Type*} [AddCommMonoid α] (f : Fin 12 → α) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, add_assoc]
  rfl

private lemma fin9_sum {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, add_assoc]
  rfl

private lemma fin3_sum {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, add_assoc]
  rfl

private lemma fin9_sum_mk {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ := by
  rw [fin9_sum]; rfl

private lemma fin3_sum_mk {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    ∑ i : Fin 3, f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  rw [fin3_sum]; rfl

/-- Explicit sparse formula for `(erkJacobian R x *ᵥ v) i` over `ℝ`. -/
private lemma erkJacobian_mulVec_row (R : ErkRates) (x v : Fin 12 → ℝ) :
    let w := erkJacobian R x *ᵥ v
    w 0 = (-R.k1 * x 1) * v 0 + (-R.k1 * x 0) * v 1 + R.lc * v 4 + R.n3 * v 5 + R.k2 * v 10 ∧
    w 1 = (-R.k1 * x 1) * v 0 + (-R.k1 * x 0 - R.kon * x 8 - R.m2 * x 9) * v 1 +
      (R.kc + R.koff) * v 6 + (R.m1 + R.m3) * v 7 + (-R.kon * x 1) * v 8 +
      (-R.m2 * x 1) * v 9 + R.k2 * v 10 ∧
    w 2 = (-R.l1 * x 11 - R.lon * x 9 - R.n1 * x 8) * v 2 + R.l2 * v 3 +
      (R.lc + R.loff) * v 4 + (R.n2 + R.n3) * v 5 + (-R.n1 * x 2) * v 8 +
      (-R.lon * x 2) * v 9 + (-R.l1 * x 2) * v 11 ∧
    w 3 = (R.l1 * x 11) * v 2 + (-(R.l2 + R.l3)) * v 3 + (R.l1 * x 2) * v 11 ∧
    w 4 = (R.lon * x 9) * v 2 + R.l3 * v 3 + (-(R.lc + R.loff)) * v 4 + (R.lon * x 2) * v 9 ∧
    w 5 = (R.n1 * x 8) * v 2 + (-(R.n2 + R.n3)) * v 5 + (R.n1 * x 2) * v 8 ∧
    w 6 = (R.kon * x 8) * v 1 + (-(R.kc + R.koff)) * v 6 + (R.kon * x 1) * v 8 + R.k3 * v 10 ∧
    w 7 = (R.m2 * x 9) * v 1 + (-(R.m1 + R.m3)) * v 7 + (R.m2 * x 1) * v 9 ∧
    w 8 = (-R.kon * x 8) * v 1 + (-R.n1 * x 8) * v 2 + R.n2 * v 5 + R.koff * v 6 +
      (-R.kon * x 1 - R.n1 * x 2) * v 8 ∧
    w 9 = (-R.m2 * x 9) * v 1 + (-R.lon * x 9) * v 2 + R.loff * v 4 + R.m1 * v 7 +
      (-R.lon * x 2 - R.m2 * x 1) * v 9 ∧
    w 10 = (R.k1 * x 1) * v 0 + (R.k1 * x 0) * v 1 + (-(R.k2 + R.k3)) * v 10 ∧
    w 11 = (-R.l1 * x 11) * v 2 + R.l2 * v 3 + R.kc * v 6 + R.m3 * v 7 + (-R.l1 * x 2) * v 11 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ j : Fin 12, erkJacobian R x 0 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero]
  · change ∑ j : Fin 12, erkJacobian R x 1 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero]
  · change ∑ j : Fin 12, erkJacobian R x 2 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, erkJacobian R x 3 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, erkJacobian R x 4 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, erkJacobian R x 5 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, erkJacobian R x 6 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, erkJacobian R x 7 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, erkJacobian R x 8 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, erkJacobian R x 9 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, erkJacobian R x 10 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero]
  · change ∑ j : Fin 12, erkJacobian R x 11 j * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, zero_mul, add_zero, zero_add]

/-- Explicit sparse formula for `((erkJacobian R x).map Complex.ofReal *ᵥ v) i` over `ℂ`. -/
private lemma erkJacobian_mapC_mulVec_row (R : ErkRates) (x : Fin 12 → ℝ) (v : Fin 12 → ℂ) :
    let w := (erkJacobian R x).map Complex.ofReal *ᵥ v
    w 0 = ((-R.k1 * x 1 : ℝ) : ℂ) * v 0 + ((-R.k1 * x 0 : ℝ) : ℂ) * v 1 + (R.lc : ℂ) * v 4 + (R.n3 : ℂ) * v 5 + (R.k2 : ℂ) * v 10 ∧
    w 1 = ((-R.k1 * x 1 : ℝ) : ℂ) * v 0 + ((-R.k1 * x 0 - R.kon * x 8 - R.m2 * x 9 : ℝ) : ℂ) * v 1 +
      ((R.kc + R.koff : ℝ) : ℂ) * v 6 + ((R.m1 + R.m3 : ℝ) : ℂ) * v 7 + ((-R.kon * x 1 : ℝ) : ℂ) * v 8 +
      ((-R.m2 * x 1 : ℝ) : ℂ) * v 9 + (R.k2 : ℂ) * v 10 ∧
    w 2 = ((-R.l1 * x 11 - R.lon * x 9 - R.n1 * x 8 : ℝ) : ℂ) * v 2 + (R.l2 : ℂ) * v 3 +
      ((R.lc + R.loff : ℝ) : ℂ) * v 4 + ((R.n2 + R.n3 : ℝ) : ℂ) * v 5 + ((-R.n1 * x 2 : ℝ) : ℂ) * v 8 +
      ((-R.lon * x 2 : ℝ) : ℂ) * v 9 + ((-R.l1 * x 2 : ℝ) : ℂ) * v 11 ∧
    w 3 = ((R.l1 * x 11 : ℝ) : ℂ) * v 2 + ((-(R.l2 + R.l3) : ℝ) : ℂ) * v 3 + ((R.l1 * x 2 : ℝ) : ℂ) * v 11 ∧
    w 4 = ((R.lon * x 9 : ℝ) : ℂ) * v 2 + (R.l3 : ℂ) * v 3 + ((-(R.lc + R.loff) : ℝ) : ℂ) * v 4 + ((R.lon * x 2 : ℝ) : ℂ) * v 9 ∧
    w 5 = ((R.n1 * x 8 : ℝ) : ℂ) * v 2 + ((-(R.n2 + R.n3) : ℝ) : ℂ) * v 5 + ((R.n1 * x 2 : ℝ) : ℂ) * v 8 ∧
    w 6 = ((R.kon * x 8 : ℝ) : ℂ) * v 1 + ((-(R.kc + R.koff) : ℝ) : ℂ) * v 6 + ((R.kon * x 1 : ℝ) : ℂ) * v 8 + (R.k3 : ℂ) * v 10 ∧
    w 7 = ((R.m2 * x 9 : ℝ) : ℂ) * v 1 + ((-(R.m1 + R.m3) : ℝ) : ℂ) * v 7 + ((R.m2 * x 1 : ℝ) : ℂ) * v 9 ∧
    w 8 = ((-R.kon * x 8 : ℝ) : ℂ) * v 1 + ((-R.n1 * x 8 : ℝ) : ℂ) * v 2 + (R.n2 : ℂ) * v 5 + (R.koff : ℂ) * v 6 +
      ((-R.kon * x 1 - R.n1 * x 2 : ℝ) : ℂ) * v 8 ∧
    w 9 = ((-R.m2 * x 9 : ℝ) : ℂ) * v 1 + ((-R.lon * x 9 : ℝ) : ℂ) * v 2 + (R.loff : ℂ) * v 4 + (R.m1 : ℂ) * v 7 +
      ((-R.lon * x 2 - R.m2 * x 1 : ℝ) : ℂ) * v 9 ∧
    w 10 = ((R.k1 * x 1 : ℝ) : ℂ) * v 0 + ((R.k1 * x 0 : ℝ) : ℂ) * v 1 + ((-(R.k2 + R.k3) : ℝ) : ℂ) * v 10 ∧
    w 11 = ((-R.l1 * x 11 : ℝ) : ℂ) * v 2 + (R.l2 : ℂ) * v 3 + (R.kc : ℂ) * v 6 + (R.m3 : ℂ) * v 7 + ((-R.l1 * x 2 : ℝ) : ℂ) * v 11 := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ j : Fin 12, (erkJacobian R x 0 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero]
  · change ∑ j : Fin 12, (erkJacobian R x 1 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero]
  · change ∑ j : Fin 12, (erkJacobian R x 2 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, (erkJacobian R x 3 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, (erkJacobian R x 4 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, (erkJacobian R x 5 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, (erkJacobian R x 6 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, (erkJacobian R x 7 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, (erkJacobian R x 8 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, (erkJacobian R x 9 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  · change ∑ j : Fin 12, (erkJacobian R x 10 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero]
  · change ∑ j : Fin 12, (erkJacobian R x 11 j : ℂ) * v j = _; rw [fin12_sum]; simp only [erkJacobian, val12_eq, Complex.ofReal_zero, zero_mul, add_zero, zero_add]

private lemma hasFDerivAt_coord_mul (c : ℝ) (i j : Fin 12) (x : Fin 12 → ℝ) :
    HasFDerivAt (fun y : Fin 12 → ℝ => c * y i * y j)
      ((c * x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) i +
        (c * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) j) x := by
  have hi : HasFDerivAt (fun y : Fin 12 → ℝ => c * y i)
      (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) i) x :=
    (hasFDerivAt_apply i x).const_mul c
  have hj : HasFDerivAt (fun y : Fin 12 → ℝ => y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) j) x := hasFDerivAt_apply j x
  have hmul := hi.mul hj
  have hL : ((c * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) j +
      (x j) • (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) i)) =
      (c * x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) i +
        (c * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) j := by
    ext v
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  rw [hL] at hmul
  exact hmul

/-- `erkJacobian R x` is literally the Fréchet derivative of `erkVectorField R` at every `x`. -/
theorem hasFDerivAt_erkVectorField (R : ErkRates) (x : Fin 12 → ℝ) :
    HasFDerivAt (erkVectorField R)
      (Matrix.toLin' (erkJacobian R x)).toContinuousLinearMap x := by
  have hpi : (Matrix.toLin' (erkJacobian R x)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun k =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) k).comp
          (Matrix.toLin' (erkJacobian R x)).toContinuousLinearMap := by
    ext v k; rfl
  rw [hpi, hasFDerivAt_pi]
  intro k
  have hc : ∀ (c : ℝ) (j : Fin 12),
      HasFDerivAt (fun y : Fin 12 → ℝ => c * y j)
        (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) j) x :=
    fun c j => (hasFDerivAt_apply j x).const_mul c
  have hproj : ∀ L : (Fin 12 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y => erkVectorField R y k) L x →
      (∀ v, L v = (erkJacobian R x *ᵥ v) k) →
      HasFDerivAt (fun y => erkVectorField R y k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) k).comp
          (Matrix.toLin' (erkJacobian R x)).toContinuousLinearMap) x := by
    intro L hL hEq
    have hL_eq : L = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) k).comp
        (Matrix.toLin' (erkJacobian R x)).toContinuousLinearMap := by
      ext v; exact hEq v
    rwa [← hL_eq]
  have hrows := fun v => erkJacobian_mulVec_row R x v
  fin_cases k
  · refine hproj _
      ((((hasFDerivAt_coord_mul (-R.k1) 0 1 x).add (hc R.k2 10)).add (hc R.lc 4)).add (hc R.n3 5))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 0; rw [(hrows v).1]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · refine hproj _
      ((((((hasFDerivAt_coord_mul (-R.k1) 0 1 x).sub (hasFDerivAt_coord_mul R.kon 1 8 x)).sub
        (hasFDerivAt_coord_mul R.m2 1 9 x)).add (hc R.k2 10)).add
        (hc (R.kc + R.koff) 6)).add (hc (R.m1 + R.m3) 7))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 1; rw [(hrows v).2.1]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · refine hproj _
      ((((((hasFDerivAt_coord_mul (-R.l1) 2 11 x).sub (hasFDerivAt_coord_mul R.lon 2 9 x)).sub
        (hasFDerivAt_coord_mul R.n1 2 8 x)).add (hc R.l2 3)).add
        (hc (R.lc + R.loff) 4)).add (hc (R.n2 + R.n3) 5))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 2; rw [(hrows v).2.2.1]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · refine hproj _
      ((hasFDerivAt_coord_mul R.l1 2 11 x).sub (hc (R.l2 + R.l3) 3))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 3; rw [(hrows v).2.2.2.1]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · refine hproj _
      (((hasFDerivAt_coord_mul R.lon 2 9 x).add (hc R.l3 3)).sub (hc (R.lc + R.loff) 4))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 4; rw [(hrows v).2.2.2.2.1]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · refine hproj _
      ((hasFDerivAt_coord_mul R.n1 2 8 x).sub (hc (R.n2 + R.n3) 5))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 5; rw [(hrows v).2.2.2.2.2.1]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · refine hproj _
      (((hasFDerivAt_coord_mul R.kon 1 8 x).add (hc R.k3 10)).sub (hc (R.kc + R.koff) 6))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 6; rw [(hrows v).2.2.2.2.2.2.1]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · refine hproj _
      ((hasFDerivAt_coord_mul R.m2 1 9 x).sub (hc (R.m1 + R.m3) 7))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 7; rw [(hrows v).2.2.2.2.2.2.2.1]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · refine hproj _
      ((((hasFDerivAt_coord_mul (-R.kon) 1 8 x).sub (hasFDerivAt_coord_mul R.n1 2 8 x)).add
        (hc R.koff 6)).add (hc R.n2 5))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 8; rw [(hrows v).2.2.2.2.2.2.2.2.1]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · refine hproj _
      ((((hasFDerivAt_coord_mul (-R.lon) 2 9 x).sub (hasFDerivAt_coord_mul R.m2 1 9 x)).add
        (hc R.loff 4)).add (hc R.m1 7))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 9; rw [(hrows v).2.2.2.2.2.2.2.2.2.1]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · refine hproj _
      ((hasFDerivAt_coord_mul R.k1 0 1 x).sub (hc (R.k2 + R.k3) 10))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 10; rw [(hrows v).2.2.2.2.2.2.2.2.2.2.1]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · refine hproj _
      ((((hasFDerivAt_coord_mul (-R.l1) 2 11 x).add (hc R.kc 6)).add (hc R.l2 3)).add (hc R.m3 7))
      fun v => ?_
    change _ = (erkJacobian R x *ᵥ v) 11; rw [(hrows v).2.2.2.2.2.2.2.2.2.2.2]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

/-! ## 2. Coordinate-Free Exponential Stability and Involution Invariance -/

/-- The 9-dimensional complexified stoichiometric subspace `ker W ⊆ ℂ^12`. -/
def InStoichSubspace (v : Fin 12 → ℂ) : Prop :=
  v 0 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9 + v 10 + v 11 = 0 ∧
  v 1 + v 6 + v 7 + v 10 = 0 ∧
  v 2 + v 3 + v 4 + v 5 = 0

/-- Exponential stability relative to the stoichiometric compatibility class (OSTT §2.1):
every complex eigenvalue of the Jacobian restricted to the 9D stoichiometric subspace
`ker W` has strictly negative real part. -/
def IsExpStable (R : ErkRates) (x : Fin 12 → ℝ) : Prop :=
  ∀ (μ : ℂ) (v : Fin 12 → ℂ),
    v ≠ 0 → InStoichSubspace v →
    (erkJacobian R x).map Complex.ofReal *ᵥ v = μ • v →
    μ.re < 0

/-- The set of exponentially stable positive steady states in compatibility class `(S, E, F)`. -/
def erkExpStableSteadyStates (R : ErkRates) (S E F : ℝ) : Set (Fin 12 → ℝ) :=
  {x ∈ erkPosSteadyStates R S E F | IsExpStable R x}

/-- Complex species involution matching `swapSpecies`. -/
def swapSpeciesC (v : Fin 12 → ℂ) (i : Fin 12) : ℂ :=
  match i.val with
  | 0 => v 11
  | 1 => v 2
  | 2 => v 1
  | 3 => v 10
  | 4 => v 6
  | 5 => v 7
  | 6 => v 4
  | 7 => v 5
  | 8 => v 9
  | 9 => v 8
  | 10 => v 3
  | _ => v 0

lemma swapSpeciesC_involutive : Function.Involutive swapSpeciesC := by
  intro v; ext i; fin_cases i <;> rfl

lemma swapSpeciesC_zero : swapSpeciesC 0 = 0 := by
  ext i; fin_cases i <;> rfl

lemma swapSpeciesC_inStoich {v : Fin 12 → ℂ} (hv : InStoichSubspace v) :
    InStoichSubspace (swapSpeciesC v) := by
  rcases hv with ⟨hS, hE, hF⟩
  refine ⟨?_, ?_, ?_⟩
  · change v 11 + v 10 + v 6 + v 7 + v 4 + v 5 + v 9 + v 8 + v 3 + v 0 = 0; linear_combination hS
  · change v 2 + v 4 + v 5 + v 3 = 0; linear_combination hF
  · change v 1 + v 10 + v 6 + v 7 = 0; linear_combination hE

lemma swapSpeciesC_smul (μ : ℂ) (v : Fin 12 → ℂ) :
    swapSpeciesC (μ • v) = μ • swapSpeciesC v := by
  ext i; fin_cases i <;> rfl

lemma erkJacobian_swap_mulVec (R : ErkRates) (x : Fin 12 → ℝ) (v : Fin 12 → ℂ) :
    (erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v =
      swapSpeciesC ((erkJacobian R x).map Complex.ofReal *ᵥ v) := by
  have hl := erkJacobian_mapC_mulVec_row (swapRates R) (swapSpecies x) (swapSpeciesC v)
  have hr := erkJacobian_mapC_mulVec_row R x v
  ext i
  fin_cases i
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 0 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 11
    rw [hl.1, hr.2.2.2.2.2.2.2.2.2.2.2]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 1 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 2
    rw [hl.2.1, hr.2.2.1]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 2 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 1
    rw [hl.2.2.1, hr.2.1]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 3 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 10
    rw [hl.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 4 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 6
    rw [hl.2.2.2.2.1, hr.2.2.2.2.2.2.1]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 5 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 7
    rw [hl.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 6 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 4
    rw [hl.2.2.2.2.2.2.1, hr.2.2.2.2.1]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 7 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 5
    rw [hl.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.1]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 8 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 9
    rw [hl.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 9 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 8
    rw [hl.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 10 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 3
    rw [hl.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.1]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring
  · change ((erkJacobian (swapRates R) (swapSpecies x)).map Complex.ofReal *ᵥ swapSpeciesC v) 11 =
      ((erkJacobian R x).map Complex.ofReal *ᵥ v) 0
    rw [hl.2.2.2.2.2.2.2.2.2.2.2, hr.1]; dsimp [swapRates, swapSpecies, swapSpeciesC]; push_cast; ring

/-- Exponential stability is invariant under the kinase-phosphatase involution. -/
lemma isExpStable_swap (R : ErkRates) (x : Fin 12 → ℝ) :
    IsExpStable R x ↔ IsExpStable (swapRates R) (swapSpecies x) := by
  have hfwd : ∀ (R' : ErkRates) (x' : Fin 12 → ℝ),
      IsExpStable R' x' → IsExpStable (swapRates R') (swapSpecies x') := by
    intro R' x' hstab μ v hv_ne hv_stoich heig
    refine hstab μ (swapSpeciesC v) ?_ (swapSpeciesC_inStoich hv_stoich) ?_
    · intro h0
      apply hv_ne
      have h1 := congr_arg swapSpeciesC h0
      rw [swapSpeciesC_involutive, swapSpeciesC_zero] at h1
      exact h1
    · have h1 := erkJacobian_swap_mulVec R' x' (swapSpeciesC v)
      rw [swapSpeciesC_involutive] at h1
      have h2 := congr_arg swapSpeciesC (h1.symm.trans heig)
      rw [swapSpeciesC_involutive, swapSpeciesC_smul] at h2
      exact h2
  refine ⟨hfwd R x, fun h => ?_⟩
  have h' := hfwd (swapRates R) (swapSpecies x) h
  rwa [swapRates_involutive, swapSpecies_involutive] at h'

/-! ## 3. Reduced 9 × 9 Jacobian and Hurwitz Determinant Sign -/

/-- Conservation-law submatrix `W_R : Matrix (Fin 3) (Fin 9) ℝ` for species `x_4..x_12`. -/
def stoichWR : Matrix (Fin 3) (Fin 9) ℝ :=
  fun i j =>
  match i.val with
  | 0 => 1
  | 1 => match j.val with | 3 => 1 | 4 => 1 | 7 => 1 | _ => 0
  | _ => match j.val with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0

/-- Left `9 × 3` Jacobian block `∂(f_4..f_12) / ∂(x_1..x_3)`. -/
def erkJacL (R : ErkRates) (x : Fin 12 → ℝ) : Matrix (Fin 9) (Fin 3) ℝ :=
  fun i j => erkJacobian R x ⟨i.val + 3, by omega⟩ ⟨j.val, by omega⟩

/-- Right `9 × 9` Jacobian block `∂(f_4..f_12) / ∂(x_4..x_12)`. -/
def erkJacR (R : ErkRates) (x : Fin 12 → ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j => erkJacobian R x ⟨i.val + 3, by omega⟩ ⟨j.val + 3, by omega⟩

/-- Reduced `9 × 9` Jacobian `J_red = J_R - J_L * W_R` on the 9D stoichiometric subspace
(with free coordinates `x_4..x_12`). -/
def erkReducedJacobian (R : ErkRates) (x : Fin 12 → ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  erkJacR R x - erkJacL R x * stoichWR

/-- Conservation-law row identities of `erkJacobian R x`: the three stoichiometric rows of
`W * J_f` vanish identically. -/
lemma erkJacobian_conservation_rows (R : ErkRates) (x : Fin 12 → ℝ) (v : Fin 12 → ℂ) :
    let w := (erkJacobian R x).map Complex.ofReal *ᵥ v
    w 0 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 = 0 ∧
    w 1 + w 6 + w 7 + w 10 = 0 ∧
    w 2 + w 3 + w 4 + w 5 = 0 := by
  intro w
  have hr := erkJacobian_mapC_mulVec_row R x v
  rcases hr with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [w]
    rw [r0, r3, r4, r5, r6, r7, r8, r9, r10, r11]; push_cast; ring
  · dsimp only [w]
    rw [r1, r6, r7, r10]; push_cast; ring
  · dsimp only [w]
    rw [r2, r3, r4, r5]; push_cast; ring

/-- Every exponentially stable state `x` has strictly negative reduced `9 × 9` Jacobian
determinant `(erkReducedJacobian R x).det < 0`. -/
theorem det_erkReducedJacobian_neg_of_isExpStable {R : ErkRates} {x : Fin 12 → ℝ}
    (hstab : IsExpStable R x) :
    (erkReducedJacobian R x).det < 0 := by
  set M : Matrix (Fin 9) (Fin 9) ℝ := erkReducedJacobian R x
  have hchar_roots : ∀ μ : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → μ.re < 0 := by
    intro μ hμ
    have hmap : M.charpoly.map (algebraMap ℝ ℂ) = (M.map (algebraMap ℝ ℂ)).charpoly :=
      (Matrix.charpoly_map M (algebraMap ℝ ℂ)).symm
    rw [hmap, Polynomial.IsRoot, Matrix.eval_charpoly] at hμ
    have hdet0 : (μ • (1 : Matrix (Fin 9) (Fin 9) ℂ) - M.map Complex.ofReal).det = 0 := by
      rw [Matrix.smul_one_eq_diagonal]
      exact hμ
    obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hu_eig : M.map Complex.ofReal *ᵥ u = μ • u := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu_zero
      exact hu_zero.symm
    -- Lift `u : Fin 9 → ℂ` to `v ∈ ker W ⊆ ℂ^12`.
    let v0 : ℂ := -(u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8)
    let v1 : ℂ := -(u 3 + u 4 + u 7)
    let v2 : ℂ := -(u 0 + u 1 + u 2)
    let v : Fin 12 → ℂ := fun i =>
      match i.val with
      | 0 => v0
      | 1 => v1
      | 2 => v2
      | 3 => u 0
      | 4 => u 1
      | 5 => u 2
      | 6 => u 3
      | 7 => u 4
      | 8 => u 5
      | 9 => u 6
      | 10 => u 7
      | _ => u 8
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hu_ne
      ext i
      have hi := congr_fun hv0 ⟨i.val + 3, by omega⟩
      fin_cases i <;> exact hi
    have hv_stoich : InStoichSubspace v := by
      refine ⟨?_, ?_, ?_⟩
      · change v0 + u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8 = 0
        simp only [v0]; ring
      · change v1 + u 3 + u 4 + u 7 = 0
        simp only [v1]; ring
      · change v2 + u 0 + u 1 + u 2 = 0
        simp only [v2]; ring
    have hv_eig : (erkJacobian R x).map Complex.ofReal *ᵥ v = μ • v := by
      have hrows3_11 : ∀ i : Fin 9,
          ((erkJacobian R x).map Complex.ofReal *ᵥ v) ⟨i.val + 3, by omega⟩ = μ * u i := by
        have hv_rows := erkJacobian_mapC_mulVec_row R x v
        intro i
        have hi := congr_fun hu_eig i
        simp only [M, erkReducedJacobian, Pi.smul_apply, smul_eq_mul] at hi
        rw [← hi]
        change ((erkJacobian R x).map Complex.ofReal *ᵥ v) ⟨i.val + 3, by omega⟩ =
          ∑ k : Fin 9, ((erkJacR R x i k - ∑ l : Fin 3, erkJacL R x i l * stoichWR l k : ℝ) : ℂ) * u k
        rw [fin9_sum]
        fin_cases i
        · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 3 = _; rw [hv_rows.2.2.2.1]; simp only [fin3_sum, erkJacL, erkJacR, erkJacobian, stoichWR, v, v0, v1, v2, val12_eq, val9_eq, val3_eq, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_zero]; push_cast; ring
        · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 4 = _; rw [hv_rows.2.2.2.2.1]; simp only [fin3_sum, erkJacL, erkJacR, erkJacobian, stoichWR, v, v0, v1, v2, val12_eq, val9_eq, val3_eq, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_zero]; push_cast; ring
        · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 5 = _; rw [hv_rows.2.2.2.2.2.1]; simp only [fin3_sum, erkJacL, erkJacR, erkJacobian, stoichWR, v, v0, v1, v2, val12_eq, val9_eq, val3_eq, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_zero]; push_cast; ring
        · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 6 = _; rw [hv_rows.2.2.2.2.2.2.1]; simp only [fin3_sum, erkJacL, erkJacR, erkJacobian, stoichWR, v, v0, v1, v2, val12_eq, val9_eq, val3_eq, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_zero]; push_cast; ring
        · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 7 = _; rw [hv_rows.2.2.2.2.2.2.2.1]; simp only [fin3_sum, erkJacL, erkJacR, erkJacobian, stoichWR, v, v0, v1, v2, val12_eq, val9_eq, val3_eq, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_zero]; push_cast; ring
        · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 8 = _; rw [hv_rows.2.2.2.2.2.2.2.2.1]; simp only [fin3_sum, erkJacL, erkJacR, erkJacobian, stoichWR, v, v0, v1, v2, val12_eq, val9_eq, val3_eq, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_zero]; push_cast; ring
        · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 9 = _; rw [hv_rows.2.2.2.2.2.2.2.2.2.1]; simp only [fin3_sum, erkJacL, erkJacR, erkJacobian, stoichWR, v, v0, v1, v2, val12_eq, val9_eq, val3_eq, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_zero]; push_cast; ring
        · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 10 = _; rw [hv_rows.2.2.2.2.2.2.2.2.2.2.1]; simp only [fin3_sum, erkJacL, erkJacR, erkJacobian, stoichWR, v, v0, v1, v2, val12_eq, val9_eq, val3_eq, mul_zero, mul_one, add_zero, zero_add, zero_sub]; push_cast; ring
        · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 11 = _; rw [hv_rows.2.2.2.2.2.2.2.2.2.2.2]; simp only [fin3_sum, erkJacL, erkJacR, erkJacobian, stoichWR, v, v0, v1, v2, val12_eq, val9_eq, val3_eq, zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, Complex.ofReal_zero]; push_cast; ring
      have hcons := erkJacobian_conservation_rows R x v
      have h3 : ((erkJacobian R x).map Complex.ofReal *ᵥ v) 3 = μ * u 0 := hrows3_11 0
      have h4 : ((erkJacobian R x).map Complex.ofReal *ᵥ v) 4 = μ * u 1 := hrows3_11 1
      have h5 : ((erkJacobian R x).map Complex.ofReal *ᵥ v) 5 = μ * u 2 := hrows3_11 2
      have h6 : ((erkJacobian R x).map Complex.ofReal *ᵥ v) 6 = μ * u 3 := hrows3_11 3
      have h7 : ((erkJacobian R x).map Complex.ofReal *ᵥ v) 7 = μ * u 4 := hrows3_11 4
      have h8 : ((erkJacobian R x).map Complex.ofReal *ᵥ v) 8 = μ * u 5 := hrows3_11 5
      have h9 : ((erkJacobian R x).map Complex.ofReal *ᵥ v) 9 = μ * u 6 := hrows3_11 6
      have h10 : ((erkJacobian R x).map Complex.ofReal *ᵥ v) 10 = μ * u 7 := hrows3_11 7
      have h11 : ((erkJacobian R x).map Complex.ofReal *ᵥ v) 11 = μ * u 8 := hrows3_11 8
      ext j
      fin_cases j
      · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 0 = μ * v0
        simp only [v0]
        linear_combination hcons.1 - h3 - h4 - h5 - h6 - h7 - h8 - h9 - h10 - h11
      · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 1 = μ * v1
        simp only [v1]
        linear_combination hcons.2.1 - h6 - h7 - h10
      · change ((erkJacobian R x).map Complex.ofReal *ᵥ v) 2 = μ * v2
        simp only [v2]
        linear_combination hcons.2.2 - h3 - h4 - h5
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact h9
      · exact h10
      · exact h11
    exact hstab μ v hv_ne hv_stoich hv_eig
  have hpos : 0 < M.charpoly.eval 0 :=
    eval_zero_pos_of_monic_roots_re_neg M.charpoly.natDegree M.charpoly le_rfl
      (Matrix.charpoly_monic M) hchar_roots
  have hdet_eq : M.charpoly.eval 0 = -M.det := by
    rw [Matrix.eval_charpoly]
    simp [Matrix.det_neg]
    ring
  linarith

/-! ## 4. Exact Block-Triangular Determinant of `erkJacR` (`det J_R < 0`) -/

private def permRfn (i : Fin 9) : Fin 9 :=
  match i.val with
  | 0 => ⟨7, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨5, by decide⟩
  | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨6, by decide⟩
  | 6 => ⟨1, by decide⟩ | 7 => ⟨0, by decide⟩ | _ => ⟨8, by decide⟩

private def permEfn (i : Fin 9) : Fin 9 :=
  match i.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
  | 3 => ⟨3, by decide⟩ | 4 => ⟨8, by decide⟩ | 5 => ⟨4, by decide⟩
  | 6 => ⟨5, by decide⟩ | 7 => ⟨6, by decide⟩ | _ => ⟨7, by decide⟩

private def permCfn (i : Fin 9) : Fin 9 :=
  match i.val with
  | 0 => ⟨7, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨5, by decide⟩
  | 3 => ⟨3, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨4, by decide⟩
  | 6 => ⟨6, by decide⟩ | 7 => ⟨0, by decide⟩ | _ => ⟨8, by decide⟩

private def leffMat : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j =>
  match i.val with
  | 0 => match j.val with | 0 => 1 | _ => 0
  | 1 => match j.val with | 1 => 1 | _ => 0
  | 2 => match j.val with | 1 => 1 | 2 => 1 | _ => 0
  | 3 => match j.val with | 1 => 1 | 2 => 1 | 3 => 1 | _ => 0
  | 4 => match j.val with | 4 => 1 | _ => 0
  | 5 => match j.val with | 4 => 1 | 5 => 1 | _ => 0
  | 6 => match j.val with | 4 => 1 | 5 => 1 | 6 => 1 | _ => 0
  | 7 => match j.val with | 7 => 1 | _ => 0
  | _ => match j.val with | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0

private def erkJacRBlock (R : ErkRates) (x : Fin 12 → ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j =>
  match i.val with
  | 0 => match j.val with | 0 => -(R.k2 + R.k3) | _ => 0
  | 1 => match j.val with | 1 => -(R.n2 + R.n3) | 2 => R.n1 * x 2 | _ => 0
  | 2 => match j.val with | 1 => -R.n3 | 2 => -R.kon * x 1 | 3 => R.koff | _ => 0
  | 3 => match j.val with | 0 => R.k3 | 1 => -R.n3 | 3 => -R.kc | _ => 0
  | 4 => match j.val with | 3 => R.kc | 4 => -R.lc | _ => 0
  | 5 => match j.val with | 5 => -(R.m1 + R.m3) | 6 => R.m2 * x 1 | _ => 0
  | 6 => match j.val with | 4 => R.loff | 5 => -R.m3 | 6 => -R.lon * x 2 | _ => 0
  | 7 => match j.val with | 4 => -R.lc | 5 => -R.m3 | 7 => R.l3 | _ => 0
  | _ => match j.val with | 7 => -(R.l2 + R.l3) | 8 => R.l1 * x 2 | _ => 0

private lemma erkJacR_perm_eq_block (R : ErkRates) (x : Fin 12 → ℝ) (i j : Fin 9) :
    (∑ k : Fin 9, leffMat (permEfn i) k * erkJacR R x (permRfn k) (permCfn j)) =
      erkJacRBlock R x i j := by
  rw [fin9_sum_mk]
  fin_cases i <;>
    (dsimp only [leffMat, permEfn, permRfn];
     simp only [zero_mul, one_mul, add_zero, zero_add];
     fin_cases j <;>
       (dsimp only [erkJacR, erkJacobian, erkJacRBlock, permCfn];
        simp only [add_zero, zero_add];
        try ring))

/-- Exact closed-form determinant of the `9 × 9` block `erkJacR R x`, computed via even
permutations and block-lower-triangular decomposition of sizes `1, 3, 1, 2, 2`. -/
theorem det_erkJacR_eq (R : ErkRates) (x : Fin 12 → ℝ) :
    (erkJacR R x).det =
      -(R.k2 + R.k3) *
        ((R.n2 + R.n3) * R.kc * R.kon * x 1 + (R.kc + R.koff) * R.n1 * R.n3 * x 2) *
        R.lc * ((R.m1 + R.m3) * R.lon * x 2 + R.m2 * R.m3 * x 1) * R.l3 * (R.l1 * x 2) := by
  let σr : Equiv.Perm (Fin 9) := Equiv.ofBijective permRfn (by decide)
  let σe : Equiv.Perm (Fin 9) := Equiv.ofBijective permEfn (by decide)
  let σc : Equiv.Perm (Fin 9) := Equiv.ofBijective permCfn (by decide)
  have hsr : Equiv.Perm.sign σr = 1 := by decide
  have hse : Equiv.Perm.sign σe = 1 := by decide
  have hsc : Equiv.Perm.sign σc = 1 := by decide
  have hLeff_det : leffMat.det = 1 := by
    have htri : leffMat.BlockTriangular OrderDual.toDual := by
      intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
    rw [Matrix.det_of_isLowerTriangular leffMat htri]
    simp [leffMat, Fin.prod_univ_succ]
  let JR := erkJacR R x
  let M1 : Matrix (Fin 9) (Fin 9) ℝ := JR.submatrix σr σc
  have hM1_det : M1.det = JR.det := by
    have hr : (JR.submatrix σr id).det = (Equiv.Perm.sign σr : ℝ) * JR.det := by
      simpa [Matrix.submatrix_id_id] using Matrix.det_permute σr JR
    have hc : (JR.submatrix σr σc).det = (Equiv.Perm.sign σc : ℝ) * (JR.submatrix σr id).det := by
      have := Matrix.det_permute' σc (JR.submatrix σr id)
      simpa [Matrix.submatrix_submatrix] using this
    rw [hc, hr, hsr, hsc]; simp
  let M : Matrix (Fin 9) (Fin 9) ℝ := (leffMat * M1).submatrix σe id
  have hM_det : M.det = JR.det := by
    have he : M.det = (Equiv.Perm.sign σe : ℝ) * (leffMat * M1).det := by
      simpa using Matrix.det_permute σe (leffMat * M1)
    rw [he, hse, Matrix.det_mul, hLeff_det, hM1_det]; simp
  let Mexp : Matrix (Fin 9) (Fin 9) ℝ := erkJacRBlock R x
  have hM_eq : M = Mexp := by
    ext i j
    exact erkJacR_perm_eq_block R x i j
  rw [← hM_det, hM_eq]
  -- Split `Mexp` cleanly into blocks `4 + 5` -> `(1 + 3) + (1 + (2 + 2))`.
  let e45 : Fin 4 ⊕ Fin 5 ≃ Fin 9 := finSumFinEquiv
  let e13 : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSumFinEquiv
  let e14 : Fin 1 ⊕ Fin 4 ≃ Fin 5 := finSumFinEquiv
  let e22 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let M45 := Mexp.submatrix e45 e45
  let A4 : Matrix (Fin 4) (Fin 4) ℝ := fun i j => M45 (Sum.inl i) (Sum.inl j)
  let B5 : Matrix (Fin 5) (Fin 5) ℝ := fun i j => M45 (Sum.inr i) (Sum.inr j)
  let C54 : Matrix (Fin 5) (Fin 4) ℝ := fun i j => M45 (Sum.inr i) (Sum.inl j)
  have hM45_blk : M45 = Matrix.fromBlocks A4 0 C54 B5 := by
    ext i j; rcases i with i | i <;> rcases j with j | j
    · rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · rfl
    · rfl
  let A4' := A4.submatrix e13 e13
  let A1 : Matrix (Fin 1) (Fin 1) ℝ := fun i j => A4' (Sum.inl i) (Sum.inl j)
  let A3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => A4' (Sum.inr i) (Sum.inr j)
  let A31 : Matrix (Fin 3) (Fin 1) ℝ := fun i j => A4' (Sum.inr i) (Sum.inl j)
  have hA4_blk : A4' = Matrix.fromBlocks A1 0 A31 A3 := by
    ext i j; rcases i with i | i <;> rcases j with j | j
    · rfl
    · fin_cases i; fin_cases j <;> rfl
    · rfl
    · rfl
  have hA1_det : A1.det = -(R.k2 + R.k3) := by
    rw [Matrix.det_unique]; rfl
  have hA3_det : A3.det =
      -((R.n2 + R.n3) * R.kc * R.kon * x 1 + (R.kc + R.koff) * R.n1 * R.n3 * x 2) := by
    rw [Matrix.det_fin_three]
    change (-(R.n2 + R.n3)) * (-R.kon * x 1) * (-R.kc) -
      (-(R.n2 + R.n3)) * R.koff * 0 -
      (R.n1 * x 2) * (-R.n3) * (-R.kc) +
      (R.n1 * x 2) * R.koff * (-R.n3) +
      0 * (-R.n3) * 0 -
      0 * (-R.kon * x 1) * (-R.n3) = _
    ring
  have hA4_det : A4.det = A1.det * A3.det := by
    rw [← Matrix.det_reindex_self e13.symm A4]
    change A4'.det = _
    rw [hA4_blk, Matrix.det_fromBlocks_zero₁₂]
  let B5' := B5.submatrix e14 e14
  let B1 : Matrix (Fin 1) (Fin 1) ℝ := fun i j => B5' (Sum.inl i) (Sum.inl j)
  let B4 : Matrix (Fin 4) (Fin 4) ℝ := fun i j => B5' (Sum.inr i) (Sum.inr j)
  let B41 : Matrix (Fin 4) (Fin 1) ℝ := fun i j => B5' (Sum.inr i) (Sum.inl j)
  have hB5_blk : B5' = Matrix.fromBlocks B1 0 B41 B4 := by
    ext i j; rcases i with i | i <;> rcases j with j | j
    · rfl
    · fin_cases i; fin_cases j <;> rfl
    · rfl
    · rfl
  have hB1_det : B1.det = -R.lc := by
    rw [Matrix.det_unique]; rfl
  let B4' := B4.submatrix e22 e22
  let B2a : Matrix (Fin 2) (Fin 2) ℝ := fun i j => B4' (Sum.inl i) (Sum.inl j)
  let B2b : Matrix (Fin 2) (Fin 2) ℝ := fun i j => B4' (Sum.inr i) (Sum.inr j)
  let B2ba : Matrix (Fin 2) (Fin 2) ℝ := fun i j => B4' (Sum.inr i) (Sum.inl j)
  have hB4_blk : B4' = Matrix.fromBlocks B2a 0 B2ba B2b := by
    ext i j; rcases i with i | i <;> rcases j with j | j
    · rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · rfl
    · rfl
  have hB2a_det : B2a.det = (R.m1 + R.m3) * R.lon * x 2 + R.m2 * R.m3 * x 1 := by
    rw [Matrix.det_fin_two]
    change (-(R.m1 + R.m3)) * (-R.lon * x 2) - (R.m2 * x 1) * (-R.m3) = _
    ring
  have hB2b_det : B2b.det = R.l3 * (R.l1 * x 2) := by
    rw [Matrix.det_fin_two]
    change R.l3 * (R.l1 * x 2) - 0 * (-(R.l2 + R.l3)) = _
    ring
  have hB4_det : B4.det = B2a.det * B2b.det := by
    rw [← Matrix.det_reindex_self e22.symm B4]
    change B4'.det = _
    rw [hB4_blk, Matrix.det_fromBlocks_zero₁₂]
  have hB5_det : B5.det = B1.det * B4.det := by
    rw [← Matrix.det_reindex_self e14.symm B5]
    change B5'.det = _
    rw [hB5_blk, Matrix.det_fromBlocks_zero₁₂]
  rw [← Matrix.det_reindex_self e45.symm Mexp]
  change M45.det = _
  rw [hM45_blk, Matrix.det_fromBlocks_zero₁₂,
    hA4_det, hB5_det, hB4_det, hA1_det, hA3_det, hB1_det, hB2a_det, hB2b_det]
  ring

lemma det_erkJacR_neg {R : ErkRates} (h : R.IsCorePos) {x : Fin 12 → ℝ}
    (hx1 : 0 < x 1) (hx2 : 0 < x 2) :
    (erkJacR R x).det < 0 := by
  rw [det_erkJacR_eq]
  have h1 : 0 < R.k2 + R.k3 := by linarith [h.hk2, h.hk3]
  have h2 : 0 < (R.n2 + R.n3) * R.kc * R.kon * x 1 + (R.kc + R.koff) * R.n1 * R.n3 * x 2 := by
    have := h.hn2; have := h.hn3; have := h.hkc; have := h.hkon; have := h.hkoff; have := h.hn1
    positivity
  have h3 : 0 < R.lc := h.hlc
  have h4 : 0 < (R.m1 + R.m3) * R.lon * x 2 + R.m2 * R.m3 * x 1 := by
    have := h.hm1; have := h.hm2; have := h.hm3; have := h.hlon
    positivity
  have h5 : 0 < R.l3 := h.hl3
  have h6 : 0 < R.l1 * x 2 := mul_pos h.hl1 hx2
  have hprod : 0 < (R.k2 + R.k3) *
      ((R.n2 + R.n3) * R.kc * R.kon * x 1 + (R.kc + R.koff) * R.n1 * R.n3 * x 2) *
      R.lc * ((R.m1 + R.m3) * R.lon * x 2 + R.m2 * R.m3 * x 1) * R.l3 * (R.l1 * x 2) := by
    positivity
  linarith

/-! ## 5. Schur Complement Reducing `det(J_red)` to the 3 × 3 Ratio Jacobian `det(M_3)` -/

/-- General `3 × 3` Jacobian matrix `M_3 = ∂(E, F, S - E - F) / ∂(s, r, z)` of system (1). -/
noncomputable def ratioJacM3 (D A B C_p : Polynomial ℝ) (s r z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Dv := D.eval r; let Dp := D.derivative.eval r
  let Av := A.eval r; let Ap := A.derivative.eval r
  let Bv := B.eval r; let Bp := B.derivative.eval r
  let Cv := C_p.eval r; let Cp := C_p.derivative.eval r
  ![![r * z * Av / Dv, z * (1 + s * Av / Dv) + r * z * s * (Ap * Dv - Av * Dp) / Dv ^ 2,
      r * (1 + s * Av / Dv)],
    ![r * z * Bv / Dv, z * s * (Bv / Dv + r * (Bp * Dv - Bv * Dp) / Dv ^ 2),
      1 + r * s * Bv / Dv],
    ![Cv / Dv, s * (Cp * Dv - Cv * Dp) / Dv ^ 2 - z, -(r + 1)]]

private noncomputable def schurDPsiCore (a : EffParams) (s r z gv gp h9 h9p : ℝ) :
    Matrix (Fin 9) (Fin 3) ℝ := fun i j =>
  let f7 := r * gv
  let f7p := gv + r * gp
  let c4 := (1 + a.a2 * a.a7) / (a.a1 * a.a3)
  let c12 := c4 / a.a12
  let c10 := a.a7 / (a.a1 * a.a11)
  match i.val with
  | 0 => match j.val with | 0 => z * c4 * f7 | 1 => s * z * c4 * f7p | _ => s * c4 * f7
  | 1 => match j.val with | 0 => z * f7 / a.a1 | 1 => s * z * f7p / a.a1 | _ => s * f7 / a.a1
  | 2 => match j.val with | 0 => z * a.a13 * h9 | 1 => s * z * a.a13 * h9p | _ => s * a.a13 * h9
  | 3 => match j.val with | 0 => z * f7 | 1 => s * z * f7p | _ => s * f7
  | 4 => match j.val with | 0 => z * a.a7 / a.a1 * f7 | 1 => s * z * a.a7 / a.a1 * f7p | _ => s * a.a7 / a.a1 * f7
  | 5 => match j.val with | 0 => h9 | 1 => s * h9p | _ => 0
  | 6 => match j.val with | 0 => c10 * gv | 1 => s * c10 * gp | _ => 0
  | 7 => match j.val with | 0 => a.a10 * r * z | 1 => a.a10 * s * z | _ => a.a10 * s * r
  | _ => match j.val with | 0 => c12 * f7 | 1 => s * c12 * f7p | _ => 0

private def schurA3 (r z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  match i.val with
  | 0 => match j.val with | 0 => 1 | _ => 0
  | 1 => match j.val with | 1 => z | 2 => r | _ => 0
  | _ => match j.val with | 2 => 1 | _ => 0

private def schurRowOp : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  match i.val with
  | 0 => match j.val with | 1 => 1 | _ => 0
  | 1 => match j.val with | 2 => 1 | _ => 0
  | _ => match j.val with | 0 => 1 | _ => -1

private lemma schur_zero_rows_lo {R : ErkRates} (h : R.IsCorePos) (hlon : R.lon = 0)
    {s r z D0v Nv gv gp h9 h9p : ℝ} (hr : 0 < r) (hz : 0 < z)
    (hD0_def : D0v = (R.toEffParams h).a13 + (R.toEffParams h).a4 * (R.toEffParams h).a9 * (R.toEffParams h).a13 +
      (R.toEffParams h).a8 * r)
    (hN_def : Nv = (R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a13 +
      (R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a8 * r)
    (hgv_def : gv = Nv / D0v)
    (hgp_def : gp = ((R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a8 * D0v -
      Nv * (R.toEffParams h).a8) / D0v ^ 2)
    (hh9_def : h9 = r * ((R.toEffParams h).a5 * (R.toEffParams h).a9 * (R.toEffParams h).a10) / D0v)
    (hh9p_def : h9p = ((R.toEffParams h).a5 * (R.toEffParams h).a9 * (R.toEffParams h).a10) *
      (D0v - r * (R.toEffParams h).a8) / D0v ^ 2)
    (i : Fin 9) (hi : i.val < 5) (j : Fin 3) :
    let a := R.toEffParams h
    let x := reconstructSpecies a s r z
    (erkJacL R x * schurA3 r z + erkJacR R x * schurDPsiCore a s r z gv gp h9 h9p) i j = 0 := by
  intro a x
  change D0v = a.a13 + a.a4 * a.a9 * a.a13 + a.a8 * r at hD0_def
  change Nv = a.a5 * a.a10 * a.a13 + a.a5 * a.a10 * a.a8 * r at hN_def
  change gp = (a.a5 * a.a10 * a.a8 * D0v - Nv * a.a8) / D0v ^ 2 at hgp_def
  change h9 = r * (a.a5 * a.a9 * a.a10) / D0v at hh9_def
  change h9p = (a.a5 * a.a9 * a.a10) * (D0v - r * a.a8) / D0v ^ 2 at hh9p_def
  have ha6 : a.a6 = 0 := by simp [a, ErkRates.toEffParams, hlon]
  have h1 : a.a1 ≠ 0 := a.ha1.ne'
  have h3 : a.a3 ≠ 0 := a.ha3.ne'
  have h11 : a.a11 ≠ 0 := a.ha11.ne'
  have h12 : a.a12 ≠ 0 := a.ha12.ne'
  have hkc : R.kc ≠ 0 := h.hkc.ne'
  have hlc : R.lc ≠ 0 := h.hlc.ne'
  have hm3 : R.m3 ≠ 0 := h.hm3.ne'
  have hn3 : R.n3 ≠ 0 := h.hn3.ne'
  have hm13 : R.m1 + R.m3 ≠ 0 := by linarith [h.hm1, h.hm3]
  have hl23 : R.l2 + R.l3 ≠ 0 := by linarith [h.hl2, h.hl3]
  have hn23 : R.n2 + R.n3 ≠ 0 := by linarith [h.hn2, h.hn3]
  have hlc_eq : R.lc = a.a1 * R.kc := by dsimp [a, ErkRates.toEffParams]; field_simp [hkc]
  have hm3_eq : R.m3 = a.a2 * (a.a1 * R.kc) := by dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hlc]
  have hl3_eq : R.l3 = a.a3 * (a.a1 * R.kc) := by dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hlc]
  have hn3_eq : R.n3 = a.a4 * R.kc := by dsimp [a, ErkRates.toEffParams]; field_simp [hkc]
  have hk3_eq : R.k3 = a.a5 * R.kc := by dsimp [a, ErkRates.toEffParams]; field_simp [hkc]
  have hloff_eq : R.loff = a.a7 * (a.a2 * (a.a1 * R.kc)) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hlc, hm3]
  have hkon_eq : R.kon = a.a8 * (a.a4 * R.kc) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hn3]
  have hkoff_eq : R.koff = a.a9 * (a.a4 * R.kc) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hn3]
  have hm2_eq : R.m2 = a.a11 * (R.m1 + a.a2 * (a.a1 * R.kc)) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hlc, hm13]
  have hl1_eq : R.l1 = a.a12 * (R.l2 + a.a3 * (a.a1 * R.kc)) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hlc, hl23]
  have hn1_eq : R.n1 = a.a13 * (R.n2 + a.a4 * R.kc) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hn23]
  have hD0_ev : (ratioD0 a).eval r = D0v := by rw [hD0_def]; simp [ratioD0]
  have hN_ev : (ratioN a).eval r = Nv := by rw [hN_def]; simp [ratioN]
  have hD0_ne : D0v ≠ 0 := by rw [← hD0_ev]; exact (ratioD0_pos a hr.le).ne'
  have hx1 : x 1 = r * z := rfl
  have hx2 : x 2 = z := rfl
  have hx8 : x 8 = s * h9 := by
    change s * r * ratioV a / (ratioD0 a).eval r = s * h9
    rw [hD0_ev, hh9_def]; dsimp only [ratioV]; ring
  have hx9 : x 9 = s * (a.a7 / (a.a1 * a.a11)) * gv := by
    change s * (ratioN a).eval r * (ratioW a).eval r /
      (a.a1 * (ratioD0 a).eval r * (ratioU a).eval r) = _
    simp only [ratioU, ratioW, ha6, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_C,
      hD0_ev, hN_ev, hgv_def]
    field_simp [hD0_ne, h1, h11]
  have hx11 : x 11 = s * (((1 + a.a2 * a.a7) / (a.a1 * a.a3)) / a.a12) * (r * gv) := by
    change ((s * (r * z) * (ratioN a).eval r / (ratioD0 a).eval r / a.a1 +
      a.a2 * (s * (r * z) * (ratioN a).eval r / (ratioD0 a).eval r / a.a1 *
        (ratioT a).eval r / (ratioU a).eval r)) / a.a3) / (a.a12 * z) = _
    simp only [ratioU, ratioT, ha6, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_C,
      hD0_ev, hN_ev, hgv_def]
    field_simp [hD0_ne, h1, h3, h12, hz.ne']
  change (∑ k : Fin 3, erkJacL R x i k * schurA3 r z k j) +
      (∑ k : Fin 9, erkJacR R x i k * schurDPsiCore a s r z gv gp h9 h9p k j) = 0
  rw [fin3_sum_mk, fin9_sum_mk]
  fin_cases i
  · fin_cases j <;>
      (dsimp only [erkJacL, erkJacR, erkJacobian, schurA3, schurDPsiCore];
       simp only [zero_mul, mul_zero, mul_one, add_zero, zero_add, hx2, hx11, hl1_eq, hl3_eq];
       field_simp [h1, h3, h12]; ring)
  · fin_cases j <;>
      (dsimp only [erkJacL, erkJacR, erkJacobian, schurA3, schurDPsiCore];
       simp only [hlon, zero_mul, mul_zero, add_zero, zero_add, hlc_eq, hl3_eq, hloff_eq];
       field_simp [h1, h3]; ring)
  · fin_cases j <;>
      (dsimp only [erkJacL, erkJacR, erkJacobian, schurA3, schurDPsiCore];
       simp only [zero_mul, mul_zero, mul_one, add_zero, zero_add, hx2, hx8, hn1_eq, hn3_eq];
       ring)
  · fin_cases j <;>
      (dsimp only [erkJacL, erkJacR, erkJacobian, schurA3, schurDPsiCore];
       simp only [zero_mul, mul_zero, add_zero, zero_add, hx1, hx8, hkon_eq, hkoff_eq, hk3_eq];
       rw [hgv_def, hh9_def]; (try rw [hgp_def]); (try rw [hh9p_def]);
       field_simp [hD0_ne]; rw [hN_def, hD0_def]; ring)
  · fin_cases j <;>
      (dsimp only [erkJacL, erkJacR, erkJacobian, schurA3, schurDPsiCore];
       simp only [zero_mul, mul_zero, add_zero, zero_add, hx1, hx9, hm2_eq, hm3_eq];
       field_simp [h1, h11]; ring)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

private lemma schur_zero_rows_hi {R : ErkRates} (h : R.IsCorePos) (hlon : R.lon = 0)
    {s r z D0v Nv gv gp h9 h9p : ℝ} (hr : 0 < r) (hz : 0 < z)
    (hD0_def : D0v = (R.toEffParams h).a13 + (R.toEffParams h).a4 * (R.toEffParams h).a9 * (R.toEffParams h).a13 +
      (R.toEffParams h).a8 * r)
    (hN_def : Nv = (R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a13 +
      (R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a8 * r)
    (hgv_def : gv = Nv / D0v)
    (hgp_def : gp = ((R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a8 * D0v -
      Nv * (R.toEffParams h).a8) / D0v ^ 2)
    (hh9_def : h9 = r * ((R.toEffParams h).a5 * (R.toEffParams h).a9 * (R.toEffParams h).a10) / D0v)
    (hh9p_def : h9p = ((R.toEffParams h).a5 * (R.toEffParams h).a9 * (R.toEffParams h).a10) *
      (D0v - r * (R.toEffParams h).a8) / D0v ^ 2)
    (i : Fin 9) (hi : 5 ≤ i.val) (j : Fin 3) :
    let a := R.toEffParams h
    let x := reconstructSpecies a s r z
    (erkJacL R x * schurA3 r z + erkJacR R x * schurDPsiCore a s r z gv gp h9 h9p) i j = 0 := by
  intro a x
  change D0v = a.a13 + a.a4 * a.a9 * a.a13 + a.a8 * r at hD0_def
  change Nv = a.a5 * a.a10 * a.a13 + a.a5 * a.a10 * a.a8 * r at hN_def
  change gp = (a.a5 * a.a10 * a.a8 * D0v - Nv * a.a8) / D0v ^ 2 at hgp_def
  change h9 = r * (a.a5 * a.a9 * a.a10) / D0v at hh9_def
  change h9p = (a.a5 * a.a9 * a.a10) * (D0v - r * a.a8) / D0v ^ 2 at hh9p_def
  have ha6 : a.a6 = 0 := by simp [a, ErkRates.toEffParams, hlon]
  have h1 : a.a1 ≠ 0 := a.ha1.ne'
  have h3 : a.a3 ≠ 0 := a.ha3.ne'
  have h11 : a.a11 ≠ 0 := a.ha11.ne'
  have h12 : a.a12 ≠ 0 := a.ha12.ne'
  have hkc : R.kc ≠ 0 := h.hkc.ne'
  have hlc : R.lc ≠ 0 := h.hlc.ne'
  have hm3 : R.m3 ≠ 0 := h.hm3.ne'
  have hn3 : R.n3 ≠ 0 := h.hn3.ne'
  have hk23 : R.k2 + R.k3 ≠ 0 := by linarith [h.hk2, h.hk3]
  have hm13 : R.m1 + R.m3 ≠ 0 := by linarith [h.hm1, h.hm3]
  have hl23 : R.l2 + R.l3 ≠ 0 := by linarith [h.hl2, h.hl3]
  have hn23 : R.n2 + R.n3 ≠ 0 := by linarith [h.hn2, h.hn3]
  have hm3_eq : R.m3 = a.a2 * (a.a1 * R.kc) := by dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hlc]
  have hk3_eq : R.k3 = a.a5 * R.kc := by dsimp [a, ErkRates.toEffParams]; field_simp [hkc]
  have hloff_eq : R.loff = a.a7 * (a.a2 * (a.a1 * R.kc)) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hlc, hm3]
  have hkon_eq : R.kon = a.a8 * (a.a4 * R.kc) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hn3]
  have hkoff_eq : R.koff = a.a9 * (a.a4 * R.kc) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hn3]
  have hk1_eq : R.k1 = a.a10 * (R.k2 + a.a5 * R.kc) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hk23]
  have hm2_eq : R.m2 = a.a11 * (R.m1 + a.a2 * (a.a1 * R.kc)) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hlc, hm13]
  have hl1_eq : R.l1 = a.a12 * (R.l2 + a.a3 * (a.a1 * R.kc)) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hlc, hl23]
  have hn1_eq : R.n1 = a.a13 * (R.n2 + a.a4 * R.kc) := by
    dsimp [a, ErkRates.toEffParams]; field_simp [hkc, hn23]
  have hD0_ev : (ratioD0 a).eval r = D0v := by rw [hD0_def]; simp [ratioD0]
  have hN_ev : (ratioN a).eval r = Nv := by rw [hN_def]; simp [ratioN]
  have hD0_ne : D0v ≠ 0 := by rw [← hD0_ev]; exact (ratioD0_pos a hr.le).ne'
  have hx0 : x 0 = s := rfl
  have hx1 : x 1 = r * z := rfl
  have hx2 : x 2 = z := rfl
  have hx8 : x 8 = s * h9 := by
    change s * r * ratioV a / (ratioD0 a).eval r = s * h9
    rw [hD0_ev, hh9_def]; dsimp only [ratioV]; ring
  have hx9 : x 9 = s * (a.a7 / (a.a1 * a.a11)) * gv := by
    change s * (ratioN a).eval r * (ratioW a).eval r /
      (a.a1 * (ratioD0 a).eval r * (ratioU a).eval r) = _
    simp only [ratioU, ratioW, ha6, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_C,
      hD0_ev, hN_ev, hgv_def]
    field_simp [hD0_ne, h1, h11]
  have hx11 : x 11 = s * (((1 + a.a2 * a.a7) / (a.a1 * a.a3)) / a.a12) * (r * gv) := by
    change ((s * (r * z) * (ratioN a).eval r / (ratioD0 a).eval r / a.a1 +
      a.a2 * (s * (r * z) * (ratioN a).eval r / (ratioD0 a).eval r / a.a1 *
        (ratioT a).eval r / (ratioU a).eval r)) / a.a3) / (a.a12 * z) = _
    simp only [ratioU, ratioT, ha6, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_C,
      hD0_ev, hN_ev, hgv_def]
    field_simp [hD0_ne, h1, h3, h12, hz.ne']
  change (∑ k : Fin 3, erkJacL R x i k * schurA3 r z k j) +
      (∑ k : Fin 9, erkJacR R x i k * schurDPsiCore a s r z gv gp h9 h9p k j) = 0
  rw [fin3_sum_mk, fin9_sum_mk]
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · fin_cases j <;>
      (dsimp only [erkJacL, erkJacR, erkJacobian, schurA3, schurDPsiCore];
       simp only [zero_mul, mul_zero, mul_one, add_zero, zero_add, hx1, hx2, hx8,
         hkon_eq, hkoff_eq, hn1_eq];
       rw [hgv_def, hh9_def]; (try rw [hgp_def]); (try rw [hh9p_def]);
       field_simp [hD0_ne]; rw [hN_def, hD0_def]; ring)
  · fin_cases j <;>
      (dsimp only [erkJacL, erkJacR, erkJacobian, schurA3, schurDPsiCore];
       simp only [hlon, zero_mul, mul_zero, add_zero, zero_add, hx1, hx9,
         hm2_eq, hloff_eq];
       field_simp [h1, h11]; ring)
  · fin_cases j <;>
      (dsimp only [erkJacL, erkJacR, erkJacobian, schurA3, schurDPsiCore];
       simp only [zero_mul, mul_zero, mul_one, add_zero, zero_add, hx0, hx1, hk1_eq, hk3_eq];
       ring)
  · fin_cases j <;>
      (dsimp only [erkJacL, erkJacR, erkJacobian, schurA3, schurDPsiCore];
       simp only [zero_mul, mul_zero, mul_one, add_zero, zero_add, hx2, hx11,
         hl1_eq, hm3_eq];
       field_simp [h1, h3, h12]; ring)

private lemma schur_zero_eq {R : ErkRates} (h : R.IsCorePos) (hlon : R.lon = 0)
    {s r z D0v Nv gv gp h9 h9p : ℝ} (hr : 0 < r) (hz : 0 < z)
    (hD0_def : D0v = (R.toEffParams h).a13 + (R.toEffParams h).a4 * (R.toEffParams h).a9 * (R.toEffParams h).a13 +
      (R.toEffParams h).a8 * r)
    (hN_def : Nv = (R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a13 +
      (R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a8 * r)
    (hgv_def : gv = Nv / D0v)
    (hgp_def : gp = ((R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a8 * D0v -
      Nv * (R.toEffParams h).a8) / D0v ^ 2)
    (hh9_def : h9 = r * ((R.toEffParams h).a5 * (R.toEffParams h).a9 * (R.toEffParams h).a10) / D0v)
    (hh9p_def : h9p = ((R.toEffParams h).a5 * (R.toEffParams h).a9 * (R.toEffParams h).a10) *
      (D0v - r * (R.toEffParams h).a8) / D0v ^ 2) :
    let a := R.toEffParams h
    let x := reconstructSpecies a s r z
    erkJacL R x * schurA3 r z + erkJacR R x * schurDPsiCore a s r z gv gp h9 h9p = 0 := by
  ext i j
  by_cases hi : i.val < 5
  · exact schur_zero_rows_lo h hlon hr hz hD0_def hN_def hgv_def hgp_def hh9_def hh9p_def i hi j
  · exact schur_zero_rows_hi h hlon hr hz hD0_def hN_def hgv_def hgp_def hh9_def hh9p_def i
      (by omega) j

private lemma schur_M3_eq {R : ErkRates} (h : R.IsCorePos) (hlon : R.lon = 0)
    {s r z D0v D0p Nv Np Vv gv gp h9 h9p : ℝ} (hr : 0 < r)
    (hD0_def : D0v = (R.toEffParams h).a13 + (R.toEffParams h).a4 * (R.toEffParams h).a9 * (R.toEffParams h).a13 +
      (R.toEffParams h).a8 * r)
    (hD0p_def : D0p = (R.toEffParams h).a8)
    (hN_def : Nv = (R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a13 +
      (R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a8 * r)
    (hNp_def : Np = (R.toEffParams h).a5 * (R.toEffParams h).a10 * (R.toEffParams h).a8)
    (hV_def : Vv = (R.toEffParams h).a5 * (R.toEffParams h).a9 * (R.toEffParams h).a10)
    (hgv_def : gv = Nv / D0v)
    (hgp_def : gp = (Np * D0v - Nv * D0p) / D0v ^ 2)
    (hh9_def : h9 = r * Vv / D0v)
    (hh9p_def : h9p = Vv * (D0v - r * D0p) / D0v ^ 2) :
    let a := R.toEffParams h
    schurRowOp * (schurA3 r z + stoichWR * schurDPsiCore a s r z gv gp h9 h9p) =
      ratioJacM3 (ratioD a) (ratioA a) (ratioB a) (ratioC a) s r z := by
  intro a
  change D0v = a.a13 + a.a4 * a.a9 * a.a13 + a.a8 * r at hD0_def
  change D0p = a.a8 at hD0p_def
  change Nv = a.a5 * a.a10 * a.a13 + a.a5 * a.a10 * a.a8 * r at hN_def
  change Np = a.a5 * a.a10 * a.a8 at hNp_def
  change Vv = a.a5 * a.a9 * a.a10 at hV_def
  have ha6 : a.a6 = 0 := by simp [a, ErkRates.toEffParams, hlon]
  have h1 : a.a1 ≠ 0 := a.ha1.ne'
  have h3 : a.a3 ≠ 0 := a.ha3.ne'
  have h11 : a.a11 ≠ 0 := a.ha11.ne'
  have h12 : a.a12 ≠ 0 := a.ha12.ne'
  have hD0_ev : (ratioD0 a).eval r = D0v := by rw [hD0_def]; simp [ratioD0]
  have hN_ev : (ratioN a).eval r = Nv := by rw [hN_def]; simp [ratioN]
  have hD0_ne : D0v ≠ 0 := by rw [← hD0_ev]; exact (ratioD0_pos a hr.le).ne'
  have hD_ev : (ratioD a).eval r = D0v := by simp [ratioD, ratioU, ha6, hD0_ev]
  have hD_der : (ratioD a).derivative.eval r = D0p := by rw [hD0p_def]; simp [ratioD, ratioD0, ratioU, ha6]
  have hA_ev : (ratioA a).eval r = Nv + a.a10 * D0v + (1 / a.a1) * (Nv * a.a7) := by
    simp [ratioA, ratioU, ratioT, ha6, hD0_ev, hN_ev]
  have hA_der : (ratioA a).derivative.eval r = Np + a.a10 * D0p + (1 / a.a1) * (Np * a.a7) := by
    rw [hNp_def, hD0p_def]; simp [ratioA, ratioN, ratioD0, ratioU, ratioT, ha6]
  have hB_ev : (ratioB a).eval r =
      a.a13 * Vv + (1 / (a.a1 * a.a3)) * (Nv * (1 + a.a3 + a.a2 * a.a7)) := by
    rw [hV_def]; simp [ratioB, ratioU, ratioT, ratioV, ha6, hN_ev]
  have hB_der : (ratioB a).derivative.eval r =
      (1 / (a.a1 * a.a3)) * (Np * (1 + a.a3 + a.a2 * a.a7)) := by
    rw [hNp_def]; simp [ratioB, ratioN, ratioU, ratioT, ha6]
  have hC_ev : (ratioC a).eval r =
      D0v + r * Vv + (1 / a.a1) * (Nv * (a.a7 / a.a11)) +
        (1 / (a.a1 * a.a3 * a.a12)) * (r * (Nv * (1 + a.a2 * a.a7))) := by
    rw [hV_def]; simp [ratioC, ratioU, ratioT, ratioW, ratioV, ha6, hD0_ev, hN_ev]
  have hC_der : (ratioC a).derivative.eval r =
      D0p + Vv + (1 / a.a1) * (Np * (a.a7 / a.a11)) +
        (1 / (a.a1 * a.a3 * a.a12)) * ((Nv + r * Np) * (1 + a.a2 * a.a7)) := by
    rw [hD0p_def, hN_def, hNp_def, hV_def]
    simp only [ratioC, ratioD0, ratioN, ratioU, ratioT, ratioW, ratioV, ha6, ↓reduceIte,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_zero, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    ring
  have h3x3 : ∀ {M N : Matrix (Fin 3) (Fin 3) ℝ},
      M 0 0 = N 0 0 → M 0 1 = N 0 1 → M 0 2 = N 0 2 →
      M 1 0 = N 1 0 → M 1 1 = N 1 1 → M 1 2 = N 1 2 →
      M 2 0 = N 2 0 → M 2 1 = N 2 1 → M 2 2 = N 2 2 → M = N := by
    intro M N h00 h01 h02 h10 h11 h12 h20 h21 h22
    ext i j; fin_cases i <;> fin_cases j <;> assumption
  apply h3x3 <;>
    (simp only [Matrix.mul_apply, Matrix.add_apply, fin3_sum, fin9_sum];
     simp only [ratioJacM3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
       schurRowOp, schurA3, stoichWR, schurDPsiCore, val3_eq, val9_eq,
       zero_mul, mul_zero, one_mul, add_zero, zero_add,
       hD_ev, hD_der, hA_ev, hA_der, hB_ev, hB_der, hC_ev, hC_der];
     (try rw [hgv_def]); (try rw [hgp_def]); (try rw [hh9_def]); (try rw [hh9p_def]);
     field_simp [hD0_ne, h1, h3, h11, h12]; ring)

/-- Exact Schur-complement factorization for `R.lon = 0`:
`(erkReducedJacobian R x).det * z = (ratioJacM3 D A B C s r z).det * (erkJacR R x).det`
at `x = reconstructSpecies a s r z`. -/
theorem det_erkReducedJacobian_mul_z_eq {R : ErkRates} (h : R.IsCorePos) (hlon : R.lon = 0)
    {s r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    let a := R.toEffParams h
    let x := reconstructSpecies a s r z
    (erkReducedJacobian R x).det * z =
      (ratioJacM3 (ratioD a) (ratioA a) (ratioB a) (ratioC a) s r z).det *
        (erkJacR R x).det := by
  intro a x
  let D0v := a.a13 + a.a4 * a.a9 * a.a13 + a.a8 * r
  let D0p := a.a8
  let Nv := a.a5 * a.a10 * a.a13 + a.a5 * a.a10 * a.a8 * r
  let Np := a.a5 * a.a10 * a.a8
  let Vv := a.a5 * a.a9 * a.a10
  let gv := Nv / D0v
  let gp := (Np * D0v - Nv * D0p) / D0v ^ 2
  let h9 := r * Vv / D0v
  let h9p := Vv * (D0v - r * D0p) / D0v ^ 2
  let DPsi := schurDPsiCore a s r z gv gp h9 h9p
  have hA3_det : (schurA3 r z).det = z := by
    rw [Matrix.det_fin_three]; simp only [schurA3, val3_eq]; ring
  have hRowOp_det : schurRowOp.det = 1 := by
    rw [Matrix.det_fin_three]; simp only [schurRowOp, val3_eq]; ring
  have hZero : erkJacL R x * schurA3 r z + erkJacR R x * DPsi = 0 :=
    schur_zero_eq h hlon hr hz rfl rfl rfl rfl rfl rfl
  have hM3_eq : schurRowOp * (schurA3 r z + stoichWR * DPsi) =
      ratioJacM3 (ratioD a) (ratioA a) (ratioB a) (ratioC a) s r z :=
    schur_M3_eq h hlon hr rfl rfl rfl rfl rfl rfl rfl rfl rfl
  -- Block matrix determinant identity on `Fin 3 ⊕ Fin 9`.
  let Jaug : Matrix (Fin 3 ⊕ Fin 9) (Fin 3 ⊕ Fin 9) ℝ :=
    Matrix.fromBlocks 1 stoichWR (erkJacL R x) (erkJacR R x)
  have hJaug_eq : Jaug.det = (erkReducedJacobian R x).det := by
    let U : Matrix (Fin 3 ⊕ Fin 9) (Fin 3 ⊕ Fin 9) ℝ := Matrix.fromBlocks 1 (-stoichWR) 0 1
    have hU_det : U.det = 1 := by simp [U]
    have hprod : Jaug * U = Matrix.fromBlocks 1 0 (erkJacL R x) (erkReducedJacobian R x) := by
      simp [Jaug, U, Matrix.fromBlocks_multiply, erkReducedJacobian, sub_eq_add_neg, add_comm]
    have hdet := congr_arg Matrix.det hprod
    rw [Matrix.det_mul, hU_det, mul_one, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hdet
    exact hdet
  let Tmat : Matrix (Fin 3 ⊕ Fin 9) (Fin 3 ⊕ Fin 9) ℝ :=
    Matrix.fromBlocks (schurA3 r z) 0 DPsi 1
  have hT_det : Tmat.det = z := by
    rw [Matrix.det_fromBlocks_zero₁₂, hA3_det, Matrix.det_one, mul_one]
  have hSchur : Jaug * Tmat =
      Matrix.fromBlocks (schurA3 r z + stoichWR * DPsi) stoichWR 0 (erkJacR R x) := by
    simp [Jaug, Tmat, Matrix.fromBlocks_multiply, hZero]
  have hdet_S := congr_arg Matrix.det hSchur
  rw [Matrix.det_mul, hJaug_eq, hT_det, Matrix.det_fromBlocks_zero₂₁] at hdet_S
  have hM3_det : (schurA3 r z + stoichWR * DPsi).det =
      (ratioJacM3 (ratioD a) (ratioA a) (ratioB a) (ratioC a) s r z).det := by
    rw [← hM3_eq, Matrix.det_mul, hRowOp_det, one_mul]
  rw [hM3_det] at hdet_S
  exact hdet_S

/-! ## 6. Universal 3 × 3 Determinant Sign Identities (Regular and Exceptional Cases) -/

/-- **Universal Regular Jacobian-Eliminant Identity:**
At ANY solution `(s, r, z)` of `RatioSystem` with `D(r) ≠ 0`,
`det(ratioJacM3) * Q(r) * D(r) + P'(r) = 0`. -/
theorem det_ratioJacM3_regular_identity {D A B C_p : Polynomial ℝ} {S E F s r z : ℝ}
    (hsol : (s, r, z) ∈ RatioSystem D A B C_p S E F) (hD : D.eval r ≠ 0) :
    (ratioJacM3 D A B C_p s r z).det * (elimQ A B).eval r * D.eval r +
      (elimP A B C_p S E F).derivative.eval r = 0 := by
  rcases hsol with ⟨_, _, _, hE, hF, hDelta⟩
  dsimp only at hE hF hDelta
  have hP_der : (elimP A B C_p S E F).derivative.eval r =
      (-F) * C_p.eval r * (elimQ A B).eval r +
      (E - F * r) * C_p.derivative.eval r * (elimQ A B).eval r +
      (E - F * r) * C_p.eval r * (elimQ A B).derivative.eval r -
      (2 * r + 1) * ((elimH A B E F).eval r) ^ 2 -
      (r + 1) * r * (2 * (elimH A B E F).eval r * (elimH A B E F).derivative.eval r) -
      (S - E - F) * (elimH A B E F).eval r * (elimQ A B).eval r -
      (S - E - F) * r * (elimH A B E F).derivative.eval r * (elimQ A B).eval r -
      (S - E - F) * r * (elimH A B E F).eval r * (elimQ A B).derivative.eval r := by
    simp only [elimP, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_zero, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
    ring
  have hQ_ev : (elimQ A B).eval r = A.eval r - r * B.eval r := eval_elimQ A B r
  have hQ_der : (elimQ A B).derivative.eval r =
      A.derivative.eval r - B.eval r - r * B.derivative.eval r := by
    simp [elimQ]; ring
  have hH_ev : (elimH A B E F).eval r = F * A.eval r - E * B.eval r := eval_elimH A B E F r
  have hH_der : (elimH A B E F).derivative.eval r =
      F * A.derivative.eval r - E * B.derivative.eval r := by
    simp [elimH]
  rw [Matrix.det_fin_three, hP_der, hQ_ev, hQ_der, hH_ev, hH_der, hDelta, hE, hF]
  simp only [ratioJacM3, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hD]
  ring

/-- In the regular case (`r ≠ E/F`), `det(ratioJacM3) > 0 ↔ (E - r F) * P'(r) < 0`. -/
lemma det_ratioJacM3_pos_iff_regular {D A B C_p : Polynomial ℝ} {S E F s r z : ℝ}
    (hsol : (s, r, z) ∈ RatioSystem D A B C_p S E F) (hD : 0 < D.eval r) (hF : 0 < F)
    (hne : r ≠ E / F) :
    0 < (ratioJacM3 D A B C_p s r z).det ↔
      (E - r * F) * (elimP A B C_p S E F).derivative.eval r < 0 := by
  have hreg := ratioSystem_regular_props hsol hD hF hne
  have hid := det_ratioJacM3_regular_identity hsol hD.ne'
  have hQ_sign : 0 < (E - r * F) * (elimQ A B).eval r := by
    have hs : 0 < s := hsol.1
    have hr : 0 < r := hsol.2.1
    have hz : 0 < z := hsol.2.2.1
    have hlin : E - r * F = r * z * s / D.eval r * (elimQ A B).eval r := by
      rw [eval_elimQ, hsol.2.2.2.1, hsol.2.2.2.2.1]
      field_simp [hD.ne']; ring
    rw [hlin]
    have hfac : 0 < r * z * s / D.eval r := by positivity
    have hsq : 0 < ((elimQ A B).eval r) ^ 2 := sq_pos_of_ne_zero hreg.1
    nlinarith
  have hmul : (E - r * F) * (elimP A B C_p S E F).derivative.eval r =
      -((E - r * F) * (elimQ A B).eval r * D.eval r) * (ratioJacM3 D A B C_p s r z).det := by
    have := congr_arg ((E - r * F) * ·) hid
    linarith
  have hpos_fac : 0 < (E - r * F) * (elimQ A B).eval r * D.eval r := mul_pos hQ_sign hD
  rw [hmul]
  constructor <;> intro h <;> nlinarith

/-- Exact factorization of both `det(ratioJacM3)` and `Ptilde(e)` on the exceptional fiber
`r = e = E / F` when `Q(e) = 0`. -/
lemma det_ratioJacM3_and_Ptilde_exceptional {D A B C_p Ptilde : Polynomial ℝ} {S E F s z : ℝ}
    (hF : 0 < F)
    (hsol : (s, E / F, z) ∈ RatioSystem D A B C_p S E F)
    (hD : 0 < D.eval (E / F))
    (hQe : (elimQ A B).eval (E / F) = 0)
    (hP_eq : elimP A B C_p S E F = (X - C (E / F)) ^ 2 * Ptilde) :
    let e := E / F
    let Xfac := F + e * z * s * (elimQ A B).derivative.eval e / D.eval e
    let Mfac := (e + 1) * e * z * B.eval e / D.eval e + F * C_p.eval e / (z * D.eval e)
    let Yfac := -F * S * D.eval e / (z * s) * (elimQ A B).derivative.eval e -
      (e + 1) * e * F * (B.eval e) ^ 2
    (ratioJacM3 D A B C_p s e z).det = Xfac * Mfac ∧
    Ptilde.eval e = Xfac * Yfac := by
  intro e Xfac Mfac Yfac
  rcases hsol with ⟨hs, he, hz, hE_eq, hF_eq, hDelta⟩
  dsimp only at hs he hz hE_eq hF_eq hDelta
  have hAe : A.eval e = e * B.eval e := by
    have := eval_elimQ A B e; linarith
  have hQ_der : (elimQ A B).derivative.eval e =
      A.derivative.eval e - B.eval e - e * B.derivative.eval e := by
    simp [elimQ]; ring
  have hHe : (elimH A B E F).eval e = 0 := by
    rw [elimH_eval_ratio A B hF.ne', hQe, mul_zero]
  have hH_der : (elimH A B E F).derivative.eval e =
      F * ((elimQ A B).derivative.eval e + B.eval e) := by
    have hE_f : E = e * F := (div_mul_cancel₀ E hF.ne').symm
    simp only [elimH, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hQ_der, hE_f]
    ring
  have h1 : (ratioJacM3 D A B C_p s e z).det = Xfac * Mfac := by
    have hF_e : F = z * (1 + e * s * B.eval e / D.eval e) := hF_eq
    have hDe : D.eval e ≠ 0 := hD.ne'
    rw [Matrix.det_fin_three]
    simp only [ratioJacM3, Xfac, Mfac, hAe, hQ_der, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hF_e]
    field_simp [hDe, hz.ne']
    ring
  have h2 : Ptilde.eval e = Xfac * Yfac := by
    have hdd1 : (elimP A B C_p S E F).derivative.derivative.eval e = 2 * Ptilde.eval e := by
      rw [hP_eq]
      have hsq : (X - C e) ^ 2 = (X - C e) * (X - C e) := sq _
      rw [hsq]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_one, sub_self, zero_mul, mul_zero, add_zero]
      ring
    have hdd2 : (elimP A B C_p S E F).derivative.derivative.eval e =
        2 * (-F * C_p.eval e * (elimQ A B).derivative.eval e -
          (e + 1) * e * ((elimH A B E F).derivative.eval e) ^ 2 -
          (S - E - F) * e * (elimH A B E F).derivative.eval e * (elimQ A B).derivative.eval e) := by
      have hEf : E - F * e = 0 := by simp [e]; field_simp [hF.ne']; ring
      have hQe' : (elimQ A B).eval e = 0 := hQe
      have hsqH : (elimH A B E F) ^ 2 = elimH A B E F * elimH A B E F := sq _
      rw [show elimP A B C_p S E F =
        (C E - C F * X) * C_p * elimQ A B - (X + 1) * X * (elimH A B E F * elimH A B E F) -
          C (S - E - F) * X * elimH A B E F * elimQ A B by rw [← hsqH]; rfl]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_add,
        Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_one,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_zero,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hQe', hHe]
      linear_combination
        (2 * C_p.derivative.eval e * (elimQ A B).derivative.eval e +
          C_p.eval e * (elimQ A B).derivative.derivative.eval e) * hEf
    have hPt_eq : Ptilde.eval e =
        -F * C_p.eval e * (elimQ A B).derivative.eval e -
        (e + 1) * e * ((elimH A B E F).derivative.eval e) ^ 2 -
        (S - E - F) * e * (elimH A B E F).derivative.eval e * (elimQ A B).derivative.eval e := by
      linarith
    have hS_eq : S = s * C_p.eval e / D.eval e - (e + 1) * z + (e + 1) * F := by
      have hE_f : E = e * F := (div_mul_cancel₀ E hF.ne').symm
      linarith
    set Dv := D.eval e
    set Bv := B.eval e
    set Cv := C_p.eval e
    set Qp := (elimQ A B).derivative.eval e
    have hDv : Dv ≠ 0 := hD.ne'
    have hF_v : F = z * (1 + e * s * Bv / Dv) := hF_eq
    have hDelta_v : S - E - F = s * Cv / Dv - (e + 1) * z := hDelta
    have hS_v : S = s * Cv / Dv - (e + 1) * z + (e + 1) * F := hS_eq
    rw [hPt_eq, hH_der]
    dsimp only [Xfac, Yfac]
    change -F * Cv * Qp - (e + 1) * e * (F * (Qp + Bv)) ^ 2 - (S - E - F) * e * (F * (Qp + Bv)) * Qp =
      (F + e * z * s * Qp / Dv) * (-F * S * Dv / (z * s) * Qp - (e + 1) * e * F * Bv ^ 2)
    rw [hDelta_v, hS_v, hF_v]
    field_simp [hDv, hz.ne', hs.ne']
    ring
  exact ⟨h1, h2⟩

/-- In the `m = 1` exceptional case (`Q(e) = 0`), if at least one regular solution `(s₁, r₁, z₁)`
exists with `r₁ ≠ e`, then at the exceptional solution `(s, e, z)` we have
`det(ratioJacM3) > 0 ↔ Ptilde(e) > 0`. -/
lemma det_ratioJacM3_pos_iff_exceptional_m1 {D A B C_p Ptilde : Polynomial ℝ} {S E F s z : ℝ}
    (hS : 0 < S) (hE : 0 < E) (hF : 0 < F)
    (hD_pos : ∀ r ≥ 0, 0 < D.eval r)
    (hB_pos : ∀ r ≥ 0, 0 < B.eval r)
    (hC_pos : ∀ r ≥ 0, 0 < C_p.eval r)
    (hA_deg : A.natDegree ≤ 1) (hB_deg : B.natDegree = 1)
    (hsol : (s, E / F, z) ∈ RatioSystem D A B C_p S E F)
    (hQe : (elimQ A B).eval (E / F) = 0)
    (hP_eq : elimP A B C_p S E F = (X - C (E / F)) ^ 2 * Ptilde)
    (hreg_ex : ∃ p ∈ RatioSystem D A B C_p S E F, p.2.1 ≠ E / F) :
    0 < (ratioJacM3 D A B C_p s (E / F) z).det ↔ 0 < Ptilde.eval (E / F) := by
  set e := E / F
  have he : 0 < e := div_pos hE hF
  have hDe : 0 < D.eval e := hD_pos e he.le
  have hBe : 0 < B.eval e := hB_pos e he.le
  have hCe : 0 < C_p.eval e := hC_pos e he.le
  rcases hsol with ⟨hs, _, hz, hE_eq, hF_eq, hDelta⟩
  dsimp only at hs hz hE_eq hF_eq hDelta
  have hfac := det_ratioJacM3_and_Ptilde_exceptional hF
    ⟨hs, he, hz, hE_eq, hF_eq, hDelta⟩ hDe hQe hP_eq
  have hMfac_pos : 0 < (e + 1) * e * z * B.eval e / D.eval e + F * C_p.eval e / (z * D.eval e) := by
    positivity
  have hH_deg : (elimH A B E F).natDegree ≤ 1 := by
    calc (elimH A B E F).natDegree
        ≤ max (C F * A).natDegree (C E * B).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ 1 := max_le
          ((Polynomial.natDegree_C_mul_le F A).trans hA_deg)
          ((Polynomial.natDegree_C_mul_le E B).trans hB_deg.le)
  have hHe : (elimH A B E F).eval e = 0 := by
    rw [elimH_eval_ratio A B hF.ne', hQe, mul_zero]
  have hH_lin : ∀ r : ℝ, (elimH A B E F).eval r = (elimH A B E F).derivative.eval e * (r - e) := by
    intro r
    have hcoeff : elimH A B E F = C ((elimH A B E F).coeff 0) + C ((elimH A B E F).coeff 1) * X := by
      apply Polynomial.ext
      intro n
      rcases n with _ | _ | n
      · simp
      · simp
      · have hgt : (elimH A B E F).natDegree < n + 2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        simp
    have hder : (elimH A B E F).derivative.eval e = (elimH A B E F).coeff 1 := by
      conv_lhs => rw [hcoeff]
      simp
    have h0 : (elimH A B E F).coeff 0 + (elimH A B E F).coeff 1 * e = 0 := by
      have := hHe
      conv_lhs at this => rw [hcoeff]
      simpa using this
    rw [hder]
    conv_lhs => rw [hcoeff]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linarith
  obtain ⟨⟨s₁, r₁, z₁⟩, hsol₁, hr₁_ne⟩ := hreg_ex
  dsimp only at hr₁_ne
  have hr₁_pos : 0 < r₁ := hsol₁.2.1
  have hreg₁ := ratioSystem_regular_props hsol₁ (hD_pos r₁ hr₁_pos.le) hF hr₁_ne
  have hHder_neg : (elimH A B E F).derivative.eval e < 0 := by
    have hs₁_eq : s₁ = (E - r₁ * F) * D.eval r₁ / (r₁ * ((elimH A B E F).derivative.eval e * (r₁ - e))) := by
      rw [← hH_lin r₁]; exact hreg₁.2.2.2.1
    have hEF_eq : E - r₁ * F = -F * (r₁ - e) := by
      have hE_f : E = e * F := (div_mul_cancel₀ E hF.ne').symm
      rw [hE_f]; ring
    have hr₁_sub : r₁ - e ≠ 0 := sub_ne_zero.mpr hr₁_ne
    have hHder_ne : (elimH A B E F).derivative.eval e ≠ 0 := by
      intro h0
      have := hreg₁.2.1
      rw [hH_lin r₁, h0, zero_mul] at this
      exact this rfl
    have hs₁_simp : s₁ = -F * D.eval r₁ / (r₁ * (elimH A B E F).derivative.eval e) := by
      rw [hs₁_eq, hEF_eq]
      field_simp [hr₁_sub, hr₁_pos.ne', hHder_ne]
    have hnum_neg : -F * D.eval r₁ < 0 := by
      have hDr1 := hD_pos r₁ hr₁_pos.le; nlinarith
    have hden_neg : r₁ * (elimH A B E F).derivative.eval e < 0 := by
      by_contra hge
      have hge' : 0 ≤ r₁ * (elimH A B E F).derivative.eval e := not_lt.mp hge
      have hpos_d : 0 < r₁ * (elimH A B E F).derivative.eval e :=
        lt_of_le_of_ne hge' (mul_ne_zero hr₁_pos.ne' hHder_ne).symm
      have hs₁_le : s₁ < 0 := by rw [hs₁_simp]; exact div_neg_of_neg_of_pos hnum_neg hpos_d
      linarith [hsol₁.1]
    nlinarith
  have hQder_lt : (elimQ A B).derivative.eval e < -B.eval e := by
    have hQ_der : (elimQ A B).derivative.eval e =
        A.derivative.eval e - B.eval e - e * B.derivative.eval e := by
      simp [elimQ]; ring
    have hH_der : (elimH A B E F).derivative.eval e =
        F * ((elimQ A B).derivative.eval e + B.eval e) := by
      have hE_f : E = e * F := (div_mul_cancel₀ E hF.ne').symm
      simp only [elimH, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hQ_der, hE_f]
      ring
    nlinarith
  have hYfac_pos : 0 < -F * S * D.eval e / (z * s) * (elimQ A B).derivative.eval e -
      (e + 1) * e * F * (B.eval e) ^ 2 := by
    have hFz : F - z = e * z * s * B.eval e / D.eval e := by
      rw [hF_eq]; field_simp [hDe.ne']; ring
    have hS_gt : (e + 1) * (F - z) < S := by
      have hE_f : E = e * F := (div_mul_cancel₀ E hF.ne').symm
      have hterm : 0 < s * C_p.eval e / D.eval e := by positivity
      linarith
    have hbound : (e + 1) * e * F * (B.eval e) ^ 2 < F * S * D.eval e / (z * s) * B.eval e := by
      have h1 : (e + 1) * (e * z * s * B.eval e / D.eval e) < S := by rwa [← hFz]
      have h2 : (e + 1) * (e * z * s * B.eval e) < S * D.eval e := by
        have := mul_lt_mul_of_pos_right h1 hDe
        rwa [mul_div_assoc', div_mul_cancel₀ _ hDe.ne'] at this
      have h3 : (e + 1) * e * F * (B.eval e) ^ 2 * (z * s) < F * S * D.eval e * B.eval e := by
        have hFBe : 0 < F * B.eval e := mul_pos hF hBe
        nlinarith
      have hzs : 0 < z * s := mul_pos hz hs
      rw [div_mul_eq_mul_div, lt_div_iff₀ hzs]
      exact h3
    have hfac_pos : 0 < F * S * D.eval e / (z * s) := by positivity
    have h4 : F * S * D.eval e / (z * s) * B.eval e <
        -F * S * D.eval e / (z * s) * (elimQ A B).derivative.eval e := by
      have : F * S * D.eval e / (z * s) * B.eval e <
          F * S * D.eval e / (z * s) * (-(elimQ A B).derivative.eval e) :=
        mul_lt_mul_of_pos_left (by linarith) hfac_pos
      linarith [show -F * S * D.eval e / (z * s) * (elimQ A B).derivative.eval e =
        F * S * D.eval e / (z * s) * (-(elimQ A B).derivative.eval e) by ring]
    linarith
  rw [hfac.1, hfac.2]
  constructor
  · intro hdet
    have hX : 0 < F + e * z * s * (elimQ A B).derivative.eval e / D.eval e := by nlinarith
    exact mul_pos hX hYfac_pos
  · intro hPt
    have hX : 0 < F + e * z * s * (elimQ A B).derivative.eval e / D.eval e := by nlinarith
    exact mul_pos hX hMfac_pos

/-! ## 7. Sign-Alternation Exclusion for `m = 1`: At Most 2 States with `det(M_3) > 0` -/

/-- Pure real-number slot helper: if `ρ 0 < ρ 1 < ρ 2 < ρ 3` and
`(e - ρ 0) * (e - ρ 1) * (e - ρ 2) * (e - ρ 3) < 0`, then `e ∈ (ρ 0, ρ 1) ∪ (ρ 2, ρ 3)`. -/
private lemma four_roots_neg_slot {r0 r1 r2 r3 e : ℝ}
    (h01 : r0 < r1) (h12 : r1 < r2) (h23 : r2 < r3)
    (hneg : (e - r0) * (e - r1) * (e - r2) * (e - r3) < 0) :
    (r0 < e ∧ e < r1) ∨ (r2 < e ∧ e < r3) := by
  by_contra hnot
  push Not at hnot
  rcases le_or_gt e r0 with h0 | h0
  · have h1 : 0 ≤ (e - r0) * (e - r1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (e - r2) * (e - r3) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have : 0 ≤ ((e - r0) * (e - r1)) * ((e - r2) * (e - r3)) := mul_nonneg h1 h2
    linarith [show (e - r0) * (e - r1) * (e - r2) * (e - r3) =
      ((e - r0) * (e - r1)) * ((e - r2) * (e - r3)) by ring]
  · have h1 : r1 ≤ e := hnot.1 h0
    rcases le_or_gt e r2 with h2 | h2
    · have ha : 0 ≤ (e - r0) * (e - r1) := mul_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ (e - r2) * (e - r3) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have : 0 ≤ ((e - r0) * (e - r1)) * ((e - r2) * (e - r3)) := mul_nonneg ha hb
      linarith [show (e - r0) * (e - r1) * (e - r2) * (e - r3) =
        ((e - r0) * (e - r1)) * ((e - r2) * (e - r3)) by ring]
    · have h3 : r3 ≤ e := hnot.2 h2
      have ha : 0 ≤ (e - r0) * (e - r1) := mul_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ (e - r2) * (e - r3) := mul_nonneg (by linarith) (by linarith)
      have : 0 ≤ ((e - r0) * (e - r1)) * ((e - r2) * (e - r3)) := mul_nonneg ha hb
      linarith [show (e - r0) * (e - r1) * (e - r2) * (e - r3) =
        ((e - r0) * (e - r1)) * ((e - r2) * (e - r3)) by ring]

/-- Exceptional-fiber case (`Q(E/F) = 0`) of the `m = 1` sign-exclusion lemma. -/
private lemma ratioSystem_m1_exceptional_no_three_pos
    {D A B C_p : Polynomial ℝ} {S E F : ℝ}
    (hS : 0 < S) (hE : 0 < E) (hF : 0 < F)
    (hD_pos : ∀ r ≥ 0, 0 < D.eval r) (hA_pos : ∀ r ≥ 0, 0 < A.eval r)
    (hB_pos : ∀ r ≥ 0, 0 < B.eval r) (hC_pos : ∀ r ≥ 0, 0 < C_p.eval r)
    (hA_deg : A.natDegree ≤ 1) (hB_deg : B.natDegree = 1) (hC_deg : C_p.natDegree = 2)
    (hB_lead : 0 < B.leadingCoeff) (hC_lead : 0 < C_p.leadingCoeff)
    (hQe : (elimQ A B).eval (E / F) = 0)
    {p₁ p₂ p₃ : ℝ × ℝ × ℝ} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hp1 : p₁ ∈ RatioSystem D A B C_p S E F ∧ 0 < (ratioJacM3 D A B C_p p₁.1 p₁.2.1 p₁.2.2).det)
    (hp2 : p₂ ∈ RatioSystem D A B C_p S E F ∧ 0 < (ratioJacM3 D A B C_p p₂.1 p₂.2.1 p₂.2.2).det)
    (hp3 : p₃ ∈ RatioSystem D A B C_p S E F ∧ 0 < (ratioJacM3 D A B C_p p₃.1 p₃.2.1 p₃.2.2).det) :
    False := by
  set e := E / F
  have he : 0 < e := div_pos hE hF
  let T := RatioSystem D A B C_p S E F
  let T_pos := {p ∈ T | 0 < (ratioJacM3 D A B C_p p.1 p.2.1 p.2.2).det}
  have hP_props := elimP_degree_and_signs (m := 1) (S := S) hE hF
    (hA_pos 0 le_rfl) (hC_pos 0 le_rfl) hA_deg hB_deg hC_deg hB_lead hC_lead
  have hinj_reg : Set.InjOn (fun p : ℝ × ℝ × ℝ => p.2.1) {p ∈ T | p.2.1 ≠ e} := by
    rintro ⟨s₁, r₁, z₁⟩ ⟨h1, hne1⟩ ⟨s₂, r₂, z₂⟩ ⟨h2, hne2⟩ hr_eq
    dsimp only at hne1 hne2 hr_eq; subst hr_eq
    have hr1 := ratioSystem_regular_props h1 (hD_pos r₁ h1.2.1.le) hF hne1
    have hr2 := ratioSystem_regular_props h2 (hD_pos r₁ h2.2.1.le) hF hne2
    rw [hr1.2.2.2.1.trans hr2.2.2.2.1.symm, hr1.2.2.1.trans hr2.2.2.1.symm]
  have hdvd : (X - C e) ^ 2 ∣ elimP A B C_p S E F := sq_X_sub_dvd_elimP_of_elimQ_zero hF.ne' hQe
  obtain ⟨Ptilde, hP_eq, hPt_deg, hPt0, hPt_lead, _, _⟩ :=
    quotient_of_sq_dvd he hP_props.1 hP_props.2.2.2 hP_props.2.2.1 hdvd
  have hexc_le : {p ∈ T | p.2.1 = e}.Finite ∧ {p ∈ T | p.2.1 = e}.ncard ≤ 1 :=
    ratioSystem_exceptional_fiber_ncard_le_one (A := A) (S := S) hE hF
      (hD_pos e he.le) (hB_pos e he.le) (hC_pos e he.le)
  have hreg_bound : {p ∈ T | p.2.1 ≠ e}.Finite ∧ {p ∈ T | p.2.1 ≠ e}.ncard ≤ 2 := by
    have hmap : Set.MapsTo (fun p : ℝ × ℝ × ℝ => p.2.1) {p ∈ T | p.2.1 ≠ e}
        {r : ℝ | 0 < r ∧ Ptilde.IsRoot r} := by
      rintro ⟨s, r, z⟩ ⟨hsol, hne⟩
      have hr := ratioSystem_regular_props hsol (hD_pos r hsol.2.1.le) hF hne
      refine ⟨hsol.2.1, ?_⟩
      have hev : (r - e) ^ 2 * Ptilde.eval r = 0 := by
        have := hr.2.2.2.2; rw [Polynomial.IsRoot, hP_eq] at this; simpa using this
      exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hne))
    have hPt_bound := posRoots_ncard_le_of_odd_deg (p := Ptilde) ⟨1, hPt_deg⟩ hPt0 hPt_lead
    exact finite_and_ncard_le_of_injOn hinj_reg hmap hPt_bound.1 (by omega)
  have hex_split : ∃ pe pa pb : ℝ × ℝ × ℝ,
      pe ∈ T_pos ∧ pa ∈ T_pos ∧ pb ∈ T_pos ∧
      pe.2.1 = e ∧ pa.2.1 ≠ e ∧ pb.2.1 ≠ e ∧ pa.2.1 < pb.2.1 := by
    have hnot_all_reg : ¬ (p₁.2.1 ≠ e ∧ p₂.2.1 ≠ e ∧ p₃.2.1 ≠ e) := by
      rintro ⟨hn1, hn2, hn3⟩
      have hsub3 : ({p₁, p₂, p₃} : Set (ℝ × ℝ × ℝ)) ⊆ {p ∈ T | p.2.1 ≠ e} := by
        intro p hp; rcases hp with rfl | rfl | rfl
        · exact ⟨hp1.1, hn1⟩
        · exact ⟨hp2.1, hn2⟩
        · exact ⟨hp3.1, hn3⟩
      have h3 : ({p₁, p₂, p₃} : Set (ℝ × ℝ × ℝ)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
          Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
      have hle := Set.ncard_le_ncard hsub3 hreg_bound.1
      omega
    have hno_two_exc : ∀ {a b : ℝ × ℝ × ℝ}, a ∈ T → b ∈ T → a ≠ b →
        a.2.1 = e → b.2.1 = e → False := by
      intro a b ha hb hab hae hbe
      have hsub2 : ({a, b} : Set (ℝ × ℝ × ℝ)) ⊆ {p ∈ T | p.2.1 = e} := by
        intro p hp; rcases hp with rfl | rfl
        · exact ⟨ha, hae⟩
        · exact ⟨hb, hbe⟩
      have h2 : ({a, b} : Set (ℝ × ℝ × ℝ)).ncard = 2 := by
        rw [Set.ncard_insert_of_notMem (by simp [hab]), Set.ncard_singleton]
      have hle := Set.ncard_le_ncard hsub2 hexc_le.1
      have hle1 : {p ∈ T | p.2.1 = e}.ncard ≤ 1 := hexc_le.2
      omega
    have hpick : ∃ pe pa pb, pe ∈ T_pos ∧ pa ∈ T_pos ∧ pb ∈ T_pos ∧
        pe.2.1 = e ∧ pa.2.1 ≠ e ∧ pb.2.1 ≠ e ∧ pa ≠ pb := by
      by_cases h1e : p₁.2.1 = e
      · exact ⟨p₁, p₂, p₃, hp1, hp2, hp3, h1e,
          fun h => hno_two_exc hp1.1 hp2.1 h12 h1e h,
          fun h => hno_two_exc hp1.1 hp3.1 h13 h1e h, h23⟩
      · by_cases h2e : p₂.2.1 = e
        · exact ⟨p₂, p₁, p₃, hp2, hp1, hp3, h2e, h1e,
            fun h => hno_two_exc hp2.1 hp3.1 h23 h2e h, h13⟩
        · have h3e : p₃.2.1 = e := by tauto
          exact ⟨p₃, p₁, p₂, hp3, hp1, hp2, h3e, h1e, h2e, h12⟩
    rcases hpick with ⟨pe, pa, pb, hpe, hpa, hpb, hpe_eq, hpa_ne, hpb_ne, hpab⟩
    have hrne : pa.2.1 ≠ pb.2.1 := fun h => hpab (hinj_reg ⟨hpa.1, hpa_ne⟩ ⟨hpb.1, hpb_ne⟩ h)
    rcases lt_or_gt_of_ne hrne with hlt | hgt'
    · exact ⟨pe, pa, pb, hpe, hpa, hpb, hpe_eq, hpa_ne, hpb_ne, hlt⟩
    · exact ⟨pe, pb, pa, hpe, hpb, hpa, hpe_eq, hpb_ne, hpa_ne, hgt'⟩
  rcases hex_split with ⟨⟨se, re, ze⟩, ⟨sa, ra, za⟩, ⟨sb, rb, zb⟩,
    hpe, hpa, hpb, hre_eq, hra_ne, hrb_ne, hrab⟩
  dsimp only at hre_eq hra_ne hrb_ne hrab
  subst hre_eq
  let ρ : Fin 2 → ℝ := ![ra, rb]
  have hρ_mono : StrictMono ρ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; exact hrab
  have hρ_pos : ∀ i, 0 < ρ i := by
    intro i; fin_cases i; exact hpa.1.2.1; exact hpb.1.2.1
  have hρ_root : ∀ i, Ptilde.IsRoot (ρ i) := by
    intro i; fin_cases i
    · have hr := ratioSystem_regular_props hpa.1 (hD_pos ra hpa.1.2.1.le) hF hra_ne
      have hev : (ra - e) ^ 2 * Ptilde.eval ra = 0 := by
        have := hr.2.2.2.2; rw [Polynomial.IsRoot, hP_eq] at this; simpa using this
      exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hra_ne))
    · have hr := ratioSystem_regular_props hpb.1 (hD_pos rb hpb.1.2.1.le) hF hrb_ne
      have hev : (rb - e) ^ 2 * Ptilde.eval rb = 0 := by
        have := hr.2.2.2.2; rw [Polynomial.IsRoot, hP_eq] at this; simpa using this
      exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hrb_ne))
  obtain ⟨q, hq_eq, hq_pos⟩ :=
    odd_deg_max_pos_roots_factor (k := 1) hPt_deg hPt0 hPt_lead hρ_mono hρ_pos hρ_root
  have hPt_da : Ptilde.derivative.eval ra < 0 := by
    have h := derivative_eval_prod_X_sub_C_mul ρ q 0
    rw [← hq_eq] at h
    have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [her, Finset.prod_singleton] at h
    change Ptilde.derivative.eval ra = (ra - rb) * q.eval ra at h
    exact h ▸ mul_neg_of_neg_of_pos (by linarith) (hq_pos ra hpa.1.2.1.le)
  have hPt_db : 0 < Ptilde.derivative.eval rb := by
    have h := derivative_eval_prod_X_sub_C_mul ρ q 1
    rw [← hq_eq] at h
    have her : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [her, Finset.prod_singleton] at h
    change Ptilde.derivative.eval rb = (rb - ra) * q.eval rb at h
    exact h ▸ mul_pos (by linarith) (hq_pos rb hpb.1.2.1.le)
  have hP_da : (elimP A B C_p S E F).derivative.eval ra < 0 := by
    have hPt_a : Ptilde.eval ra = 0 := hρ_root 0
    have hd : (elimP A B C_p S E F).derivative.eval ra = (ra - e) ^ 2 * Ptilde.derivative.eval ra := by
      rw [hP_eq, Polynomial.derivative_mul]; simp [hPt_a]
    rw [hd]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hra_ne)) hPt_da
  have hP_db : 0 < (elimP A B C_p S E F).derivative.eval rb := by
    have hPt_b : Ptilde.eval rb = 0 := hρ_root 1
    have hd : (elimP A B C_p S E F).derivative.eval rb = (rb - e) ^ 2 * Ptilde.derivative.eval rb := by
      rw [hP_eq, Polynomial.derivative_mul]; simp [hPt_b]
    rw [hd]; exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hrb_ne)) hPt_db
  have ha_sign : (E - ra * F) * (elimP A B C_p S E F).derivative.eval ra < 0 :=
    (det_ratioJacM3_pos_iff_regular hpa.1 (hD_pos ra hpa.1.2.1.le) hF hra_ne).mp hpa.2
  have hb_sign : (E - rb * F) * (elimP A B C_p S E F).derivative.eval rb < 0 :=
    (det_ratioJacM3_pos_iff_regular hpb.1 (hD_pos rb hpb.1.2.1.le) hF hrb_ne).mp hpb.2
  have he_sign : 0 < Ptilde.eval e :=
    (det_ratioJacM3_pos_iff_exceptional_m1 hS hE hF hD_pos hB_pos hC_pos hA_deg hB_deg
      hpe.1 hQe hP_eq ⟨(sa, ra, za), hpa.1, hra_ne⟩).mp hpe.2
  have hra_lt : ra < e := by
    have : 0 < E - ra * F := by nlinarith
    exact (lt_div_iff₀ hF).mpr (by linarith)
  have he_lt_rb : e < rb := by
    have : E - rb * F < 0 := by nlinarith
    exact (div_lt_iff₀ hF).mpr (by linarith)
  have hPt_e_neg : Ptilde.eval e < 0 := by
    rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_prod]
    have hprod : (∏ i : Fin 2, (X - C (ρ i)).eval e) = (e - ra) * (e - rb) := by
      simp [Fin.prod_univ_two, ρ]
    rw [hprod]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (hq_pos e he.le)
  linarith

/-- Regular case (`Q(E/F) ≠ 0`) of the `m = 1` sign-exclusion lemma. -/
private lemma ratioSystem_m1_regular_no_three_pos
    {D A B C_p : Polynomial ℝ} {S E F : ℝ}
    (hS : 0 < S) (hE : 0 < E) (hF : 0 < F)
    (hD_pos : ∀ r ≥ 0, 0 < D.eval r) (hA_pos : ∀ r ≥ 0, 0 < A.eval r)
    (hB_pos : ∀ r ≥ 0, 0 < B.eval r) (hC_pos : ∀ r ≥ 0, 0 < C_p.eval r)
    (hA_deg : A.natDegree ≤ 1) (hB_deg : B.natDegree = 1) (hC_deg : C_p.natDegree = 2)
    (hB_lead : 0 < B.leadingCoeff) (hC_lead : 0 < C_p.leadingCoeff)
    (hQe : (elimQ A B).eval (E / F) ≠ 0)
    {p₁ p₂ p₃ : ℝ × ℝ × ℝ} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hp1 : p₁ ∈ RatioSystem D A B C_p S E F ∧ 0 < (ratioJacM3 D A B C_p p₁.1 p₁.2.1 p₁.2.2).det)
    (hp2 : p₂ ∈ RatioSystem D A B C_p S E F ∧ 0 < (ratioJacM3 D A B C_p p₂.1 p₂.2.1 p₂.2.2).det)
    (hp3 : p₃ ∈ RatioSystem D A B C_p S E F ∧ 0 < (ratioJacM3 D A B C_p p₃.1 p₃.2.1 p₃.2.2).det) :
    False := by
  set e := E / F
  have he : 0 < e := div_pos hE hF
  let T := RatioSystem D A B C_p S E F
  have hP_props := elimP_degree_and_signs (m := 1) (S := S) hE hF
    (hA_pos 0 le_rfl) (hC_pos 0 le_rfl) hA_deg hB_deg hC_deg hB_lead hC_lead
  have hinj_reg : Set.InjOn (fun p : ℝ × ℝ × ℝ => p.2.1) {p ∈ T | p.2.1 ≠ e} := by
    rintro ⟨s₁, r₁, z₁⟩ ⟨h1, hne1⟩ ⟨s₂, r₂, z₂⟩ ⟨h2, hne2⟩ hr_eq
    dsimp only at hne1 hne2 hr_eq; subst hr_eq
    have hr1 := ratioSystem_regular_props h1 (hD_pos r₁ h1.2.1.le) hF hne1
    have hr2 := ratioSystem_regular_props h2 (hD_pos r₁ h2.2.1.le) hF hne2
    rw [hr1.2.2.2.1.trans hr2.2.2.2.1.symm, hr1.2.2.1.trans hr2.2.2.1.symm]
  have hne1 : p₁.2.1 ≠ e := ratioSystem_ne_ratio_of_elimQ_ne_zero hE hF (hD_pos e he.le) hQe hp1.1
  have hne2 : p₂.2.1 ≠ e := ratioSystem_ne_ratio_of_elimQ_ne_zero hE hF (hD_pos e he.le) hQe hp2.1
  have hne3 : p₃.2.1 ≠ e := ratioSystem_ne_ratio_of_elimQ_ne_zero hE hF (hD_pos e he.le) hQe hp3.1
  have hr12 : p₁.2.1 ≠ p₂.2.1 := fun h => h12 (hinj_reg ⟨hp1.1, hne1⟩ ⟨hp2.1, hne2⟩ h)
  have hr13 : p₁.2.1 ≠ p₃.2.1 := fun h => h13 (hinj_reg ⟨hp1.1, hne1⟩ ⟨hp3.1, hne3⟩ h)
  have hr23 : p₂.2.1 ≠ p₃.2.1 := fun h => h23 (hinj_reg ⟨hp2.1, hne2⟩ ⟨hp3.1, hne3⟩ h)
  have hPe : (elimP A B C_p S E F).eval e < 0 := by
    rw [elimP_eval_ratio A B C_p S E hF.ne']
    have hQ2 : 0 < ((elimQ A B).eval e) ^ 2 := sq_pos_of_ne_zero hQe
    nlinarith [mul_pos (mul_pos he hF) hS]
  have hHe_ne : (elimH A B E F).eval e ≠ 0 := by
    rw [elimH_eval_ratio A B hF.ne']; exact mul_ne_zero hF.ne' hQe
  have hbad_data : ∃ r_bad : ℝ, 0 < r_bad ∧ (elimP A B C_p S E F).IsRoot r_bad ∧
      r_bad ≠ p₁.2.1 ∧ r_bad ≠ p₂.2.1 ∧ r_bad ≠ p₃.2.1 ∧
      ((e < r_bad ∧ ∀ p ∈ ({p₁, p₂, p₃} : Finset (ℝ × ℝ × ℝ)), ¬ (e < p.2.1 ∧ p.2.1 < r_bad)) ∨
       (r_bad < e ∧ ∀ p ∈ ({p₁, p₂, p₃} : Finset (ℝ × ℝ × ℝ)), ¬ (r_bad < p.2.1 ∧ p.2.1 < e))) := by
    rcases lt_or_gt_of_ne hHe_ne with hHe_neg | hHe_pos
    · have hPH : ∀ h, 0 < h → h < e → (elimH A B E F).IsRoot h → 0 < (elimP A B C_p S E F).eval h := by
        intro h hh0 hhe hhroot
        rw [elimP_eval_of_elimH_zero A B C_p S E F h hF.ne' hhroot]
        have hsq : 0 < (e - h) ^ 2 := sq_pos_of_pos (by linarith)
        have hCh := hC_pos h hh0.le; have hBh := hB_pos h hh0.le; positivity
      obtain ⟨a, ha0, _, hH_neg, r_bad, hr_Ioo, hr_root⟩ :=
        exists_inadmissible_interval_left he hHe_neg hP_props.2.2.2 hPe hPH
      have hno_adm : ∀ p ∈ T, ¬ (a < p.2.1 ∧ p.2.1 < e) := by
        intro p hp ⟨hap, hpe⟩
        have hne := ratioSystem_ne_ratio_of_elimQ_ne_zero hE hF (hD_pos e he.le) hQe hp
        have hreg := ratioSystem_regular_props hp (hD_pos p.2.1 hp.2.1.le) hF hne
        have hHp : (elimH A B E F).eval p.2.1 < 0 := hH_neg p.2.1 ⟨hap, hpe⟩
        have hEF : 0 < E - p.2.1 * F := by linarith [(lt_div_iff₀ hF).mp hpe]
        have hneg : (E - p.2.1 * F) * D.eval p.2.1 / (p.2.1 * (elimH A B E F).eval p.2.1) < 0 :=
          div_neg_of_pos_of_neg (mul_pos hEF (hD_pos p.2.1 hp.2.1.le))
            (mul_neg_of_pos_of_neg hp.2.1 hHp)
        linarith [hp.1, hreg.2.2.2.1]
      refine ⟨r_bad, lt_of_le_of_lt ha0 hr_Ioo.1, hr_root,
        fun h => hno_adm p₁ hp1.1 (h ▸ hr_Ioo),
        fun h => hno_adm p₂ hp2.1 (h ▸ hr_Ioo),
        fun h => hno_adm p₃ hp3.1 (h ▸ hr_Ioo),
        Or.inr ⟨hr_Ioo.2, fun p hp ⟨hrp, hpe⟩ => ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hno_adm _ hp1.1 ⟨lt_trans hr_Ioo.1 hrp, hpe⟩
      · exact hno_adm _ hp2.1 ⟨lt_trans hr_Ioo.1 hrp, hpe⟩
      · exact hno_adm _ hp3.1 ⟨lt_trans hr_Ioo.1 hrp, hpe⟩
    · have hPH : ∀ h > e, (elimH A B E F).IsRoot h → 0 < (elimP A B C_p S E F).eval h := by
        intro h hhe hhroot
        have hh0 : 0 < h := lt_trans he hhe
        rw [elimP_eval_of_elimH_zero A B C_p S E F h hF.ne' hhroot]
        have hsq : 0 < (e - h) ^ 2 := sq_pos_of_ne_zero (by linarith)
        have hCh := hC_pos h hh0.le; have hBh := hB_pos h hh0.le; positivity
      obtain ⟨b, _, hH_pos, r_bad, hr_Ioo, hr_root⟩ :=
        exists_inadmissible_interval_right hHe_pos hPe hP_props.2.2.1 hPH
      have hno_adm : ∀ p ∈ T, ¬ (e < p.2.1 ∧ p.2.1 < b) := by
        intro p hp ⟨hep, hpb⟩
        have hne := ratioSystem_ne_ratio_of_elimQ_ne_zero hE hF (hD_pos e he.le) hQe hp
        have hreg := ratioSystem_regular_props hp (hD_pos p.2.1 hp.2.1.le) hF hne
        have hHp : 0 < (elimH A B E F).eval p.2.1 := hH_pos p.2.1 ⟨hep, hpb⟩
        have hEF : E - p.2.1 * F < 0 := by linarith [(div_lt_iff₀ hF).mp hep]
        have hneg : (E - p.2.1 * F) * D.eval p.2.1 / (p.2.1 * (elimH A B E F).eval p.2.1) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hEF (hD_pos p.2.1 hp.2.1.le))
            (mul_pos hp.2.1 hHp)
        linarith [hp.1, hreg.2.2.2.1]
      refine ⟨r_bad, lt_trans he hr_Ioo.1, hr_root,
        fun h => hno_adm p₁ hp1.1 (h ▸ hr_Ioo),
        fun h => hno_adm p₂ hp2.1 (h ▸ hr_Ioo),
        fun h => hno_adm p₃ hp3.1 (h ▸ hr_Ioo),
        Or.inl ⟨hr_Ioo.1, fun p hp ⟨hep, hpr⟩ => ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hno_adm _ hp1.1 ⟨hep, lt_trans hpr hr_Ioo.2⟩
      · exact hno_adm _ hp2.1 ⟨hep, lt_trans hpr hr_Ioo.2⟩
      · exact hno_adm _ hp3.1 ⟨hep, lt_trans hpr hr_Ioo.2⟩
  rcases hbad_data with ⟨r_bad, hbad_pos, hbad_root, hbad1, hbad2, hbad3, hbad_pos_rel⟩
  let F4 : Finset ℝ := {p₁.2.1, p₂.2.1, p₃.2.1, r_bad}
  have hF4_card : F4.card = 4 := by
    simp [F4, hr12, hr13, hr23, hbad1.symm, hbad2.symm, hbad3.symm]
  let ρ : Fin 4 → ℝ := F4.orderEmbOfFin hF4_card
  have hρ_mono : StrictMono ρ := (F4.orderEmbOfFin hF4_card).strictMono
  have hρ_mem : ∀ i, ρ i ∈ F4 := fun i => F4.orderEmbOfFin_mem hF4_card i
  have hρ_pos : ∀ i, 0 < ρ i := by
    intro i; have hm := hρ_mem i
    simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · rw [h]; exact hp1.1.2.1
    · rw [h]; exact hp2.1.2.1
    · rw [h]; exact hp3.1.2.1
    · rw [h]; exact hbad_pos
  have hρ_root : ∀ i, (elimP A B C_p S E F).IsRoot (ρ i) := by
    intro i; have hm := hρ_mem i
    simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · rw [h]; exact (ratioSystem_regular_props hp1.1 (hD_pos _ hp1.1.2.1.le) hF hne1).2.2.2.2
    · rw [h]; exact (ratioSystem_regular_props hp2.1 (hD_pos _ hp2.1.2.1.le) hF hne2).2.2.2.2
    · rw [h]; exact (ratioSystem_regular_props hp3.1 (hD_pos _ hp3.1.2.1.le) hF hne3).2.2.2.2
    · rw [h]; exact hbad_root
  obtain ⟨q, hq_eq, hq_pos⟩ :=
    odd_deg_max_pos_roots_factor (k := 2) hP_props.1 hP_props.2.2.2 hP_props.2.2.1
      hρ_mono hρ_pos hρ_root
  have h01 : ρ 0 < ρ 1 := hρ_mono (by decide : (0 : Fin 4) < 1)
  have h12' : ρ 1 < ρ 2 := hρ_mono (by decide : (1 : Fin 4) < 2)
  have h23' : ρ 2 < ρ 3 := hρ_mono (by decide : (2 : Fin 4) < 3)
  have hPd1 : 0 < (elimP A B C_p S E F).derivative.eval (ρ 1) := by
    have h := derivative_eval_prod_X_sub_C_mul ρ q 1
    rw [← hq_eq] at h
    have her : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
    rw [her] at h
    simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton] at h
    rw [h]
    exact mul_pos (mul_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
      (hq_pos (ρ 1) (hρ_pos 1).le)
  have hPd2 : (elimP A B C_p S E F).derivative.eval (ρ 2) < 0 := by
    have h := derivative_eval_prod_X_sub_C_mul ρ q 2
    rw [← hq_eq] at h
    have her : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
    rw [her] at h
    simp only [Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton] at h
    rw [h]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg (by linarith) (by linarith)))
      (hq_pos (ρ 2) (hρ_pos 2).le)
  have hadm_sign : ∀ i : Fin 4, ρ i ≠ r_bad →
      (E - ρ i * F) * (elimP A B C_p S E F).derivative.eval (ρ i) < 0 := by
    intro i hne_bad; have hm := hρ_mem i
    simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · rw [h]; exact (det_ratioJacM3_pos_iff_regular hp1.1 (hD_pos _ hp1.1.2.1.le) hF hne1).mp hp1.2
    · rw [h]; exact (det_ratioJacM3_pos_iff_regular hp2.1 (hD_pos _ hp2.1.2.1.le) hF hne2).mp hp2.2
    · rw [h]; exact (det_ratioJacM3_pos_iff_regular hp3.1 (hD_pos _ hp3.1.2.1.le) hF hne3).mp hp3.2
    · exact absurd h hne_bad
  have hadm_in_set : ∀ i : Fin 4, ρ i ≠ r_bad →
      ∃ p ∈ ({p₁, p₂, p₃} : Finset (ℝ × ℝ × ℝ)), p.2.1 = ρ i := by
    intro i hne_bad; have hm := hρ_mem i
    simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact ⟨p₁, by simp, h.symm⟩
    · exact ⟨p₂, by simp, h.symm⟩
    · exact ⟨p₃, by simp, h.symm⟩
    · exact absurd h hne_bad
  have hprod_neg : (e - ρ 0) * (e - ρ 1) * (e - ρ 2) * (e - ρ 3) < 0 := by
    have hPe' : ((e - ρ 0) * (e - ρ 1) * (e - ρ 2) * (e - ρ 3)) * q.eval e < 0 := by
      have h := hPe
      rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_prod] at h
      have hp4 : (∏ i : Fin 4, (X - C (ρ i)).eval e) =
          (e - ρ 0) * (e - ρ 1) * (e - ρ 2) * (e - ρ 3) := by
        simp [Fin.prod_univ_four]
      rwa [hp4] at h
    have hqe := hq_pos e he.le
    by_contra hge
    have : 0 ≤ ((e - ρ 0) * (e - ρ 1) * (e - ρ 2) * (e - ρ 3)) * q.eval e :=
      mul_nonneg (not_lt.mp hge) hqe.le
    linarith
  rcases four_roots_neg_slot h01 h12' h23' hprod_neg with ⟨_, he1⟩ | ⟨he2, _⟩
  · have hne2_bad : ρ 2 ≠ r_bad := by
      intro h2b
      rcases hbad_pos_rel with ⟨_, hno_between⟩ | ⟨hbad_lt, _⟩
      · have h1_ne_bad : ρ 1 ≠ r_bad := by linarith
        obtain ⟨p, hp_mem, hp_eq⟩ := hadm_in_set 1 h1_ne_bad
        exact hno_between p hp_mem ⟨hp_eq ▸ he1, by linarith⟩
      · linarith
    have hs2 := hadm_sign 2 hne2_bad
    have hEF2 : E - ρ 2 * F < 0 := by
      have : e < ρ 2 := by linarith
      linarith [(div_lt_iff₀ hF).mp this]
    have : 0 < (E - ρ 2 * F) * (elimP A B C_p S E F).derivative.eval (ρ 2) :=
      mul_pos_of_neg_of_neg hEF2 hPd2
    linarith
  · have hne1_bad : ρ 1 ≠ r_bad := by
      intro h1b
      rcases hbad_pos_rel with ⟨hbad_gt, _⟩ | ⟨_, hno_between⟩
      · linarith
      · have h2_ne_bad : ρ 2 ≠ r_bad := by linarith
        obtain ⟨p, hp_mem, hp_eq⟩ := hadm_in_set 2 h2_ne_bad
        exact hno_between p hp_mem ⟨by linarith, hp_eq ▸ he2⟩
    have hs1 := hadm_sign 1 hne1_bad
    have hEF1 : 0 < E - ρ 1 * F := by
      have : ρ 1 < e := by linarith
      linarith [(lt_div_iff₀ hF).mp this]
    have : 0 < (E - ρ 1 * F) * (elimP A B C_p S E F).derivative.eval (ρ 1) :=
      mul_pos hEF1 hPd1
    linarith

/-- For any `m = 1` polynomial-ratio system (1), at most 2 distinct positive solutions can
satisfy `0 < (ratioJacM3 D A B C_p s r z).det`. -/
theorem ratioSystem_m1_at_most_two_pos_detM3
    (D A B C_p : Polynomial ℝ) (S E F : ℝ)
    (hS : 0 < S) (hE : 0 < E) (hF : 0 < F)
    (hD_pos : ∀ r ≥ 0, 0 < D.eval r)
    (hA_pos : ∀ r ≥ 0, 0 < A.eval r)
    (hB_pos : ∀ r ≥ 0, 0 < B.eval r)
    (hC_pos : ∀ r ≥ 0, 0 < C_p.eval r)
    (hA_deg : A.natDegree ≤ 1)
    (hB_deg : B.natDegree = 1)
    (hC_deg : C_p.natDegree = 2)
    (hB_lead : 0 < B.leadingCoeff)
    (hC_lead : 0 < C_p.leadingCoeff) :
    let T := RatioSystem D A B C_p S E F
    let T_pos := {p ∈ T | 0 < (ratioJacM3 D A B C_p p.1 p.2.1 p.2.2).det}
    T_pos.Finite ∧ T_pos.ncard ≤ 2 := by
  intro T T_pos
  have hT := erk_ratio_system_upper_bound 1 D A B C_p S E F hS hE hF
    hD_pos hA_pos hB_pos hC_pos hA_deg hB_deg hC_deg hB_lead hC_lead
  have hsub : T_pos ⊆ T := fun _ hp => hp.1
  have hfin : T_pos.Finite := hT.1.subset hsub
  refine ⟨hfin, ?_⟩
  by_contra hgt
  have hcard3 : T_pos.ncard = 3 := by
    have hle : T_pos.ncard ≤ 3 := (Set.ncard_le_ncard hsub hT.1).trans hT.2
    omega
  have hfinset_card : hfin.toFinset.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card T_pos hfin, hcard3]
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hfinset_card
  have hp1 : p₁ ∈ T_pos := (hfin.mem_toFinset).mp (by rw [hset]; simp)
  have hp2 : p₂ ∈ T_pos := (hfin.mem_toFinset).mp (by rw [hset]; simp)
  have hp3 : p₃ ∈ T_pos := (hfin.mem_toFinset).mp (by rw [hset]; simp)
  by_cases hQe : (elimQ A B).eval (E / F) = 0
  · exact ratioSystem_m1_exceptional_no_three_pos hS hE hF hD_pos hA_pos hB_pos hC_pos
      hA_deg hB_deg hC_deg hB_lead hC_lead hQe h12 h13 h23 hp1 hp2 hp3
  · exact ratioSystem_m1_regular_no_three_pos hS hE hF hD_pos hA_pos hB_pos hC_pos
      hA_deg hB_deg hC_deg hB_lead hC_lead hQe h12 h13 h23 hp1 hp2 hp3

/-! ## 8. Headline Exponential-Stability Theorems -/

/-- For any `IsCorePos` ERK network with `l_on = 0`, every stoichiometric compatibility class
`(S, E, F)` has at most 2 exponentially stable positive steady states. -/
theorem erk_core_no_lon_at_most_two_stable {R : ErkRates} (h : R.IsCorePos) (hlon : R.lon = 0)
    (S E F : ℝ) :
    let X_stab := erkExpStableSteadyStates R S E F
    X_stab.Finite ∧ X_stab.ncard ≤ 2 := by
  intro X_stab
  by_cases htot : 0 < S ∧ 0 < E ∧ 0 < F
  · rcases htot with ⟨hS, hE, hF⟩
    let a := R.toEffParams h
    have ha6 : a.a6 = 0 := by simp [a, ErkRates.toEffParams, hlon]
    have hprops := ratioPolys_props_m1 a ha6
    have hbound := ratioSystem_m1_at_most_two_pos_detM3
      (ratioD a) (ratioA a) (ratioB a) (ratioC a) S E F hS hE hF
      hprops.1 hprops.2.1 hprops.2.2.1 hprops.2.2.2.1
      hprops.2.2.2.2.1 hprops.2.2.2.2.2.1 hprops.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.2
    have hbij := erk_ratio_bijOn h S E F
    refine finite_and_ncard_le_of_injOn (hbij.injOn.mono fun _ hx => hx.1) ?_ hbound.1 hbound.2
    intro x ⟨hx_ss, hx_stab⟩
    have hmem : (x 0, x 1 / x 2, x 2) ∈
        RatioSystem (ratioD a) (ratioA a) (ratioB a) (ratioC a) S E F :=
      hbij.mapsTo hx_ss
    refine ⟨hmem, ?_⟩
    have hrec : x = reconstructSpecies a (x 0) (x 1 / x 2) (x 2) :=
      eq_reconstructSpecies_of_effective hx_ss.1 ((erkVectorField_zero_iff_effective h x).mp hx_ss.2.1)
    have hdet_red : (erkReducedJacobian R x).det < 0 :=
      det_erkReducedJacobian_neg_of_isExpStable hx_stab
    have hdet_R : (erkJacR R x).det < 0 :=
      det_erkJacR_neg h (hx_ss.1 1) (hx_ss.1 2)
    have hschur := det_erkReducedJacobian_mul_z_eq h hlon (s := x 0)
      (div_pos (hx_ss.1 1) (hx_ss.1 2)) (hx_ss.1 2)
    dsimp only at hschur
    rw [← hrec] at hschur
    have hz : 0 < x 2 := hx_ss.1 2
    nlinarith
  · have hempty : X_stab = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      exact htot (totals_pos_of_mem_erkPosSteadyStates hx.1)
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩

/-- Minimally bistable ERK subnetwork (COST 2021): at most 2 exponentially stable positive
steady states in every stoichiometric compatibility class. -/
theorem minimal_erk_at_most_two_stable {R : ErkRates} (h : R.IsMinimal) (S E F : ℝ) :
    let X_stab := erkExpStableSteadyStates R S E F
    X_stab.Finite ∧ X_stab.ncard ≤ 2 :=
  erk_core_no_lon_at_most_two_stable h.toIsCorePos h.hlon_zero S E F

/-- Full ERK network with `l_on = 0`: at most 2 exponentially stable positive steady states
in every stoichiometric compatibility class. -/
theorem full_erk_no_lon_at_most_two_stable {R : ErkRates} (h : R.IsFullNoLon) (S E F : ℝ) :
    let X_stab := erkExpStableSteadyStates R S E F
    X_stab.Finite ∧ X_stab.ncard ≤ 2 :=
  erk_core_no_lon_at_most_two_stable h.toCorePos h.hlon_zero S E F

/-- **Theorem 2 (`k_on = 0` Exponential Stability Bound, Conjecture 5.10):**
Every stoichiometric compatibility class `(S, E, F)` of the full ERK network with `k_on = 0`
has at most 2 exponentially stable positive steady states (proved unconditionally from the
literal 12-species mass-action ODE Jacobian). -/
theorem full_erk_no_kon_at_most_two_stable {R : ErkRates} (h : R.IsFullNoKon) (S E F : ℝ) :
    let X_stab := erkExpStableSteadyStates R S E F
    X_stab.Finite ∧ X_stab.ncard ≤ 2 := by
  have hswap := full_erk_no_lon_at_most_two_stable (swapRates_isFullNoLon_of_isFullNoKon h) S F E
  have hbij := erkPosSteadyStates_swap_bijOn R S E F
  refine finite_and_ncard_le_of_injOn (hbij.injOn.mono fun _ hx => hx.1) ?_ hswap.1 hswap.2
  intro x ⟨hx_ss, hx_stab⟩
  exact ⟨hbij.mapsTo hx_ss, (isExpStable_swap R x).mp hx_stab⟩

end ConradiErk
