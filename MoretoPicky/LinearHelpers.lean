module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.LinearCombination

/-!
# Cube Roots of Unity and Kronecker Product Matrix Helpers

Provides:
- Explicit primitive cube root of unity `ω3 = -1/2 + (√3/2) i ∈ ℂ` and `ω3Pow : ZMod 3 → ℂ`
  with exact additive/multiplicative, conjugation, and orthogonality identities.
- Kronecker product `kronMat` of finite complex matrices with multiplicativity and trace
  factorization (`trace_kronMat`), plus `kronHom` and `conjMatHom` for matrix representations.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace MoretoPicky

/-! ### 1. Primitive Cube Root of Unity `ω3` -/

/-- The primitive cube root of unity `ω = -1/2 + (√3 / 2) i ∈ ℂ`. -/
def ω3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem ω3_sq_add : ω3 ^ 2 + ω3 + 1 = 0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [ω3, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith
  · simp only [ω3, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

theorem ω3_cube : ω3 ^ 3 = 1 := by
  linear_combination (ω3 - 1) * ω3_sq_add

theorem ω3_ne_one : ω3 ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num [ω3] at this

theorem ω3_ne_zero : ω3 ≠ 0 := by
  intro h
  have := ω3_cube
  rw [h] at this
  norm_num at this

theorem ω3_conj : starRingEnd ℂ ω3 = ω3 ^ 2 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [ω3, sq, Complex.conj_re, Complex.mul_re]
    nlinarith
  · simp only [ω3, sq, Complex.conj_im, Complex.mul_im]
    ring

theorem ω3_sub_sq_sq : (ω3 - ω3 ^ 2) ^ 2 = -3 := by
  have h1 := ω3_sq_add
  have h2 := ω3_cube
  linear_combination h1 + (ω3 - 2) * h2

theorem ω3_sub_sq_ne_zero : ω3 - ω3 ^ 2 ≠ 0 := by
  intro h
  have h0 := ω3_sub_sq_sq
  rw [h] at h0
  norm_num at h0

theorem zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a; decide

/-- The homomorphism `k ↦ ω^k` from `(ZMod 3, +)` to `(ℂ, *)`. -/
def ω3Pow (k : ZMod 3) : ℂ :=
  if k = 0 then 1 else if k = 1 then ω3 else ω3 ^ 2

@[simp] theorem ω3Pow_zero : ω3Pow 0 = 1 := by simp [ω3Pow]
@[simp] theorem ω3Pow_one : ω3Pow 1 = ω3 := by simp [ω3Pow]
@[simp] theorem ω3Pow_two : ω3Pow 2 = ω3 ^ 2 := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [ω3Pow, h20, h21]

theorem ω3Pow_ne_zero (a : ZMod 3) : ω3Pow a ≠ 0 := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · simp
  · simp [ω3_ne_zero]
  · simp [ω3_ne_zero]

theorem ω3Pow_add (a b : ZMod 3) : ω3Pow (a + b) = ω3Pow a * ω3Pow b := by
  have hc := ω3_cube
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · rw [show (1 : ZMod 3) + 1 = 2 by decide]; simp [sq]
  · rw [show (1 : ZMod 3) + 2 = 0 by decide]; simp; linear_combination -hc
  · simp
  · rw [show (2 : ZMod 3) + 1 = 0 by decide]; simp; linear_combination -hc
  · rw [show (2 : ZMod 3) + 2 = 1 by decide]; simp; linear_combination -ω3 * hc

theorem ω3Pow_neg (a : ZMod 3) : ω3Pow (-a) = (ω3Pow a)⁻¹ := by
  have h := ω3Pow_add a (-a)
  rw [add_neg_cancel, ω3Pow_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem ω3Pow_conj (a : ZMod 3) : starRingEnd ℂ (ω3Pow a) = ω3Pow (-a) := by
  have hc := ω3_conj
  have h3 := ω3_cube
  rcases zmod3_cases a with rfl | rfl | rfl
  · simp
  · rw [show -(1 : ZMod 3) = 2 by decide, ω3Pow_one, ω3Pow_two, hc]
  · rw [show -(2 : ZMod 3) = 1 by decide, ω3Pow_two, ω3Pow_one, map_pow, hc]
    linear_combination ω3 * h3

theorem ω3Pow_mul_neg (a : ZMod 3) : ω3Pow a * ω3Pow (-a) = 1 := by
  rw [← ω3Pow_add, add_neg_cancel, ω3Pow_zero]

theorem sum_ω3Pow (a : ZMod 3) :
    ∑ k : ZMod 3, ω3Pow (a * k) = if a = 0 then 3 else 0 := by
  have hsum : (1 : ℂ) + ω3 + ω3 ^ 2 = 0 := by linear_combination ω3_sq_add
  have h3sum : ∀ f : ZMod 3 → ℂ, ∑ k : ZMod 3, f k = f 0 + f 1 + f 2 := fun f =>
    Fin.sum_univ_three f
  rw [h3sum]
  rcases zmod3_cases a with rfl | rfl | rfl
  · simp; norm_num
  · have hne : (1 : ZMod 3) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, one_mul, ω3Pow_zero, ω3Pow_one, ω3Pow_two]
    exact hsum
  · have hne : (2 : ZMod 3) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, mul_zero, mul_one, show (2 : ZMod 3) * 2 = 1 by decide,
      ω3Pow_zero, ω3Pow_one, ω3Pow_two]
    linear_combination hsum

/-! ### 2. Kronecker Products of Finite Complex Matrices -/

/-- Kronecker product of two complex matrices. -/
def kronMat {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

theorem kronMat_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    kronMat (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [kronMat, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]

theorem kronMat_mul {α β : Type*} [Fintype α] [Fintype β]
    (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    kronMat (A₁ * A₂) (B₁ * B₂) = kronMat A₁ B₁ * kronMat A₂ B₂ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [kronMat, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem trace_kronMat {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix.trace (kronMat A B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag_apply, kronMat, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Tensor (Kronecker) product of two matrix representations of a group `G`. -/
def kronHom {G α β : Type*} [Group G] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M₁ : G →* Matrix α α ℂ) (M₂ : G →* Matrix β β ℂ) :
    G →* Matrix (α × β) (α × β) ℂ where
  toFun g := kronMat (M₁ g) (M₂ g)
  map_one' := by simp [kronMat_one]
  map_mul' g₁ g₂ := by simp [kronMat_mul]

@[simp]
theorem trace_kronHom {G α β : Type*} [Group G] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M₁ : G →* Matrix α α ℂ) (M₂ : G →* Matrix β β ℂ) (g : G) :
    Matrix.trace (kronHom M₁ M₂ g) = Matrix.trace (M₁ g) * Matrix.trace (M₂ g) :=
  trace_kronMat (M₁ g) (M₂ g)

/-- Entrywise complex conjugate of a matrix representation. -/
def conjMatHom {G α : Type*} [Group G] [Fintype α] [DecidableEq α]
    (M : G →* Matrix α α ℂ) : G →* Matrix α α ℂ where
  toFun g := (M g).map (starRingEnd ℂ)
  map_one' := by
    ext i j
    simp only [map_one, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' g₁ g₂ := by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]

@[simp]
theorem trace_conjMatHom {G α : Type*} [Group G] [Fintype α] [DecidableEq α]
    (M : G →* Matrix α α ℂ) (g : G) :
    Matrix.trace (conjMatHom M g) = starRingEnd ℂ (Matrix.trace (M g)) := by
  simp [conjMatHom, Matrix.trace, map_sum]

end MoretoPicky
