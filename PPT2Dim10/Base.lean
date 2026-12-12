module

public import PPT2Dim10.Tests
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker
noncomputable section

abbrev D := Fin 10
abbrev Cell := D × D
abbrev Mat (R : Type) := Matrix D D R
abbrev Big (R : Type) := Matrix Cell Cell R

def mat {n m : ℕ} (a : Tab) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => ↑(a i j)
abbrev m10 (a : Tab) : Mat ℝ := mat a

def big (a : Four) : Big ℝ := Matrix.of fun u v => ↑(a u.1 v.1 u.2 v.2)

theorem every_iff {n : ℕ} {f : ℕ → Bool} :
    every n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih => rw [every, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

theorem total_cast (n : ℕ) (f : ℕ → ℤ) :
    (↑(total n f) : ℝ) = ∑ i : Fin n, (f i : ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Int.cast_add, ih, Fin.sum_univ_castSucc, add_comm]; rfl

theorem eq_of_test {n m : ℕ} {a b : Tab} (h : eqT n m a b = true) :
    (mat a : Matrix (Fin n) (Fin m) ℝ) = mat b := by
  simp only [eqT, every_iff, beq_iff_eq] at h
  ext i j
  exact congrArg Int.cast (h i i.isLt j j.isLt)

@[simp] theorem mat_apply {m n : ℕ} (x : Tab) (i : Fin m) (j : Fin n) :
    mat x i j = (x i j : ℝ) := rfl
@[simp] theorem big_apply (x : Four) (i j : D) (a b : D) :
    big x (i,a) (j,b) = (x i j a b : ℝ) := rfl

theorem gram_mat {m n : ℕ} (a : Tab) :
    (mat (gramZ m a) : Matrix (Fin n) (Fin n) ℝ) =
      (mat a : Matrix (Fin m) (Fin n) ℝ)ᵀ * mat a := by
  ext i j
  simp [Matrix.mul_apply, gramZ, total_cast]

end
end QCh
