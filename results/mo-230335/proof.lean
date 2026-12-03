import OMAStatements.S_mo_230335

open Polynomial Finset.HasAntidiagonal
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA _ hP hQ
  rw [Polynomial.coeff_mul]
  calc
    |∑ ij ∈ antidiagonal m, P.coeff ij.1 * Q.coeff ij.2|
        ≤ ∑ ij ∈ antidiagonal m, |P.coeff ij.1 * Q.coeff ij.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ij ∈ antidiagonal m, A * B := by
      apply Finset.sum_le_sum
      intro ij _
      rw [abs_mul]
      exact mul_le_mul (hP ij.1) (hQ ij.2) (abs_nonneg _) hA
    _ = ((m + 1 : ℕ) : ℤ) * A * B := by
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_assoc]
