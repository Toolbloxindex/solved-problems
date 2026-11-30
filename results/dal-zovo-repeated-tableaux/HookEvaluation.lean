/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import StripNodes

namespace RepeatedTableaux.Strip
open Finset Matrix Polynomial
variable {r N : ℕ}

theorem base_det (r : ℕ) : factorialDet (fun i : Fin r => (i.val : ℤ)) = 1 := by
  change Matrix.det _ = _
  rw [Matrix.det_of_isUpperTriangular]
  · simp [factorialMatrix,invFact]
  · intro i j h
    change invFact ((j.val : ℤ) - i.val) = 0
    exact if_neg (by change j.val < i.val at h; omega)

private theorem row_scaled (v k : ℕ) :
    (v.factorial : ℚ) * invFact ((v : ℤ) - k) = v.descFactorial k := by
  by_cases h : k ≤ v
  · have hh := Nat.factorial_mul_descFactorial h
    simp only [invFact,if_pos (show (0:ℤ) ≤ v-k by omega),Int.toNat_sub]
    rw [← div_eq_mul_inv,div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero (v-k))]
    exact_mod_cast (by simpa [Nat.mul_comm] using hh.symm : v.factorial = v.descFactorial k * (v-k).factorial)
  · simp only [invFact,if_neg (show ¬ (0:ℤ) ≤ v-k by omega),mul_zero,Nat.descFactorial_of_lt (by omega : v < k),
      Nat.cast_zero]

theorem scaled_det (v : Fin r → ℕ) :
    (∏ i, ((v i).factorial : ℚ)) * factorialDet (fun i => (v i : ℤ)) =
      (Matrix.vandermonde (fun i => (v i : ℚ))).det := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun j => descPochhammer ℚ j.val)
    (fun j => descPochhammer_natDegree ℚ j.val) (fun j => monic_descPochhammer ℚ j.val)]
  unfold factorialDet
  rw [← Matrix.det_mul_row,← Matrix.det_transpose (Matrix.of _)]
  apply congrArg Matrix.det
  ext i j
  change ((v i).factorial : ℚ) * invFact ((v i : ℤ)-j.val) = (descPochhammer ℚ j.val).eval (v i : ℚ)
  rw [row_scaled,descPochhammer_eval_eq_descFactorial]

theorem rectangle_det (r N : ℕ) :
    factorialDet (fun i : Fin r => (N : ℤ) + i.val) =
      (∏ i : Fin r, (i.val.factorial : ℚ)) / ∏ i : Fin r, ((N+i.val).factorial : ℚ) := by
  have hn : (∏ i : Fin r, ((N+i.val).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by exact_mod_cast Nat.factorial_ne_zero _)
  apply (eq_div_iff hn).2
  rw [mul_comm]
  have h := scaled_det (fun i : Fin r => N+i.val)
  push_cast at h
  have hh := Matrix.det_vandermonde_add (fun i : Fin r => (i.val : ℚ)) (N : ℚ)
  simp only [add_comm (N : ℚ)] at h ⊢
  rw [h,hh,← scaled_det (fun i : Fin r => i.val),base_det,mul_one]

end RepeatedTableaux.Strip
#print axioms RepeatedTableaux.Strip.rectangle_det
