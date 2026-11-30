/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RepeatedTableaux.Strip
open Finset Matrix
variable {r : ℕ}

/-- Reciprocal factorial on integers, extended by zero to negative integers. -/
def invFact (a : ℤ) : ℚ := if 0 ≤ a then ((a.toNat.factorial : ℚ))⁻¹ else 0

private theorem invFact_step (a : ℤ) : invFact (a-1) = a * invFact a := by
  by_cases h : a ≤ 0
  · rcases lt_or_eq_of_le h with hn | rfl
    · simp only [invFact,if_neg (show ¬0 ≤ a-1 by omega),if_neg (not_le.mpr hn),mul_zero]
    · norm_num [invFact]
  · have hh : a.toNat = (a-1).toNat + 1 := by omega
    have hc : (a : ℚ) = ((a-1).toNat+1 : ℕ) := by exact_mod_cast (show a = (↑((a-1).toNat+1) : ℤ) by omega)
    simp only [invFact,if_pos (show 0 ≤ a-1 by omega),if_pos (show 0 ≤ a by omega)]
    rw [hh,Nat.factorial_succ,hc]
    push_cast
    field_simp

def factorialMatrix (x : Fin r → ℤ) : Matrix (Fin r) (Fin r) ℚ :=
  of (fun j i => invFact (x i - j.val))

noncomputable def factorialDet (x : Fin r → ℤ) : ℚ := (factorialMatrix x).det

def lowerNode (x : Fin r → ℤ) (i : Fin r) : Fin r → ℤ := Function.update x i (x i-1)

/-- The corner recursion as a polynomial identity, including negative and colliding nodes. -/
theorem sum_lower_det (x : Fin r → ℤ) :
    ∑ i, factorialDet (lowerNode x i) = (∑ i, ((x i : ℚ) - i.val)) * factorialDet x := by
  classical
  simp only [factorialDet,Matrix.det_apply',factorialMatrix,Matrix.of_apply]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  let M (i : Fin r) := invFact (x i-(σ i).val)
  have changeOne (i : Fin r) : (∏ j, invFact (lowerNode x i j - (σ j).val)) =
      ((x i : ℚ) - (σ i).val) * ∏ j, M j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ M (Finset.mem_univ i)]
    have eh : (∏ j ∈ univ.erase i, invFact (lowerNode x i j - (σ j).val)) =
        ∏ j ∈ univ.erase i, M j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [lowerNode,Finset.ne_of_mem_erase hj,M]
    rw [eh]
    simp only [lowerNode,Function.update_self]
    rw [show x i - 1 - (σ i).val = (x i - (σ i).val)-1 by omega,invFact_step]
    push_cast
    simp [M,mul_assoc]
  simp_rw [changeOne]
  rw [← Finset.mul_sum,← Finset.sum_mul]
  have hsum : (∑ i, ((x i : ℚ) - (σ i).val)) = ∑ i, ((x i : ℚ) - i.val) := by
    simp only [Finset.sum_sub_distrib]
    rw [Equiv.sum_comp σ (fun j : Fin r => (j.val : ℚ))]
  rw [hsum]
  ac_rfl

theorem factorialDet_zero_column {x : Fin r → ℤ} {i : Fin r} (h : x i < 0) : factorialDet x = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro j
  change invFact (x i - j.val) = 0
  exact if_neg (by omega)

theorem factorialDet_collision {x : Fin r → ℤ} {i j : Fin r} (hn : i ≠ j) (h : x i = x j) :
    factorialDet x = 0 := by
  apply Matrix.det_zero_of_column_eq hn
  intro k
  change invFact (x i-k.val) = invFact (x j-k.val)
  rw [h]

end RepeatedTableaux.Strip
#print axioms RepeatedTableaux.Strip.sum_lower_det
