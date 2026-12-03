import OMAStatements.S_mo_460581

open scoped BigOperators Matrix

lemma mo460581_projection_idempotent (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![a ^ 2, a * b; a * b, b ^ 2]
    P * P = P := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination a ^ 2 * h
  · linear_combination (a * b) * h
  · linear_combination (a * b) * h
  · linear_combination b ^ 2 * h

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have hP := mo460581_projection_idempotent a b h
    dsimp only at hP
    rw [hP, hP, sub_self]
  · intro v
    calc
      0 ≤ (a * v 0 + b * v 1) ^ 2 := sq_nonneg _
      _ = _ := by
        simp [Fin.sum_univ_two]
        ring
