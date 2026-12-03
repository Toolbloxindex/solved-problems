import OMAStatements.S_mo_218665

open OMA.S_mo_218665

theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by
  intro a b ha hb
  have hentry : (L a b * L a b) 0 2 = a * b := by
    simp [L, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨hentry, hentry.symm ▸ mul_pos ha hb, ?_⟩
  intro i
  fin_cases i <;> simp [L, Fin.sum_univ_three] <;> ring
