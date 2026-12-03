import OMAStatements.S_mo_376719

open OMA.S_mo_376719

theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  have hEF : bracket E F = H := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [bracket, E, F, H, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hH : eta H = 1 := by
    norm_num [eta, H]
  refine ⟨hEF, ?_, ?_, hH, ?_, ?_, ?_⟩
  · norm_num [eta, E]
  · norm_num [eta, F]
  · rw [hEF, hH]
  · norm_num [eta, bracket, H, E, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [eta, bracket, H, F, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
