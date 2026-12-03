import OMAStatements.S_mo_401288

open OMA.S_mo_401288

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [F, H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  · intro A hA
    have htrace : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hA
    have hdiag : A 1 1 = -A 0 0 := by
      linear_combination htrace
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, F, H, Matrix.smul_apply, smul_eq_mul, hdiag]
