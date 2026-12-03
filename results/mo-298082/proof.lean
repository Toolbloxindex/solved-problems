import OMAStatements.S_mo_298082

theorem OMA.solution : type_of% @OMA.S_mo_298082.main := by
  intro X _ _ _ μ x c exponent
  simp only [two_mul, sub_self, zero_div, MeasureTheory.integral_zero]
