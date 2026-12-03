import OMAStatements.S_mo_425189

theorem OMA.solution : type_of% @OMA.S_mo_425189.main := by
  intro n _ t
  rw [div_pow, div_pow, ← add_div, add_comm, Real.sin_sq_add_cos_sq]
