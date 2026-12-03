import OMAStatements.S_mo_350703

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have hac : a = 0 ∨ c = 0 := by
    apply mul_eq_zero.mp
    simpa only [mul_one, mul_zero, add_zero] using h 1 0
  have hbd : b = 0 ∨ d = 0 := by
    apply mul_eq_zero.mp
    simpa only [mul_one, mul_zero, zero_add] using h 0 1
  rcases hac with rfl | rfl <;> rcases hbd with rfl | rfl
  · exfalso
    simpa using h 1 1
  · exact Or.inr ⟨rfl, rfl, by simpa using h 1 1⟩
  · exact Or.inl ⟨rfl, rfl, by simpa using h 1 1⟩
  · exfalso
    simpa using h 1 1
