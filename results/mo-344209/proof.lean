import OMAStatements.S_mo_344209

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u y
    have h : (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 = ((u ^ 2 - 1) * u) ^ 2 := by
      ring
    rw [h, sq_eq_sq_iff_eq_or_eq_neg]
  · intro u
    have h : (u ^ 2 - 1) * u - (-((u ^ 2 - 1) * u)) =
        2 * (u * ((u - 1) * (u - (-1)))) := by
      ring
    rw [← sub_eq_zero, h]
    simp only [mul_eq_zero, show (2 : ℂ) ≠ 0 by norm_num, false_or, sub_eq_zero]
  · rintro u (rfl | rfl | rfl) <;> norm_num
