import OMAStatements.S_mo_410494

theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u a r h
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have ha : 0 < a := by
    change 0 < 1 / Real.cosh u ^ 2
    exact div_pos zero_lt_one (pow_pos hc 2)
  have hr : 0 < r := mul_pos ha hc
  refine ⟨ha, hr, ?_, ?_, ?_⟩
  · have hcosh : 1 + Real.sinh u ^ 2 = Real.cosh u ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq u]
    calc
      r ^ 2 + h ^ 2 = a ^ 2 * Real.cosh u ^ 2 * (1 + Real.sinh u ^ 2) := by
        change (a * Real.cosh u) ^ 2 + (a * Real.cosh u * Real.sinh u) ^ 2 = _
        ring
      _ = 1 := by
        rw [hcosh]
        change (1 / Real.cosh u ^ 2) ^ 2 * Real.cosh u ^ 2 * Real.cosh u ^ 2 = 1
        field_simp [hc.ne']
  · change r * Real.sinh u / r = Real.sinh u
    field_simp [hr.ne']
  · have harg : a * u / a = u := by field_simp [ha.ne']
    have hslope : a * (Real.sinh (a * u / a) * (1 / a)) = Real.sinh u := by
      rw [harg]
      field_simp [ha.ne']
    rw [← hslope]
    exact ((Real.hasDerivAt_cosh (a * u / a)).comp (a * u)
      ((hasDerivAt_id (a * u)).div_const a)).const_mul a
