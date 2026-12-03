import OMAStatements.S_mo_430877

theorem OMA.solution : type_of% @OMA.S_mo_430877.main := by
  constructor
  · intro t
    exact ⟨Real.cos_sq_add_sin_sq t, Real.hasDerivAt_cos t, Real.hasDerivAt_sin t⟩
  · simp only [neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
