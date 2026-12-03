import OMAStatements.S_mo_362083

-- Problem: Calculate Radon-Nikodym derivative
-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have half : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have factor : Real.exp (-(2 : ℝ) * (Real.exp (-Real.log 2) - 1)) = Real.exp 1 := by
    rw [half, show -(2 : ℝ) * (1 / 2 - 1) = 1 by norm_num]
  refine ⟨half, factor, ?_⟩
  rw [factor, ← Real.exp_add]
  exact ne_of_gt (Real.exp_lt_exp.mpr (by norm_num))
