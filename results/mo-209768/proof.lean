import OMAStatements.S_mo_209768

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    funext t
    simpa using (((hasDerivAt_id t).const_mul a).add_const b).deriv
  rw [hd]
  constructor
  · intro x
    simp
  · intro s
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hc : Real.sqrt (1 + a ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (by positivity))
    refine ⟨s / Real.sqrt (1 + a ^ 2), div_mul_cancel₀ s hc, ?_⟩
    intro x hx
    exact (eq_div_iff hc).2 hx
