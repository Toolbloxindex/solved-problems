import OMAStatements.S_mo_277827

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_277827.main := by
  intro t c ht
  have splitExponent (x : ℝ) : -t * (x ^ 2 + c) = -t * c + -t * x ^ 2 := by
    ring
  simp_rw [splitExponent, Real.exp_add]
  rw [integral_const_mul, integral_gaussian] <;> assumption
