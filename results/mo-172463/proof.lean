import OMAStatements.S_mo_172463

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_172463.main := by
  constructor
  · intro a
    dsimp only
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two, pow_two] <;> ring
  · have h : Continuous fun a : ℝ => (a / (1 + a ^ 2)) ^ 2 :=
      (continuous_id.div (by fun_prop) (fun a => by positivity)).pow 2
    simpa [ContinuousAt] using (h.continuousAt : ContinuousAt _ (0 : ℝ))
