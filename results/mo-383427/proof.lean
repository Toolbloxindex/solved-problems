import OMAStatements.S_mo_383427

-- Credit: @Toolbloxindex
theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have htime := (hexp.const_mul (1 + x)).sub_const 1
  have hspeed := (hasDerivAt_id x).const_add 1
  have hspace : HasDerivAt (fun y : ℝ => (1 + y) * Real.exp (-t) - 1)
      (Real.exp (-t)) x := by
    simpa using (hspeed.mul_const (Real.exp (-t))).sub_const 1
  have ht := hexp.mul ((hf _).comp t htime)
  have hx := hspeed.mul (((hf _).comp x hspace).const_mul (Real.exp (-t)))
  refine ⟨_, _, ht, hx, ?_⟩
  simp only [Function.comp_apply, id_eq]
  ring
