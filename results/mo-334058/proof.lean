import OMAStatements.S_mo_334058

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_334058.main := by
  refine ⟨?_, MemLp.zero, ?_⟩
  · intro x
    simp only [deriv_const]
  · rw [memLp_const_iff (by norm_num) (by simp), Real.volume_univ]
    simp
