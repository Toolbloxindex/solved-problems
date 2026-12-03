import OMAStatements.S_mo_284505

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  have closed_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have open_not_mem : (0 : ℝ) ∉ Ioo 0 1 := fun h => (lt_irrefl 0) h.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.dirac_apply, indicator_of_mem closed_mem]
    rfl
  · rw [Measure.dirac_apply, indicator_of_notMem open_not_mem]
  · rw [integral_dirac, indicator_of_mem closed_mem]
  · rw [integral_dirac, indicator_of_notMem open_not_mem]
