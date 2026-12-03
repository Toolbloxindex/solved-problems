import OMAStatements.S_mo_215895

theorem OMA.solution : type_of% @OMA.S_mo_215895.main := by
  intro edges hEdges
  refine ⟨fun i => i % 2, ?_, ?_⟩
  · intro i
    change i % 2 = 0 ∨ i % 2 = 1
    omega
  · intro e he
    obtain ⟨i, rfl⟩ := hEdges e he
    refine ⟨i, by simp, i + 1, by simp, ?_⟩
    change i % 2 ≠ (i + 1) % 2
    omega
