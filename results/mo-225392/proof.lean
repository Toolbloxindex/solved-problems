import OMAStatements.S_mo_225392

open OMA.S_mo_225392

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  have hIntersection : upper ∩ lower = torus := by
    apply Set.ext
    intro m
    change ((m.det = 1 ∧ m 1 0 = 0) ∧ (m.det = 1 ∧ m 0 1 = 0)) ↔
      (m.det = 1 ∧ m 1 0 = 0 ∧ m 0 1 = 0)
    constructor
    · rintro ⟨⟨hdet, h10⟩, ⟨_, h01⟩⟩
      exact ⟨hdet, h10, h01⟩
    · rintro ⟨hdet, h10, h01⟩
      exact ⟨⟨hdet, h10⟩, ⟨hdet, h01⟩⟩
  refine ⟨hIntersection, ?_, ?_⟩
  · intro h
    have hu : (!![1, 1; 0, 1] : Mat) ∈ upper := by
      norm_num [upper, Matrix.det_fin_two, Matrix.vecCons, Matrix.vecEmpty]
    have hl : (!![1, 1; 0, 1] : Mat) ∉ lower := by
      norm_num [lower, Matrix.det_fin_two, Matrix.vecCons, Matrix.vecEmpty]
    exact hl (h ▸ hu)
  · intro t ht
    rw [hIntersection]
    norm_num [torus, Matrix.det_fin_two, Matrix.vecCons, Matrix.vecEmpty, ht]
