import OMAStatements.S_mo_430934

open OMA.S_mo_430934

theorem OMA.solution : type_of% @OMA.S_mo_430934.main := by
  constructor
  · intro a b s t u v
    rw [Matrix.det_fin_three]
    simp [hankel]
    ring
  · rw [Matrix.det_fin_three]
    simp [hankel]
