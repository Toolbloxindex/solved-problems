import OMAStatements.S_mo_427978

open Set

theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  have hroot (i : Fin k) : ∃ x ∈ Icc (0 : ℝ) 1, f x = c i :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf
      ⟨(hlo i).le, (hhi i).le⟩
  choose a ha hfa using hroot
  refine ⟨a, fun i => ⟨ha i, hfa i⟩, ?_⟩
  intro i j hij
  apply lt_of_not_ge
  intro hji
  have hle := hm (ha j) (ha i) hji
  rw [hfa j, hfa i] at hle
  exact (not_le_of_gt (hc hij)) hle
