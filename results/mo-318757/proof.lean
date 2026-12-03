import OMAStatements.S_mo_318757

-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hnonneg hzero htotallyReal v hv
  apply lt_of_not_ge
  intro hsum
  obtain ⟨hqv, hqJv⟩ := (add_eq_zero_iff_of_nonneg (hnonneg v) (hnonneg (J v))).mp
    (le_antisymm hsum (add_nonneg (hnonneg v) (hnonneg (J v))))
  exact hv (htotallyReal v ((hzero v).mp hqv) ((hzero (J v)).mp hqJv))
