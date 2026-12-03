import OMAStatements.S_mo_309177

-- Credit: @Toolbloxindex

private lemma mo309177_sq_le_iff_between_sqrt (z y : ℝ) (hy : 0 ≤ y) :
    z ^ 2 ≤ y ↔ -Real.sqrt y ≤ z ∧ z ≤ Real.sqrt y := by
  rw [← abs_le, ← sq_le_sq₀ (abs_nonneg z) (Real.sqrt_nonneg y),
    sq_abs, Real.sq_sqrt hy]

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  by_cases hx : x < -1
  · rw [if_pos hx]
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hz
    linarith [sq_nonneg z]
  · have hy : 0 ≤ x + 1 := by linarith [le_of_not_gt hx]
    rw [if_neg hx]
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Icc, sub_le_iff_le_add]
    exact mo309177_sq_le_iff_between_sqrt z (x + 1) hy
