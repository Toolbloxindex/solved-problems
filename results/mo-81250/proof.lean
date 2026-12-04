import OMAStatements.S_mo_81250

theorem OMA.solution : type_of% @OMA.S_mo_81250.main := by
  intro n a w hw
  constructor
  · intro i
    exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  · intro f hf
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    obtain ⟨hf0, hf1⟩ := hf i
    by_cases ha0 : a i ≤ 0
    · rw [max_eq_left ha0, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      have h : 0 ≤ f i - 2 * a i := by linarith
      nlinarith only [mul_nonneg hf0 h]
    · rw [max_eq_right (le_of_not_ge ha0)]
      by_cases ha1 : a i ≤ 1
      · rw [min_eq_right ha1]
        simpa using sq_nonneg (f i - a i)
      · rw [min_eq_left (le_of_not_ge ha1)]
        have h : 0 ≤ 2 * a i - 1 - f i := by linarith
        nlinarith only [mul_nonneg (sub_nonneg.mpr hf1) h]
