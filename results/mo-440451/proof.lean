import OMAStatements.S_mo_440451

lemma mo_440451_integer_gap (a b : ℤ) (h : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  have hgap : (1 : ℤ) ≤ |a - b| := by
    rcases le_total b a with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      omega
    · rw [abs_of_nonpos (sub_nonpos.mpr hba)]
      omega
  exact_mod_cast hgap

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  constructor
  · intro a b h
    exact lt_of_lt_of_le (by norm_num) (mo_440451_integer_gap a b h)
  · intro a
    norm_num [Int.cast_add, add_sub_cancel_left]
