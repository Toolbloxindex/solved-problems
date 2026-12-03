import OMAStatements.S_mo_313235

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L hL hLupper
  have hLpos : 0 < L := Real.pi_pos.trans hL
  constructor
  · have hratio : Real.pi / L < 1 := (div_lt_one hLpos).2 hL
    have hnonneg : 0 ≤ Real.pi / L := div_nonneg Real.pi_pos.le hLpos.le
    apply sub_neg.mpr
    simpa only [one_pow] using pow_lt_pow_left₀ hratio hnonneg (by decide : (2 : ℕ) ≠ 0)
  · intro n hn
    have hnReal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnumerator : L ≤ (n : ℝ) * Real.pi :=
      hLupper.le.trans (mul_le_mul_of_nonneg_right hnReal Real.pi_pos.le)
    have hratio : 1 ≤ (n : ℝ) * Real.pi / L := by
      apply (le_div_iff₀ hLpos).2
      simpa only [one_mul] using hnumerator
    apply sub_nonneg.mpr
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hratio 2
