import OMAStatements.S_mo_310913

open OMA.S_mo_310913

private lemma mo_310913_imbalance {p a b c d : ℝ} (h : coupling p a b c d) :
    p - 1 / 2 = c - b := by
  rcases h with ⟨_, _, _, _, hab, _, hac, _⟩
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  intro p D hp hp1 hD
  constructor
  · intro a b c d h
    rw [mo_310913_imbalance h]
    rcases h with ⟨_, hb, hc, _, _, _, _, _⟩
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hD <;> linarith
  · rcases le_total p (1 / 2) with hpHalf | hpHalf
    · refine ⟨p, 1 / 2 - p, 0, 1 / 2, ?_, ?_⟩
      · unfold coupling
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hpHalf)]
        congr 1 <;> ring
    · refine ⟨1 / 2, 0, p - 1 / 2, 1 - p, ?_, ?_⟩
      · unfold coupling
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · simp only [zero_add, abs_of_nonneg (sub_nonneg.mpr hpHalf)]
