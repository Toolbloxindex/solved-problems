import OMAStatements.S_mo_222682

-- Finite-type A₁ case for SL₂(ℂ)
-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d ha hb hc hd hdet
  have hprod : a * (a + d) = 2 := by
    linear_combination ha + hdet
  have htrace : a + d ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    norm_num at hprod
  have hb_zero : b = 0 := (mul_eq_zero.mp hb).resolve_right htrace
  have hc_zero : c = 0 := (mul_eq_zero.mp hc).resolve_right htrace
  have hdiff : (a - d) * (a + d) = 0 := by
    linear_combination ha - hd
  have had : a = d :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right htrace)
  have hsign : (a - 1) * (a + 1) = 0 := by
    rw [hb_zero, zero_mul, add_zero] at ha
    linear_combination ha
  rcases mul_eq_zero.mp hsign with h | h
  · have ha_one : a = 1 := sub_eq_zero.mp h
    exact Or.inl ⟨ha_one, hb_zero, hc_zero, had.symm.trans ha_one⟩
  · have ha_neg : a = -1 := by linear_combination h
    exact Or.inr ⟨ha_neg, hb_zero, hc_zero, had.symm.trans ha_neg⟩
