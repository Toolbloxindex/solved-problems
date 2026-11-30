import Claim

theorem OMA.disproof : ¬ (OMA.S_mo_258314.claim) := by
  intro h
  let _ : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have ha : IsAlgebraic ℚ (0 : PadicComplex 2) := isAlgebraic_zero
  have hn : ‖(0 : PadicComplex 2)‖ < 1 := by simp
  have hs : (∑' n : ℕ, (0 : PadicComplex 2) ^ ((2 : ℕ) ^ n)) = 0 := by
    simp [zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
  have ht := h 2 (0 : PadicComplex 2) ha hn
  rw [hs] at ht
  exact ht ha
