import OMAStatements.S_mo_439826

-- Credit: @Toolbloxindex

private theorem mo439826_four_dvd_square (v : Fin 4 → ℤ)
    (h1 : v 1 = 2 * v 0) (h3 : v 3 = -2 * v 2) :
    (4 : ℤ) ∣ 2 * (v 0 * v 1 + v 2 * v 3) := by
  refine ⟨v 0 ^ 2 - v 2 ^ 2, ?_⟩
  rw [h1, h3]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  constructor
  · intro v h1 h3 hsquare
    have hdiv := mo439826_four_dvd_square v h1 h3
    rw [hsquare] at hdiv
    obtain ⟨k, hk⟩ := hdiv
    omega
  · intro m hm v h1 h3
    constructor
    · apply mul_left_cancel₀ hm
      rw [h1]
      ring
    · apply mul_left_cancel₀ hm
      rw [h3]
      ring
