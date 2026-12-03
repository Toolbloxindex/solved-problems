import OMAStatements.S_mo_336187

-- Problem: Lie algebras with unique invariant bilinear symmetric form
-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M
  dsimp only
  constructor
  · rintro ⟨hsymm, hinv⟩
    let x : Fin 2 → ℂ := ![1, 0]
    let y : Fin 2 → ℂ := ![0, 1]
    have h01 : M 0 1 = 0 := by
      have h := hinv x x y
      norm_num [x, y] at h
      exact h.symm
    have h10 : M 1 0 = 0 := by
      have h := hsymm y x
      simpa [x, y, h01] using h
    have h11 : M 1 1 = 0 := by
      have h := hinv x y y
      simpa [x, y] using h
    exact ⟨h01, h10, h11⟩
  · rintro ⟨h01, h10, h11⟩
    constructor
    · intro u v
      simp only [h01, h10, h11, mul_zero, zero_mul, add_zero]
      ring
    · intro u v w
      simp [h01, h10, h11]
