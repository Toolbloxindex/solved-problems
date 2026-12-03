import OMAStatements.S_mo_239017

-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  constructor
  · have h₁ : deriv (fun w : ℂ => w - 2 * w^2) z = 1 - 4 * z := by
      have h := (hasDerivAt_id z).sub (((hasDerivAt_id z).pow 2).const_mul 2)
      change HasDerivAt (fun w : ℂ => w - 2 * w^2) _ z at h
      exact h.deriv.trans (by simp [id]; ring)
    have h₂ : deriv (fun w : ℂ => -Complex.I * (w + 2 * w^2)) z =
        Complex.I * (-(1 + 4 * z)) := by
      have h := ((hasDerivAt_id z).add
        (((hasDerivAt_id z).pow 2).const_mul 2)).const_mul (-Complex.I)
      change HasDerivAt (fun w : ℂ => -Complex.I * (w + 2 * w^2)) _ z at h
      exact h.deriv.trans (by simp [id]; ring)
    have h₃ : deriv (fun w : ℂ => -2 * Complex.I * w^3) z =
        Complex.I * (-(6 * z^2)) := by
      have h := ((hasDerivAt_id z).pow 3).const_mul (-2 * Complex.I)
      change HasDerivAt (fun w : ℂ => -2 * Complex.I * w^3) _ z at h
      exact h.deriv.trans (by simp [id]; ring)
    rw [h₁, h₂, h₃]
    simp only [mul_pow, Complex.I_sq]
    ring
  · norm_num
