import OMAStatements.S_mo_266356

private lemma mo266356_nonzero_color (c : Fin 3) : c ≠ 0 → c = 1 ∨ c = 2 := by
  fin_cases c <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  refine ⟨fun v => h v 0, ?_⟩
  intro v
  obtain ⟨e₁, ⟨hi₁, hc₁⟩, hu₁⟩ := h v 1
  obtain ⟨e₂, ⟨hi₂, hc₂⟩, hu₂⟩ := h v 2
  refine ⟨e₁, e₂, ?_, hi₁, hi₂, ?_⟩
  · intro he
    have hdistinct : (1 : Fin 3) ≠ 2 := by decide
    exact hdistinct (hc₁.symm.trans ((congrArg color he).trans hc₂))
  · intro e
    constructor
    · rintro ⟨he, hn⟩
      rcases mo266356_nonzero_color (color e) hn with h₁ | h₂
      · exact Or.inl (hu₁ e ⟨he, h₁⟩)
      · exact Or.inr (hu₂ e ⟨he, h₂⟩)
    · rintro (rfl | rfl)
      · exact ⟨hi₁, by rw [hc₁]; decide⟩
      · exact ⟨hi₂, by rw [hc₂]; decide⟩
