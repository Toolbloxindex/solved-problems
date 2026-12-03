import OMAStatements.S_mo_335201

-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B _ s d₀ d₁ ba bb section₀ section₁ preserves identity a b
  have h : ba a b = ba a b + ba a b := by
    simpa only [preserves, section₀, section₁] using identity (d₀ a) b
  exact add_left_cancel (h.symm.trans (add_zero (ba a b)).symm)
