import OMAStatements.S_mo_125470

-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by
  intro G _ _
  constructor
  · intro h x y
    simpa only [MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.single_left_inj one_ne_zero] using
      h (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)
  · intro h
    letI : CommGroup G := { ‹Group G› with mul_comm := h }
    exact mul_comm
