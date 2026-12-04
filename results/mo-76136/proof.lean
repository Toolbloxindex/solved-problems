import OMAStatements.S_mo_76136

-- Problem: proving fast decrease of Fourier transforms
-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_76136.main := by
  intro ω
  exact fourierIntegral_gaussian (b := 1) (by norm_num) (ω : ℂ)
