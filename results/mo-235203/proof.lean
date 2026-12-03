import OMAStatements.S_mo_235203

-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  constructor
  · intro a
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hre : (1 + (a : ℂ) * Complex.I).re = 1 := by
      simp [Complex.mul_re]
    simpa [hz] using hre
  · intro z
    constructor
    · intro hz
      by_contra hne
      have hu : IsUnit (-z) := isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hne)
      simpa using hz 1 (-z) hu
    · rintro rfl a u hu
      simpa using hu
