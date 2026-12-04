import OMAStatements.S_mo_57501

open OMA.S_mo_57501

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, hfirst, _, hlast⟩
  have hq : q = qi * qi := by
    simpa only [one_mul] using hlast
  rw [hq] at hfirst
  have hre : ((qj * qj) * (qi * qi)).re ≠ ((qj * qi) * (qj * qi)).re := by
    decide +kernel
  exact hre (congrArg (fun x : Quaternion ℚ => x.re) hfirst)
