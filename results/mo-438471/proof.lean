import OMAStatements.S_mo_438471

open OMA.S_mo_438471

theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A h
    have h00 : A 0 0 = 0 := by
      have hentry := congrArg (fun M : Mat => M 0 0) h
      change A 0 0 = -A 0 0 at hentry
      linarith only [hentry]
    have h11 : A 1 1 = 0 := by
      have hentry := congrArg (fun M : Mat => M 1 1) h
      change A 1 1 = -A 1 1 at hentry
      linarith only [hentry]
    have h10 : A 1 0 = -A 0 1 :=
      congrArg (fun M : Mat => M 0 1) h
    have hA : A = A 0 1 • J := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [J, h00, h11, h10]
    refine ⟨A 0 1, hA, ?_⟩
    rw [Matrix.det_fin_two, h00, h11, h10]
    simp [pow_two]
  · exact isConnected_Ioi
  · exact isConnected_Iio
  · ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_setOf_eq]
    constructor
    · rintro (ht | ht)
      · exact ne_of_gt ht
      · exact ne_of_lt ht
    · intro ht
      rcases lt_or_gt_of_ne ht with ht | ht
      · exact Or.inr ht
      · exact Or.inl ht
