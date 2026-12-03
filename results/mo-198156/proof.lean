import OMAStatements.S_mo_198156

-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  constructor
  · intro p q hpq
    have h := congrArg (fun r : ℝ × ℝ => (r.1, -r.2)) hpq
    simpa only [neg_neg, Prod.eta] using h
  · intro x y hcircle
    refine ⟨?_, ?_⟩
    · simpa only [neg_sq] using hcircle
    · constructor
      · intro hy
        have hy0 : y = 0 := by linarith only [hy]
        rw [hy0] at hcircle
        have hprod : (x - 1) * (x + 1) = 0 := by nlinarith only [hcircle]
        refine ⟨?_, hy0⟩
        rcases mul_eq_zero.mp hprod with hm | hp
        · left
          linarith only [hm]
        · right
          linarith only [hp]
      · rintro ⟨_, rfl⟩
        exact neg_zero
