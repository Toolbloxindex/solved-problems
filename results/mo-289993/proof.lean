import OMAStatements.S_mo_289993

private theorem mo289993_cubic_deriv (a y : ℝ) :
    HasDerivAt (fun z : ℝ => z ^ 2 - a * z ^ 3) (2 * y - 3 * a * y ^ 2) y := by
  have h := ((hasDerivAt_id y).pow 2).sub (((hasDerivAt_id y).pow 3).const_mul a)
  change HasDerivAt (fun z : ℝ => z ^ 2 - a * z ^ 3)
    ((2 : ℝ) * y ^ (2 - 1) * 1 - a * (3 * y ^ (3 - 1) * 1)) y at h
  convert h using 1 <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  let x : ℝ := ε / 2
  have hx : 0 < x := by dsimp [x]; linarith
  let a : ℝ := 2 / (3 * x)
  have ha : 3 * a * x = 2 := by
    calc
      3 * a * x = a * (3 * x) := by ring
      _ = 2 := div_mul_cancel₀ _ (by positivity)
  have hcrit : 2 * x - 3 * a * x ^ 2 = 0 := by
    linear_combination -x * ha
  refine ⟨a, x, hx, ?_, ?_, hcrit ▸ mo289993_cubic_deriv a x, ?_⟩
  · dsimp [x]
    linarith
  · simpa using mo289993_cubic_deriv a 0
  · have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).sub
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (3 * a))
    change HasDerivAt (fun z : ℝ => 2 * z - 3 * a * z ^ 2)
      (2 * 1 - 3 * a * ((2 : ℝ) * 0 ^ (2 - 1) * 1)) 0 at h
    convert h using 1 <;> norm_num
