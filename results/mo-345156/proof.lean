import OMAStatements.S_mo_345156

open OMA.S_mo_345156

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hx (x y : ℝ) :
      HasDerivAt (fun t => f (t, y)) (4 * x * (x ^ 2 + y ^ 2)) x := by
    unfold f
    refine (((hasDerivAt_id x).pow 2).add (hasDerivAt_const x (y ^ 2))).pow 2 |>.congr_deriv ?_
    dsimp
    ring
  have hy (x y : ℝ) :
      HasDerivAt (fun t => f (x, t)) (4 * y * (x ^ 2 + y ^ 2)) y := by
    unfold f
    refine ((hasDerivAt_const y (x ^ 2)).add ((hasDerivAt_id y).pow 2)).pow 2 |>.congr_deriv ?_
    dsimp
    ring
  have radius_zero (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
    have hxx : x * x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hyy : y * y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨(mul_eq_zero.mp hxx).elim id id, (mul_eq_zero.mp hyy).elim id id⟩
  have hsecond : deriv (fun t : ℝ => 4 * t * t ^ 2) 0 = 0 := by
    apply HasDerivAt.deriv
    have hid := hasDerivAt_id (0 : ℝ)
    refine ((hid.const_mul 4).mul (hid.pow 2)).congr_deriv ?_
    norm_num
  have haxis_x :
      (fun x => deriv (fun t => f (t, 0)) x) = fun x : ℝ => 4 * x * x ^ 2 := by
    funext x
    simpa using (hx x 0).deriv
  have haxis_y :
      (fun y => deriv (fun t => f (0, t)) y) = fun y : ℝ => 4 * y * y ^ 2 := by
    funext y
    simpa using (hy 0 y).deriv
  refine ⟨?_, fun x y => ⟨hx x y, hy x y⟩, ?_, ?_, ?_, ?_⟩
  · unfold f
    fun_prop
  · intro x y
    dsimp [f]
    refine ⟨sq_nonneg _, ?_, ?_, ?_⟩
    · constructor
      · intro h
        rw [pow_two] at h
        exact radius_zero x y ((mul_eq_zero.mp h).elim id id)
      · rintro ⟨rfl, rfl⟩
        norm_num
    · intro h
      have hr := add_nonneg (sq_nonneg x) (sq_nonneg y)
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hr]
    · intro h
      rw [h]
      norm_num
  · intro x y
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases h : x ^ 2 + y ^ 2 = 0
      · exact radius_zero x y h
      · have hx₀ := (mul_eq_zero.mp h₁).resolve_right h
        have hy₀ := (mul_eq_zero.mp h₂).resolve_right h
        exact ⟨(mul_eq_zero.mp hx₀).resolve_left (by norm_num),
          (mul_eq_zero.mp hy₀).resolve_left (by norm_num)⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · rwa [haxis_x]
  · rwa [haxis_y]
