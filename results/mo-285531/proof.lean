import OMAStatements.S_mo_285531

private theorem mo285531_second_deriv (s : ℝ) :
    deriv (deriv (fun x : ℝ => s * x ^ 2)) 0 = 2 * s := by
  have h : deriv (fun x : ℝ => s * x ^ 2) = fun x => s * (2 * x) := by
    funext x
    simpa using (((hasDerivAt_id x).pow 2).const_mul s).deriv
  rw [h]
  simpa only [id_eq, mul_one, mul_comm s (2 : ℝ)] using
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul s).deriv

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  have hIntegral : (∫ s in (0 : ℝ)..1, 2 * s) = 1 := by
    rw [intervalIntegral.integral_const_mul 2 (fun s : ℝ => s), integral_id]
    norm_num
  dsimp only
  simp only [mo285531_second_deriv, hIntegral, intervalIntegral.integral_const]
  norm_num
