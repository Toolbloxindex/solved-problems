import OMAStatements.S_mo_234490

lemma mo234490_scaled_deriv (H : ℝ → ℝ) (A θ v : ℝ)
    (hv : 0 < v) (hH : DifferentiableAt ℝ H v) :
    v * deriv (fun x : ℝ => A * x ^ θ * H x) v =
      A * v ^ θ * (θ * H v + v * deriv H v) := by
  have hp := Real.hasDerivAt_rpow_const (x := v) (p := θ) (Or.inl hv.ne')
  have hd : HasDerivAt (fun x : ℝ => A * x ^ θ * H x)
      (A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v) v :=
    (hp.const_mul A).mul hH.hasDerivAt
  rw [hd.deriv, Real.rpow_sub hv, Real.rpow_one]
  field_simp [hv.ne']

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH hvalue hslope
  have hscaled := mo234490_scaled_deriv H A θ v hv hH
  rw [hslope, mul_one] at hscaled
  have hbalance : (v - I) * (θ * H v + v * deriv H v) = v * H v := calc
    _ = (A * v ^ θ * (θ * H v + v * deriv H v)) * H v := by
      rw [← hvalue]
      ring
    _ = _ := by rw [← hscaled]
  linear_combination hbalance
