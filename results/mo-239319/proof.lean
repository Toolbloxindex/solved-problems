import OMAStatements.S_mo_239319

open OMA.S_mo_239319

private lemma mo239319_gaussian_derivative (x : ℝ) :
    HasDerivAt g (-x * g x) x := by
  have hp : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
    have h := (((hasDerivAt_id x).pow 2).div_const 2).neg
    change HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) _ x at h
    convert h using 1
    simp only [id_eq]
    ring
  change HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2)))
    (-x * Real.exp (-(x ^ 2 / 2))) x
  simpa only [mul_comm] using hp.exp

private lemma mo239319_gaussian_slope_derivative (x : ℝ) :
    HasDerivAt (fun t => -t * g t) ((x ^ 2 - 1) * g x) x := by
  have h := ((hasDerivAt_id x).neg).mul (mo239319_gaussian_derivative x)
  change HasDerivAt (fun t => -t * g t) _ x at h
  convert h using 1
  simp only [Pi.neg_apply, id_eq]
  ring

private lemma mo239319_scaled_gaussian_second_derivative (a b x : ℝ) :
    deriv (deriv (fun t => a * g t * b)) x = a * ((x ^ 2 - 1) * g x) * b := by
  have first : deriv (fun t => a * g t * b) = fun t => a * (-t * g t) * b := by
    funext t
    exact (((mo239319_gaussian_derivative t).const_mul a).mul_const b).deriv
  rw [first]
  exact (((mo239319_gaussian_slope_derivative x).const_mul a).mul_const b).deriv

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have hx : deriv (deriv (fun t => F t y z)) x = ((x ^ 2 - 1) * g x) * g y * g z := by
    simpa only [F, one_mul, mul_assoc] using
      mo239319_scaled_gaussian_second_derivative 1 (g y * g z) x
  have hy : deriv (deriv (fun t => F x t z)) y = g x * ((y ^ 2 - 1) * g y) * g z := by
    exact mo239319_scaled_gaussian_second_derivative (g x) (g z) y
  have hz : deriv (deriv (fun t => F x y t)) z = g x * g y * ((z ^ 2 - 1) * g z) := by
    simpa only [F, mul_one] using
      mo239319_scaled_gaussian_second_derivative (g x * g y) 1 z
  rw [hx, hy, hz]
  unfold F
  ring
