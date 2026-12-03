import OMAStatements.S_mo_355256

private lemma mo355256_hasDerivAt_scale (k x : ℝ) :
    HasDerivAt (fun y : ℝ => k * y) k x := by
  simpa only [mul_one, id_eq] using! (hasDerivAt_id x).const_mul k

private lemma mo355256_hasDerivAt_sin (k x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.sin (k * y)) (Real.cos (k * x) * k) x :=
  (Real.hasDerivAt_sin (k * x)).comp x (mo355256_hasDerivAt_scale k x)

private lemma mo355256_hasDerivAt_cos (k x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
  (Real.hasDerivAt_cos (k * x)).comp x (mo355256_hasDerivAt_scale k x)

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL k u v
  have hkL : k * L = Real.pi := div_mul_cancel₀ _ (ne_of_gt hL)
  have hkHalf : k * (L / 2) = Real.pi / 2 := by
    rw [← mul_div_assoc, hkL]
  have hu : deriv u = fun x => Real.cos (k * x) * k :=
    funext fun x => (mo355256_hasDerivAt_sin k x).deriv
  have hv : deriv v = fun x => -Real.sin (k * x) * k :=
    funext fun x => (mo355256_hasDerivAt_cos k x).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u]
  · simp [u, hkL]
  · simpa only [u, hkHalf] using Real.sin_pi_div_two
  · rw [hv]
    simp
  · rw [hv]
    simp [hkL]
  · simp [v]
  · intro x
    rw [hu, ((mo355256_hasDerivAt_cos k x).mul_const k).deriv]
    dsimp [u]
    ring
  · intro x
    have h : HasDerivAt (fun y : ℝ => -Real.sin (k * y) * k)
        (-(Real.cos (k * x) * k) * k) x :=
      (mo355256_hasDerivAt_sin k x).neg.mul_const k
    rw [hv, h.deriv]
    dsimp [v]
    ring
