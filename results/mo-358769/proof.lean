import OMAStatements.S_mo_358769

open Complex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358769.main) := by
  intro valid
  let a : ℂ := 1 / 2
  let period : ℂ := 2 * (Real.pi : ℂ) * I
  let h : ℂ → ℂ := fun w => exp (a * w)
  have hperiod : exp period = 1 := by
    have hdouble : period = (Real.pi : ℂ) * I + (Real.pi : ℂ) * I := by
      dsimp [period]
      ring
    rw [hdouble, exp_add, exp_pi_mul_I]
    norm_num
  have hfactor : exp (a * period) = -1 := by
    have hhalf : a * period = (Real.pi : ℂ) * I := by
      dsimp [a, period]
      ring
    rw [hhalf, exp_pi_mul_I]
  have hshift (w : ℂ) : h (w + period) = exp (a * period) * h w := by
    simp only [h, mul_add, exp_add]
    ac_rfl
  have hdiff : Differentiable ℂ h :=
    differentiable_exp.comp ((differentiable_const a).mul differentiable_id)
  have hextension : ∃ (g : ℂ → ℂ) (r : ℝ), MeromorphicAt g 0 ∧ 0 < r ∧ r ≤ 1 ∧
      ∀ w : ℂ, ‖exp w‖ < r → h w = exp (a * w) * g (exp w) := by
    refine ⟨fun _ => 1, 1, ?_, zero_lt_one, le_rfl, ?_⟩
    · exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0).meromorphicAt
    · intro w _
      exact (mul_one _).symm
  obtain ⟨f, m, r, _, hr, _, hformula⟩ :=
    (valid a h hdiff.differentiableOn (fun w _ => hshift w)).mp hextension
  let w : ℂ := (Real.log (r / 2) : ℝ)
  have hw : ‖exp w‖ < r := by
    have hrhalf : 0 < r / 2 := by positivity
    rw [norm_exp]
    change Real.exp (Real.log (r / 2)) < r
    rw [Real.exp_log hrhalf]
    linarith
  have hexp : exp (w + period) = exp w := by
    rw [exp_add, hperiod, mul_one]
  have hshift_mem : ‖exp (w + period)‖ < r := by
    rw [hexp]
    exact hw
  have hsame : h (w + period) = h w := by
    rw [hformula (w + period) hshift_mem, hformula w hw, hexp]
  have hneg : -h w = h w := by
    rw [hshift, hfactor, neg_one_mul] at hsame
    exact hsame
  exact exp_ne_zero (a * w) (neg_eq_self.mp hneg)
