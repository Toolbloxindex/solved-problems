import OMAStatements.S_mo_439179

-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  classical
  have isolating : ∀ x : X, ∃ r : ℝ, 0 < r ∧ Metric.ball x r = {x} := by
    intro x
    have hclosed : IsClosed ({x} : Set X)ᶜ :=
      (Set.toFinite ({x} : Set X)ᶜ).isClosed
    have hopen : IsOpen ({x} : Set X) := by
      simpa only [compl_compl] using hclosed.isOpen_compl
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen x (Set.mem_singleton x)
    refine ⟨r, hr, le_antisymm hsub ?_⟩
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact Metric.mem_ball_self hr
  choose r hr using isolating
  refine ⟨r, hr, Finset.sum_eq_zero ?_⟩
  intro x _
  rw [(hr x).2, Metric.diam_singleton, Real.zero_rpow (ne_of_gt (hf x))]
