import OMAStatements.S_mo_306887

-- Problem: Approximating the expectation of a matrix inverse
-- Upstream: formal-conjectures statements/mo-306887.lean:0 (declaration OMA.S_mo_306887.main)
-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by
  intro m a l g hl hg
  dsimp only
  have hsum : 0 ≤ ∑ i, a i ^ 2 / l i :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg (a i)) (hl i).le
  have hg_inv : 0 < 1 / g := one_div_pos.mpr hg
  refine ⟨one_div_pos.mpr (add_pos_of_nonneg_of_pos hsum hg_inv), ?_⟩
  have hle : 1 / g ≤ (∑ i, a i ^ 2 / l i) + 1 / g :=
    le_add_of_nonneg_left hsum
  simpa only [one_div_one_div] using one_div_le_one_div_of_le hg_inv hle
