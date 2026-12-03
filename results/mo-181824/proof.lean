import OMAStatements.S_mo_181824

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have hcompare (y : EuclideanSpace ℝ (Fin 3)) :
      inner ℝ a y > inner ℝ b y ↔ 0 < inner ℝ (a - b) y := by
    rw [inner_sub_left, sub_pos]
  let v := a - b
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  let x := ‖v‖⁻¹ • v
  have hxnorm : ‖x‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (ne_of_gt hnorm)]
  have hxpos : 0 < inner ℝ v x := by
    change 0 < inner ℝ v (‖v‖⁻¹ • v)
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr hnorm) (sq_pos_of_pos hnorm)
  refine ⟨hcompare, ⟨x, hxnorm, (hcompare x).mpr hxpos⟩, ⟨-x, ?_, ?_⟩⟩
  · rw [norm_neg, hxnorm]
  · apply sub_neg.mp
    rw [← inner_sub_left]
    change inner ℝ v (-x) < 0
    rw [inner_neg_right]
    exact neg_neg_of_pos hxpos
