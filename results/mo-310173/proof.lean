import OMAStatements.S_mo_310173

theorem OMA.solution : type_of% @OMA.S_mo_310173.main := by
  intro n k A B U V hA hUpdate
  have hOne : (1 : Matrix (Fin k) (Fin k) ℝ)⁻¹ = 1 := by simp
  have hMiddle : IsUnit ((1 : Matrix (Fin k) (Fin k) ℝ)⁻¹ + (V * B) * A⁻¹ * U) := by
    simpa only [hOne] using hUpdate
  simpa only [hOne, Matrix.mul_one, Matrix.mul_assoc] using
    Matrix.add_mul_mul_inv_eq_sub A U 1 (V * B) hA isUnit_one hMiddle
