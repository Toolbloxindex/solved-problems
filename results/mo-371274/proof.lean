import OMAStatements.S_mo_371274

-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B hB
  have hFixed : ((X + W) * B * (X + W).transpose) * (X + W) = X + W := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hB, Matrix.mul_one]
  apply eq_sub_of_add_eq
  rw [← Matrix.mul_add]
  exact hFixed
