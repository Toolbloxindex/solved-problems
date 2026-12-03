import OMAStatements.S_mo_438422

open OMA.S_mo_438422

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hreflected_le : G t (x + y) ≤ G t (x - y) := by
    unfold G
    have hs : -(x + y)^2 ≤ -(x - y)^2 := by
      nlinarith [mul_pos hx hy]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs (by positivity)))
      (by positivity)
  have hreflected_pos : 0 < G t (x + y) := by
    unfold G
    have hpi := Real.pi_pos
    positivity
  exact ⟨sub_nonneg.mpr hreflected_le, sub_lt_self _ hreflected_pos⟩
