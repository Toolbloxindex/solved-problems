import OMAStatements.S_mo_429424

lemma chart_inverse_recovers_y (x y : ℂ) (hx : x ≠ 0) :
    (x * y + 1 - 1) / x = y := by
  rw [add_sub_cancel_right, mul_comm x y, mul_div_cancel_right₀ _ hx]

theorem OMA.solution : type_of% @OMA.S_mo_429424.main := by
  intro S T
  let forward : S → T := fun p =>
    ⟨(p.val.1, p.val.1 * p.val.2 + 1), p.property.1, p.property.2.2, by
      intro h
      exact mul_ne_zero p.property.1 p.property.2.1
        (add_right_cancel (h.trans (zero_add (1 : ℂ)).symm))⟩
  let backward : T → S := fun q =>
    ⟨(q.val.1, (q.val.2 - 1) / q.val.1), q.property.1,
      div_ne_zero (sub_ne_zero.mpr q.property.2.2) q.property.1, by
        change q.val.1 * ((q.val.2 - 1) / q.val.1) + 1 ≠ 0
        rw [mul_comm q.val.1, div_mul_cancel₀ _ q.property.1, sub_add_cancel]
        exact q.property.2.1⟩
  refine ⟨{ toFun := forward, invFun := backward, left_inv := ?_, right_inv := ?_ }, ?_⟩
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl (chart_inverse_recovers_y _ _ p.property.1)
  · intro q
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change q.val.1 * ((q.val.2 - 1) / q.val.1) + 1 = q.val.2
      rw [mul_comm q.val.1, div_mul_cancel₀ _ q.property.1, sub_add_cancel]
  · intro p
    rfl
