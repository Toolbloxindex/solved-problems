import OMAStatements.S_mo_295630

private theorem mo295630_not_flat : ¬ Module.Flat ℤ (ℤ × ZMod 2) := by
  intro h
  have : Module.IsTorsionFree ℤ (ℤ × ZMod 2) := inferInstance
  have ht : (2 : ℤ) • ((0, 1) : ℤ × ZMod 2) = 0 := by
    decide
  rcases smul_eq_zero.mp ht with h2 | h01
  · norm_num at h2
  · have hs := congrArg Prod.snd h01
    change (1 : ZMod 2) = 0 at hs
    exact one_ne_zero hs

theorem OMA.solution : type_of% @OMA.S_mo_295630.main := by
  refine ⟨fun _ => rfl, mo295630_not_flat, ?_⟩
  intro R _ x y hx hxx hy hyy
  have hxy : 2 * (x * y) = 0 := by
    rw [← mul_assoc, hx, zero_mul]
  have hneg : -x = x := calc
    -x = x - 2 * x := by ring
    _ = x := by rw [hx, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_add, hx, hy, add_zero]
  · calc
      (x + y)^2 = x^2 + y^2 + 2 * (x * y) := by ring
      _ = x + y := by rw [hxx, hyy, hxy, add_zero]
  · rw [hneg]
    exact ⟨hx, hxx⟩
