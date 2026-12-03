import OMAStatements.S_mo_385743

-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  let scale : DihedralGroup 0 → DihedralGroup 0
    | .r z => .r (m * z)
    | .sr z => .sr (m * z)
  let φ : DihedralGroup 0 →* DihedralGroup 0 :=
    { toFun := scale
      map_one' := by
        change DihedralGroup.r (m * (0 : ZMod 0)) = 1
        rw [mul_zero, DihedralGroup.r_zero]
      map_mul' := by
        intro a b
        cases a <;> cases b <;>
          simp only [scale, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
            DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, mul_add, mul_sub] }
  refine ⟨φ, ?_, fun _ => rfl, fun _ => rfl⟩
  intro a b h
  change scale a = scale b at h
  cases a <;> cases b <;>
    simp only [scale, DihedralGroup.r.injEq, DihedralGroup.sr.injEq, reduceCtorEq] at h ⊢ <;>
    exact mul_left_cancel₀ hm h
