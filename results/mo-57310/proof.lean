import OMAStatements.S_mo_57310

open OMA.S_mo_57310

private theorem mo57310_translation (x y : ℤ) :
    (a * b ^ 2) (x, y) = (x - 1, y - 1) := by
  change (-(1 - x), -(1 - y)) = (x - 1, y - 1)
  congr 1 <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  on_goal 4 =>
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, mo57310_translation, Nat.cast_succ]
        congr 1 <;> omega
  all_goals
    apply Equiv.ext
    rintro ⟨x, y⟩
    simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      a, b, Equiv.coe_fn_mk]
    congr 1 <;> omega
