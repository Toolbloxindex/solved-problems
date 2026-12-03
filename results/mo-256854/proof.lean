import OMAStatements.S_mo_256854

private theorem mo256854_int_of_int_square (q : ℚ) (m : ℤ)
    (h : q ^ 2 = (m : ℚ)) : ∃ z : ℤ, q = (z : ℚ) := by
  have hd := congrArg Rat.den h
  simp at hd
  exact ⟨q.num, ((Rat.den_eq_one_iff q).mp hd).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_256854.main := by
  intro x y h
  let m : ℤ := 3 * (3 * x ^ 5 - 18 * x ^ 3 - 9 * x) + 2 * x ^ 2
  have hm : (3 * y) ^ 2 = (m : ℚ) := by
    calc
      (3 * y) ^ 2 = 9 * y ^ 2 := by ring
      _ = (m : ℚ) := by
        rw [h]
        unfold m
        push_cast
        ring
  obtain ⟨z, hz⟩ := mo256854_int_of_int_square (3 * y) m hm
  rw [hz] at hm
  have hi : z ^ 2 = m := by exact_mod_cast hm
  have hc := congrArg (Int.castRingHom (ZMod 3)) hi
  change ((z ^ 2 : ℤ) : ZMod 3) = (m : ZMod 3) at hc
  unfold m at hc
  push_cast at hc
  have hthree : (3 : ZMod 3) = 0 := by decide
  rw [hthree, zero_mul, zero_add] at hc
  have hres : ∀ a b : ZMod 3, a ^ 2 = 2 * b ^ 2 → b = 0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp (hres _ _ hc)
