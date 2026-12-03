import OMAStatements.S_mo_330474

-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have normLower (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) : 1 ≤ x ^ 2 + y ^ 2 := by
    rcases h with hx | hy
    · have hpos : 0 < x ^ 2 :=
        lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
      have hnonneg : 0 ≤ y ^ 2 := sq_nonneg y
      omega
    · have hpos : 0 < y ^ 2 :=
        lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy))
      have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
      omega
  have scale (m n : ℤ) :
      (a * m - b * n) ^ 2 + (b * m + a * n) ^ 2 =
        (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) := by
    ring
  have shortest (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
      a ^ 2 + b ^ 2 ≤ (a * m - b * n) ^ 2 + (b * m + a * n) ^ 2 := by
    rw [scale]
    calc
      a ^ 2 + b ^ 2 = (a ^ 2 + b ^ 2) * 1 := (mul_one _).symm
      _ ≤ (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) :=
        mul_le_mul_of_nonneg_left (normLower m n hmn) (by positivity)
  refine ⟨scale, shortest, ?_⟩
  intro m n hm hn
  by_contra hmn
  have hne : m ≠ 0 ∨ n ≠ 0 := by omega
  have h := shortest m n hne
  rw [hm, hn] at h
  norm_num at h
  have habLower := normLower a b hab
  omega
