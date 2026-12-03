import OMAStatements.S_mo_234449

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t ht ht_one
  have hu : 0 < 1 - t := sub_pos.mpr ht_one
  have hratio : 0 ≤ (1 - t) / t := div_nonneg hu.le ht.le
  have hquot : t * ((1 - t) / t) = 1 - t := by
    field_simp [ht.ne'] <;> ring
  have hmix : Real.sqrt ((1 - t) * t) = t * Real.sqrt ((1 - t) / t) := by
    calc
      Real.sqrt ((1 - t) * t) = Real.sqrt (t ^ 2 * ((1 - t) / t)) := by
        congr 1
        rw [pow_two, mul_assoc, hquot, mul_comm]
      _ = t * Real.sqrt ((1 - t) / t) := by
        rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hprod :
      t * Real.sqrt ((1 - t) / t) * Real.sqrt ((1 - t) / t) = 1 - t := by
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hratio, hquot]
  dsimp only
  rw [Real.sqrt_sq (show 0 ≤ 1 / (2 * t) by positivity),
    Real.sqrt_sq (Real.sqrt_nonneg ((1 - t) / t)),
    Real.sqrt_sq (show 0 ≤ 2 * (1 - t) by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_two t, Real.sqrt_sq ht.le, div_self ht.ne', Real.sqrt_one, one_mul]
    apply (eq_div_iff (by positivity)).2
    field_simp [ht.ne'] <;> ring
  · rw [hmix]
    apply (eq_div_iff (by positivity)).2
    rw [mul_add, mul_one, ← mul_assoc, hprod]
    ring
  · rw [← pow_two (1 - t), Real.sqrt_sq hu.le, div_self hu.ne', Real.sqrt_one, one_mul]
    apply (eq_div_iff (by positivity)).2
    ring
