import OMAStatements.S_mo_217990

open OMA.S_mo_217990

theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  constructor
  · intro x
    unfold fluxThreeHalves flux3
    by_cases hx : 0 ≤ x
    · rw [if_pos (mul_nonneg hx (abs_nonneg x)), abs_of_nonneg hx,
        ← pow_two, Real.sqrt_sq hx]
    · have hneg : x < 0 := lt_of_not_ge hx
      have hflux : x * |x| < 0 := mul_neg_of_neg_of_pos hneg (abs_pos.mpr hneg.ne)
      rw [if_neg (not_le.mpr hflux), abs_of_neg hneg]
      rw [show -(x * -x) = (-x) ^ 2 by ring,
        Real.sqrt_sq (neg_nonneg.mpr hneg.le), neg_neg]
  · intro y
    unfold fluxThreeHalves flux3
    by_cases hy : 0 ≤ y
    · rw [if_pos hy, abs_of_nonneg (Real.sqrt_nonneg y), ← pow_two, Real.sq_sqrt hy]
    · have hneg : 0 ≤ -y := neg_nonneg.mpr (le_of_not_ge hy)
      rw [if_neg hy, abs_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg (-y)))]
      calc
        -Real.sqrt (-y) * -(-Real.sqrt (-y)) = -(Real.sqrt (-y) ^ 2) := by ring
        _ = y := by rw [Real.sq_sqrt hneg, neg_neg]
