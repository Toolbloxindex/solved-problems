import OMAStatements.S_mo_441351

open MeasureTheory Set OMA.S_mo_441351
open scoped ENNReal

-- The constant observation counterexample is due to Michael Greinecker.
-- Lean proof by Toolbloxindex.
theorem OMA.solution : type_of% @OMA.S_mo_441351.main := by
  refine ⟨fun x => -x, 0, measurable_neg, ?_⟩
  rintro ⟨K, hK⟩
  have hobs : observation (fun x => -x) 0 = fun _ => 0 := by
    funext g
    simp [observation]
  obtain ⟨hmeas, h⟩ := hK (Icc 0 1) measurableSet_Icc
  rw [hobs, Measure.map_const, Real.volume_univ, lintegral_smul_measure,
    lintegral_dirac' _ hmeas, Real.volume_Icc] at h
  have hone : (1 : ℝ≥0∞) = ∞ * K 0 (Icc 0 1) := by
    simpa only [smul_eq_mul, sub_zero, ENNReal.ofReal_one] using h
  by_cases hzero : K 0 (Icc 0 1) = 0
  · rw [hzero, mul_zero] at hone
    exact one_ne_zero hone
  · exact ENNReal.one_ne_top (hone.trans (ENNReal.top_mul hzero))
