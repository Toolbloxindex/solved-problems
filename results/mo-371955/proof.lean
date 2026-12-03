import OMAStatements.S_mo_371955

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  let f : ℝ → ℝ := (Iic 1).indicator (fun _ => 1)
  change (∀ t ≥ 1, (∫ s in (0:ℝ)..t, f s) = 1) ∧
    (∫ t in (0:ℝ)..1, t * (f t)^2) = 1/2 ∧
    ¬ IntegrableOn (fun t : ℝ => t * ((∫ s in (0:ℝ)..t, f s)/t)^2) (Ioi 1)
  have havg : ∀ t ≥ 1, (∫ s in (0:ℝ)..t, f s) = 1 := by
    intro t ht
    have hset : Ioc (0:ℝ) t ∩ Iic 1 = Ioc 0 1 := by
      ext s
      constructor
      · rintro ⟨⟨hs, _⟩, hs1⟩
        exact ⟨hs, hs1⟩
      · rintro ⟨hs, hs1⟩
        exact ⟨⟨hs, hs1.trans ht⟩, hs1⟩
    rw [intervalIntegral.integral_of_le (zero_le_one.trans ht)]
    rw [show f = (Iic 1).indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator measurableSet_Iic, setIntegral_const,
      Measure.real, Measure.restrict_apply measurableSet_Iic, inter_comm (Iic (1:ℝ)), hset]
    norm_num [Real.volume_Ioc]
  refine ⟨havg, ?_, ?_⟩
  · calc
      (∫ t in (0:ℝ)..1, t * (f t)^2) = ∫ t in (0:ℝ)..1, t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
        simp [f, indicator_of_mem (show t ∈ Iic (1:ℝ) from ht.2)]
      _ = 1/2 := by rw [integral_id]; norm_num
  · intro h
    have heq : EqOn (fun t : ℝ => t * ((∫ s in (0:ℝ)..t, f s)/t)^2)
        (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi 1) := by
      intro t ht
      have ht' : 1 < t := ht
      have ht0 : t ≠ 0 := by linarith
      change t * ((∫ s in (0:ℝ)..t, f s) / t)^2 = t ^ (-1 : ℝ)
      rw [havg t ht'.le, Real.rpow_neg_one]
      field_simp <;> ring
    have hpow := h.congr_fun heq measurableSet_Ioi
    have hlt : (-1 : ℝ) < -1 := (integrableOn_Ioi_rpow_iff (by norm_num)).mp hpow
    exact (lt_irrefl _ hlt)
