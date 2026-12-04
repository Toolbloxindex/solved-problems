import OMAStatements.S_mo_224130

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace OMA.S_mo_224130

theorem continuous_cdf_of_null_singletons (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ : ℝ → ℝ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hzero : (cdf μ).measure {x} = 0 := by
    rw [measure_cdf]
    exact measure_singleton x
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hzero
  apply (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.2
  rw [((cdf μ).right_continuous' x).rightLim_eq]
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) (sub_nonpos.mp hzero)

theorem iso_of_continuous_cumulative (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : ℝ → ℝ) (hcont : Continuous F) (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    (h_le : ∀ x, F x ≤ 1) (h_mass : ∀ x, ENNReal.ofReal (F x) = μ (Iic x)) :
    IsoModZero μ (volume.restrict (Icc (0 : ℝ) 1)) := by
  classical
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  -- On the open unit interval the quantile is the minimum of a closed upper level set.
  let Q : ℝ → ℝ := fun u =>
    if u ∈ Ioo (0 : ℝ) 1 then sInf {x : ℝ | u ≤ F x} else 0
  have hsection (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      F (Q u) = u ∧ ∀ x : ℝ, Q u ≤ x ↔ u ≤ F x := by
    obtain ⟨a, ha⟩ := (hbot.eventually (eventually_lt_nhds hu.1)).exists
    obtain ⟨b, hb⟩ := (htop.eventually (eventually_gt_nhds hu.2)).exists
    have hab : a ≤ b := le_of_not_gt fun h => (not_lt_of_ge (hmono h.le)) (ha.trans hb)
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
    let s : Set ℝ := {x | u ≤ F x}
    have hs : s.Nonempty := ⟨b, hb.le⟩
    have hbelow : BddBelow s := by
      refine ⟨a, fun x hx => le_of_not_gt ?_⟩
      intro hxa
      exact (not_le_of_gt ha) ((show u ≤ F x from hx).trans (hmono hxa.le))
    have hclosed : IsClosed s := isClosed_le continuous_const hcont
    have hinf : sInf s ∈ s := hclosed.csInf_mem hs hbelow
    have hQ : Q u = sInf s := if_pos hu
    have huF : u ≤ F (Q u) := by
      rw [hQ]
      exact hinf
    refine ⟨le_antisymm ?_ huF, fun x => ⟨fun hx => huF.trans (hmono hx), ?_⟩⟩
    · have hys : y ∈ s := le_of_eq hy.symm
      rw [hQ, ← hy]
      exact hmono (csInf_le hbelow hys)
    · rw [hQ]
      exact csInf_le hbelow
  have hQmeas : Measurable Q := by
    apply measurable_of_Iic
    intro x
    have he : Q ⁻¹' Iic x = (Ioo (0 : ℝ) 1 ∩ Iic (F x)) ∪
        (if 0 ≤ x then (Ioo (0 : ℝ) 1)ᶜ else ∅) := by
      ext u
      change Q u ≤ x ↔ (u ∈ Ioo (0 : ℝ) 1 ∧ u ≤ F x) ∨
        u ∈ (if 0 ≤ x then (Ioo (0 : ℝ) 1)ᶜ else ∅)
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · rw [(hsection u hu).2 x]
        by_cases hx : 0 ≤ x <;> simp [hu, hx]
      · have hQu : Q u = 0 := if_neg hu
        rw [hQu]
        by_cases hx : 0 ≤ x <;> simp [hu, hx]
    rw [he]
    refine (measurableSet_Ioo.inter measurableSet_Iic).union ?_
    split
    · exact measurableSet_Ioo.compl
    · exact MeasurableSet.empty
  have hνIoo : ∀ᵐ u ∂ν, u ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc,
      ν.ae_ne 0, ν.ae_ne 1] with u hu h0 h1
    exact ⟨lt_of_le_of_ne hu.1 h0.symm, lt_of_le_of_ne hu.2 h1⟩
  have : IsFiniteMeasure (ν.map Q) := ⟨by
    rw [Measure.map_apply hQmeas MeasurableSet.univ, preimage_univ]
    simp [ν, Real.volume_Icc]⟩
  have hQmap : ν.map Q = μ := by
    apply Measure.ext_of_Iic
    intro x
    rw [Measure.map_apply hQmeas measurableSet_Iic]
    calc
      ν (Q ⁻¹' Iic x) = ν (Iic (F x)) := by
        apply measure_congr
        filter_upwards [hνIoo] with u hu
        exact propext ((hsection u hu).2 x)
      _ = μ (Iic x) := by
        have hI : Iic (F x) ∩ Icc (0 : ℝ) 1 = Icc 0 (F x) := by
          ext u
          change (u ≤ F x ∧ 0 ≤ u ∧ u ≤ 1) ↔ (0 ≤ u ∧ u ≤ F x)
          exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans (h_le x)⟩⟩
        rw [show ν (Iic (F x)) = volume (Iic (F x) ∩ Icc (0 : ℝ) 1) from
          Measure.restrict_apply measurableSet_Iic, hI, Real.volume_Icc, sub_zero, h_mass]
  have hright : ∀ᵐ u ∂ν, F (Q u) = u := by
    filter_upwards [hνIoo] with u hu
    exact (hsection u hu).1
  have hFm := hcont.measurable
  have hFmap : μ.map F = ν := by
    rw [← hQmap, Measure.map_map hFm hQmeas]
    calc
      ν.map (F ∘ Q) = ν.map id := Measure.map_congr hright
      _ = ν := Measure.map_id
  have hleft : ∀ᵐ x ∂μ, Q (F x) = x := by
    rw [← hQmap]
    refine (ae_map_iff hQmeas.aemeasurable
      (measurableSet_eq_fun (hQmeas.comp hFm) measurable_id)).2 ?_
    filter_upwards [hright] with u hu
    change Q (F (Q u)) = Q u
    rw [hu]
  exact ⟨F, Q, hFm, hQmeas, hFmap, hQmap, hleft, hright⟩

end OMA.S_mo_224130

open OMA.S_mo_224130 in
theorem OMA.solution : type_of% @OMA.S_mo_224130.main := by
  intro μ _ _
  apply iso_of_continuous_cumulative μ (cdf μ)
  · exact continuous_cdf_of_null_singletons μ
  · exact monotone_cdf μ
  · exact tendsto_cdf_atBot μ
  · exact tendsto_cdf_atTop μ
  · exact cdf_le_one μ
  · exact ofReal_cdf μ
