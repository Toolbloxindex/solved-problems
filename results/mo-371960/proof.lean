import OMAStatements.S_mo_371960

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped Topology ENNReal NNReal
open OMA.S_mo_371960

private lemma mo371960_minkowski_of_power_bounds {A : Set ℝ} {s c C : ℝ}
    (hne : A.Nonempty) (hb : Bornology.IsBounded A) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ r ∈ Ioo (0 : ℝ) 1,
      c * r ^ (1 - s) ≤ (volume (Metric.thickening r A)).toReal ∧
        (volume (Metric.thickening r A)).toReal ≤ C * r ^ (1 - s)) :
    HasMinkowskiDimension A s := by
  refine ⟨hne, hb, ?_⟩
  have hlog : Tendsto Real.log (𝓝[(Ioo (0 : ℝ) 1)] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.mono_left (nhdsWithin_mono _ fun _ hr => hr.1)
  have hinv := tendsto_inv_atBot_zero.comp hlog
  have hl (b : ℝ) : Tendsto (fun r : ℝ => s - Real.log b * (Real.log r)⁻¹)
      (𝓝[(Ioo (0 : ℝ) 1)] 0) (𝓝 s) := by
    simpa [Function.comp_def] using tendsto_const_nhds.sub (hinv.const_mul (Real.log b))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl c) (hl C)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hrlog : Real.log r < 0 := Real.log_neg hr.1 hr.2
    have hp : 0 < r ^ (1 - s) := Real.rpow_pos_of_pos hr.1 _
    have hv : 0 < (volume (Metric.thickening r A)).toReal :=
      (mul_pos hc hp).trans_le (h r hr).1
    have hh := Real.log_le_log (mul_pos hc hp) (h r hr).1
    rw [Real.log_mul hc.ne' hp.ne', Real.log_rpow hr.1] at hh
    have hdiv := mul_le_mul_of_nonpos_right hh (inv_nonpos.mpr hrlog.le)
    simp only [← div_eq_mul_inv] at hdiv
    rw [add_div, mul_div_assoc, div_self hrlog.ne, mul_one] at hdiv
    simp only [div_eq_mul_inv] at hdiv ⊢
    linarith
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hrlog : Real.log r < 0 := Real.log_neg hr.1 hr.2
    have hp : 0 < r ^ (1 - s) := Real.rpow_pos_of_pos hr.1 _
    have hv : 0 < (volume (Metric.thickening r A)).toReal :=
      (mul_pos hc hp).trans_le (h r hr).1
    have hh := Real.log_le_log hv (h r hr).2
    rw [Real.log_mul hC.ne' hp.ne', Real.log_rpow hr.1] at hh
    have hdiv := mul_le_mul_of_nonpos_right hh (inv_nonpos.mpr hrlog.le)
    simp only [← div_eq_mul_inv] at hdiv
    rw [add_div, mul_div_assoc, div_self hrlog.ne, mul_one] at hdiv
    simp only [div_eq_mul_inv] at hdiv ⊢
    linarith

private lemma mo371960_singleton_minkowski :
    HasMinkowskiDimension ({0} : Set ℝ) 0 := by
  refine mo371960_minkowski_of_power_bounds (c := 2) (C := 2)
    (singleton_nonempty _) Bornology.isBounded_singleton (by norm_num) (by norm_num) ?_
  intro r hr
  rw [Metric.thickening_singleton, Real.volume_ball, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hr.1.le)]
  simp

private lemma mo371960_charFun_of_support_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ.support ⊆ {0}) (ξ : ℝ) : charFun μ ξ = 1 := by
  have ha : ∀ᶠ x in ae μ, x ∈ ({0} : Set ℝ) :=
    ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr hμ) Measure.measure_compl_support)
  rw [charFun_apply]
  calc
    _ = ∫ _ : ℝ, (1 : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      simp only [mem_singleton_iff] at hx
      simp [hx]
    _ = 1 := by simp

private lemma mo371960_singleton_fourier : HasFourierDimension ({0} : Set ℝ) 0 := by
  refine ⟨MeasurableSet.singleton _, ?_⟩
  have h0 : (0 : ℝ) ∈ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.support ⊆ ({0} : Set ℝ) ∧
        charFun μ =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-t / 2))} := by
    refine ⟨by norm_num, Measure.dirac 0, inferInstance, ?_, ?_⟩
    · exact Measure.support_subset_of_isClosed isClosed_singleton (by simp)
    · apply IsBigO.of_bound 1
      filter_upwards [] with x
      simp [charFun_dirac]
  refine ⟨?_, fun y hy => hy h0⟩
  intro t ht
  change t ∈ Icc (0 : ℝ) 1 ∧ _ at ht
  rcases ht with ⟨ht, μ, hμ, hsupp, hdec⟩
  by_contra! hpos
  obtain ⟨c, hc, hbound⟩ := hdec.exists_nonneg
  have hb : ∀ᶠ x : ℝ in cocompact ℝ, 1 ≤ c * |x| ^ (-t / 2) := by
    filter_upwards [hbound.bound] with x hx
    simpa [mo371960_charFun_of_support_zero hsupp, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)] using hx
  obtain ⟨K, hK, hdisj⟩ := mem_cocompact.mp hb
  obtain ⟨B, hB⟩ := hK.bddAbove
  let x := max (B + 1) ((c + 1) ^ (2 / t))
  have hxpos : 0 < x := (Real.rpow_pos_of_pos (by linarith : 0 < c + 1) _).trans_le (le_max_right _ _)
  have hxK : x ∉ K := fun hx => by
    have := hB hx
    have : B + 1 ≤ x := le_max_left _ _
    linarith
  have hx := hdisj hxK
  change 1 ≤ c * |x| ^ (-t / 2) at hx
  rw [abs_of_pos hxpos, show -t / 2 = -(t / 2) by ring, Real.rpow_neg hxpos.le,
    ← div_eq_mul_inv] at hx
  have hc' : c + 1 ≤ x ^ (t / 2) := by
    have hh := Real.rpow_le_rpow
      (Real.rpow_nonneg (by linarith : 0 ≤ c + 1) (2 / t)) (le_max_right (B + 1) _)
      (by linarith : 0 ≤ t / 2)
    rw [← Real.rpow_mul (by linarith : 0 ≤ c + 1),
      show (2 / t) * (t / 2) = 1 by field_simp, Real.rpow_one] at hh
    exact hh
  have := (le_div_iff₀ (Real.rpow_pos_of_pos hxpos _)).mp hx
  linarith

private lemma mo371960_interval_fourier :
    HasFourierDimension (Icc (0 : ℝ) 1) 1 := by
  refine ⟨measurableSet_Icc, ?_⟩
  have h1 : (1 : ℝ) ∈ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.support ⊆ Icc (0 : ℝ) 1 ∧
        charFun μ =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-t / 2))} := by
    let μ : Measure ℝ := volume.restrict (Icc 0 1)
    have hμ : IsProbabilityMeasure μ := by
      rw [isProbabilityMeasure_iff, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    refine ⟨by norm_num, μ, hμ, ?_, ?_⟩
    · exact Measure.support_subset_of_isClosed isClosed_Icc (ae_restrict_mem measurableSet_Icc)
    · apply IsBigO.of_bound 2
      have hfreq : ∀ᶠ ξ : ℝ in cocompact ℝ, 1 ≤ |ξ| := by
        refine mem_cocompact.mpr ⟨Icc (-1) 1, isCompact_Icc, fun ξ hξ => ?_⟩
        change 1 ≤ |ξ|
        by_contra! h
        have hh := abs_lt.mp h
        exact hξ ⟨hh.1.le, hh.2.le⟩
      filter_upwards [hfreq] with ξ hξ
      have hξa : 0 < |ξ| := by linarith
      have hξ' : ξ ≠ 0 := by
        intro he
        norm_num [he] at hξ
      have hc : (ξ : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hξ') Complex.I_ne_zero
      have hf : charFun μ ξ =
          (Complex.exp ((ξ : ℂ) * Complex.I) - 1) / ((ξ : ℂ) * Complex.I) := by
        rw [charFun_apply]
        change (∫ x in Icc (0 : ℝ) 1, Complex.exp (↑(inner ℝ x ξ) * Complex.I)) = _
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        have he (x : ℝ) : (↑(inner ℝ x ξ) : ℂ) * Complex.I =
            ((ξ : ℂ) * Complex.I) * (x : ℂ) := by
          rw [Real.inner_apply, Complex.ofReal_mul]
          ring
        simp_rw [he]
        simpa using integral_exp_mul_complex (a := 0) (b := 1) hc
      have hnum : ‖Complex.exp ((ξ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
        calc
          _ ≤ ‖Complex.exp ((ξ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by simp [Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [hf, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      change _ ≤ 2 * ‖|ξ| ^ ((-1 : ℝ) / 2)‖
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hξa.le _)]
      refine (div_le_div_of_nonneg_right hnum hξa.le).trans ?_
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)) (by norm_num)
  exact ⟨fun t ht => ht.1.2, fun _ hy => hy h1⟩

private lemma mo371960_thickening_Icc {r : ℝ} (hr : 0 < r) :
    Metric.thickening r (Icc (0 : ℝ) 1) = Ioo (-r) (1 + r) := by
  ext x
  rw [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨z, hz, hxz⟩
    change 0 ≤ z ∧ z ≤ 1 at hz
    rw [Real.dist_eq, abs_lt] at hxz
    exact ⟨by linarith [hz.1, hxz.1], by linarith [hz.2, hxz.2]⟩
  · rintro ⟨hx₁, hx₂⟩
    by_cases h₁ : x < 0
    · refine ⟨0, by norm_num, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    by_cases h₂ : 1 < x
    · refine ⟨1, by norm_num, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact ⟨x, ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩, by simpa using hr⟩

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped Topology ENNReal NNReal

private lemma mo371960_interval_minkowski :
    HasMinkowskiDimension (Icc (0 : ℝ) 1) 1 := by
  refine mo371960_minkowski_of_power_bounds (c := 1) (C := 3)
    ⟨0, by norm_num⟩ isCompact_Icc.isBounded (by norm_num) (by norm_num) ?_
  intro r hr
  rw [mo371960_thickening_Icc hr.1, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [hr.1])]
  simp only [sub_self, Real.rpow_zero, mul_one]
  constructor <;> linarith [hr.1, hr.2]

private lemma mo371960_interval_dimH :
    dimH (Icc (0 : ℝ) 1) = 1 := by
  let I : Set ℝ := Icc 0 1
  let f (z : ℤ) (x : ℝ) := (z : ℝ) + x
  have hcover : (⋃ z : ℤ, f z '' I) = univ := by
    refine eq_univ_of_forall fun x => ?_
    refine mem_iUnion.mpr ⟨⌊x⌋, x - (⌊x⌋ : ℝ), ?_, ?_⟩
    · exact ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
    · change (⌊x⌋ : ℝ) + (x - (⌊x⌋ : ℝ)) = x
      ring
  have hdim (z : ℤ) : dimH (f z '' I) = dimH I := by
    have hi : Isometry (f z) := by
      intro x y
      simp only [f, edist_dist, Real.dist_eq, add_sub_add_left_eq_sub]
    exact hi.dimH_image I
  have he : dimH (univ : Set ℝ) = dimH I := by
    rw [← hcover, dimH_iUnion]
    simp only [hdim, iSup_const]
  exact he.symm.trans Real.dimH_univ

private lemma mo371960_lintegral_ball (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) : (∫⁻ y : ℝ, μ (Metric.ball y r)) = ENNReal.ofReal (2 * r) := by
  classical
  let S : Set (ℝ × ℝ) := {p | dist p.2 p.1 < r}
  let f : ℝ × ℝ → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hS : MeasurableSet S := (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hf : Measurable f := measurable_const.indicator hS
  have h₁ (y : ℝ) : (∫⁻ x : ℝ, f (y, x) ∂μ) = μ (Metric.ball y r) := by
    have hh : (fun x : ℝ => f (y, x)) = (Metric.ball y r).indicator (fun _ => 1) := by
      funext x
      rfl
    rw [hh, lintegral_indicator_const Metric.isOpen_ball.measurableSet, one_mul]
  have h₂ (x : ℝ) : (∫⁻ y : ℝ, f (y, x)) = ENNReal.ofReal (2 * r) := by
    have hh : (fun y : ℝ => f (y, x)) = (Metric.ball x r).indicator (fun _ => 1) := by
      funext y
      change (if dist x y < r then (1 : ℝ≥0∞) else 0) = _
      rw [indicator_apply]
      simp only [Metric.mem_ball, dist_comm x y]
    rw [hh, lintegral_indicator_const Metric.isOpen_ball.measurableSet, one_mul, Real.volume_ball]
  simp_rw [← h₁]
  rw [lintegral_lintegral_swap (f := fun y x => f (y, x)) hf.aemeasurable]
  simp [h₂]

private lemma mo371960_volume_of_ahlfors {A : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hμ : μ.support ⊆ A)
    (hlower : ∀ x ∈ A, ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (c * r ^ s) ≤ μ (Metric.ball x r))
    (hupper : ∀ x : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ∀ r ∈ Ioo (0 : ℝ) 1,
      (2 / C) * r ^ (1 - s) ≤ (volume (Metric.thickening r A)).toReal ∧
        (volume (Metric.thickening r A)).toReal ≤ (4 / c) * r ^ (1 - s) := by
  intro r hr
  let U := Metric.thickening r A
  have hU : MeasurableSet U := Metric.isOpen_thickening.measurableSet
  have hp : 0 < r ^ s := Real.rpow_pos_of_pos hr.1 _
  have hus : ENNReal.ofReal (c * r ^ s) * volume U ≤ ENNReal.ofReal (4 * r) := by
    have hpt : U.indicator (fun _ => ENNReal.ofReal (c * r ^ s)) ≤
        fun y => μ (Metric.ball y (2 * r)) := by
      intro y
      by_cases hy : y ∈ U
      · obtain ⟨x, hx, hxy⟩ := Metric.mem_thickening_iff.mp hy
        rw [indicator_of_mem hy]
        apply (hlower x hx r hr).trans
        apply measure_mono
        intro z hz
        change dist z x < r at hz
        have htri := dist_triangle z x y
        rw [dist_comm x y] at htri
        change dist z y < 2 * r
        linarith
      · simp [indicator_of_notMem hy]
    have h := lintegral_mono (μ := volume) hpt
    rw [lintegral_indicator_const hU, mo371960_lintegral_ball μ (r := 2 * r) (by linarith [hr.1])] at h
    simpa only [show (2 : ℝ) * (2 * r) = 4 * r by ring] using h
  have hls : ENNReal.ofReal (2 * r) ≤ ENNReal.ofReal (C * r ^ s) * volume U := by
    have hpt : (fun y => μ (Metric.ball y r)) ≤
        U.indicator (fun _ => ENNReal.ofReal (C * r ^ s)) := by
      intro y
      by_cases hy : y ∈ U
      · simpa only [indicator_of_mem hy] using hupper y r hr
      · rw [indicator_of_notMem hy]
        apply le_of_eq
        apply measure_mono_null _ Measure.measure_compl_support
        intro x hx hx'
        exact hy (Metric.mem_thickening_iff.mpr ⟨x, hμ hx', by simpa [dist_comm] using hx⟩)
    have h := lintegral_mono (μ := volume) hpt
    rwa [lintegral_indicator_const hU, mo371960_lintegral_ball μ hr.1] at h
  have hvol : volume U ≠ ∞ := by
    intro he
    rw [he, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hc hp)))] at hus
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hus)
  have hus' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hus
  have hls' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol) hls
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hc.le hp.le),
    ENNReal.toReal_ofReal (by linarith [hr.1] : 0 ≤ 4 * r)] at hus'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC.le hp.le),
    ENNReal.toReal_ofReal (by linarith [hr.1] : 0 ≤ 2 * r)] at hls'
  have hex : r ^ (1 - s) * r ^ s = r := by
    rw [← Real.rpow_add hr.1, sub_add_cancel, Real.rpow_one]
  change (2 / C) * r ^ (1 - s) ≤ (volume U).toReal ∧
      (volume U).toReal ≤ (4 / c) * r ^ (1 - s)
  have he (d k : ℝ) (hd : d ≠ 0) : (d * r ^ s) * ((k / d) * r ^ (1 - s)) = k * r := by
    calc
      _ = (k / d * d) * (r ^ (1 - s) * r ^ s) := by ring
      _ = _ := by rw [hex, div_mul_cancel₀ _ hd]
  constructor
  · apply (mul_le_mul_iff_right₀ (mul_pos hC hp)).mp
    rw [he C 2 hC.ne']
    exact hls'
  · apply (mul_le_mul_iff_right₀ (mul_pos hc hp)).mp
    rw [he c 4 hc.ne']
    exact hus'

private noncomputable def mo371960_phase (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

private lemma mo371960_phase_add (u v : ℝ) :
    mo371960_phase (u + v) = mo371960_phase u * mo371960_phase v := by
  simp only [mo371960_phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma mo371960_phase_integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ}
    (hg : Continuous g) : Integrable (fun x => mo371960_phase (g x)) μ := by
  apply Integrable.of_bound (C := 1)
  · have hcont : Continuous (fun x => mo371960_phase (g x)) := by
      unfold mo371960_phase
      fun_prop
    exact hcont.aestronglyMeasurable
  · exact Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I (g x)).le

private lemma mo371960_charFun_phase (μ : Measure ℝ) (t : ℝ) :
    charFun μ t = ∫ x, mo371960_phase (x * t) ∂μ := by
  simp only [charFun_apply, Real.inner_apply, mo371960_phase]

private lemma mo371960_fourier_correlation (μ ν ρ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (r : ℝ) :
    (∫ ξ, charFun μ (ξ / r) * charFun ν (-(ξ / r)) ∂ρ) =
      ∫ p : ℝ × ℝ, charFun ρ ((p.1 - p.2) / r) ∂(μ.prod ν) := by
  let f (ξ : ℝ) (p : ℝ × ℝ) := mo371960_phase ((p.1 - p.2) * (ξ / r))
  have hf : Integrable (Function.uncurry f) (ρ.prod (μ.prod ν)) := by
    apply mo371960_phase_integrable
    fun_prop
  have hleft (ξ : ℝ) :
      charFun μ (ξ / r) * charFun ν (-(ξ / r)) =
        ∫ p : ℝ × ℝ, f ξ p ∂(μ.prod ν) := by
    rw [mo371960_charFun_phase, mo371960_charFun_phase]
    have he (p : ℝ × ℝ) : f ξ p =
        mo371960_phase (p.1 * (ξ / r)) * mo371960_phase (p.2 * (-(ξ / r))) := by
      rw [← mo371960_phase_add]
      change mo371960_phase ((p.1 - p.2) * (ξ / r)) =
        mo371960_phase (p.1 * (ξ / r) + p.2 * (-(ξ / r)))
      exact congrArg mo371960_phase (by ring)
    simp_rw [he]
    exact (integral_prod_mul (fun x => mo371960_phase (x * (ξ / r)))
      (fun y => mo371960_phase (y * (-(ξ / r))))).symm
  have hright (p : ℝ × ℝ) :
      charFun ρ ((p.1 - p.2) / r) = ∫ ξ, f ξ p ∂ρ := by
    rw [mo371960_charFun_phase]
    congr 1
    funext ξ
    change mo371960_phase (ξ * ((p.1 - p.2) / r)) = mo371960_phase ((p.1 - p.2) * (ξ / r))
    congr 1
    ring
  simp_rw [hleft, hright]
  exact integral_integral_swap hf

private lemma mo371960_global_decay {f : ℝ → ℂ} {α : ℝ}
    (hα : 0 ≤ α) (hf : ∀ ξ, ‖f ξ‖ ≤ 1)
    (h : f =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ≠ 0, ‖f ξ‖ ≤ C * |ξ| ^ (-α) := by
  obtain ⟨c, hc, hbound⟩ := h.exists_nonneg
  obtain ⟨K, hK, hs⟩ := mem_cocompact.mp hbound.bound
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  let R := max 1 (max |a| |b|)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let C := max c (R ^ α)
  have hc' : 0 < C := (Real.rpow_pos_of_pos hR _).trans_le (le_max_right _ _)
  refine ⟨C, hc', fun ξ hξ => ?_⟩
  have hξ' : 0 < |ξ| := abs_pos.mpr hξ
  have hp := Real.rpow_pos_of_pos hξ' α
  by_cases hξK : ξ ∈ K
  · have hsmall : |ξ| ≤ R := by
      apply abs_le.mpr
      constructor
      · have ha' : |a| ≤ R := (le_max_left _ _).trans (le_max_right (1 : ℝ) _)
        linarith [neg_abs_le a, ha hξK]
      · have hb' : |b| ≤ R := (le_max_right _ _).trans (le_max_right (1 : ℝ) _)
        linarith [le_abs_self b, hb hξK]
    have hpow : |ξ| ^ α ≤ C :=
      (Real.rpow_le_rpow hξ'.le hsmall hα).trans (le_max_right _ _)
    rw [Real.rpow_neg hξ'.le, ← div_eq_mul_inv]
    exact (hf ξ).trans ((le_div_iff₀ hp).mpr (by simpa using hpow))
  · have hξb := hs hξK
    change ‖f ξ‖ ≤ c * ‖|ξ| ^ (-α)‖ at hξb
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hξ'.le _)] at hξb
    exact hξb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ'.le _))

private lemma mo371960_correlation_lower {A : Set ℝ} (μ ν ρ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {s c r k₀ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) (hk₀ : 0 < k₀)
    (hsupp : μ.support ⊆ A)
    (hmass : ∀ x ∈ A, ENNReal.ofReal (c * r ^ s) ≤ ν (Metric.ball x r))
    (k : ℝ → ℝ) (hk : Continuous k)
    (hnonneg : ∀ u, 0 ≤ k u) (hnear : ∀ u, |u| < 1 → k₀ ≤ k u)
    (hchar : ∀ u, charFun ρ u = (k u : ℂ)) :
    k₀ * (c * r ^ s) ≤
      (∫ ξ, charFun μ (ξ / r) * charFun ν (-(ξ / r)) ∂ρ).re := by
  let f (p : ℝ × ℝ) := k ((p.1 - p.2) / r)
  have hkbound (u : ℝ) : ‖k u‖ ≤ 1 := by
    have h := norm_charFun_le_one (μ := ρ) u
    rw [hchar, Complex.norm_real] at h
    exact h
  have hfcont : Continuous f := by fun_prop
  have hf : Integrable f (μ.prod ν) :=
    Integrable.of_bound hfcont.aestronglyMeasurable 1 (Eventually.of_forall fun p => hkbound _)
  rw [mo371960_fourier_correlation]
  simp_rw [hchar]
  change _ ≤ (∫ p, (f p : ℂ) ∂(μ.prod ν)).re
  rw [integral_complex_ofReal, Complex.ofReal_re, integral_prod f hf]
  have hae : ∀ᵐ x ∂μ, x ∈ A :=
    ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr hsupp) Measure.measure_compl_support)
  have hpt : ∀ᵐ x ∂μ, k₀ * (c * r ^ s) ≤ ∫ y, f (x, y) ∂ν := by
    filter_upwards [hae] with x hx
    have hfx : Integrable (fun y => f (x, y)) ν :=
      Integrable.of_bound (hfcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        1 (Eventually.of_forall fun y => hkbound _)
    have hle : (Metric.ball x r).indicator (fun _ => k₀) ≤ fun y => f (x, y) := by
      intro y
      by_cases hy : y ∈ Metric.ball x r
      · rw [indicator_of_mem hy]
        apply hnear
        rw [abs_div, abs_of_pos hr.1, div_lt_one hr.1]
        simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hy
      · rw [indicator_of_notMem hy]
        exact hnonneg _
    have hi := integral_mono
      ((integrable_const k₀).indicator Metric.isOpen_ball.measurableSet) hfx hle
    rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul] at hi
    change (ν (Metric.ball x r)).toReal * k₀ ≤ _ at hi
    have hm := ENNReal.toReal_mono (measure_ne_top ν _) (hmass x hx)
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hr.1.le _))] at hm
    exact (mul_le_mul_of_nonneg_left hm hk₀.le).trans (by simpa only [mul_comm] using hi)
  simpa using integral_mono_ae (integrable_const (k₀ * (c * r ^ s))) hf.integral_prod_left hpt

private lemma mo371960_fourier_upper_of_kernel {A : Set ℝ} {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {s t c k₀ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : 0 < c) (hk₀ : 0 < k₀) (hνsupp : ν.support ⊆ A)
    (hmass : ∀ x ∈ A, ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (c * r ^ s) ≤ μ (Metric.ball x r))
    (hμdec : ∀ u ∈ Ico (0 : ℝ) s,
      charFun μ =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-u / 2)))
    (hνdec : charFun ν =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-t / 2)))
    (k : ℝ → ℝ) (hk : Continuous k)
    (hnonneg : ∀ u, 0 ≤ k u) (hnear : ∀ u, |u| < 1 → k₀ ≤ k u)
    (hchar : ∀ u, charFun ρ u = (k u : ℂ))
    (hzero : ρ {0} = 0)
    (hmom : ∀ q ∈ Ioo (0 : ℝ) 1, Integrable (fun ξ : ℝ => |ξ| ^ (-q)) ρ) :
    t ≤ s := by
  by_contra! hst
  let u := (max 0 (2 * s - t) + s) / 2
  have hul : 0 ≤ u := by dsimp [u]; positivity
  have hur : u < s := by
    have hh : max 0 (2 * s - t) < s := max_lt hs₀ (by linarith)
    dsimp [u]
    linarith
  let q := (t + u) / 2
  have hsq : s < q := by
    have hh := le_max_right (0 : ℝ) (2 * s - t)
    dsimp [q, u]
    linarith
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨hs₀.trans hsq, by dsimp [q]; linarith [ht.2, hur]⟩
  have hμd := hμdec u ⟨hul, hur⟩
  have e (z : ℝ) : -z / 2 = -(z / 2) := by ring
  simp only [e] at hμd hνdec
  obtain ⟨D, hD, hDb⟩ := mo371960_global_decay (by linarith : 0 ≤ u / 2)
    (fun ξ => norm_charFun_le_one ξ) hμd
  obtain ⟨E, hE, hEb⟩ := mo371960_global_decay (by linarith [ht.1] : 0 ≤ t / 2)
    (fun ξ => norm_charFun_le_one ξ) hνdec
  let J := ∫ ξ : ℝ, |ξ| ^ (-q) ∂ρ
  let B := E * D * J
  have hdecay (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      k₀ * (c * r ^ s) ≤ B * r ^ q := by
    let f (ξ : ℝ) := charFun ν (ξ / r) * charFun μ (-(ξ / r))
    have hf : Integrable f ρ := by
      apply Integrable.of_bound (C := 1)
      · exact ((continuous_charFun.comp (continuous_id.div_const r)).mul
          (continuous_charFun.comp (continuous_id.div_const r).neg)).aestronglyMeasurable
      · exact Eventually.of_forall fun ξ => by
          dsimp [f]
          rw [norm_mul]
          nlinarith [norm_charFun_le_one (μ := ν) (ξ / r), norm_charFun_le_one (μ := μ) (-(ξ / r)),
            mul_nonneg (norm_nonneg (charFun ν (ξ / r)))
              (sub_nonneg.mpr (norm_charFun_le_one (μ := μ) (-(ξ / r))))]
    have ha : ∀ᵐ ξ ∂ρ, ξ ≠ (0 : ℝ) := by
      rw [ae_iff]
      simpa using hzero
    have hpt : ∀ᵐ ξ ∂ρ, ‖f ξ‖ ≤ (E * D * r ^ q) * |ξ| ^ (-q) := by
      filter_upwards [ha] with ξ hξ
      have hp := abs_pos.mpr hξ
      have heq : -(t / 2) + -(u / 2) = -q := by dsimp [q]; ring
      rw [show ‖f ξ‖ = ‖charFun ν (ξ / r)‖ * ‖charFun μ (-(ξ / r))‖ by simp [f]]
      calc
        _ ≤ (E * |ξ / r| ^ (-(t / 2))) * (D * |-(ξ / r)| ^ (-(u / 2))) :=
          mul_le_mul (hEb _ (div_ne_zero hξ hr.1.ne')) (hDb _ (neg_ne_zero.mpr (div_ne_zero hξ hr.1.ne')))
            (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [abs_neg]
          calc
            _ = E * D * (|ξ / r| ^ (-(t / 2)) * |ξ / r| ^ (-(u / 2))) := by ring
            _ = _ := by
              rw [← Real.rpow_add (abs_pos.mpr (div_ne_zero hξ hr.1.ne')), heq,
                abs_div, abs_of_pos hr.1, Real.div_rpow hp.le hr.1.le, Real.rpow_neg hr.1.le,
                div_inv_eq_mul]
              ring
    calc
      _ ≤ (∫ ξ, f ξ ∂ρ).re :=
        mo371960_correlation_lower ν μ ρ hr hc hk₀ hνsupp (fun x hx => hmass x hx r hr)
          k hk hnonneg hnear hchar
      _ ≤ ‖∫ ξ, f ξ ∂ρ‖ := Complex.re_le_norm _
      _ ≤ ∫ ξ, ‖f ξ‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, (E * D * r ^ q) * |ξ| ^ (-q) ∂ρ :=
        integral_mono_ae hf.norm ((hmom q hq).const_mul _) hpt
      _ = _ := by rw [integral_const_mul]; dsimp [B, J]; ring
  have hspos : 0 < q - s := sub_pos.mpr hsq
  let z := min (1 / 2) ((k₀ * c) / (2 * (|B| + 1)))
  have hzpos : 0 < z := by dsimp [z]; positivity
  have hzlt : z < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let r := z ^ (1 / (q - s))
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hzpos _, Real.rpow_lt_one hzpos.le hzlt (one_div_pos.mpr hspos)⟩
  have hrr : r ^ (q - s) = z := by
    dsimp [r]
    rw [← Real.rpow_mul hzpos.le, one_div_mul_cancel hspos.ne', Real.rpow_one]
  have hqeq : r ^ q = r ^ (q - s) * r ^ s := by
    rw [← Real.rpow_add hr.1, sub_add_cancel]
  have hh := hdecay r hr
  rw [hqeq, hrr, ← mul_assoc, ← mul_assoc] at hh
  have hh' : k₀ * c ≤ B * z := le_of_mul_le_mul_right hh (Real.rpow_pos_of_pos hr.1 _)
  have hzB : z ≤ (k₀ * c) / (2 * (|B| + 1)) := min_le_right _ _
  have Bpos : 0 < |B| + 1 := by positivity
  have hzB' := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) Bpos)).mp hzB
  have hhB := mul_le_mul_of_nonneg_right (show B ≤ |B| + 1 by linarith [le_abs_self B]) hzpos.le
  nlinarith

private lemma mo371960_gaussian_moment {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun ξ : ℝ => |ξ| ^ (-q)) (gaussianReal 0 1) := by
  let g (x : ℝ) := x ^ (-q) * Real.exp (-(1 / 2) * x ^ 2)
  have hg : Integrable g volume :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith [hq.2])
  have hg' : Integrable (fun x => g (-x)) volume := hg.comp_neg
  have habs : Integrable (fun x : ℝ => |x| ^ (-q) * Real.exp (-(1 / 2) * x ^ 2)) volume := by
    apply (hg.norm.add hg'.norm).mono'
    · exact (measurable_id.abs.pow_const _ |>.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [] with x
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
        exact le_add_of_nonneg_right (norm_nonneg (g (-x)))
      · have hx' := le_of_not_ge hx
        rw [abs_of_nonpos hx']
        have hsq : (-x) ^ 2 = x ^ 2 := by ring
        change ‖(-x) ^ (-q) * Real.exp (-(1 / 2) * x ^ 2)‖ ≤ ‖g x‖ + ‖g (-x)‖
        simpa only [g, hsq] using le_add_of_nonneg_left (a := ‖g (-x)‖) (norm_nonneg (g x))
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff]
  · have hpdf (x : ℝ) : (gaussianPDF 0 1 x).toReal =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
      rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
      norm_num [gaussianPDFReal]
      rw [show -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 by ring]
      simp [neg_mul]
    simp_rw [hpdf]
    have he (x : ℝ) :
        |x| ^ (-q) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2)) =
          (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ (-q) * Real.exp (-(1 / 2) * x ^ 2)) := by ring
    simp_rw [he]
    exact habs.const_mul _
  · exact measurable_gaussianPDF _ _
  · exact Eventually.of_forall fun x => by
      rw [gaussianPDF]
      exact ENNReal.ofReal_lt_top

private lemma mo371960_gaussian_kernel (u : ℝ) :
    charFun (gaussianReal 0 1) u = (Real.exp (-(u ^ 2) / 2) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  push_cast
  norm_num
  ring

private lemma mo371960_ball_upper_dimH {A : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s C : ℝ} (hs : 0 ≤ s) (hC : 0 < C) (hμ : μ.support ⊆ A)
    (hu : ∀ x : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ENNReal.ofReal s ≤ dimH A := by
  let c := ENNReal.ofReal C
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  let ν := c⁻¹ • μ
  have hν : ν ≤ Measure.hausdorffMeasure s := by
    refine Measure.le_hausdorffMeasure s ν (ENNReal.ofReal (1 / 2)) (by norm_num) ?_
    intro S hS
    have hdf : Metric.ediam S ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
    let d := (Metric.ediam S).toReal
    have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
    have hd₁ : d < 1 := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
      rw [ENNReal.toReal_ofReal (by norm_num)] at hh
      linarith
    have hd : ENNReal.ofReal d = Metric.ediam S := ENNReal.ofReal_toReal hdf
    by_cases hem : S = ∅
    · simp [hem]
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hem
    have hradius (r : ℝ) (hr : r ∈ Ioo d 1) :
        μ S ≤ ENNReal.ofReal (C * r ^ s) := by
      apply (measure_mono (t := Metric.ball x r) ?_).trans (hu x r ⟨hd₀.trans_lt hr.1, hr.2⟩)
      intro y hy
      have h := ENNReal.toReal_mono hdf (Metric.edist_le_ediam_of_mem hy hx)
      have hdxy : dist y x ≤ d := by simpa [edist_dist] using h
      exact hdxy.trans_lt hr.1
    have hnb : NeBot (𝓝[Ioo d 1] d) := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      rw [closure_Ioo hd₁.ne]
      exact ⟨le_rfl, hd₁.le⟩
    letI : NeBot (𝓝[Ioo d 1] d) := hnb
    have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r ^ s))
        (𝓝[Ioo d 1] d) (𝓝 (ENNReal.ofReal (C * d ^ s))) := by
      have hc' : ContinuousAt (fun r : ℝ => r ^ s) d := Real.continuousAt_rpow_const d s (Or.inr hs)
      exact (ENNReal.continuous_ofReal.continuousAt.comp (hc'.const_mul C)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ r : ℝ in 𝓝[Ioo d 1] d, r ∈ Ioo d 1 := self_mem_nhdsWithin
    have hμS : μ S ≤ ENNReal.ofReal (C * d ^ s) :=
      ge_of_tendsto hlim (hev.mono fun r hr => hradius r hr)
    rw [← hd, ENNReal.ofReal_rpow_of_nonneg hd₀ hs]
    change c⁻¹ * μ S ≤ ENNReal.ofReal (d ^ s)
    have hh : c⁻¹ * μ S ≤ c⁻¹ * ENNReal.ofReal (C * d ^ s) := by gcongr
    refine hh.trans_eq ?_
    rw [ENNReal.ofReal_mul hC.le, ← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul]
  have hfull : μ A = 1 := by
    have ha : A ∈ ae μ := ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr hμ)
      Measure.measure_compl_support)
    rw [measure_congr (eventuallyEq_univ.mpr ha), measure_univ]
  have hpos : ν A ≠ 0 := by
    change c⁻¹ * μ A ≠ 0
    rw [hfull, mul_one]
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hp : Measure.hausdorffMeasure s A ≠ 0 :=
    fun he => hpos (le_antisymm (he ▸ hν A) bot_le)
  let t := NNReal.mk s hs
  have ht : (t : ℝ≥0∞) ≤ dimH A := le_dimH_of_hausdorffMeasure_ne_zero (d := t) hp
  rw [ENNReal.ofReal_eq_coe_nnreal hs]
  exact ht

private lemma mo371960_pack_bound {A : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s c r : ℝ} (hc : 0 < c) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hl : ∀ x ∈ A, ∀ q ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (c * q ^ s) ≤ μ (Metric.ball x q))
    (p : Finset ℝ) (hp : (↑p : Set ℝ) ⊆ A)
    (hsep : (↑p : Set ℝ).Pairwise fun x y => r ≤ dist x y) :
    (p.card : ℝ) * (c * (r / 2) ^ s) ≤ 1 := by
  let B (x : ℝ) := Metric.ball x (r / 2)
  have hdis : (↑p : Set ℝ).PairwiseDisjoint B := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun z hzx hzy => ?_
    have h := hsep hx hy hxy
    change dist z x < r / 2 at hzx
    change dist z y < r / 2 at hzy
    have htr := dist_triangle x z y
    rw [dist_comm x z] at htr
    linarith
  have hpos : 0 < c * (r / 2) ^ s := mul_pos hc (Real.rpow_pos_of_pos (by linarith [hr.1]) _)
  have hsum : (∑ x ∈ p, ENNReal.ofReal (c * (r / 2) ^ s)) ≤ 1 := by
    calc
      _ ≤ ∑ x ∈ p, μ (B x) := Finset.sum_le_sum fun x hx =>
        hl x (hp hx) (r / 2) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      _ = μ (⋃ x ∈ p, B x) := (measure_biUnion_finset hdis
        (fun _ _ => Metric.isOpen_ball.measurableSet)).symm
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  simp only [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg p.card)] at hsum
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg p.card) hpos.le),
    ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hsum


private lemma mo371960_pack_cover {A : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s c r : ℝ} (hc : 0 < c) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hl : ∀ x ∈ A, ∀ q ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (c * q ^ s) ≤ μ (Metric.ball x q)) :
    ∃ p : Finset ℝ, (A ⊆ ⋃ x ∈ p, Metric.ball x r) ∧ (p.card : ℝ) * (c * (r / 2) ^ s) ≤ 1 := by
  classical
  let T : Set ℕ := {n | ∃ p : Finset ℝ, p.card = n ∧ (↑p : Set ℝ) ⊆ A ∧
    (↑p : Set ℝ).Pairwise fun x y => r ≤ dist x y}
  have hpos : 0 < c * (r / 2) ^ s := mul_pos hc (Real.rpow_pos_of_pos (by linarith [hr.1]) _)
  have hT : BddAbove T := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((c * (r / 2) ^ s)⁻¹)
    refine ⟨M, fun n hn => ?_⟩
    obtain ⟨p, rfl, hp, hsep⟩ := hn
    have hh := mo371960_pack_bound hc hr hl p hp hsep
    have hcard : (p.card : ℝ) ≤ (c * (r / 2) ^ s)⁻¹ :=
      (le_div_iff₀ hpos).mpr hh |>.trans_eq (one_div _)
    exact_mod_cast hcard.trans hM.le
  have hne : T.Nonempty := ⟨0, ∅, by simp⟩
  have hmax : sSup T ∈ T := Nat.sSup_mem hne hT
  obtain ⟨p, hcard, hp, hsep⟩ := hmax
  refine ⟨p, ?_, mo371960_pack_bound hc hr hl p hp hsep⟩
  intro x hx
  by_contra h
  have hfar (y : ℝ) (hy : y ∈ p) : r ≤ dist x y := by
    apply le_of_not_gt
    intro hy'
    exact h (mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, hy'⟩⟩)
  have hxp : x ∉ p := fun hx' => by have := hfar x hx'; simp at this; linarith [hr.1]
  have hnew : (↑(insert x p) : Set ℝ) ⊆ A := by simpa [Set.insert_subset_iff, hx, hp]
  have hsep' : (↑(insert x p) : Set ℝ).Pairwise fun x y => r ≤ dist x y := by
    intro y hy z hz hyz
    simp only [Finset.mem_coe, Finset.mem_insert] at hy hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact (hyz rfl).elim
    · exact hfar _ hz
    · rw [dist_comm]
      exact hfar _ hy
    · exact hsep hy hz hyz
  have hmem : (insert x p).card ∈ T := ⟨_, rfl, hnew, hsep'⟩
  have hh := le_csSup hT hmem
  rw [Finset.card_insert_of_notMem hxp, hcard] at hh
  omega

private lemma mo371960_ball_lower_dimH {A : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c)
    (hl : ∀ x ∈ A, ∀ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (c * r ^ s) ≤ μ (Metric.ball x r)) :
    dimH A ≤ ENNReal.ofReal s := by
  let r (n : ℕ) := ((2 : ℝ) ^ n)⁻¹ / 2
  have hr (n : ℕ) : r n ∈ Ioo (0 : ℝ) 1 := by
    have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hu : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
    exact ⟨by dsimp [r]; positivity, by dsimp [r]; linarith⟩
  obtain ⟨p, hp⟩ := Classical.skolem.mp (fun n => mo371960_pack_cover hc (hr n) hl)
  have hcover (n : ℕ) := (hp n).1
  have hcard (n : ℕ) := (hp n).2
  let t (n : ℕ) (i : p n) := Metric.ball (i : ℝ) (r n)
  let u (n : ℕ) := ENNReal.ofReal (2 * r n)
  have hu : Tendsto u atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hco : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
      have hh := (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
      rwa [ENNReal.ofReal_zero] at hh
    have he (n : ℕ) : u n = ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n) := by
      rw [inv_pow]
      congr 1
      dsimp [u, r]
      ring
    exact (hco.comp hh).congr' (Eventually.of_forall fun n => (he n).symm)
  have ht (n : ℕ) (i : p n) : Metric.ediam (t n i) ≤ u n := by
    apply Metric.ediam_le_iff.mpr
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    change dist x (i : ℝ) < r n at hx
    change dist y (i : ℝ) < r n at hy
    change dist x y ≤ 2 * r n
    have h := dist_triangle x (i : ℝ) y
    rw [dist_comm (i : ℝ) y] at h
    linarith
  have ha (n : ℕ) : A ⊆ ⋃ i : p n, t n i := by
    simpa [t, iUnion_subtype] using hcover n
  have hh := Measure.hausdorffMeasure_le_liminf_sum s A u hu t
    (Eventually.of_forall ht) (Eventually.of_forall ha)
  have hpow (n : ℕ) : (2 * r n) ^ s = (4 : ℝ) ^ s * (r n / 2) ^ s := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by linarith [(hr n).1])]
    congr 1
    ring
  have hsum (n : ℕ) :
      (∑ i : p n, Metric.ediam (t n i) ^ s) ≤ ENNReal.ofReal ((4 : ℝ) ^ s / c) := by
    have hp : 0 ≤ (2 : ℝ) * r n := by linarith [(hr n).1]
    have hreal : ((p n).card : ℝ) * (2 * r n) ^ s ≤ (4 : ℝ) ^ s / c := by
      apply (le_div_iff₀ hc).mpr
      rw [hpow]
      calc
        _ = (4 : ℝ) ^ s * (((p n).card : ℝ) * (c * (r n / 2) ^ s)) := by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (hcard n) (by positivity : 0 ≤ (4 : ℝ) ^ s)
    calc
      _ ≤ ∑ _ : p n, (u n) ^ s := Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (ht n i) hs
      _ = ENNReal.ofReal (((p n).card : ℝ) * (2 * r n) ^ s) := by
        simp only [u, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          Fintype.card_coe, ← ENNReal.ofReal_natCast]
        rw [ENNReal.ofReal_rpow_of_nonneg hp hs, ← ENNReal.ofReal_mul (Nat.cast_nonneg (p n).card)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  have hfin : Measure.hausdorffMeasure s A ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hh.trans
      (liminf_le_of_frequently_le (Frequently.of_forall hsum)))
  let t := NNReal.mk s hs
  have ht' : dimH A ≤ (t : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top (d := t) hfin
  rw [ENNReal.ofReal_eq_coe_nnreal hs]
  exact ht'

private def mo371960_interval (n i : ℕ) : Set ℝ :=
  Icc ((i : ℝ) / (2 ^ n : ℝ)) (((i : ℝ) + 1) / (2 ^ n : ℝ))

private def mo371960_positions (b : ℕ → Bool) (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) :
    ℕ → ℕ → ℕ
  | 0 => id
  | n + 1 =>
    let p := mo371960_positions b orient n
    if b n then fun j => 2 * p (j / 2) + j % 2
    else fun j => 2 * p j + if orient n p j then 1 else 0

private lemma mo371960_positions_mono (b : ℕ → Bool)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) (n : ℕ) :
    StrictMono (mo371960_positions b orient n) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih =>
    intro i j hij
    change mo371960_positions b orient (n + 1) i <
      mo371960_positions b orient (n + 1) j
    rw [mo371960_positions]
    split_ifs <;> dsimp only
    · by_cases h : i / 2 < j / 2
      · have hh := ih h
        omega
      · have he : i / 2 = j / 2 := by omega
        rw [he]
        omega
    · have h := ih hij
      split_ifs <;> omega

private lemma mo371960_positions_lt {N : ℕ → ℕ} (hN₀ : N 0 = 1) {b : ℕ → Bool}
    (hN : ∀ n, N (n + 1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) (n j : ℕ) (hj : j < N n) :
    mo371960_positions b orient n j < 2 ^ n := by
  induction n generalizing j with
  | zero => simpa [mo371960_positions, hN₀] using hj
  | succ n ih =>
    rw [mo371960_positions, hN] at *
    split_ifs at hj ⊢ <;> dsimp only
    · have hh := ih (j / 2) (by omega)
      rw [pow_succ]
      omega
    · have hh := ih j hj
      rw [pow_succ]
      split_ifs <;> omega

private lemma mo371960_interval_child {n i j : ℕ} (h : i = 2 * j ∨ i = 2 * j + 1) :
    mo371960_interval (n + 1) i ⊆ mo371960_interval n j := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  apply Icc_subset_Icc
  · rw [pow_succ, ← div_div]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
    rcases h with rfl | rfl <;> push_cast <;> linarith
  · rw [pow_succ, ← div_div]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
    rcases h with rfl | rfl <;> push_cast <;> linarith

private lemma mo371960_floor_double {x : ℝ} (hx : 0 ≤ x) :
    ⌊2 * x⌋₊ / 2 = ⌊x⌋₊ := by
  have hp : (0 : ℝ) ≤ 2 * x := by positivity
  have h₁ : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le hx]
  have h₂ : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := by
    apply (Nat.floor_lt hp).mpr
    push_cast
    linarith [Nat.lt_floor_add_one x]
  omega

private lemma mo371960_address_lt {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) : ⌊(N : ℝ) * x⌋₊ < N := by
  apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) hx.1)).mpr
  simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 (show (0 : ℝ) < N by exact_mod_cast hN)

private lemma mo371960_address_interval {N : ℕ} (hN : 0 < N) {x : ℝ} {j : ℕ}
    (hx : 0 ≤ x) :
    ⌊(N : ℝ) * x⌋₊ = j ↔ x ∈ Ico ((j : ℝ) / N) ((j + 1 : ℝ) / N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) ≤ (N : ℝ) * x := mul_nonneg hn.le hx
  constructor
  · intro h
    refine ⟨(div_le_iff₀ hn).mpr ?_, (lt_div_iff₀ hn).mpr ?_⟩
    · rw [mul_comm, ← h]
      exact Nat.floor_le hp
    · rw [mul_comm, ← h]
      exact Nat.lt_floor_add_one _
  · intro h
    have hl := (div_le_iff₀ hn).mp h.1
    have hu := (lt_div_iff₀ hn).mp h.2
    have hl' : j ≤ ⌊(N : ℝ) * x⌋₊ := Nat.le_floor (by simpa only [mul_comm] using hl)
    have hu' : ⌊(N : ℝ) * x⌋₊ < j + 1 := (Nat.floor_lt hp).mpr (by simpa only [Nat.cast_add,
      Nat.cast_one, mul_comm] using hu)
    omega

private lemma mo371960_nested_address {N : ℕ → ℕ} {b : ℕ → Bool}
    (hN : ∀ n, N (n + 1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    mo371960_interval (n + 1) (mo371960_positions b orient (n + 1) ⌊(N (n + 1) : ℝ) * x⌋₊) ⊆
      mo371960_interval n (mo371960_positions b orient n ⌊(N n : ℝ) * x⌋₊) := by
  apply mo371960_interval_child
  rw [mo371960_positions, hN]
  split_ifs with h <;> dsimp only
  · have he : ⌊((2 * N n : ℕ) : ℝ) * x⌋₊ / 2 = ⌊(N n : ℝ) * x⌋₊ := by
      push_cast
      rw [mul_assoc, mo371960_floor_double (mul_nonneg (Nat.cast_nonneg _) hx)]
    rw [he]
    omega
  · split_ifs <;> omega

private def mo371960_treeSet (N : ℕ → ℕ) (p : ℕ → ℕ → ℕ) : Set ℝ :=
  ⋂ n : ℕ, ⋃ j : Fin (N n), mo371960_interval n (p n j)

private lemma mo371960_treeSet_compact (N : ℕ → ℕ) (p : ℕ → ℕ → ℕ) :
    IsCompact (mo371960_treeSet N p) := by
  have hcompact (n : ℕ) : IsCompact (⋃ j : Fin (N n), mo371960_interval n (p n j)) :=
    isCompact_iUnion fun _ => isCompact_Icc
  apply (hcompact 0).of_isClosed_subset (isClosed_iInter fun n => (hcompact n).isClosed)
  exact iInter_subset _ 0

private noncomputable def mo371960_addressPoint (N : ℕ → ℕ) (p : ℕ → ℕ → ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ico (0 : ℝ) 1 then
    sSup (range (fun n : ℕ => (p n ⌊(N n : ℝ) * x⌋₊ : ℝ) / 2 ^ n))
  else 0

private lemma mo371960_addressPoint_mem {N : ℕ → ℕ} (hN₀ : N 0 = 1)
    (hNpos : ∀ n, 0 < N n) {b : ℕ → Bool}
    (hN : ∀ n, N (n + 1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    mo371960_addressPoint N (mo371960_positions b orient) x ∈
      mo371960_interval n (mo371960_positions b orient n ⌊(N n : ℝ) * x⌋₊) := by
  let p := mo371960_positions b orient
  let a (n : ℕ) := (p n ⌊(N n : ℝ) * x⌋₊ : ℝ) / 2 ^ n
  let J (n : ℕ) := mo371960_interval n (p n ⌊(N n : ℝ) * x⌋₊)
  have han : Antitone J := antitone_nat_of_succ_le fun n =>
    mo371960_nested_address hN orient n hx.1
  have hm (n : ℕ) : a n ∈ J n :=
    ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  have hb (n : ℕ) : ∀ m : ℕ, a m ≤ ((p n ⌊(N n : ℝ) * x⌋₊ : ℝ) + 1) / 2 ^ n := by
    intro m
    rcases le_total n m with h | h
    · exact (han h (hm m)).2
    · exact ((han h (hm n)).1).trans (hm n).2
  have hbd : BddAbove (range a) := ⟨_, fun y ⟨m, hm⟩ => hm ▸ hb 0 m⟩
  rw [mo371960_addressPoint, if_pos hx]
  change sSup (range a) ∈ J n
  exact ⟨le_csSup hbd (mem_range_self n), csSup_le (range_nonempty a) (by
    rintro y ⟨m, rfl⟩
    exact hb n m)⟩

private noncomputable def mo371960_approx (N : ℕ → ℕ) (p : ℕ → ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ico (0 : ℝ) 1 then (p n ⌊(N n : ℝ) * x⌋₊ : ℝ) / 2 ^ n else 0

private lemma mo371960_approx_measurable (N : ℕ → ℕ) (p : ℕ → ℕ → ℕ) (n : ℕ) :
    Measurable (mo371960_approx N p n) := by
  apply Measurable.piecewise measurableSet_Ico _ measurable_const
  have hp : Measurable (fun j : ℕ => (p n j : ℝ) / 2 ^ n) := by
    exact Measurable.of_discrete
  exact hp.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

private lemma mo371960_addressPoint_tendsto {N : ℕ → ℕ} (hN₀ : N 0 = 1)
    (hNpos : ∀ n, 0 < N n) {b : ℕ → Bool}
    (hN : ∀ n, N (n + 1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) (x : ℝ) :
    Tendsto (fun n => mo371960_approx N (mo371960_positions b orient) n x) atTop
      (𝓝 (mo371960_addressPoint N (mo371960_positions b orient) x)) := by
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · have hinv : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hinv.eventually_lt_const hε] with n hn
    have hm := mo371960_addressPoint_mem hN₀ hNpos hN orient hx n
    rw [mo371960_approx, if_pos hx, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm.1)]
    calc
      _ ≤ ((2 : ℝ) ^ n)⁻¹ := by
        have hdist : ∀ u : ℝ, (u + 1) / 2 ^ n - u / 2 ^ n = ((2 : ℝ) ^ n)⁻¹ := by
          intro u
          rw [add_div, add_sub_cancel_left, one_div]
        exact (sub_le_sub_right hm.2 _).trans_eq (hdist _)
      _ < ε := hn
  · simpa only [mo371960_approx, mo371960_addressPoint, if_neg hx] using tendsto_const_nhds

private lemma mo371960_addressPoint_measurable {N : ℕ → ℕ} (hN₀ : N 0 = 1)
    (hNpos : ∀ n, 0 < N n) {b : ℕ → Bool}
    (hN : ∀ n, N (n + 1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) :
    Measurable (mo371960_addressPoint N (mo371960_positions b orient)) := by
  apply measurable_of_tendsto_metrizable (f := fun n => mo371960_approx N (mo371960_positions b orient) n)
    (fun n => mo371960_approx_measurable _ _ n)
  exact tendsto_pi_nhds.mpr (mo371960_addressPoint_tendsto hN₀ hNpos hN orient)


private noncomputable def mo371960_treeMeasure (N : ℕ → ℕ) (p : ℕ → ℕ → ℕ) : Measure ℝ :=
  (volume.restrict (Ico 0 1)).map (mo371960_addressPoint N p)

private lemma mo371960_treeMeasure_apply {N : ℕ → ℕ} (hN₀ : N 0 = 1)
    (hNpos : ∀ n, 0 < N n) {b : ℕ → Bool}
    (hN : ∀ n, N (n + 1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) {B : Set ℝ} (hB : MeasurableSet B) :
    mo371960_treeMeasure N (mo371960_positions b orient) B =
      volume ((mo371960_addressPoint N (mo371960_positions b orient) ⁻¹' B) ∩ Ico 0 1) := by
  have hm := mo371960_addressPoint_measurable hN₀ hNpos hN orient
  rw [mo371960_treeMeasure, Measure.map_apply hm hB, Measure.restrict_apply (hm hB)]

private lemma mo371960_treeMeasure_prob {N : ℕ → ℕ} (hN₀ : N 0 = 1)
    (hNpos : ∀ n, 0 < N n) {b : ℕ → Bool}
    (hN : ∀ n, N (n + 1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) :
    IsProbabilityMeasure (mo371960_treeMeasure N (mo371960_positions b orient)) := by
  rw [isProbabilityMeasure_iff, mo371960_treeMeasure_apply hN₀ hNpos hN orient MeasurableSet.univ]
  simp [Real.volume_Ico]

private lemma mo371960_addressPoint_mem_tree {N : ℕ → ℕ} (hN₀ : N 0 = 1)
    (hNpos : ∀ n, 0 < N n) {b : ℕ → Bool}
    (hN : ∀ n, N (n + 1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    mo371960_addressPoint N (mo371960_positions b orient) x ∈
      mo371960_treeSet N (mo371960_positions b orient) := by
  apply mem_iInter.mpr
  intro n
  exact mem_iUnion.mpr ⟨⟨_, mo371960_address_lt (hNpos n) hx⟩,
    mo371960_addressPoint_mem hN₀ hNpos hN orient hx n⟩

private lemma mo371960_treeMeasure_support {N : ℕ → ℕ} (hN₀ : N 0 = 1)
    (hNpos : ∀ n, 0 < N n) {b : ℕ → Bool}
    (hN : ∀ n, N (n + 1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) :
    (mo371960_treeMeasure N (mo371960_positions b orient)).support ⊆
      mo371960_treeSet N (mo371960_positions b orient) := by
  let A := mo371960_treeSet N (mo371960_positions b orient)
  have hc : IsClosed A := (mo371960_treeSet_compact _ _).isClosed
  apply Measure.support_subset_of_isClosed hc
  apply ae_iff.mpr
  change mo371960_treeMeasure N (mo371960_positions b orient) Aᶜ = 0
  rw [mo371960_treeMeasure_apply hN₀ hNpos hN orient hc.measurableSet.compl]
  have he : mo371960_addressPoint N (mo371960_positions b orient) ⁻¹' Aᶜ ∩ Ico 0 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxa, hx⟩
    exact hxa (mo371960_addressPoint_mem_tree hN₀ hNpos hN orient hx)
  rw [he, measure_empty]

private lemma mo371960_cell_mass_lower {N : ℕ → ℕ} (hN₀ : N 0 = 1)
    (hNpos : ∀ n, 0 < N n) {b : ℕ → Bool}
    (hN : ∀ n, N (n + 1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) {x r : ℝ}
    (hx : x ∈ mo371960_treeSet N (mo371960_positions b orient)) (n : ℕ)
    (hr : ((2 : ℝ) ^ n)⁻¹ < r) :
    ENNReal.ofReal ((N n : ℝ)⁻¹) ≤
      mo371960_treeMeasure N (mo371960_positions b orient) (Metric.ball x r) := by
  let p := mo371960_positions b orient
  let F := mo371960_addressPoint N p
  let D : ℝ := 2 ^ n
  have hD : 0 < D := by dsimp [D]; positivity
  have hNp : (0 : ℝ) < N n := by exact_mod_cast hNpos n
  obtain ⟨j, hxj⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
  let J := Ico ((j.val : ℝ) / N n) ((j.val + 1 : ℝ) / N n)
  have hJ : J ⊆ F ⁻¹' Metric.ball x r ∩ Ico 0 1 := by
    intro y hy
    have hy' : y ∈ Ico (0 : ℝ) 1 := by
      refine ⟨(div_nonneg (Nat.cast_nonneg _) hNp.le).trans hy.1, hy.2.trans_le ?_⟩
      apply (div_le_iff₀ hNp).mpr
      rw [one_mul]
      exact_mod_cast j.isLt
    have ha := (mo371960_address_interval (hNpos n) hy'.1).mpr hy
    have hyj := mo371960_addressPoint_mem hN₀ hNpos hN orient hy' n
    rw [ha] at hyj
    refine ⟨?_, hy'⟩
    change dist (F y) x < r
    rw [Real.dist_eq, abs_lt]
    change D⁻¹ < r at hr
    have hrr : 1 < r * D := (div_lt_iff₀ hD).mp (by simpa only [one_div] using hr)
    have hxa := (div_le_iff₀ hD).mp hxj.1
    have hxb := (le_div_iff₀ hD).mp hxj.2
    have hya := (div_le_iff₀ hD).mp hyj.1
    have hyb := (le_div_iff₀ hD).mp hyj.2
    change -r < F y - x ∧ F y - x < r
    constructor
    · by_contra! hh
      have hh' := mul_le_mul_of_nonneg_right hh hD.le
      change x * D ≤ (p n j : ℝ) + 1 at hxb
      change (p n j : ℝ) ≤ F y * D at hya
      linarith
    · by_contra! hh
      have hh' := mul_le_mul_of_nonneg_right hh hD.le
      change (p n j : ℝ) ≤ x * D at hxa
      change F y * D ≤ (p n j : ℝ) + 1 at hyb
      linarith
  rw [mo371960_treeMeasure_apply hN₀ hNpos hN orient Metric.isOpen_ball.measurableSet]
  have hv : volume J = ENNReal.ofReal ((N n : ℝ)⁻¹) := by
    change volume (Ico ((j.val : ℝ) / N n) ((j.val + 1 : ℝ) / N n)) = _
    rw [Real.volume_Ico, add_div, add_sub_cancel_left, one_div]
  exact hv ▸ measure_mono hJ

private lemma mo371960_cell_mass_upper {N : ℕ → ℕ} (hN₀ : N 0 = 1)
    (hNpos : ∀ n, 0 < N n) {b : ℕ → Bool}
    (hN : ∀ n, N (n + 1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) {x r : ℝ} (n : ℕ)
    (hr : r ≤ ((2 : ℝ) ^ n)⁻¹) :
    mo371960_treeMeasure N (mo371960_positions b orient) (Metric.ball x r) ≤
      ENNReal.ofReal (7 * (N n : ℝ)⁻¹) := by
  let p := mo371960_positions b orient
  let F := mo371960_addressPoint N p
  let D : ℝ := 2 ^ n
  let E := F ⁻¹' Metric.ball x r ∩ Ico 0 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hNp : (0 : ℝ) < N n := by exact_mod_cast hNpos n
  have hmono : StrictMono (p n) := mo371960_positions_mono b orient n
  have hstep (i k : ℕ) : p n i + k ≤ p n (i + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hmono (show i + k < i + (k + 1) by omega)
      omega
  rw [mo371960_treeMeasure_apply hN₀ hNpos hN orient Metric.isOpen_ball.measurableSet]
  change volume E ≤ _
  by_cases hem : E = ∅
  · simp [hem]
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hem
  let j₀ := ⌊(N n : ℝ) * y₀⌋₊
  let J := Ico (((j₀ : ℝ) - 3) / N n) (((j₀ : ℝ) + 4) / N n)
  have hrD : r * D ≤ 1 := (le_div_iff₀ hD).mp (by simpa only [one_div] using hr)
  have hsep {y z : ℝ} (hy : y ∈ E) (hz : z ∈ E)
      {i j : ℕ} (hi : i = ⌊(N n : ℝ) * y⌋₊) (hj : j = ⌊(N n : ℝ) * z⌋₊) :
      j < i + 4 := by
    by_contra! h
    have hgap := (hstep i 4).trans (hmono.monotone h)
    have hgapR : (p n i : ℝ) + 4 ≤ (p n j : ℝ) := by exact_mod_cast hgap
    have hyJ := mo371960_addressPoint_mem hN₀ hNpos hN orient hy.2 n
    have hzJ := mo371960_addressPoint_mem hN₀ hNpos hN orient hz.2 n
    have hyup := (le_div_iff₀ hD).mp hyJ.2
    have hzlow := (div_le_iff₀ hD).mp hzJ.1
    rw [← hi] at hyup
    rw [← hj] at hzlow
    have hdist : dist (F z) (F y) < 2 * r := by
      have hyb : dist (F y) x < r := hy.1
      have hzb : dist (F z) x < r := hz.1
      have htr := dist_triangle (F z) x (F y)
      rw [dist_comm x (F y)] at htr
      linarith
    have hd := mul_lt_mul_of_pos_right (show F z - F y < 2 * r by
      rw [Real.dist_eq] at hdist
      exact (le_abs_self _).trans_lt hdist) hD
    change F y * D ≤ (p n i : ℝ) + 1 at hyup
    change (p n j : ℝ) ≤ F z * D at hzlow
    linarith
  have hsub : E ⊆ J := by
    intro y hy
    let j := ⌊(N n : ℝ) * y⌋₊
    have h₁ : j₀ < j + 4 := hsep hy hy₀ rfl rfl
    have h₂ : j < j₀ + 4 := hsep hy₀ hy rfl rfl
    have hlo : (j₀ : ℝ) - 3 ≤ (j : ℝ) := by
      have hn : j₀ ≤ j + 3 := by omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast hn)
    have hup : (j : ℝ) + 1 ≤ (j₀ : ℝ) + 4 := by exact_mod_cast h₂
    have hyJ := (mo371960_address_interval (j := j) (hNpos n) hy.2.1).mp rfl
    exact ⟨(div_le_div_of_nonneg_right hlo hNp.le).trans hyJ.1,
      hyJ.2.trans_le (div_le_div_of_nonneg_right hup hNp.le)⟩
  have hv : volume J = ENNReal.ofReal (7 * (N n : ℝ)⁻¹) := by
    change volume (Ico (((j₀ : ℝ) - 3) / N n) (((j₀ : ℝ) + 4) / N n)) = _
    rw [Real.volume_Ico]
    congr 1
    ring
  exact (measure_mono hsub).trans_eq hv

private lemma mo371960_choose_dyadic_scale {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ n : ℕ, ((2 : ℝ) ^ (n + 1))⁻¹ < r ∧ r ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have hex : ∃ n : ℕ, ((2 : ℝ) ^ n)⁻¹ < r := by
    have hpow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ, Nat.cast_succ]
        linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨n, hn⟩ := exists_nat_gt r⁻¹
    refine ⟨n, (inv_lt_comm₀ (by positivity) hr.1).2 ?_⟩
    linarith [hpow n]
  have hfind : ((2 : ℝ) ^ Nat.find hex)⁻¹ < r := Nat.find_spec hex
  have hnz : Nat.find hex ≠ 0 := by
    intro h
    simp [h] at hfind
    exact hfind.not_ge hr.2.le
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hnz
  refine ⟨n, by simpa [hn] using hfind, le_of_not_gt ?_⟩
  exact Nat.find_min hex (by omega)

private lemma mo371960_floor_succ {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (n : ℕ) :
    ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ =
      ⌊(n : ℝ) * s⌋₊ + if ⌊(n : ℝ) * s⌋₊ < ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ then 1 else 0 := by
  have hn : 0 ≤ (n : ℝ) * s := mul_nonneg (Nat.cast_nonneg n) hs₀
  have hstep : ((n + 1 : ℕ) : ℝ) * s = (n : ℝ) * s + s := by push_cast; ring
  have hl : ⌊(n : ℝ) * s⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ := by
    apply Nat.floor_mono
    rw [hstep]
    linarith
  have hu : ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ < ⌊(n : ℝ) * s⌋₊ + 2 := by
    apply (Nat.floor_lt (by rw [hstep]; positivity)).2
    have hh := Nat.lt_floor_add_one ((n : ℝ) * s)
    rw [hstep]
    push_cast
    linarith
  split <;> omega

private lemma mo371960_inverse_count {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    let N := (2 : ℝ) ^ ⌊(n : ℝ) * s⌋₊
    let d := ((2 : ℝ) ^ n)⁻¹
    d ^ s ≤ N⁻¹ ∧ N⁻¹ ≤ 2 * d ^ s := by
  dsimp only
  let k := ⌊(n : ℝ) * s⌋₊
  let N := (2 : ℝ) ^ k
  let D := (2 : ℝ) ^ n
  have hn : (0 : ℝ) ≤ (n : ℝ) * s := mul_nonneg (Nat.cast_nonneg n) hs
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : D ^ s = (2 : ℝ) ^ ((n : ℝ) * s) := by
    change ((2 : ℝ) ^ n) ^ s = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hL : N ≤ D ^ s := by
    rw [hE]
    change (2 : ℝ) ^ k ≤ _
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hn)
  have hU : D ^ s ≤ 2 * N := by
    rw [hE]
    change (2 : ℝ) ^ ((n : ℝ) * s) ≤ 2 * (2 : ℝ) ^ k
    rw [← pow_succ', ← Real.rpow_natCast, Nat.cast_succ]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.lt_floor_add_one _).le
  change (D⁻¹) ^ s ≤ N⁻¹ ∧ N⁻¹ ≤ 2 * (D⁻¹) ^ s
  rw [Real.inv_rpow hD.le]
  constructor
  · exact (inv_le_inv₀ (Real.rpow_pos_of_pos hD _) hN).mpr hL
  · have hh := (inv_le_inv₀ (mul_pos (by norm_num) hN) (Real.rpow_pos_of_pos hD _)).mpr hU
    have he : N⁻¹ = 2 * (2 * N)⁻¹ := by field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)

private lemma mo371960_count_step {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    let N (n : ℕ) := 2 ^ ⌊(n : ℝ) * s⌋₊
    let b (n : ℕ) := decide (⌊(n : ℝ) * s⌋₊ < ⌊((n + 1 : ℕ) : ℝ) * s⌋₊)
    ∀ n : ℕ, N (n + 1) = if b n then 2 * N n else N n := by
  intro N b n
  have h := mo371960_floor_succ hs₀ hs₁ n
  by_cases hh : ⌊(n : ℝ) * s⌋₊ < ⌊((n + 1 : ℕ) : ℝ) * s⌋₊
  · have hb : b n = true := by
      change decide (⌊(n : ℝ) * s⌋₊ < ⌊((n + 1 : ℕ) : ℝ) * s⌋₊) = true
      rwa [decide_eq_true_eq]
    simp only [if_pos hh] at h
    rw [if_pos hb]
    change 2 ^ ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = 2 * 2 ^ ⌊(n : ℝ) * s⌋₊
    rw [h, pow_succ']
  · have hb : ¬b n = true := by
      change ¬decide (⌊(n : ℝ) * s⌋₊ < ⌊((n + 1 : ℕ) : ℝ) * s⌋₊) = true
      rwa [decide_eq_true_eq]
    simp only [if_neg hh, add_zero] at h
    rw [if_neg hb]
    change 2 ^ ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = 2 ^ ⌊(n : ℝ) * s⌋₊
    rw [h]

private lemma mo371960_tree_regular {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    let N (n : ℕ) := 2 ^ ⌊(n : ℝ) * s⌋₊
    let b (n : ℕ) := decide (⌊(n : ℝ) * s⌋₊ < ⌊((n + 1 : ℕ) : ℝ) * s⌋₊)
    ∀ orient : ℕ → (ℕ → ℕ) → ℕ → Bool,
    let A := mo371960_treeSet N (mo371960_positions b orient)
    let μ := mo371960_treeMeasure N (mo371960_positions b orient)
    IsCompact A ∧ A.Nonempty ∧ IsProbabilityMeasure μ ∧ μ.support ⊆ A ∧
      (∀ x ∈ A, ∀ r ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 / 2) * r ^ s) ≤ μ (Metric.ball x r)) ∧
      (∀ x : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
        μ (Metric.ball x r) ≤ ENNReal.ofReal (28 * r ^ s)) := by
  intro N b orient A μ
  have hN₀ : N 0 = 1 := by simp [N]
  have hNpos (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hN (n : ℕ) : N (n + 1) = if b n then 2 * N n else N n :=
    mo371960_count_step hs₀ hs₁ n
  have hcomp : IsCompact A := mo371960_treeSet_compact _ _
  have hne : A.Nonempty :=
    ⟨_, mo371960_addressPoint_mem_tree hN₀ hNpos hN orient (show (0 : ℝ) ∈ Ico 0 1 by norm_num)⟩
  have hscale {x y : ℝ} (hx : 0 < x) (hxy : x ≤ 2 * y) (hy : 0 < y) : x ^ s ≤ 2 * y ^ s := by
    calc
      _ ≤ (2 * y) ^ s := Real.rpow_le_rpow hx.le hxy hs₀
      _ = (2 : ℝ) ^ s * y ^ s := Real.mul_rpow (by norm_num) hy.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs₁)
        (Real.rpow_nonneg hy.le _)
  refine ⟨hcomp, hne, mo371960_treeMeasure_prob hN₀ hNpos hN orient,
    mo371960_treeMeasure_support hN₀ hNpos hN orient, ?_, ?_⟩
  · intro x hx r hr
    obtain ⟨n, hn₁, hn₂⟩ := mo371960_choose_dyadic_scale hr
    have hd : ((2 : ℝ) ^ n)⁻¹ = 2 * ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [pow_succ]
      field_simp
    have hpow := hscale hr.1 (hd ▸ hn₂) (by positivity)
    have hI := (mo371960_inverse_count hs₀ (n + 1)).1
    have up := mo371960_cell_mass_lower hN₀ hNpos hN orient hx (n + 1) hn₁
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) up
    have he : (N (n + 1) : ℝ) = (2 : ℝ) ^ ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ := by simp [N]
    rw [he]
    linarith
  · intro x r hr
    obtain ⟨n, hn₁, hn₂⟩ := mo371960_choose_dyadic_scale hr
    have hd : ((2 : ℝ) ^ n)⁻¹ = 2 * ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [pow_succ]
      field_simp
    have hpow := hscale (by positivity) (show ((2 : ℝ) ^ n)⁻¹ ≤ 2 * r by rw [hd]; linarith) hr.1
    have hI := (mo371960_inverse_count hs₀ n).2
    have up := mo371960_cell_mass_upper hN₀ hNpos hN orient (x := x) n hn₂
    refine up.trans (ENNReal.ofReal_le_ofReal ?_)
    have he : (N n : ℝ) = (2 : ℝ) ^ ⌊(n : ℝ) * s⌋₊ := by simp [N]
    rw [he]
    linarith


private lemma mo371960_fourier_of_exponents {A : Set ℝ} {s : ℝ}
    (hA : MeasurableSet A) (hs : 0 < s) {μ : Measure ℝ}
    (hμ : IsProbabilityMeasure μ) (hsupp : μ.support ⊆ A)
    (hdec : ∀ t ∈ Ico (0 : ℝ) s,
      charFun μ =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-t / 2)))
    (hs₁ : s ≤ 1)
    (hupper : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ ν : Measure ℝ,
      IsProbabilityMeasure ν → ν.support ⊆ A →
        (charFun ν =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-t / 2))) → t ≤ s) :
    HasFourierDimension A s := by
  refine ⟨hA, ?_, ?_⟩
  · rintro t ⟨ht, ν, hν, hνs, hνd⟩
    exact hupper t ht ν hν hνs hνd
  · intro b hb
    by_contra! h
    let t := (max 0 b + s) / 2
    have hts : t < s := by
      have hh : max 0 b < s := max_lt hs h
      dsimp [t]
      linarith
    have ht₀ : 0 ≤ t := by dsimp [t]; positivity
    have hmem : t ∈ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
        ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.support ⊆ A ∧
          charFun ν =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-t / 2))} :=
      ⟨⟨ht₀, hts.le.trans hs₁⟩, μ, hμ, hsupp, hdec t ⟨ht₀, hts⟩⟩
    have hbt : b < t := by
      have hh := le_max_right (0 : ℝ) b
      dsimp [t]
      linarith
    exact hbt.not_ge (hb hmem)

private def mo371960_sign (b : Bool) : ℝ := if b then -1 else 1

-- Average the two exponential potentials to choose each successive sign.
private lemma mo371960_balance {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N)
    (a : ι → ℕ → ℝ) (ha : ∀ i j, |a i j| ≤ 1) (L : ℝ)
    (hL : (Fintype.card ι : ℝ) * Real.exp 1 ≤ Real.exp L) :
    ∃ b : ℕ → Bool, ∀ i, ∑ j ∈ Finset.range N, mo371960_sign (b j) * a i j ≤
      Real.sqrt N * L := by
  classical
  let R := Real.sqrt (N : ℝ)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : 0 < R := Real.sqrt_pos.2 hN'
  have hR₂ : R ^ 2 = (N : ℝ) := Real.sq_sqrt hN'.le
  let S (m : ℕ) (b : ℕ → Bool) (i : ι) :=
    ∑ j ∈ Finset.range m, mo371960_sign (b j) * a i j
  let P (m : ℕ) (b : ℕ → Bool) := ∑ i, Real.exp (S m b i / R)
  have hstep (m : ℕ) (b : ℕ → Bool) :
      ∃ c : ℕ → Bool, P (m+1) c ≤ P m b * Real.exp ((N : ℝ)⁻¹) := by
    let c (v : Bool) := Function.update b m v
    have hc (v : Bool) (i : ι) :
        S (m+1) (c v) i = S m b i + mo371960_sign v * a i m := by
      dsimp only [S]
      rw [Finset.sum_range_succ, show c v m = v from Function.update_self m v b]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [show c v j = b j from Function.update_of_ne (Finset.mem_range.mp hj).ne v b]
    have hbnd (i : ι) : Real.cosh (a i m / R) ≤ Real.exp ((N : ℝ)⁻¹) := by
      refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
      have hsq : (a i m) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha i m) 2
      rw [div_pow, hR₂, inv_eq_one_div]
      calc
        _ ≤ ((a i m) ^ 2 / (N : ℝ)) := by
          have hh : 0 ≤ (a i m) ^ 2 / (N : ℝ) := by positivity
          linarith
        _ ≤ _ := (div_le_div_iff_of_pos_right hN').mpr hsq
    have htotal : P (m+1) (c false) + P (m+1) (c true) ≤
        2 * (P m b * Real.exp ((N : ℝ)⁻¹)) := by
      simp only [P, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simp only [hc, mo371960_sign, Bool.false_eq_true, if_false, if_true, one_mul,
        neg_one_mul, add_div, neg_div, Real.exp_add]
      calc
        _ = 2 * (Real.exp (S m b i / R) * Real.cosh (a i m / R)) := by
          rw [Real.cosh_eq]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hbnd i) (Real.exp_pos _).le) (by norm_num)
    by_cases h : P (m+1) (c false) ≤ P m b * Real.exp ((N : ℝ)⁻¹)
    · exact ⟨c false, h⟩
    · exact ⟨c true, by linarith⟩
  have hex (m : ℕ) : ∃ b, P m b ≤ (Fintype.card ι : ℝ) * Real.exp (m * (N : ℝ)⁻¹) := by
    induction m with
    | zero => exact ⟨fun _ => false, by simp [P, S]⟩
    | succ m ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := hstep m b
      refine ⟨c, hc.trans ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  obtain ⟨b, hb⟩ := hex N
  refine ⟨b, fun i => ?_⟩
  rw [mul_inv_cancel₀ hN'.ne'] at hb
  have hi : Real.exp (S N b i / R) ≤ P N b :=
    Finset.single_le_sum (f := fun i => Real.exp (S N b i / R))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hh := Real.exp_le_exp.mp (hi.trans (hb.trans hL))
  simpa only [S, R, mul_comm L] using (div_le_iff₀ hR).mp hh

private lemma mo371960_phase_norm (x : ℝ) : ‖mo371960_phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private lemma mo371960_phase_cont : Continuous mo371960_phase := by
  unfold mo371960_phase
  fun_prop

private lemma mo371960_phase_dist (x y : ℝ) :
    ‖mo371960_phase x - mo371960_phase y‖ ≤ 2 * |x - y| := by
  by_cases h : |x - y| ≤ 1
  · have he : mo371960_phase x - mo371960_phase y =
        (mo371960_phase (x-y) - 1) * mo371960_phase y := by
      rw [sub_mul, one_mul, ← mo371960_phase_add, sub_add_cancel]
    rw [he, norm_mul, mo371960_phase_norm, mul_one]
    have hn : ‖((↑(x-y) : ℂ) * Complex.I)‖ = |x-y| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.norm_exp_sub_one_le (hn.trans_le h)).trans_eq (by rw [hn])
  · have H := norm_sub_le (mo371960_phase x) (mo371960_phase y)
    rw [mo371960_phase_norm, mo371960_phase_norm] at H
    exact H.trans (by linarith)

private lemma mo371960_phase_int (k : ℤ) :
    mo371960_phase ((2 * Real.pi) * k) = 1 := by
  convert Complex.exp_int_mul_two_pi_mul_I k using 1
  unfold mo371960_phase
  push_cast
  ring

private noncomputable def mo371960_signedSum (N : ℕ) (p : ℕ → ℕ)
    (b : ℕ → Bool) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, (mo371960_sign (b j) : ℂ) * mo371960_phase ((p j : ℝ) * x)

-- The integer phases are periodic, so a finite grid controls every real argument.
private lemma mo371960_uniform_balance (n N : ℕ) (hN : 0 < N) (hND : N ≤ 2 ^ n)
    (p : ℕ → ℕ) (hp : ∀ j < N, p j ≤ 2 ^ n) :
    ∃ b : ℕ → Bool, ∀ x : ℝ,
      ‖mo371960_signedSum N p b x‖ ≤ 24 * ((n : ℝ) + 1) * Real.sqrt N := by
  let D : ℕ := 2 ^ n
  let M := D * D
  have hD : 0 < (D : ℝ) := by positivity
  have hM : 0 < (M : ℝ) := by positivity
  let g (i : Fin M) (j : ℕ) := mo371960_phase ((p j : ℝ) * ((2 * Real.pi) * (i : ℕ) / M))
  let a (ij : Fin M × Fin 4) (j : ℕ) : ℝ :=
    if (ij.2 : ℕ) = 0 then (g ij.1 j).re else
    if (ij.2 : ℕ) = 1 then -(g ij.1 j).re else
    if (ij.2 : ℕ) = 2 then (g ij.1 j).im else -(g ij.1 j).im
  have ha (ij : Fin M × Fin 4) (j : ℕ) : |a ij j| ≤ 1 := by
    have hr := Complex.abs_re_le_norm (g ij.1 j)
    have hi := Complex.abs_im_le_norm (g ij.1 j)
    have hh : ‖g ij.1 j‖ = 1 := mo371960_phase_norm _
    rw [hh] at hr hi
    dsimp [a]
    split_ifs <;> (try simp only [abs_neg]) <;> assumption
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    convert Real.add_one_le_exp (1 : ℝ) using 1 <;> norm_num
  have hL : (Fintype.card (Fin M × Fin 4) : ℝ) * Real.exp 1 ≤ Real.exp (2 * n + 4) := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he (2*n+4)
    rw [← Real.exp_nat_mul, mul_one] at hpow
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hpow
    refine le_trans ?_ hpow
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    have hm : (M : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by simp [M, D]
    rw [pow_add, mul_comm 2 n, pow_mul, hm]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
      (show 0 ≤ (2 : ℝ) ^ n * 2 ^ n by positivity)]
  obtain ⟨b, hb⟩ := mo371960_balance N hN a ha (2 * n + 4) hL
  let F := mo371960_signedSum N p b
  have hgrid (i : Fin M) :
      ‖F ((2 * Real.pi) * (i : ℕ) / M)‖ ≤ 2 * (Real.sqrt N * (2*n+4)) := by
    have h1 := hb (i, 0)
    have h2 := hb (i, 1)
    have h3 := hb (i, 2)
    have h4 := hb (i, 3)
    change (∑ j ∈ Finset.range N, mo371960_sign (b j) * (g i j).re) ≤ _ at h1
    change (∑ j ∈ Finset.range N, mo371960_sign (b j) * -(g i j).re) ≤ _ at h2
    change (∑ j ∈ Finset.range N, mo371960_sign (b j) * (g i j).im) ≤ _ at h3
    change (∑ j ∈ Finset.range N, mo371960_sign (b j) * -(g i j).im) ≤ _ at h4
    simp only [mul_neg, Finset.sum_neg_distrib] at h2 h4
    have hr : |(F ((2 * Real.pi) * (i : ℕ) / M)).re| ≤ Real.sqrt N * (2*n+4) := by
      apply abs_le.mpr
      simp only [F, mo371960_signedSum, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      change -(Real.sqrt N * (2*n+4)) ≤ (∑ j ∈ Finset.range N, mo371960_sign (b j) * (g i j).re) ∧ _
      exact ⟨by linarith, h1⟩
    have hi : |(F ((2 * Real.pi) * (i : ℕ) / M)).im| ≤ Real.sqrt N * (2*n+4) := by
      apply abs_le.mpr
      simp only [F, mo371960_signedSum, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      change -(Real.sqrt N * (2*n+4)) ≤ (∑ j ∈ Finset.range N, mo371960_sign (b j) * (g i j).im) ∧ _
      exact ⟨by linarith, h3⟩
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  refine ⟨b, fun x => ?_⟩
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hT8 : T ≤ 8 := by dsimp [T]; linarith [Real.pi_lt_four]
  let y := Int.fract (x / T)
  have hy : 0 ≤ y := Int.fract_nonneg _
  have hy1 : y < 1 := Int.fract_lt_one _
  have hper : F x = F (T * y) := by
    unfold F mo371960_signedSum
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hx : x = T * (y + (⌊x / T⌋ : ℝ)) := by
      rw [Int.fract_add_floor, mul_comm T, div_mul_cancel₀ _ hT.ne']
    rw [show (p j : ℝ) * x = (p j : ℝ) * (T * y) + T * (↑((p j : ℤ) * ⌊x / T⌋) : ℝ) by
      push_cast
      nth_rw 1 [hx]
      ring, mo371960_phase_add]
    have hk := mo371960_phase_int ((p j : ℤ) * ⌊x / T⌋)
    change mo371960_phase (T * _) = 1 at hk
    rw [hk, mul_one]
  let i : Fin M := ⟨⌊(M : ℝ) * y⌋₊,
    mo371960_address_lt (show 0 < M by exact_mod_cast hM) ⟨hy, hy1⟩⟩
  have hi : y ∈ Ico (((i : ℕ) : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M) :=
    (mo371960_address_interval (show 0 < M by exact_mod_cast hM) hy).mp rfl
  have hdis : |T * y - T * (i : ℕ) / M| ≤ 8 / M := by
    rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos hT, abs_of_nonneg (sub_nonneg.mpr hi.1)]
    calc
      _ ≤ T * (1 / (M : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hT.le
        have hhi := hi.2
        rw [add_div] at hhi
        linarith
      _ ≤ _ := by rw [← mul_div_assoc, mul_one]; exact div_le_div_of_nonneg_right hT8 hM.le
  have hdif : ‖F (T * y) - F (T * (i : ℕ) / M)‖ ≤ 16 := by
    unfold F mo371960_signedSum
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range N, (16 / (D : ℝ)) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        have hsign : ‖(mo371960_sign (b j) : ℂ)‖ = 1 := by
          cases b j <;> simp [mo371960_sign]
        rw [← mul_sub, norm_mul, hsign, one_mul]
        apply (mo371960_phase_dist _ _).trans
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hp' : (p j : ℝ) ≤ D := by exact_mod_cast hp j (Finset.mem_range.mp hj)
        calc
          _ ≤ 2 * ((D : ℝ) * (8 / (M : ℝ))) := by gcongr
          _ = _ := by
            dsimp [M]
            push_cast
            field_simp
            <;> ring
      _ = (N : ℝ) * (16 / (D : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        have hND' : (N : ℝ) ≤ D := by exact_mod_cast hND
        calc
          _ ≤ (D : ℝ) * (16 / (D : ℝ)) :=
            mul_le_mul_of_nonneg_right hND' (by positivity)
          _ = _ := by field_simp
  change ‖F x‖ ≤ _
  rw [hper]
  have htri := norm_add_le (F (T * y) - F (T * (i : ℕ) / M)) (F (T * (i : ℕ) / M))
  rw [sub_add_cancel] at htri
  have hg := hgrid i
  have hsqrt : (1 : ℝ) ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact htri.trans (by dsimp only [T] at *; nlinarith)

-- Uniform mass on each surviving cell supplies a common Fourier factor.
private noncomputable def mo371960_kernel (u : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, mo371960_phase (x * u)

private lemma mo371960_kernel_formula {u : ℝ} (hu : u ≠ 0) :
    mo371960_kernel u = (mo371960_phase u - 1) / ((u : ℂ) * Complex.I) := by
  have hc : (u : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
  have he (x : ℝ) : ((↑(x * u) : ℂ) * Complex.I) = ((u : ℂ) * Complex.I) * (x : ℂ) := by
    push_cast
    ring
  simp only [mo371960_kernel, mo371960_phase, he]
  simpa using integral_exp_mul_complex (a := 0) (b := 1) hc

private lemma mo371960_kernel_one (u : ℝ) : ‖mo371960_kernel u‖ ≤ 1 := by
  unfold mo371960_kernel
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  simp only [mo371960_phase_norm, intervalIntegral.integral_const, sub_zero, one_smul, le_rfl]

private lemma mo371960_kernel_tail {u : ℝ} (hu : u ≠ 0) :
    ‖mo371960_kernel u‖ ≤ 2 / |u| := by
  rw [mo371960_kernel_formula hu, norm_div, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  exact (norm_sub_le _ _).trans_eq (by rw [mo371960_phase_norm, norm_one]; norm_num)

private lemma mo371960_kernel_power {u α : ℝ} (hu : u ≠ 0) (hα : α ∈ Icc (0 : ℝ) 1) :
    ‖mo371960_kernel u‖ ≤ 2 * |u| ^ (-α) := by
  have hp := abs_pos.mpr hu
  by_cases h : |u| ≤ 1
  · have hh : 1 ≤ |u| ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp h
      (neg_nonpos.mpr hα.1)
    exact (mo371960_kernel_one u).trans (by linarith)
  · have hh := mo371960_kernel_tail hu
    rw [div_eq_mul_inv, ← Real.rpow_neg_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith [hα.2])) (by norm_num))

private lemma mo371960_kernel_double {u : ℝ} (hu : u ≠ 0) :
    mo371960_kernel (2 * u) =
      mo371960_kernel u * (1 + mo371960_phase u) / 2 := by
  rw [mo371960_kernel_formula (mul_ne_zero (by norm_num) hu), mo371960_kernel_formula hu,
    two_mul, mo371960_phase_add]
  push_cast
  have hz : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  field_simp [hz, Complex.I_ne_zero]
  <;> ring

private lemma mo371960_kernel_near (u : ℝ) : ‖mo371960_kernel u - 1‖ ≤ 2 * |u| := by
  have hint : IntervalIntegrable (fun x : ℝ => mo371960_phase (x * u)) volume 0 1 :=
    (mo371960_phase_cont.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  have hone : (∫ x in (0 : ℝ)..1, (1 : ℂ)) = 1 := by simp
  rw [mo371960_kernel, ← hone, ← intervalIntegral.integral_sub hint intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  rw [← show (∫ x in (0 : ℝ)..1, 2 * |u|) = 2 * |u| by simp]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (continuous_norm.comp
      ((mo371960_phase_cont.comp (continuous_id.mul continuous_const)).sub continuous_const)).intervalIntegrable _ _
  · exact intervalIntegrable_const
  · intro x hx
    have h := mo371960_phase_dist (x * u) 0
    simp only [sub_zero, mo371960_phase, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      abs_mul, abs_of_nonneg hx.1] at h
    exact h.trans (by nlinarith [hx.2, abs_nonneg u, mul_nonneg (sub_nonneg.mpr hx.2) (abs_nonneg u)])

private noncomputable def mo371960_pointSum (N : ℕ) (p : ℕ → ℕ) (u : ℝ) : ℂ :=
  (∑ j ∈ Finset.range N, mo371960_phase ((p j : ℝ) * u)) / (N : ℂ)

private noncomputable def mo371960_levelFun (N : ℕ) (p : ℕ → ℕ) (n : ℕ) (ξ : ℝ) : ℂ :=
  mo371960_kernel (ξ / 2 ^ n) * mo371960_pointSum N p (ξ / 2 ^ n)

private lemma mo371960_level_split {N : ℕ} (hN : 0 < N) (p : ℕ → ℕ) (n : ℕ)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    mo371960_levelFun (2*N) (fun j => 2 * p (j / 2) + j % 2) (n+1) ξ =
      mo371960_levelFun N p n ξ := by
  let u := ξ / (2 : ℝ) ^ (n + 1)
  have hu : u ≠ 0 := div_ne_zero hξ (by positivity)
  have h2u : ξ / (2 : ℝ) ^ n = 2 * u := by
    dsimp [u]
    rw [pow_succ]
    field_simp
  have hsum (m : ℕ) :
      ∑ j ∈ Finset.range (2*m), mo371960_phase
          (((2 * p (j / 2) + j % 2 : ℕ) : ℝ) * u) =
        ∑ j ∈ Finset.range m, mo371960_phase ((p j : ℝ) * (2*u)) *
          (1 + mo371960_phase u) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rw [show (2*m)/2 = m by omega, show (2*m)%2 = 0 by omega,
        show (2*m+1)/2 = m by omega, show (2*m+1)%2 = 1 by omega]
      push_cast
      rw [show (2 * (p m : ℝ) + 0) * u = (p m : ℝ) * (2*u) by ring,
        show (2 * (p m : ℝ) + 1) * u = (p m : ℝ) * (2*u) + u by ring,
        mo371960_phase_add]
      ring
  unfold mo371960_levelFun mo371960_pointSum
  rw [h2u, hsum, ← Finset.sum_mul, mo371960_kernel_double hu]
  rw [show ((2 * N : ℕ) : ℂ) = 2 * (N : ℂ) by push_cast; rfl]
  generalize (∑ j ∈ Finset.range N, mo371960_phase ((p j : ℝ) * (2*u))) = z
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNc]
  <;> ring

private lemma mo371960_level_single (N : ℕ) (p : ℕ → ℕ) (b : ℕ → Bool) (n : ℕ)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    let u := ξ / (2 : ℝ) ^ (n + 1)
    mo371960_levelFun N (fun j => 2 * p j + if b j then 1 else 0) (n+1) ξ -
      mo371960_levelFun N p n ξ =
      mo371960_kernel u * ((1 - mo371960_phase u) / 2) *
        (mo371960_signedSum N p b (2*u) / (N : ℂ)) := by
  dsimp only
  let u := ξ / (2 : ℝ) ^ (n + 1)
  have hu : u ≠ 0 := div_ne_zero hξ (by positivity)
  have h2u : ξ / (2 : ℝ) ^ n = 2 * u := by
    dsimp [u]
    rw [pow_succ]
    field_simp
  let A (j : ℕ) := mo371960_phase (((2 * p j + if b j then 1 else 0 : ℕ) : ℝ) * u)
  let B (j : ℕ) := mo371960_phase ((p j : ℝ) * (2*u))
  let C (j : ℕ) := (mo371960_sign (b j) : ℂ) * B j
  let k := mo371960_kernel u
  let e := mo371960_phase u
  have hterm (j : ℕ) : A j - ((1+e)/2) * B j = ((1-e)/2) * C j := by
    dsimp only [A, B, C, e]
    cases h : b j
    · simp only [h, Bool.false_eq_true, if_false, Nat.add_zero, mo371960_sign,
        Complex.ofReal_one, one_mul]
      rw [Nat.cast_mul, Nat.cast_ofNat,
        show (2 * (p j : ℝ)) * u = (p j : ℝ) * (2*u) by ring]
      ring
    · simp only [h, if_true, mo371960_sign, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        show (2 * (p j : ℝ) + 1) * u = (p j : ℝ) * (2*u) + u by ring,
        mo371960_phase_add]
      ring
  have hsum : (∑ j ∈ Finset.range N, A j) - ((1+e)/2) * (∑ j ∈ Finset.range N, B j) =
      ((1-e)/2) * (∑ j ∈ Finset.range N, C j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hterm j
  unfold mo371960_levelFun mo371960_pointSum mo371960_signedSum
  rw [h2u, mo371960_kernel_double hu]
  change k * ((∑ j ∈ Finset.range N, A j) / _) -
      (k * (1+e) / 2) * ((∑ j ∈ Finset.range N, B j) / _) =
    k * ((1-e)/2) * ((∑ j ∈ Finset.range N, C j) / _)
  calc
    _ = k * (((∑ j ∈ Finset.range N, A j) - ((1+e)/2) * (∑ j ∈ Finset.range N, B j)) / (N : ℂ)) := by ring
    _ = _ := by rw [hsum]; ring

private lemma mo371960_pointSum_integral {N : ℕ → ℕ} (hNpos : ∀ n, 0 < N n)
    (p : ℕ → ℕ → ℕ) (n : ℕ) (ξ : ℝ) :
    mo371960_pointSum (N n) (p n) (ξ / 2 ^ n) =
      ∫ x, mo371960_phase (mo371960_approx N p n x * ξ) ∂(volume.restrict (Ico 0 1)) := by
  let S := Ico (0 : ℝ) 1
  let m := N n
  let J (j : ℕ) := Ico ((j : ℝ) / m) ((((j + 1 : ℕ) : ℝ)) / m)
  let c (j : ℕ) := mo371960_phase ((p n j : ℝ) * (ξ / 2 ^ n))
  have hm : (0 : ℝ) < m := by exact_mod_cast hNpos n
  have hJ (j : ℕ) (hj : j < m) : J j ⊆ S := by
    refine Ico_subset_Ico (by positivity) ?_
    apply (div_le_iff₀ hm).mpr
    rw [one_mul]
    exact_mod_cast Nat.succ_le_of_lt hj
  have hJm (j : ℕ) : MeasurableSet (J j) := measurableSet_Ico
  have hmass (j : ℕ) : (volume (J j)).toReal = (m : ℝ)⁻¹ := by
    have he : (((j+1 : ℕ) : ℝ) / (m : ℝ)) - (j : ℝ) / m = (m : ℝ)⁻¹ := by
      push_cast
      rw [add_div, add_sub_cancel_left, one_div]
    rw [Real.volume_Ico, he, ENNReal.toReal_ofReal (by positivity)]
  let ν : Measure ℝ := volume.restrict S
  have hν : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
  letI : IsProbabilityMeasure ν := hν
  have heq : (fun x => mo371960_phase (mo371960_approx N p n x * ξ)) =ᵐ[ν]
      fun x => ∑ j ∈ Finset.range m, (J j).indicator (fun _ => c j) x := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ico] with x hx
    let j := ⌊(m : ℝ) * x⌋₊
    have hj : j < m := mo371960_address_lt (hNpos n) hx
    have hmemb (k : ℕ) : x ∈ J k ↔ j = k := by
      simpa only [J, Nat.cast_add, Nat.cast_one, j] using
        (mo371960_address_interval (hNpos n) (j := k) hx.1).symm
    rw [Finset.sum_eq_single j, indicator_of_mem ((hmemb j).mpr rfl), mo371960_approx, if_pos hx]
    · dsimp [c, j, m]
      congr 1
      ring
    · intro k _ hkj
      rw [indicator_of_notMem (fun hh => hkj ((hmemb k).mp hh).symm)]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr hj))
  rw [integral_congr_ae heq, integral_finsetSum]
  · have hterm (j : ℕ) (hj : j ∈ Finset.range m) :
        (∫ x, (J j).indicator (fun _ => c j) x ∂ν) = c j / (m : ℂ) := by
      rw [integral_indicator (hJm j)]
      change (∫ _ : ℝ, c j ∂(volume.restrict S).restrict (J j)) = _
      rw [Measure.restrict_restrict (hJm j), inter_eq_left.mpr (hJ j (Finset.mem_range.mp hj)),
        integral_const, Measure.real_def, Measure.restrict_apply_univ, hmass]
      simp [Complex.real_smul, div_eq_mul_inv, mul_comm]
    unfold mo371960_pointSum
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hterm j hj]
    change c j * (m : ℂ)⁻¹ = c j / (m : ℂ)
    exact (div_eq_mul_inv _ _).symm
  · intro j _
    exact (integrable_const (c j)).indicator (hJm j)

private lemma mo371960_level_limit {N : ℕ → ℕ} (hN₀ : N 0 = 1)
    (hNpos : ∀ n, 0 < N n) {b : ℕ → Bool}
    (hN : ∀ n, N (n+1) = if b n then 2 * N n else N n)
    (orient : ℕ → (ℕ → ℕ) → ℕ → Bool) (ξ : ℝ) :
    Tendsto (fun n => mo371960_levelFun (N n) (mo371960_positions b orient n) n ξ) atTop
      (𝓝 (charFun (mo371960_treeMeasure N (mo371960_positions b orient)) ξ)) := by
  let p := mo371960_positions b orient
  let ν : Measure ℝ := volume.restrict (Ico 0 1)
  have hν : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
  letI : IsProbabilityMeasure ν := hν
  have hconv : Tendsto (fun n => mo371960_pointSum (N n) (p n) (ξ / 2 ^ n)) atTop
      (𝓝 (charFun (mo371960_treeMeasure N p) ξ)) := by
    simp only [mo371960_pointSum_integral hNpos, mo371960_charFun_phase, mo371960_treeMeasure]
    rw [integral_map (μ := ν) (f := fun x : ℝ => mo371960_phase (x * ξ))
      (mo371960_addressPoint_measurable hN₀ hNpos hN orient).aemeasurable
      (mo371960_phase_cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro n
      exact (mo371960_phase_cont.measurable.comp
        ((mo371960_approx_measurable N p n).mul measurable_const)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun x => (mo371960_phase_norm _).le
    · exact Eventually.of_forall fun x =>
        (mo371960_phase_cont.tendsto _).comp
          ((mo371960_addressPoint_tendsto hN₀ hNpos hN orient x).mul tendsto_const_nhds)
  have hz : Tendsto (fun n : ℕ => ξ / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hc : Tendsto (fun _ : ℕ => ξ) atTop (𝓝 ξ) := tendsto_const_nhds
    simpa only [inv_pow, ← div_eq_mul_inv, mul_zero] using hc.mul hh
  have hk : Tendsto (fun n : ℕ => mo371960_kernel (ξ / 2 ^ n)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hb : Tendsto (fun n : ℕ => 2 * |ξ / (2 : ℝ) ^ n|) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
      simpa only [abs_zero, mul_zero] using hc.mul hz.abs
    filter_upwards [hb.eventually_lt_const hε] with n hn
    rw [dist_eq_norm]
    exact (mo371960_kernel_near _).trans_lt hn
  simpa only [mo371960_levelFun, one_mul] using hk.mul hconv

private lemma mo371960_normalized_count {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    let N := (2 : ℝ) ^ ⌊(n : ℝ) * s⌋₊
    Real.sqrt N / N ≤ 2 * ((2 : ℝ) ^ n) ^ (-s / 2) := by
  dsimp only
  let N := (2 : ℝ) ^ ⌊(n : ℝ) * s⌋₊
  let D := (2 : ℝ) ^ n
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hsq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN.le
  have he : Real.sqrt N / N = Real.sqrt N⁻¹ := by
    rw [Real.sqrt_inv]
    field_simp [hN.ne', hr.ne']
    nlinarith
  have h := Real.sqrt_le_sqrt (mo371960_inverse_count hs n).2
  change Real.sqrt N⁻¹ ≤ Real.sqrt (2 * (D⁻¹) ^ s) at h
  change Real.sqrt N / N ≤ 2 * D ^ (-s/2)
  rw [he]
  refine h.trans ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow ((D⁻¹) ^ s),
    ← Real.rpow_mul (by positivity), Real.inv_rpow hD.le,
    ← Real.rpow_neg hD.le, show -(s * (1 / 2)) = -s/2 by ring]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hD.le _)
  calc
    Real.sqrt 2 ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

private lemma mo371960_increment_bound {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (p : ℕ → ℕ) (b : ℕ → Bool) {ξ : ℝ} (hξ : ξ ≠ 0)
    (hbal : ∀ u, ‖mo371960_signedSum (2 ^ ⌊(n : ℝ) * s⌋₊) p b u‖ ≤
      24 * ((n : ℝ) + 1) * Real.sqrt (↑(2 ^ ⌊(n : ℝ) * s⌋₊ : ℕ) : ℝ)) :
    let N : ℕ := 2 ^ ⌊(n : ℝ) * s⌋₊
    ‖mo371960_levelFun N (fun j => 2 * p j + if b j then 1 else 0) (n+1) ξ -
      mo371960_levelFun N p n ξ‖ ≤
      192 * ((n : ℝ) + 1) * ((2 : ℝ) ^ n) ^ ((t-s)/2) * |ξ| ^ (-t/2) := by
  dsimp only
  let N : ℕ := 2 ^ ⌊(n : ℝ) * s⌋₊
  let D := (2 : ℝ) ^ n
  let u := ξ / ((2 : ℝ) ^ (n + 1))
  have hu : u ≠ 0 := div_ne_zero hξ (by positivity)
  have hD : 0 < D := by dsimp [D]; positivity
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hhalf : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hkn := mo371960_kernel_power hu hhalf
  have hκ : ‖mo371960_kernel u‖ ≤ 4 * D ^ (t/2) * |ξ| ^ (-t/2) := by
    refine hkn.trans ?_
    have he : |u| ^ (-(t/2)) = |ξ| ^ (-t/2) * ((2 : ℝ) ^ (n + 1)) ^ (t / 2) := by
      dsimp only [u]
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (n+1)),
        Real.div_rpow (abs_nonneg _) (by positivity),
        Real.rpow_neg (x := (2 : ℝ) ^ (n + 1)) (by positivity)]
      rw [div_inv_eq_mul, neg_div]
    rw [he, pow_succ, Real.mul_rpow hD.le (by norm_num)]
    have hb : (2 : ℝ) ^ (t / 2) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hhalf.2
    calc
      _ ≤ 2 * (|ξ| ^ (-t/2) * (D ^ (t/2) * 2)) := by gcongr
      _ = _ := by ring
  have hdiff : ‖(1 - mo371960_phase u) / (2 : ℂ)‖ ≤ 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact (norm_sub_le _ _).trans_eq (by rw [norm_one, mo371960_phase_norm]; norm_num)
  have hR : Real.sqrt (N : ℝ) / N ≤ 2 * D ^ (-s / 2) := by
    simpa [N, D] using mo371960_normalized_count hs n
  have hB : ‖mo371960_signedSum N p b (2*u) / (N : ℂ)‖ ≤
      48 * ((n : ℝ) + 1) * D ^ (-s/2) := by
    rw [norm_div, Complex.norm_natCast]
    calc
      _ ≤ (24 * ((n : ℝ) + 1) * Real.sqrt (N : ℝ)) / N :=
        div_le_div_of_nonneg_right (hbal _) hN.le
      _ = (24 * ((n : ℝ) + 1)) * (Real.sqrt (N : ℝ) / N) := by ring
      _ ≤ (24 * ((n : ℝ) + 1)) * (2 * D ^ (-s/2)) := by gcongr
      _ = _ := by ring
  change ‖mo371960_levelFun N _ _ ξ - mo371960_levelFun N _ _ ξ‖ ≤
    192 * ((n : ℝ) + 1) * D ^ ((t-s)/2) * |ξ| ^ (-t/2)
  rw [mo371960_level_single N p b n hξ, norm_mul, norm_mul]
  change ‖mo371960_kernel u‖ * ‖(1 - mo371960_phase u) / (2 : ℂ)‖ *
    ‖mo371960_signedSum N p b (2*u) / (N : ℂ)‖ ≤ _
  calc
    _ ≤ (4 * D ^ (t/2) * |ξ| ^ (-t/2)) * 1 * (48 * ((n : ℝ) + 1) * D ^ (-s/2)) := by
      gcongr
    _ = _ := by
      rw [show (t-s)/2 = t/2 + -s/2 by ring, Real.rpow_add hD]
      ring

-- The exponent gap absorbs the linear loss in the level number.
private lemma mo371960_sum_weights {a : ℝ} (ha : a < 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ,
      ∑ n ∈ Finset.range m, ((n : ℝ) + 1) * ((2 : ℝ) ^ n) ^ a ≤ B := by
  let q := (2 : ℝ) ^ (a / 2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hsum : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one hq.le hq1
  let Q := ∑' n : ℕ, q ^ n
  have hpart (m : ℕ) : ∑ n ∈ Finset.range m, q ^ n ≤ Q :=
    hsum.sum_le_tsum _ (fun n _ => by positivity)
  have hQ : 0 ≤ Q := (by simp : (0 : ℝ) ≤ ∑ n ∈ Finset.range 0, q ^ n).trans (hpart 0)
  have hpow (n : ℕ) : ((2 : ℝ) ^ n) ^ a = q ^ n * q ^ n := by
    calc
      _ = (2 : ℝ) ^ ((n : ℝ) * a) := (Real.rpow_natCast_mul (by norm_num) n a).symm
      _ = (2 : ℝ) ^ (a * (n : ℝ)) := by rw [mul_comm (n : ℝ) a]
      _ = ((2 : ℝ) ^ a) ^ n := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = _ := by
        dsimp only [q]
        rw [← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show a/2 + a/2 = a by ring]
  refine ⟨Q * Q, by positivity, fun m => ?_⟩
  calc
    _ ≤ ∑ n ∈ Finset.range m, Q * q ^ n := by
      apply Finset.sum_le_sum
      intro n _
      rw [hpow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ = ∑ _i ∈ Finset.range (n+1), q ^ n := by simp [nsmul_eq_mul, Nat.cast_succ]
        _ ≤ ∑ i ∈ Finset.range (n+1), q ^ i := by
          apply Finset.sum_le_sum
          intro i hi
          exact pow_le_pow_of_le_one hq.le hq1.le (by simpa using hi)
        _ ≤ _ := hpart _
    _ ≤ Q * Q := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hpart m) hQ

private lemma mo371960_tree_decay {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    let N (n : ℕ) := 2 ^ ⌊(n : ℝ) * s⌋₊
    let b (n : ℕ) := decide (⌊(n : ℝ) * s⌋₊ < ⌊((n + 1 : ℕ) : ℝ) * s⌋₊)
    ∃ orient : ℕ → (ℕ → ℕ) → ℕ → Bool, ∀ t ∈ Ico (0 : ℝ) s,
      charFun (mo371960_treeMeasure N (mo371960_positions b orient))
        =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-t / 2)) := by
  classical
  intro N b
  have hN₀ : N 0 = 1 := by simp [N]
  have hNpos (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hN (n : ℕ) : N (n + 1) = if b n then 2 * N n else N n :=
    mo371960_count_step hs₀ hs₁ n
  have hcount (n : ℕ) : N n ≤ 2 ^ n := by
    apply pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hs₁
  have hchoose (n : ℕ) (p : ℕ → ℕ) : ∃ o : ℕ → Bool,
      (∀ j < N n, p j < 2 ^ n) → ∀ u,
      ‖mo371960_signedSum (N n) p o u‖ ≤ 24 * ((n : ℝ) + 1) * Real.sqrt (N n) := by
    by_cases hp : ∀ j < N n, p j < 2 ^ n
    · obtain ⟨o, ho⟩ := mo371960_uniform_balance n (N n) (hNpos n) (hcount n) p
        (fun j hj => (hp j hj).le)
      exact ⟨o, fun _ => ho⟩
    · exact ⟨fun _ => false, fun h => (hp h).elim⟩
  choose orient horient using hchoose
  refine ⟨orient, ?_⟩
  let p := mo371960_positions b orient
  have hpstep (n : ℕ) : p (n+1) =
      if b n then fun j => 2 * p n (j / 2) + j % 2
      else fun j => 2 * p n j + if orient n (p n) j then 1 else 0 := rfl
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hs₁⟩
  obtain ⟨B, hB, hBound⟩ := mo371960_sum_weights (show (t-s)/2 < 0 by linarith [ht.2])
  apply IsBigO.of_bound (2 + 192 * B)
  have hfreq : ∀ᶠ ξ : ℝ in cocompact ℝ, ξ ≠ 0 := by
    exact (isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact
  filter_upwards [hfreq] with ξ hξ
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  let F (n : ℕ) := mo371960_levelFun (N n) (p n) n ξ
  let W := |ξ| ^ (-t / 2)
  have hW : 0 ≤ W := Real.rpow_nonneg (abs_nonneg _) _
  have hbase : ‖F 0‖ ≤ 2 * W := by
    have hhalf : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    simpa [F, hN₀, p, mo371960_levelFun, mo371960_pointSum, mo371960_positions,
      mo371960_phase, W, neg_div] using mo371960_kernel_power hξ hhalf
  have hinc (n : ℕ) : ‖F (n+1) - F n‖ ≤
      192 * ((n : ℝ) + 1) * ((2 : ℝ) ^ n) ^ ((t-s)/2) * W := by
    dsimp only [F]
    rw [hN, hpstep]
    split_ifs with h
    · rw [mo371960_level_split (hNpos n) (p n) n hξ, sub_self, norm_zero]
      positivity
    · exact mo371960_increment_bound hs₀ ht' n (p n) (orient n (p n)) hξ
        (horient n (p n) (mo371960_positions_lt hN₀ hN orient n))
  have hb (m : ℕ) : ‖F m‖ ≤ (2 + 192 * (∑ n ∈ Finset.range m,
      ((n : ℝ) + 1) * ((2 : ℝ) ^ n) ^ ((t-s)/2))) * W := by
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      have htri := norm_add_le (F (m+1) - F m) (F m)
      rw [sub_add_cancel] at htri
      rw [Finset.sum_range_succ]
      exact htri.trans (by linarith [hinc m])
  have hall (m : ℕ) : ‖F m‖ ≤ (2 + 192 * B) * W :=
    (hb m).trans (by gcongr; exact hBound m)
  exact le_of_tendsto ((mo371960_level_limit hN₀ hNpos hN orient ξ).norm) (Eventually.of_forall hall)

theorem OMA.solution : type_of% @OMA.S_mo_371960.main := by
  intro s hs
  by_cases h : s = 0
  · subst s
    exact ⟨{0}, mo371960_singleton_fourier, by simp, mo371960_singleton_minkowski⟩
  by_cases h₁ : s = 1
  · subst s
    exact ⟨Icc 0 1, mo371960_interval_fourier,
      by simpa using mo371960_interval_dimH, mo371960_interval_minkowski⟩
  have hs₀ : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h)
  have hs₁ : s < 1 := lt_of_le_of_ne hs.2 h₁
  let N (n : ℕ) := 2 ^ ⌊(n : ℝ) * s⌋₊
  let b (n : ℕ) := decide (⌊(n : ℝ) * s⌋₊ < ⌊((n + 1 : ℕ) : ℝ) * s⌋₊)
  obtain ⟨orient, hdec⟩ :
      ∃ orient : ℕ → (ℕ → ℕ) → ℕ → Bool, ∀ t ∈ Ico (0 : ℝ) s,
        charFun (mo371960_treeMeasure N (mo371960_positions b orient))
          =O[cocompact ℝ] (fun ξ : ℝ => |ξ| ^ (-t / 2)) := by
    exact mo371960_tree_decay hs.1 hs.2
  let A := mo371960_treeSet N (mo371960_positions b orient)
  let μ := mo371960_treeMeasure N (mo371960_positions b orient)
  have hc : 0 < (1 / 2 : ℝ) := by norm_num
  have hC : 0 < (28 : ℝ) := by norm_num
  obtain ⟨hA, hne, hμ, hsupp, hlow, hupp⟩ := mo371960_tree_regular hs.1 hs.2 orient
  letI : IsProbabilityMeasure μ := hμ
  have hH : dimH A = ENNReal.ofReal s := le_antisymm
    (mo371960_ball_lower_dimH hs.1 hc hlow)
    (mo371960_ball_upper_dimH hs.1 hC hsupp hupp)
  refine ⟨A, mo371960_fourier_of_exponents hA.measurableSet hs₀ hμ hsupp hdec hs.2 ?_,
    hH, mo371960_minkowski_of_power_bounds hne hA.isBounded (by positivity) (by positivity)
      (mo371960_volume_of_ahlfors hc hC hsupp hlow hupp)⟩
  intro t ht ν hν hνsupp hνdec
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  apply mo371960_fourier_upper_of_kernel (ρ := gaussianReal 0 1) hs₀ hs₁ ht hc
    (Real.exp_pos (-(1 : ℝ) / 2)) hνsupp hlow hdec hνdec
    (fun u => Real.exp (-(u ^ 2) / 2)) (by fun_prop)
    (fun u => (Real.exp_pos _).le) ?_ mo371960_gaussian_kernel ?_
    (fun q hq => mo371960_gaussian_moment hq)
  · intro u hu
    apply Real.exp_le_exp.mpr
    have hu₂ := pow_le_pow_left₀ (abs_nonneg u) hu.le 2
    rw [sq_abs, one_pow] at hu₂
    linarith
  · exact gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
