import OMAStatements.S_mo_396282

open MeasureTheory Set Filter BoxIntegral
open scoped ENNReal NNReal Topology BigOperators

namespace Mo396282

structure Staircase where
  toFun : ℝ → ℝ
  continuous_toFun : Continuous toFun
  monotone_toFun : Monotone toFun
  value_zero : ∀ t ≤ 0, toFun t = 0
  value_one : ∀ t ≥ 1, toFun t = 1
  locally_constant : ∀ t ∉ cantorSet, toFun =ᶠ[𝓝 t] fun _ => toFun t

-- Encode uniform binary digits as ternary digits in the Cantor set.
noncomputable def cantorSample (x : ℝ) : cantorSet :=
  cantorSetHomeomorphNatToBool.symm (fun n => decide (x.digits 2 n = 1))

lemma measurable_cantorSample : Measurable (fun x : ℝ => (cantorSample x : ℝ)) := by
  apply (continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous).measurable.comp
  apply measurable_pi_lambda
  intro n
  exact (Measurable.of_discrete (f := fun m : ℕ => decide (Fin.ofNat 2 m = 1))).comp
    ((measurable_id.mul_const ((2 : ℝ) ^ (n + 1))).nat_floor)

lemma cantorSample_inj : InjOn (fun x : ℝ => (cantorSample x : ℝ)) (Ico 0 1) := by
  intro x hx y hy heq
  have heq' : cantorSample x = cantorSample y := Subtype.ext heq
  have hbits := cantorSetHomeomorphNatToBool.symm.injective heq'
  have hd : x.digits 2 = y.digits 2 := by
    funext n
    have h := congrFun hbits n
    change decide (x.digits 2 n = 1) = decide (y.digits 2 n = 1) at h
    generalize x.digits 2 n = i at h ⊢
    generalize y.digits 2 n = j at h ⊢
    fin_cases i <;> fin_cases j <;> simp_all
  rw [← Real.ofDigits_digits (by decide : 1 < 2) hx, ← Real.ofDigits_digits (by decide : 1 < 2) hy, hd]

noncomputable def cantorProb : Measure ℝ :=
  Measure.map (fun x : ℝ => (cantorSample x : ℝ)) (volume.restrict (Ico 0 1))

instance : IsProbabilityMeasure cantorProb := by
  constructor
  rw [cantorProb, Measure.map_apply measurable_cantorSample MeasurableSet.univ]
  simp [Real.volume_Ico]

lemma cantorProb_singleton (t : ℝ) : cantorProb {t} = 0 := by
  rw [cantorProb, Measure.map_apply measurable_cantorSample (measurableSet_singleton t),
    Measure.restrict_apply (measurable_cantorSample (measurableSet_singleton t))]
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  apply cantorSample_inj hx.2 hy.2
  exact (Set.mem_singleton_iff.mp hx.1).trans (Set.mem_singleton_iff.mp hy.1).symm

lemma cantorProb_compl : cantorProb cantorSetᶜ = 0 := by
  rw [cantorProb, Measure.map_apply measurable_cantorSample isClosed_cantorSet.measurableSet.compl]
  have h : (fun x : ℝ => (cantorSample x : ℝ)) ⁻¹' cantorSetᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hx (cantorSample x).2)
  rw [h, measure_empty]

lemma cantorProb_cdf_eq_of_Ioc (a b : ℝ) (hab : a ≤ b) (h : Ioc a b ⊆ cantorSetᶜ) :
    ProbabilityTheory.cdf cantorProb a = ProbabilityTheory.cdf cantorProb b := by
  let C := ProbabilityTheory.cdf cantorProb
  have hm : C.measure (Ioc a b) = 0 := by
    rw [ProbabilityTheory.measure_cdf]
    exact measure_mono_null h cantorProb_compl
  rw [C.measure_Ioc] at hm
  exact le_antisymm (C.mono' hab) (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hm))

noncomputable def cantorStaircase : Staircase where
  toFun := ProbabilityTheory.cdf cantorProb
  continuous_toFun := by
    let C := ProbabilityTheory.cdf cantorProb
    rw [continuous_iff_continuousAt]
    intro t
    have hsing : C.measure {t} = 0 := by
      rw [ProbabilityTheory.measure_cdf]
      exact cantorProb_singleton t
    rw [C.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at hsing
    have hleft : Function.leftLim C t = C t := le_antisymm (C.mono'.leftLim_le le_rfl) hsing
    have hright : Function.rightLim C t = C t :=
      C.right_continuous' t |>.rightLim_eq
    exact C.mono'.continuousAt_iff_leftLim_eq_rightLim.mpr (hleft.trans hright.symm)
  monotone_toFun := (ProbabilityTheory.cdf cantorProb).mono'
  value_zero := by
    intro t ht
    rw [ProbabilityTheory.cdf_eq_real, Measure.real]
    have hzero : cantorProb (Iic t) = 0 := by
      simp only [cantorProb, Measure.map_apply measurable_cantorSample measurableSet_Iic]
      apply measure_mono_null _ (show (volume.restrict (Ico (0 : ℝ) 1))
        ((fun x : ℝ => (cantorSample x : ℝ)) ⁻¹' {0}) = 0 by
          rw [← Measure.map_apply measurable_cantorSample (measurableSet_singleton (0 : ℝ))]
          exact cantorProb_singleton 0)
      intro x hx
      exact Set.mem_singleton_iff.mpr (le_antisymm (hx.trans ht)
        (cantorSet_subset_unitInterval (cantorSample x).2).1)
    rw [hzero, ENNReal.toReal_zero]
  value_one := by
    intro t ht
    rw [ProbabilityTheory.cdf_eq_real, Measure.real, cantorProb,
      Measure.map_apply measurable_cantorSample measurableSet_Iic]
    have h : (fun x : ℝ => (cantorSample x : ℝ)) ⁻¹' Iic t = univ :=
      Set.eq_univ_of_forall (fun x => (cantorSet_subset_unitInterval (cantorSample x).2).2.trans ht)
    simp [h, Real.volume_Ico]
  locally_constant := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp isClosed_cantorSet.isOpen_compl t ht
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    change dist u t < ε at hu
    rw [Real.dist_eq, abs_lt] at hu
    by_cases hut : u ≤ t
    · apply cantorProb_cdf_eq_of_Ioc u t hut
      intro z hz
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hz.1, hu.1], by linarith [hz.2]⟩
    · symm
      apply cantorProb_cdf_eq_of_Ioc t u (le_of_not_ge hut)
      intro z hz
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hz.1], by linarith [hz.2, hu.2]⟩

-- This locally finite sum extends the staircase along the positive real axis.
noncomputable def Staircase.extend (S : Staircase) (t : ℝ) : ℝ :=
  ∑' n : ℕ, S.toFun (t - n)

lemma Staircase.extend_eq_sum (S : Staircase) (t : ℝ) (N : ℕ) (h : t ≤ N) :
    S.extend t = ∑ n ∈ Finset.range N, S.toFun (t - n) := by
  apply tsum_eq_sum
  intro n hn
  apply S.value_zero
  have hn' : N ≤ n := Nat.le_of_not_gt (fun hlt => hn (Finset.mem_range.mpr hlt))
  exact sub_nonpos.mpr (h.trans (by exact_mod_cast hn'))

lemma Staircase.continuous_extend (S : Staircase) : Continuous S.extend := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have heq : S.extend =ᶠ[𝓝 t] (fun u => ∑ n ∈ Finset.range N, S.toFun (u - n)) :=
    (eventually_lt_nhds hN).mono (fun u hu => S.extend_eq_sum u N hu.le)
  exact (continuous_finsetSum _ (fun n _ => S.continuous_toFun.comp
    (continuous_id.sub continuous_const))).continuousAt.congr heq.symm

lemma Staircase.monotone_extend (S : Staircase) : Monotone S.extend := by
  intro t u htu
  obtain ⟨N, hN⟩ := exists_nat_gt u
  rw [S.extend_eq_sum t N (htu.trans hN.le), S.extend_eq_sum u N hN.le]
  exact Finset.sum_le_sum (fun n _ => S.monotone_toFun (sub_le_sub_right htu _))

lemma Staircase.nonneg (S : Staircase) (t : ℝ) : 0 ≤ S.toFun t := by
  by_cases ht : 0 ≤ t
  · simpa only [S.value_zero 0 le_rfl] using S.monotone_toFun ht
  · rw [S.value_zero t (le_of_not_ge ht)]

lemma Staircase.le_one (S : Staircase) (t : ℝ) : S.toFun t ≤ 1 := by
  by_cases ht : t ≤ 1
  · simpa only [S.value_one 1 le_rfl] using S.monotone_toFun ht
  · rw [S.value_one t (le_of_not_ge ht)]

lemma Staircase.extend_bounds (S : Staircase) (t : ℝ) (ht : 0 ≤ t) :
    t - 1 ≤ S.extend t ∧ S.extend t ≤ t + 1 := by
  let N := ⌊t⌋₊
  have hN : (N : ℝ) ≤ t := Nat.floor_le ht
  have hN' : t < (N : ℝ) + 1 := Nat.lt_floor_add_one t
  have hsum : ∑ n ∈ Finset.range N, S.toFun (t - n) = (N : ℝ) := by
    calc
      _ = ∑ _n ∈ Finset.range N, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        apply S.value_one
        have hn' : ((n + 1 : ℕ) : ℝ) ≤ N := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hn)
        push_cast at hn'
        linarith
      _ = _ := by simp
  rw [S.extend_eq_sum t (N + 1) (by exact_mod_cast hN'.le),
    Finset.sum_range_succ, hsum]
  constructor
  · linarith [S.nonneg (t - N)]
  · linarith [S.le_one (t - N)]

lemma Staircase.extend_locally_constant (S : Staircase) (t : ℝ)
    (ht : ∀ n : ℕ, t - n ∉ cantorSet) :
    S.extend =ᶠ[𝓝 t] fun _ => S.extend t := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hall : ∀ᶠ u in 𝓝 t, ∀ n ∈ Finset.range N, S.toFun (u - n) = S.toFun (t - n) := by
    apply (Finset.eventually_all _).2
    intro n _
    have hcont : Tendsto (fun u : ℝ => u - n) (𝓝 t) (𝓝 (t - n)) :=
      (continuous_id.sub continuous_const).continuousAt
    exact hcont.eventually (S.locally_constant _ (ht n))
  filter_upwards [eventually_lt_nhds hN, hall] with u hu heq
  rw [S.extend_eq_sum u N hu.le, S.extend_eq_sum t N hN.le]
  exact Finset.sum_congr rfl heq

noncomputable def Staircase.primitive (S : Staircase) (x : ℝ) : ℝ :=
  if 0 < x then x * S.extend x⁻¹ - 1 else 0

noncomputable def Staircase.slope (S : Staircase) (x : ℝ) : ℝ :=
  if 0 < x then S.extend x⁻¹ else 0

lemma Staircase.abs_primitive_le (S : Staircase) (x : ℝ) (hx : 0 < x) :
    |S.primitive x| ≤ x := by
  obtain ⟨hlo, hhi⟩ := S.extend_bounds x⁻¹ (by positivity)
  have heq : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  rw [Staircase.primitive, if_pos hx, abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo hx.le
    rw [mul_sub, heq, mul_one] at h
    linarith
  · have h := mul_le_mul_of_nonneg_left hhi hx.le
    rw [mul_add, heq, mul_one] at h
    linarith

lemma Staircase.continuous_primitive (S : Staircase) : Continuous S.primitive := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [eventually_lt_nhds hx] with y hy
    simp [Staircase.primitive, hy.not_gt]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro y hy
    rw [Real.dist_eq, show S.primitive 0 = 0 by simp [Staircase.primitive], sub_zero]
    by_cases hy' : 0 < y
    · exact (S.abs_primitive_le y hy').trans_lt (by
        simpa [Real.dist_eq, abs_of_pos hy'] using hy)
    · simpa [Staircase.primitive, hy'] using hε
  · have hcont : ContinuousAt (fun y : ℝ => y * S.extend y⁻¹ - 1) x :=
      (continuousAt_id.mul (S.continuous_extend.continuousAt.comp
        (continuousAt_id.inv₀ hx.ne'))).sub continuousAt_const
    apply hcont.congr
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp [Staircase.primitive, hy]

lemma Staircase.hasDerivAt_primitive (S : Staircase) (x : ℝ) (hx : 0 < x)
    (hgood : ∀ n : ℕ, x⁻¹ - n ∉ cantorSet) :
    HasDerivAt S.primitive (S.slope x) x := by
  have hc : Tendsto (fun y : ℝ => y⁻¹) (𝓝 x) (𝓝 x⁻¹) :=
    continuousAt_id.inv₀ hx.ne'
  have heq : (fun y : ℝ => y * S.extend x⁻¹ - 1) =ᶠ[𝓝 x] S.primitive := by
    filter_upwards [eventually_gt_nhds hx, hc.eventually (S.extend_locally_constant _ hgood)]
      with y hy hy'
    simp [Staircase.primitive, hy, hy']
  rw [Staircase.slope, if_pos hx]
  have hder : HasDerivAt (fun y : ℝ => y * S.extend x⁻¹ - 1) (S.extend x⁻¹) x := by
    simpa using ((hasDerivAt_id x).mul_const (S.extend x⁻¹)).sub_const 1
  exact hder.congr_of_eventuallyEq heq.symm

lemma cantorLevel_volume (n : ℕ) {g : ℝ → ℝ} (K : ℝ≥0) (hg : LipschitzWith K g) :
    volume (g '' preCantorSet n) ≤ ENNReal.ofReal (2 * (K : ℝ) * (2 / 3) ^ n) := by
  induction n generalizing g K with
  | zero =>
    rw [preCantorSet_zero, pow_zero, mul_one]
    have hsub : g '' Icc 0 1 ⊆ Icc (g 0 - (K : ℝ)) (g 0 + (K : ℝ)) := by
      rintro _ ⟨x, hx, rfl⟩
      have h := hg.dist_le_mul x 0
      rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at h
      have h' : |g x - g 0| ≤ (K : ℝ) :=
        h.trans (by simpa using mul_le_mul_of_nonneg_left hx.2 K.2)
      exact ⟨by linarith [(abs_le.mp h').1], by linarith [(abs_le.mp h').2]⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [Real.volume_Icc]
    congr 1
    ring
  | succ n ih =>
    have hLip (a : ℝ) : LipschitzWith (K / 3) (fun x => g ((a + x) / 3)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hdist : dist ((a + x) / 3) ((a + y) / 3) = dist x y / 3 := by
        rw [Real.dist_eq, Real.dist_eq,
          show (a + x) / 3 - (a + y) / 3 = (x - y) / 3 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc
        _ ≤ (K : ℝ) * dist ((a + x) / 3) ((a + y) / 3) := hg.dist_le_mul _ _
        _ = _ := by rw [hdist]; push_cast; ring
    rw [preCantorSet_succ, image_union, image_image, image_image]
    have h₀ : volume ((fun x => g (x / 3)) '' preCantorSet n) ≤
        ENNReal.ofReal (2 * ((K / 3 : ℝ≥0) : ℝ) * (2 / 3) ^ n) := by
      simpa only [zero_add] using ih (K / 3) (hLip 0)
    have h₂ := ih (K / 3) (hLip 2)
    refine (measure_union_le _ _).trans ((add_le_add h₀ h₂).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [pow_succ]
    push_cast
    ring

lemma cantor_image_volume_zero {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    volume (g '' cantorSet) = 0 := by
  have hlim0 : Tendsto (fun n : ℕ => (2 * (K : ℝ)) * ((2 / 3 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)).const_mul (2 * (K : ℝ))
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (K : ℝ) * (2 / 3) ^ n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hlim0
  refine le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)) bot_le
  exact (measure_mono (image_mono (iInter_subset (fun n => preCantorSet n) n))).trans
    (cantorLevel_volume n K hg)

lemma lipschitz_cappedReciprocal (n : ℕ) :
    LipschitzWith 1 (fun t : ℝ => (max (t + n) 1)⁻¹) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  wlog hxy : x ≤ y
  · rw [dist_comm ((max (x + (n : ℝ)) 1)⁻¹) _, dist_comm x y]
    exact this n y x (le_of_not_ge hxy)
  let a := max (x + (n : ℝ)) 1
  let b := max (y + (n : ℝ)) 1
  change dist a⁻¹ b⁻¹ ≤ ((1 : ℝ≥0) : ℝ) * dist x y
  have ha : 1 ≤ a := le_max_right _ _
  have hb : 1 ≤ b := le_max_right _ _
  have hap : 0 < a := zero_lt_one.trans_le ha
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have hab : a ≤ b := max_le_max (add_le_add_left hxy _) le_rfl
  have hd : b - a ≤ y - x := by
    apply sub_le_iff_le_add.mpr
    apply max_le
    · have hax : x + (n : ℝ) ≤ a := le_max_left _ _
      linarith
    · linarith
  have hcalc : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp
  have hprod : 1 ≤ a * b := by
    simpa using mul_le_mul ha hb (by norm_num : (0 : ℝ) ≤ 1) hap.le
  rw [Real.dist_eq, hcalc, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity)),
    NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
  linarith [div_le_self (sub_nonneg.mpr hab) hprod]

lemma Staircase.ae_deriv (S : Staircase) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivWithinAt S.primitive (S.slope x) (Icc 0 1) x := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hbad (n : ℕ) :
      ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (fun t : ℝ => (max (t + n) 1)⁻¹) '' cantorSet :=
    ae_iff.mpr (measure_mono_null (fun _ hx => Classical.not_not.mp hx)
      (cantor_image_volume_zero (lipschitz_cappedReciprocal n)))
  have hall := ae_all_iff.mpr hbad
  have hz : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hall, hz] with x hx hx0 hxI
  have hxp : 0 < x := lt_of_le_of_ne hxI.1 (Ne.symm hx0)
  apply (S.hasDerivAt_primitive x hxp ?_).hasDerivWithinAt
  intro n hn
  apply hx n
  refine ⟨x⁻¹ - n, hn, ?_⟩
  have hi : 1 ≤ x⁻¹ := by
    rw [← one_div, le_div_iff₀ hxp, one_mul]
    exact hxI.2
  dsimp only
  rw [sub_add_cancel, max_eq_left hi, inv_inv]

lemma Staircase.extend_nonneg (S : Staircase) (t : ℝ) : 0 ≤ S.extend t := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  rw [S.extend_eq_sum t N hN.le]
  exact Finset.sum_nonneg (fun n _ => S.nonneg _)

-- The Stieltjes measure of a single increasing function controls the oscillations.
lemma Staircase.boundedVariation (S : Staircase) {a : ℝ} (ha : 0 < a) :
    OMA.S_mo_396282.HasBoundedRestrictedVariationOn S.primitive (Icc a 1) := by
  let U (x : ℝ) := S.extend (max x a)⁻¹
  let M := U a
  have hU_nonneg (x : ℝ) : 0 ≤ U x := S.extend_nonneg _
  have hU_anti : Antitone U := by
    intro x y hxy
    exact S.monotone_extend (inv_anti₀ (ha.trans_le (le_max_right x a))
      (max_le_max hxy le_rfl))
  have hU_cont : Continuous U :=
    S.continuous_extend.comp ((continuous_id.max continuous_const).inv₀
      (fun x => (ha.trans_le (le_max_right x a)).ne'))
  let H : StieltjesFunction ℝ :=
    ⟨fun x => M * x - U x,
      fun x y hxy => sub_le_sub (mul_le_mul_of_nonneg_left hxy (hU_nonneg a)) (hU_anti hxy),
      fun x => ((continuous_const.mul continuous_id).sub hU_cont).continuousAt.continuousWithinAt⟩
  have hdist (x y : ℝ) (hx : x ∈ Icc a 1) (hy : y ∈ Icc a 1) (hxy : x ≤ y) :
      dist (S.primitive y) (S.primitive x) ≤ H y - H x := by
    have hxp := ha.trans_le hx.1
    have hyp := ha.trans_le hy.1
    have hdiff : S.primitive y - S.primitive x =
        (y - x) * U y - x * (U x - U y) := by
      simp only [Staircase.primitive, if_pos hxp, if_pos hyp, U,
        max_eq_left hx.1, max_eq_left hy.1]
      ring
    have hp : 0 ≤ (y - x) * U y := mul_nonneg (sub_nonneg.mpr hxy) (hU_nonneg y)
    have hq : 0 ≤ x * (U x - U y) :=
      mul_nonneg hxp.le (sub_nonneg.mpr (hU_anti hxy))
    have hp' := mul_le_mul_of_nonneg_left (hU_anti hy.1) (sub_nonneg.mpr hxy)
    have hq' := mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr (hU_anti hxy))
    rw [Real.dist_eq, hdiff, abs_le]
    change -(M * y - U y - (M * x - U x)) ≤ _ ∧ _ ≤ M * y - U y - (M * x - U x)
    constructor <;> linarith
  refine ⟨(H.measure (Ioc a 1)).toNNReal, ?_⟩
  intro n lower upper h
  let J (i : Fin n) : Set ℝ := Ioc (lower i : ℝ) (upper i : ℝ)
  have hJdisj : Pairwise (fun i j => Disjoint (J i) (J j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hmax : max (lower i : ℝ) (lower j : ℝ) < z := max_lt hzi.1 hzj.1
    let w := (max (lower i : ℝ) (lower j : ℝ) + z) / 2
    have hwl : max (lower i : ℝ) (lower j : ℝ) < w := by dsimp [w]; linarith
    have hwz : w < z := by dsimp [w]; linarith
    exact Set.disjoint_left.mp (h.2 hij)
      ⟨(le_max_left _ _).trans_lt hwl, hwz.trans_le hzi.2⟩
      ⟨(le_max_right _ _).trans_lt hwl, hwz.trans_le hzj.2⟩
  have hJsub (i : Fin n) : J i ⊆ Ioc a 1 := fun _ hz =>
    ⟨(lower i).2.1.trans_lt hz.1, hz.2.trans (upper i).2.2⟩
  have hdiam (i : Fin n) :
      Metric.ediam (S.primitive '' Icc (lower i : ℝ) (upper i : ℝ)) ≤ H.measure (J i) := by
    rw [show H.measure (J i) = ENNReal.ofReal (H (upper i) - H (lower i)) from H.measure_Ioc _ _]
    apply Metric.ediam_le_iff.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx' : x ∈ Icc a 1 := ⟨(lower i).2.1.trans hx.1, hx.2.trans (upper i).2.2⟩
    have hy' : y ∈ Icc a 1 := ⟨(lower i).2.1.trans hy.1, hy.2.trans (upper i).2.2⟩
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total x y with hxy | hyx
    · rw [dist_comm]
      exact (hdist x y hx' hy' hxy).trans
        (sub_le_sub (H.mono' hy.2) (H.mono' hx.1))
    · exact (hdist y x hy' hx' hyx).trans
        (sub_le_sub (H.mono' hx.2) (H.mono' hy.1))
  have hfinite : H.measure (Ioc a 1) ≠ ⊤ := by
    rw [H.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.coe_toNNReal hfinite]
  refine (Finset.sum_le_sum (fun i _ => hdiam i)).trans ?_
  have hdis : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint J :=
    fun _ _ _ _ hij => hJdisj hij
  rw [← measure_biUnion_finset hdis (fun i _ => measurableSet_Ioc)]
  exact measure_mono (iUnion₂_subset fun i _ => hJsub i)

lemma Staircase.isVBG (S : Staircase) :
    OMA.S_mo_396282.IsVBGStarOn S.primitive (Icc 0 1) := by
  let pieces : ℕ → Set ℝ
    | 0 => {0}
    | n + 1 => Icc ((n + 1 : ℝ)⁻¹) 1
  refine ⟨pieces, ?_, ?_⟩
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => have hx : x = 0 := hn; simp [hx]
      | succ n => exact ⟨(by positivity : 0 ≤ ((n + 1 : ℝ)⁻¹)).trans hn.1, hn.2⟩
    · intro hx
      rcases eq_or_lt_of_le hx.1 with h | h
      · exact ⟨0, h.symm⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt x⁻¹
        refine ⟨n + 1, ?_⟩
        change ((n + 1 : ℝ)⁻¹) ≤ x ∧ x ≤ 1
        refine ⟨?_, hx.2⟩
        have hn' : x⁻¹ ≤ (n + 1 : ℝ) := hn.le.trans (by linarith)
        simpa using inv_anti₀ (inv_pos.mpr h) hn'
  · intro n
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      intro m lower upper _
      have hlo (i : Fin m) : (lower i : ℝ) = 0 := (lower i).2
      have hhi (i : Fin m) : (upper i : ℝ) = 0 := (upper i).2
      simp [hlo, hhi]
    | succ n => exact S.boundedVariation (by positivity : 0 < ((n + 1 : ℝ)⁻¹))

def unitBox : Box (Fin 1) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩

noncomputable def dyad (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

lemma dyad_pos (n : ℕ) : 0 < dyad n := by
  unfold dyad
  positivity

lemma dyad_succ (n : ℕ) : dyad (n + 1) = dyad n / 2 := by
  simp [dyad, pow_succ, div_eq_mul_inv]

lemma dyad_anti : Antitone dyad := by
  apply antitone_nat_of_succ_le
  intro n
  rw [dyad_succ]
  linarith [dyad_pos n]

lemma dyad_le_half (n : ℕ) : dyad n ≤ 1 / 2 := by
  calc
    dyad n ≤ dyad 0 := dyad_anti (Nat.zero_le n)
    _ = _ := by norm_num [dyad]

noncomputable def dyadBox (n : ℕ) : Box (Fin 1) :=
  ⟨fun _ => dyad (n + 1), fun _ => dyad n, fun _ => by
    rw [dyad_succ]
    linarith [dyad_pos n]⟩

lemma dyadBox_bounds {x : Fin 1 → ℝ} {n : ℕ} (h : x ∈ dyadBox n) :
    dyad (n + 1) < x 0 ∧ x 0 ≤ dyad n :=
  ((Box.mem_def (dyadBox n)).mp h) 0

lemma dyadBox_subset_unit (n : ℕ) :
    (↑(dyadBox n) : Set (Fin 1 → ℝ)) ⊆ (↑unitBox : Set (Fin 1 → ℝ)) := by
  intro x hx
  have hb := dyadBox_bounds hx
  apply (Box.mem_def unitBox).mpr
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change 0 < x 0 ∧ x 0 ≤ 1
  exact ⟨(dyad_pos _).trans hb.1, hb.2.trans ((dyad_le_half n).trans (by norm_num))⟩

lemma dyadBox_index_unique {x : Fin 1 → ℝ} {n m : ℕ} (hn : x ∈ dyadBox n)
    (hm : x ∈ dyadBox m) : n = m := by
  have hn' := dyadBox_bounds hn
  have hm' := dyadBox_bounds hm
  rcases lt_trichotomy n m with h | h | h
  · exact (not_lt_of_ge (hm'.2.trans (dyad_anti (Nat.succ_le_of_lt h))) hn'.1).elim
  · exact h
  · exact (not_lt_of_ge (hn'.2.trans (dyad_anti (Nat.succ_le_of_lt h))) hm'.1).elim

-- Each dyadic box contributes the same positive amount to the lower bound.
noncomputable def dyadTest (n : ℕ) : (Fin 1 → ℝ) → ℝ :=
  (↑(dyadBox n) : Set (Fin 1 → ℝ)).indicator (fun _ => (1 / dyad n) / 2)

lemma hasIntegral_dyadTest (n : ℕ) :
    HasIntegral unitBox IntegrationParams.Henstock (dyadTest n) BoxAdditiveMap.volume (1 / 4) := by
  have h := hasIntegralIndicatorConst IntegrationParams.Henstock rfl (dyadBox n).measurableSet_coe
    unitBox ((1 / dyad n) / 2) volume
  rw [Set.inter_eq_left.mpr (dyadBox_subset_unit n), smul_eq_mul] at h
  have hvol : (volume : Measure (Fin 1 → ℝ)).real (↑(dyadBox n) : Set (Fin 1 → ℝ)) =
      dyad n - dyad (n + 1) := by
    calc
      _ = (BoxAdditiveMap.volume (E := ℝ) (dyadBox n)) 1 := by
        rw [BoxAdditiveMap.volume, BoxAdditiveMap.toSMul_apply,
          Measure.toBoxAdditive_apply, smul_eq_mul, mul_one]
      _ = _ := by
        rw [BoxAdditiveMap.volume_apply, Fin.prod_univ_one, smul_eq_mul, mul_one]
        rfl
  rw [hvol, dyad_succ] at h
  have hproduct : (dyad n - dyad n / 2) * (1 / dyad n / 2) = 1 / 4 := by
    field_simp [(dyad_pos n).ne']
    ring
  rw [hproduct] at h
  exact h

lemma Staircase.slope_nonneg (S : Staircase) (x : ℝ) : 0 ≤ S.slope x := by
  unfold Staircase.slope
  split_ifs
  · exact S.extend_nonneg _
  · exact le_rfl

lemma Staircase.dyadTest_le (S : Staircase) (n : ℕ) (x : Fin 1 → ℝ) :
    dyadTest n x ≤ S.slope (x 0) := by
  by_cases hx : x ∈ dyadBox n
  · have hb := dyadBox_bounds hx
    have hxp : 0 < x 0 := (dyad_pos _).trans hb.1
    have hle : 1 / dyad n ≤ (x 0)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hxp hb.2
    have hge : (1 : ℝ) ≤ (1 / dyad n) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul, le_div_iff₀ (dyad_pos n)]
      linarith [dyad_le_half n]
    have hbound := (S.extend_bounds (x 0)⁻¹ (by positivity)).1
    rw [dyadTest, indicator_of_mem hx, Staircase.slope, if_pos hxp]
    linarith
  · rw [dyadTest, indicator_of_notMem hx]
    exact S.slope_nonneg _

lemma Staircase.sum_dyadTest_le (S : Staircase) (N : ℕ) (x : Fin 1 → ℝ) :
    (∑ n ∈ Finset.range N, dyadTest n x) ≤ S.slope (x 0) := by
  classical
  by_cases hex : ∃ n ∈ Finset.range N, x ∈ dyadBox n
  · obtain ⟨n, hn, hxn⟩ := hex
    rw [Finset.sum_eq_single_of_mem n hn]
    · exact S.dyadTest_le n x
    · intro m _ hmn
      exact indicator_of_notMem (fun hm => hmn (dyadBox_index_unique hm hxn)) _
  · have hzero : ∀ n ∈ Finset.range N, dyadTest n x = 0 := by
      intro n hn
      exact indicator_of_notMem (fun h => hex ⟨n, hn, h⟩) _
    rw [Finset.sum_eq_zero hzero]
    exact S.slope_nonneg _

lemma henstock_integral_le {f g : (Fin 1 → ℝ) → ℝ} {u v : ℝ}
    (hf : HasIntegral unitBox IntegrationParams.Henstock f BoxAdditiveMap.volume u)
    (hg : HasIntegral unitBox IntegrationParams.Henstock g BoxAdditiveMap.volume v)
    (hfg : ∀ x ∈ unitBox.Icc, f x ≤ g x) : u ≤ v := by
  have hne := IntegrationParams.toFilteriUnion_neBot IntegrationParams.Henstock unitBox ⊤
  apply le_of_tendsto_of_tendsto (hb := hne) hf.tendsto hg.tendsto
  refine Eventually.of_forall fun π => ?_
  change integralSum f BoxAdditiveMap.volume π ≤ integralSum g BoxAdditiveMap.volume π
  unfold integralSum
  apply Finset.sum_le_sum
  intro J _
  simp only [BoxAdditiveMap.volume_apply, Fin.prod_univ_one, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hfg _ (π.tag_mem_Icc J))
    (sub_nonneg.mpr (J.lower_lt_upper 0).le)

lemma Staircase.not_integrable (S : Staircase) :
    ¬ OMA.S_mo_396282.DenjoyPerronIntegrableOn S.slope 0 1 := by
  rintro (heq | ⟨_, v, hv⟩)
  · norm_num at heq
  change HasIntegral unitBox IntegrationParams.Henstock
    (fun x => S.slope (x 0)) BoxAdditiveMap.volume v at hv
  have hbound (N : ℕ) : (N : ℝ) / 4 ≤ v := by
    have htest := HasIntegral.sum (s := Finset.range N) (fun n _ => hasIntegral_dyadTest n)
    have h := henstock_integral_le htest hv (fun x _ => S.sum_dyadTest_le N x)
    simpa [nsmul_eq_mul, div_eq_mul_inv] using h
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * v)
  linarith [hbound N]

end Mo396282

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396282.main) := by
  intro h
  let S := Mo396282.cantorStaircase
  have hi := h 0 1 zero_le_one S.slope ⟨S.primitive,
    S.continuous_primitive.continuousOn, S.isVBG, S.ae_deriv⟩
  exact S.not_integrable hi
