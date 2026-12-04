import OMAStatements.S_mo_206067

open Filter MeasureTheory Metric Set OMA.S_mo_206067
open scoped Topology ENNReal NNReal

private lemma heat_ball_averages {d : ℕ} (μ : Measure (Point d)) [IsFiniteMeasure μ]
    {f : Point d → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖f y - f x‖ ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hf.locallyIntegrable]
    with x hx
  exact hx.comp (Besicovitch.tendsto_filterAt μ x)

private lemma heat_ball_bounds {d : ℕ} {μ : Measure (Point d)} [IsFiniteMeasure μ]
    (hμ : μ ≤ volume) {x : Point d} {h : Point d → ℝ} (hi : Integrable h μ)
    (hn : ∀ y, 0 ≤ h y)
    (hx : Tendsto (fun r : ℝ => ⨍ y in closedBall x r, h y ∂μ) (𝓝[>] 0) (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r →
      (∫ y in closedBall x r, h y ∂μ) ≤ η * r ^ d + B * r ^ (d + 1) := by
  let V := (volume : Measure (Point d)).real (ball 0 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hVp : 0 < V + 1 := by linarith
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hx (η / (V + 1)) (div_pos hη hVp)
  let B := (∫ y, h y ∂μ) / δ ^ (d + 1)
  have htotal : 0 ≤ ∫ y, h y ∂μ := integral_nonneg hn
  have hB : 0 ≤ B := div_nonneg htotal (by positivity)
  refine ⟨B, hB, fun r hr => ?_⟩
  by_cases hsmall : r < δ
  · have havg : (⨍ y in closedBall x r, h y ∂μ) ≤ η / (V + 1) := by
      have hh := hδ' (show r ∈ Ioi (0 : ℝ) from hr)
        (by simpa [Real.dist_eq, abs_of_pos hr] using hsmall)
      rw [Real.dist_eq, sub_zero] at hh
      exact (le_abs_self _).trans hh.le
    have hvol : μ.real (closedBall x r) ≤ r ^ d * V := by
      calc
        μ.real (closedBall x r) ≤ (volume : Measure (Point d)).real (closedBall x r) :=
          ENNReal.toReal_mono isBounded_closedBall.measure_lt_top.ne (hμ _)
        _ = r ^ d * V := by
          rw [measureReal_def, Measure.addHaar_closedBall volume x hr.le,
            finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
          rfl
    have hId : (∫ y in closedBall x r, h y ∂μ) =
        μ.real (closedBall x r) * (⨍ y in closedBall x r, h y ∂μ) := by
      by_cases hm : μ.real (closedBall x r) = 0
      · have hz : μ (closedBall x r) = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp hm).resolve_right (measure_ne_top μ _)
        rw [hm, zero_mul, setIntegral_measure_zero h hz]
      · rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    have hfac : V * (η / (V + 1)) ≤ η := by
      calc
        V * (η / (V + 1)) ≤ (V + 1) * (η / (V + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η := by field_simp
    calc
      (∫ y in closedBall x r, h y ∂μ) ≤ (r ^ d * V) * (η / (V + 1)) := by
        rw [hId]
        exact (mul_le_mul_of_nonneg_left havg measureReal_nonneg).trans
          (mul_le_mul_of_nonneg_right hvol (by positivity))
      _ = r ^ d * (V * (η / (V + 1))) := by ring
      _ ≤ r ^ d * η := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ ≤ η * r ^ d + B * r ^ (d + 1) := by
        rw [mul_comm (r ^ d) η]
        exact le_add_of_nonneg_right (by positivity)
  · have hδr : δ ≤ r := le_of_not_gt hsmall
    calc
      (∫ y in closedBall x r, h y ∂μ) ≤ ∫ y, h y ∂μ :=
        setIntegral_le_integral hi (Eventually.of_forall hn)
      _ = B * δ ^ (d + 1) := by dsimp [B]; field_simp
      _ ≤ B * r ^ (d + 1) := by gcongr
      _ ≤ η * r ^ d + B * r ^ (d + 1) := le_add_of_nonneg_left (by positivity)

private lemma heat_ring_locate {s c ρ : ℝ} (hs : 0 < s) (hc : 0 < c) (hρ : 0 ≤ ρ) :
    ∃ n : ℕ, ρ ≤ ((n : ℝ) + 1) * s ∧
        Real.exp (-(ρ ^ 2) / (c * s ^ 2)) ≤ (Real.exp (-1 / c)) ^ n := by
  let z := ρ / s
  have hz : 0 ≤ z := div_nonneg hρ hs.le
  let n := ⌊z⌋₊
  have hn : (n : ℝ) ≤ z := Nat.floor_le hz
  have hn' : z < (n : ℝ) + 1 := Nat.lt_floor_add_one z
  have hsquare : (n : ℝ) ≤ z ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h, sq_nonneg]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith [mul_nonneg hz (show 0 ≤ z - 1 by linarith)]
  refine ⟨n, ((div_lt_iff₀ hs).mp hn').le, ?_⟩
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [show -(ρ ^ 2) / (c * s ^ 2) = -(z ^ 2) / c by
    dsimp [z]
    field_simp]
  rw [show (n : ℝ) * (-1 / c) = (-(n : ℝ)) / c by ring]
  exact div_le_div_of_nonneg_right (by linarith) hc.le

private noncomputable def heat_weight (d : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (d + 1) * (Real.exp (-1 / c)) ^ n

private lemma heat_weight_nonneg (d : ℕ) (c : ℝ) (n : ℕ) : 0 ≤ heat_weight d c n := by
  unfold heat_weight
  positivity

private lemma heat_weight_summable {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable (heat_weight d c) := by
  let q := Real.exp (-1 / c)
  have hq : 0 < q := Real.exp_pos _
  have hq' : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hc)
  let F (n : ℕ) := (n : ℝ) ^ (d + 1) * q ^ n
  have hF : Summable F := summable_pow_mul_geometric_of_norm_lt_one (d + 1) hq'
  have hshift := (summable_nat_add_iff (f := F) 1).2 hF
  have heq : heat_weight d c = fun n => q⁻¹ * F (n + 1) := by
    funext n
    change ((n : ℝ) + 1) ^ (d + 1) * q ^ n =
      q⁻¹ * (((n + 1 : ℕ) : ℝ) ^ (d + 1) * q ^ (n + 1))
    rw [Nat.cast_add, Nat.cast_one, pow_succ q n]
    field_simp [hq.ne']
    <;> ring
  rw [heq]
  exact hshift.mul_left q⁻¹

private lemma heat_gaussian_integral_le {d : ℕ} {μ : Measure (Point d)} {x : Point d}
    {h k : Point d → ℝ} (hi : Integrable h μ) (hn : ∀ y, 0 ≤ h y)
    (hki : Integrable (fun y => k y * h y) μ)
    {C c s η B : ℝ} (hC : 0 < C) (hc : 0 < c) (hs : 0 < s)
    (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hk : ∀ᵐ y ∂μ, 0 ≤ k y ∧
      k y ≤ C / s ^ d * Real.exp (-(‖x - y‖ ^ 2) / (c * s ^ 2)))
    (hball : ∀ r : ℝ, 0 < r →
      (∫ y in closedBall x r, h y ∂μ) ≤ η * r ^ d + B * r ^ (d + 1)) :
    (∫ y, k y * h y ∂μ) ≤ C * (η + B * s) * ∑' n, heat_weight d c n := by
  let q := Real.exp (-1 / c)
  let R (n : ℕ) := ((n : ℝ) + 1) * s
  let A (n : ℕ) := C / s ^ d * q ^ n
  let G (n : ℕ) (y : Point d) :=
    ENNReal.ofReal (A n) * (closedBall x (R n)).indicator (fun z => ENNReal.ofReal (h z)) y
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hA (n : ℕ) : 0 ≤ A n := by dsimp [A, q]; positivity
  have hG (n : ℕ) : AEMeasurable (G n) μ :=
    aemeasurable_const.mul (hi.aemeasurable.ennreal_ofReal.indicator measurableSet_closedBall)
  have hkn : 0 ≤ᵐ[μ] (fun y => k y * h y) := by
    filter_upwards [hk] with y hy
    exact mul_nonneg hy.1 (hn y)
  have hpoint : ∀ᵐ y ∂μ, ENNReal.ofReal (k y * h y) ≤ ∑' n, G n y := by
    filter_upwards [hk] with y hy
    obtain ⟨n, hr, he⟩ := heat_ring_locate hs hc (norm_nonneg (x - y))
    have hym : y ∈ closedBall x (R n) := by
      rwa [mem_closedBall, dist_comm y x, dist_eq_norm]
    have hle : k y ≤ A n :=
      hy.2.trans (mul_le_mul_of_nonneg_left he (by positivity))
    calc
      ENNReal.ofReal (k y * h y) ≤ ENNReal.ofReal (A n * h y) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (hn y))
      _ = G n y := by
        dsimp only [G]
        rw [indicator_of_mem hym, ENNReal.ofReal_mul (hA n)]
      _ ≤ ∑' n, G n y := ENNReal.le_tsum n
  have hterm (n : ℕ) :
      (∫⁻ y, G n y ∂μ) ≤ ENNReal.ofReal (C * (η + B * s) * heat_weight d c n) := by
    have hz : 0 ≤ᵐ[μ.restrict (closedBall x (R n))] h := Eventually.of_forall hn
    dsimp only [G]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_closedBall,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn hz,
      ← ENNReal.ofReal_mul (hA n)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (hball _ (hR n)) (hA n)).trans ?_
    have hpow : ((n : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1) ^ (d + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg n))
    calc
      A n * (η * R n ^ d + B * R n ^ (d + 1)) =
          C * (η * ((n : ℝ) + 1) ^ d + B * s * ((n : ℝ) + 1) ^ (d + 1)) * q ^ n := by
        dsimp only [A, R]
        simp only [mul_pow, pow_succ s d]
        field_simp
      _ ≤ C * (η * ((n : ℝ) + 1) ^ (d + 1) + B * s * ((n : ℝ) + 1) ^ (d + 1)) * q ^ n := by
        gcongr
      _ = C * (η + B * s) * heat_weight d c n := by
        change _ = C * (η + B * s) * (((n : ℝ) + 1) ^ (d + 1) * q ^ n)
        ring
  have hcoef : 0 ≤ C * (η + B * s) := by positivity
  have hsum : 0 ≤ ∑' n, heat_weight d c n := tsum_nonneg (heat_weight_nonneg d c)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hcoef hsum)).mp
  calc
    ENNReal.ofReal (∫ y, k y * h y ∂μ) = ∫⁻ y, ENNReal.ofReal (k y * h y) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hki hkn
    _ ≤ ∫⁻ y, ∑' n, G n y ∂μ := lintegral_mono_ae hpoint
    _ = ∑' n, ∫⁻ y, G n y ∂μ := lintegral_tsum hG
    _ ≤ ∑' n, ENNReal.ofReal (C * (η + B * s) * heat_weight d c n) :=
      ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (C * (η + B * s) * ∑' n, heat_weight d c n) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg hcoef (heat_weight_nonneg d c n))
        ((heat_weight_summable hc).mul_left (C * (η + B * s))), tsum_mul_left]

theorem OMA.solution : type_of% @OMA.S_mo_206067.main := by
  intro d Ω _ hΩ hΩb
  let μ : Measure (Point d) := volume.restrict Ω
  change ∀ (K : ℝ → Point d → Point d → ℝ) (C c : ℝ), _
  intro K C c hC hc hmeas hGaussian hmass f hf
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hf1 : Integrable f μ := MemLp.integrable (by norm_num) hf
  filter_upwards [hmass, ae_restrict_mem hΩ.measurableSet, heat_ball_averages μ hf1]
    with x hxmass hx hxavg
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hK {t : ℝ} (ht' : t ∈ Ioc (0 : ℝ) 1) :
      ∀ᵐ y ∂μ, 0 ≤ K t x y ∧ K t x y ≤
        C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2) / (c * t)) := by
    filter_upwards [ae_restrict_mem (μ := volume) hΩ.measurableSet] with y hy
    exact hGaussian t x y ht'.1 ht'.2 hx hy
  have hmul {t : ℝ} (ht' : t ∈ Ioc (0 : ℝ) 1) {g : Point d → ℝ} (hg : Integrable g μ) :
      Integrable (fun y => K t x y * g y) μ := by
    have ht0 : 0 < t := ht'.1
    have hcoef : 0 ≤ C / Real.rpow t ((d : ℝ) / 2) :=
      div_nonneg hC.le (Real.rpow_pos_of_pos ht0 _).le
    apply hg.bdd_mul (hmeas t x ht'.1 hx).aestronglyMeasurable
      (c := C / Real.rpow t ((d : ℝ) / 2))
    filter_upwards [hK ht'] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    refine hy.2.trans (mul_le_of_le_one_right hcoef ?_)
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  let h (y : Point d) := ‖f y - f x‖
  have hsub : Integrable (fun y => f y - f x) μ := hf1.sub (integrable_const _)
  have hhi : Integrable h μ := hsub.norm
  let S := ∑' n, heat_weight d c n
  have hS : 0 ≤ S := tsum_nonneg (heat_weight_nonneg d c)
  let L := C * S
  have hL : 0 ≤ L := mul_nonneg hC.le hS
  have herr : Tendsto (fun t => ∫ y, K t x y * (f y - f x) ∂μ) (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε / (2 * (L + 1))
    have hLp : 0 < L + 1 := by linarith
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨B, hB, hball⟩ := heat_ball_bounds Measure.restrict_le_self
      hhi (fun _ => norm_nonneg _) hxavg hη
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have haff : Tendsto (fun t => L * (η + B * Real.sqrt t)) (𝓝[>] 0) (𝓝 (L * η)) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := L)).mul
          ((tendsto_const_nhds (x := η)).add ((tendsto_const_nhds (x := B)).mul hsqrt))
    have hε' : L * η < ε := calc
      L * η ≤ (L + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = ε / 2 := by dsimp [η]; field_simp
      _ < ε := by linarith
    filter_upwards [ht, (tendsto_order.mp haff).2 ε hε'] with t ht' hlt
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht'.1
    have hs2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht'.1.le
    have hsd : (Real.sqrt t) ^ d = Real.rpow t ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht'.1.le]
      congr 1
      ring
    have hKg : ∀ᵐ y ∂μ, 0 ≤ K t x y ∧
        K t x y ≤ C / (Real.sqrt t) ^ d *
          Real.exp (-(‖x - y‖ ^ 2) / (c * (Real.sqrt t) ^ 2)) := by
      simpa only [hs2, hsd] using hK ht'
    have hbound := heat_gaussian_integral_le hhi (fun _ => norm_nonneg _) (hmul ht' hhi)
      hC hc hs hη.le hB hKg hball
    rw [dist_zero_right]
    calc
      ‖∫ y, K t x y * (f y - f x) ∂μ‖ ≤ ∫ y, ‖K t x y * (f y - f x)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ = ∫ y, K t x y * h y ∂μ := by
        apply integral_congr_ae
        filter_upwards [hK ht'] with y hy
        rw [norm_mul, Real.norm_eq_abs (K t x y), abs_of_nonneg hy.1]
      _ ≤ L * (η + B * Real.sqrt t) := by
        dsimp only [L, S]
        rw [mul_right_comm C]
        exact hbound
      _ < ε := hlt
  have hlim := herr.add (hxmass.mul_const (f x))
  simp only [one_mul, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [ht] with t ht'
  change (∫ y, K t x y * (f y - f x) ∂μ) + (∫ y, K t x y ∂μ) * f x =
    (∫ y, K t x y * f y ∂μ)
  rw [← integral_mul_const, ← integral_add (hmul ht' hsub) (hmul ht' (integrable_const _))]
  congr 1
  ext y
  ring
