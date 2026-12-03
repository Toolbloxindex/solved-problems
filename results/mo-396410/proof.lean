import OMAStatements.S_mo_396410

namespace OMA.Mo396410

open MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem weight_pos (t q : ℝ) (ht : 0 ≤ t) (hq : -t ≤ q) :
    0 < 1 + q + t ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (t - 1 / 2)) (show 0 ≤ t + 1 by linarith)]

def weight (x : E) : ℝ :=
  1 + (x 0 ^ 2 - x 1 ^ 2) + (∑ i : Fin 3, x i ^ 2) ^ 3

theorem weight_ge_half (x : E) : (1 / 2 : ℝ) ≤ weight x := by
  let t := ∑ i : Fin 3, x i ^ 2
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have h₁ : x 1 ^ 2 ≤ t := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (by simp)
  have hq : -t ≤ x 0 ^ 2 - x 1 ^ 2 := by linarith [sq_nonneg (x 0)]
  change (1 / 2 : ℝ) ≤ 1 + (x 0 ^ 2 - x 1 ^ 2) + t ^ 3
  nlinarith [mul_nonneg (sq_nonneg (t - 1)) ht, sq_nonneg (2 * t - 1)]

theorem weight_smooth : ContDiff ℝ ∞ weight := by
  have hi (i : Fin 3) : ContDiff ℝ ∞ fun x : E => x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
  have hsum : (fun x : E => ∑ i : Fin 3, x i ^ 2) =
      fun x => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
    funext fun x => Fin.sum_univ_three _
  have ht : ContDiff ℝ ∞ fun x : E => ∑ i : Fin 3, x i ^ 2 :=
    hsum.symm ▸ (((hi 0).pow 2).add ((hi 1).pow 2)).add ((hi 2).pow 2)
  exact (contDiff_const.add (((hi 0).pow 2).sub ((hi 1).pow 2))).add (ht.pow 3)

theorem conformal_product_identity (F : E → ℝ) (hF : ContDiff ℝ ∞ F) (x v : E) :
    let W := fun y : E => fderiv ℝ weight y v
    (fderiv ℝ (weight * F) x v) ^ 2 - weight x ^ 2 * (fderiv ℝ F x v) ^ 2 =
      fderiv ℝ (weight * (F * F) * W) x v - weight x * F x ^ 2 * fderiv ℝ W x v := by
  let W := fun y : E => fderiv ℝ weight y v
  change (fderiv ℝ (weight * F) x v) ^ 2 - weight x ^ 2 * (fderiv ℝ F x v) ^ 2 =
      fderiv ℝ (weight * (F * F) * W) x v - weight x * F x ^ 2 * fderiv ℝ W x v
  have Dmul (A B : E → ℝ) (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x) :
      fderiv ℝ (A * B) x v = A x * fderiv ℝ B x v + B x * fderiv ℝ A x v := by
    have h := congrArg (fun L : E →L[ℝ] ℝ => L v) (ha.hasFDerivAt.mul hb.hasFDerivAt).fderiv
    simpa only [add_apply, smul_apply, smul_eq_mul] using h
  have hw := weight_smooth.differentiable (by simp) x
  have hf := hF.differentiable (by simp) x
  have hW : ContDiff ℝ ∞ W :=
    (weight_smooth.fderiv_right (by simp)).clm_apply contDiff_const
  rw [Dmul weight F hw hf, Dmul (weight * (F * F)) W (hw.mul (hf.mul hf))
      (hW.differentiable (by simp) x), Dmul weight (F * F) hw (hf.mul hf),
    Dmul F F hf hf]
  simp only [Pi.mul_apply]
  ring

theorem pointwise_weight_power (u : ℝ) (hu : 0 < u) (f : ℝ) :
    Real.rpow |u * f| (2 * (3 : ℝ) / (3 - 2)) =
      u ^ 6 * Real.rpow |f| (2 * (3 : ℝ) / (3 - 2)) := by
  have hexp : 2 * (3 : ℝ) / (3 - 2) = (6 : ℕ) := by norm_num
  rw [abs_mul, abs_of_pos hu]
  change (u * |f|) ^ (2 * (3 : ℝ) / (3 - 2)) =
    u ^ 6 * |f| ^ (2 * (3 : ℝ) / (3 - 2))
  rw [Real.mul_rpow hu.le (abs_nonneg f), hexp, Real.rpow_natCast u 6]

theorem dual_norm_on_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) :
    sSup {a : ℝ | ∃ v : V, ‖v‖ ≤ r ∧ a = (L v) ^ 2} = (‖L‖ * r) ^ 2 := by
  let S := {a : ℝ | ∃ v : V, ‖v‖ ≤ r ∧ a = (L v) ^ 2}
  have hz : 0 ∈ S := ⟨0, by simp [hr.le]⟩
  have hb : ∀ a ∈ S, a ≤ (‖L‖ * r) ^ 2 := by
    rintro a ⟨v, hv, rfl⟩
    have h := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg L))
    rw [Real.norm_eq_abs] at h
    simpa only [sq_abs] using
      (pow_le_pow_left₀ (abs_nonneg (L v)) h 2)
  have hs : BddAbove S := ⟨_, hb⟩
  have hnon : 0 ≤ sSup S := le_csSup hs hz
  apply le_antisymm (csSup_le ⟨0, hz⟩ hb)
  have hd : ‖L‖ ≤ Real.sqrt (sSup S) / r := by
    apply L.opNorm_le_bound (div_nonneg (Real.sqrt_nonneg _) hr.le)
    intro x
    by_cases hx : x = 0
    · simp [hx]
    let v : V := (r / ‖x‖) • x
    have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hv : ‖v‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hxnorm),
        div_mul_cancel₀ _ (ne_of_gt hxnorm)]
    have hv₂ : (L v) ^ 2 ≤ sSup S := le_csSup hs ⟨v, hv, rfl⟩
    have hv₃ := Real.sqrt_le_sqrt hv₂
    rw [Real.sqrt_sq_eq_abs, show L v = (r / ‖x‖) * L x by
      simp [v, smul_eq_mul], abs_mul, abs_of_pos (div_pos hr hxnorm)] at hv₃
    rw [Real.norm_eq_abs]
    calc
      |L x| = ((r / ‖x‖) * |L x|) * (‖x‖ / r) := by
        field_simp
      _ ≤ Real.sqrt (sSup S) * (‖x‖ / r) :=
        mul_le_mul_of_nonneg_right hv₃ (by positivity)
      _ = Real.sqrt (sSup S) / r * ‖x‖ := by ring
  have hmul := (le_div_iff₀ hr).mp hd
  calc
    (‖L‖ * r) ^ 2 ≤ (Real.sqrt (sSup S)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg L) hr.le) hmul 2
    _ = sSup S := Real.sq_sqrt hnon

theorem positive_least_constant {X : Type*} {P : X → Prop} {A B : X → ℝ}
    (hB : ∀ x, P x → 0 ≤ B x)
    (hex : ∃ c : ℝ, ∀ x, P x → A x ≤ c * B x)
    (hx : ∃ x, P x ∧ 0 < A x) :
    ∃ c : ℝ, 0 < c ∧ IsLeast {d : ℝ | ∀ x, P x → A x ≤ d * B x} c := by
  let S := {d : ℝ | ∀ x, P x → A x ≤ d * B x}
  obtain ⟨c₀, hc₀⟩ := hex
  obtain ⟨x₀, hP₀, hA₀⟩ := hx
  have hB₀ : 0 < B x₀ := by
    have h := hc₀ x₀ hP₀
    by_contra! hle
    have hz : B x₀ = 0 := le_antisymm hle (hB x₀ hP₀)
    rw [hz, mul_zero] at h
    exact (not_le_of_gt hA₀) h
  have hl : ∀ d ∈ S, A x₀ / B x₀ ≤ d := fun d hd =>
    (div_le_iff₀ hB₀).mpr (hd x₀ hP₀)
  have hb : BddBelow S := ⟨_, hl⟩
  have hn : S.Nonempty := ⟨c₀, hc₀⟩
  refine ⟨sInf S, (div_pos hA₀ hB₀).trans_le (le_csInf hn hl), ?_, fun _ hd => csInf_le hb hd⟩
  intro x hx
  rcases (hB x hx).eq_or_lt with hzero | hpos
  · simpa only [← hzero, mul_zero] using hc₀ x hx
  · exact (div_le_iff₀ hpos).mp <|
      le_csInf hn fun d hd => (div_le_iff₀ hpos).mpr (hd x hx)

theorem sobolev_transfer {M : Type*} [MeasurableSpace M] {dv : Measure M}
    {test : (M → ℝ) → Prop} {grad : (M → ℝ) → M → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (he : S_mo_396410.EuclideanSobolevInequality 3 C)
    (transfer : ∀ f, test f → ∃ F : E → ℝ,
      (ContDiff ℝ ∞ F ∧ HasCompactSupport F) ∧
        (∫ x, Real.rpow |f x| (2 * (3 : ℝ) / (3 - 2)) ∂dv) =
          (∫ x, Real.rpow |F x| (2 * (3 : ℝ) / (3 - 2))) ∧
        (∫ x, ‖fderiv ℝ F x‖ ^ 2) ≤ ∫ x, grad f x ∂dv) :
    S_mo_396410.SobolevInequality 3 C dv test grad := by
  intro f hf
  obtain ⟨F, hF, hpow, henergy⟩ := transfer f hf
  exact (hpow ▸ he F hF).trans (mul_le_mul_of_nonneg_left henergy hC)

theorem bump_positive :
    ∃ f : E → ℝ, (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧
      0 < Real.rpow (∫ x, Real.rpow |f x| (2 * (3 : ℝ) / (3 - 2))) ((3 - 2) / 3) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩, Real.rpow_pos_of_pos ?_ _⟩
  have hexp : 2 * (3 : ℝ) / (3 - 2) = (6 : ℕ) := by norm_num
  change 0 < ∫ x, |b x| ^ (2 * (3 : ℝ) / (3 - 2))
  simp only [hexp, Real.rpow_natCast]
  have hcont : Continuous fun x => |b x| ^ 6 :=
    ((b.contDiff (n := 0)).continuous.abs).pow _
  have hcs : HasCompactSupport fun x => |b x| ^ 6 := by
    refine b.hasCompactSupport.mono ?_
    intro x hx hx'
    apply hx
    simp [hx']
  apply (integral_pos_iff_support_of_nonneg (fun x => by positivity)
    (hcont.integrable_of_hasCompactSupport hcs)).mpr
  apply (Metric.measure_ball_pos volume (0 : E) (show (0 : ℝ) < 1 by norm_num)).trans_le
  apply measure_mono
  intro x hx
  have hbx : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  simp [Function.mem_support, hbx]

theorem lpNorm_power {V : Type*} [NormedAddCommGroup V] {F : E → V}
    (hF : Continuous F) {k : ℕ} (hk : k ≠ 0) :
    (eLpNorm F (k : ℝ≥0∞) volume).toReal =
      Real.rpow (∫ x, ‖F x‖ ^ k) (1 / (k : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hk) (by simp),
    ← ENNReal.toReal_rpow]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => pow_nonneg (norm_nonneg (F x)) k)
    (hF.norm.pow k).aestronglyMeasurable]
  congr 2
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_pow (norm_nonneg (F x))]
  simp

theorem euclidean_admissible : ∃ c, S_mo_396410.EuclideanSobolevInequality 3 c := by
  let K := SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) 2
  refine ⟨(K : ℝ) ^ 2, ?_⟩
  intro f hf
  obtain ⟨hsmooth, hcs⟩ := hf
  have hn : Module.finrank ℝ E = 3 := by simp [E, finrank_euclideanSpace]
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E)
    (hsmooth.of_le (by simp)) hcs (p := 2) (p' := 6) (by norm_num)
    (by omega) (by norm_num [hn])
  change eLpNorm f 6 volume ≤ (K : ℝ≥0∞) * eLpNorm (fderiv ℝ f) 2 volume at h
  have hd := hsmooth.continuous_fderiv (by simp)
  have hfd : MemLp (fderiv ℝ f) 2 (volume : Measure E) :=
    hd.memLp_of_hasCompactSupport (hcs.fderiv ℝ)
  have h6 := lpNorm_power hsmooth.continuous (k := 6) (by decide)
  have h2 := lpNorm_power hd (k := 2) (by decide)
  norm_num only [Nat.cast_ofNat] at h6 h2
  have ht₂ := pow_le_pow_left₀ (ENNReal.toReal_nonneg (a := eLpNorm f 6 volume))
    (ENNReal.toReal_mono
      (ne_of_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfd.eLpNorm_lt_top)) h) 2
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, h6, h2, mul_pow] at ht₂
  have hsquare (a q : ℝ) (ha : 0 ≤ a) :
      (Real.rpow a q) ^ 2 = Real.rpow a (q * 2) := by
    change (a ^ q) ^ 2 = a ^ (q * (2 : ℝ))
    rw [Real.rpow_mul ha, Real.rpow_two]
  rw [hsquare _ _ (integral_nonneg (fun x => pow_nonneg (norm_nonneg (f x)) _)),
    hsquare _ _ (integral_nonneg (fun x => sq_nonneg ‖fderiv ℝ f x‖))] at ht₂
  norm_num at ht₂
  change (∫ x, |f x| ^ (2 * ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2))) ^
    ((((3 : ℕ) : ℝ) - 2) / ((3 : ℕ) : ℝ)) ≤ _
  have hx : 2 * ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2) = (6 : ℕ) := by norm_num
  rw [hx]
  simp only [Real.rpow_natCast]
  simpa only [Real.norm_eq_abs, Nat.cast_ofNat, show (3 : ℝ) - 2 = 1 by norm_num] using ht₂

theorem least_euclidean (hex : ∃ c, S_mo_396410.EuclideanSobolevInequality 3 c) :
    ∃ c, 0 < c ∧ IsLeast {d : ℝ | S_mo_396410.EuclideanSobolevInequality 3 d} c := by
  exact positive_least_constant
    (fun f _ => integral_nonneg (fun x => sq_nonneg ‖fderiv ℝ f x‖)) hex bump_positive

universe u

abbrev U := ULift.{u} E

abbrev uniformChart : OpenPartialHomeomorph U E :=
  Homeomorph.ulift.toOpenPartialHomeomorph

instance conformalCharted : ChartedSpace E U := uniformChart.singletonChartedSpace rfl

instance conformalSmooth {k : ℕ∞ω} : IsManifold 𝓘(ℝ, E) k U := by
  let hg : HasGroupoid U (contDiffGroupoid k 𝓘(ℝ, E)) :=
    uniformChart.singleton_hasGroupoid rfl _
  exact @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ hg

theorem down_smooth {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) k (ULift.down : U → E) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := k) (x := (ULift.up 0 : U))

theorem up_smooth {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) k (ULift.up : E → U) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := k) (x := (ULift.up 0 : U))

noncomputable def standardInner : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

noncomputable def conformalInner (x : U) : E →L[ℝ] E →L[ℝ] ℝ :=
  weight x.down ^ 4 • standardInner

theorem conformalInner_self (x : U) (v : E) :
    conformalInner x v v = weight x.down ^ 4 * ‖v‖ ^ 2 := by
  change weight x.down ^ 4 * (standardInner v v) = _
  have h : standardInner v v = inner ℝ v v := innerSL_apply_apply ℝ v v
  rw [h, real_inner_self_eq_norm_sq]

theorem conformalInner_bounded (x : U) :
    Bornology.IsVonNBounded ℝ {v : E | conformalInner x v v < 1} := by
  rw [NormedSpace.isVonNBounded_iff]
  apply (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball (0 : E) 4)).subset
  intro v hv
  change conformalInner x v v < 1 at hv
  rw [conformalInner_self] at hv
  rw [Metric.mem_ball, dist_zero_right]
  by_contra! h
  have h₄ : (1 / 16 : ℝ) ≤ weight x.down ^ 4 := by
    rw [← show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) (weight_ge_half x.down) 4
  have hn : (16 : ℝ) ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 4)]
  have hprod := mul_le_mul h₄ hn (by norm_num : (0 : ℝ) ≤ 16) (by positivity)
  linarith

theorem lift_mfderiv (y : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ULift.up : E → U) y =
      ContinuousLinearMap.id ℝ E := by
  apply HasMFDerivAt.mfderiv
  refine ⟨continuous_uliftUp.continuousAt, ?_⟩
  change HasFDerivWithinAt (fun z : E => z) (ContinuousLinearMap.id ℝ E) _ y
  exact (hasFDerivAt_id y).hasFDerivWithinAt

theorem smooth_in_coordinates {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiff ℝ ∞ (fun y : E => f (ULift.up y)) :=
  contMDiff_iff_contDiff.mp (hf.comp up_smooth)

theorem function_mfderiv {f : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : U) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x =
      fderiv ℝ (fun y : E => f (ULift.up y)) x.down := by
  apply HasMFDerivAt.mfderiv
  refine ⟨hf.continuous.continuousAt, ?_⟩
  change HasFDerivWithinAt (fun y : E => f (ULift.up y)) _ _ x.down
  exact ((smooth_in_coordinates hf).differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt

noncomputable def coordinateVolume : Measure E :=
  volume.withDensity fun x => ENNReal.ofReal (weight x ^ 6)

noncomputable def conformalVolume : Measure U :=
  Measure.map (ULift.up : E → U) coordinateVolume

abbrev MetricData :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
    (TangentSpace 𝓘(ℝ, E) : U → Type)

theorem conformalVolume_property (g : MetricData.{u})
    (hg : ∀ (x : U) (v w : E), g.inner x v w = conformalInner x v w) :
    S_mo_396410.HasRiemannianVolume g conformalVolume := by
  intro x
  change Measure.map (ULift.down : U → E) (conformalVolume.restrict Set.univ) =
    ((volume : Measure E).restrict Set.univ).withDensity _
  simp only [Measure.restrict_univ, conformalVolume]
  rw [Measure.map_map (show Measurable (ULift.down : U → E) from
      MeasurableEquiv.ulift.measurable)
    (show Measurable (ULift.up : E → U) from MeasurableEquiv.ulift.symm.measurable)]
  rw [show (ULift.down : U → E) ∘ ULift.up = id by rfl, Measure.map_id]
  unfold coordinateVolume
  congr 1
  funext y
  let L : E →L[ℝ] E :=
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (ULift.up : E → U) Set.univ y
  have hid : L = ContinuousLinearMap.id ℝ E := by
    exact (congrFun (mfderivWithin_univ (f := (ULift.up : E → U))) y).trans
      (lift_mfderiv y)
  change ENNReal.ofReal (weight y ^ 6) =
    ENNReal.ofReal (Real.sqrt (Matrix.det
      (fun i j : Fin 3 => g.inner (ULift.up y)
        (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1)))))
  rw [hid]
  have hmatrix : (fun i j : Fin 3 =>
      g.inner (ULift.up y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      (weight y ^ 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    calc
      _ = conformalInner (ULift.up y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
        hg _ _ _
      _ = weight y ^ 4 * (inner ℝ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
        congrArg (fun z : ℝ => weight y ^ 4 * z) (innerSL_apply_apply ℝ _ _)
      _ = _ := by
        by_cases hij : i = j
        · subst j
          simp [Matrix.smul_apply, smul_eq_mul]
        · simp [EuclideanSpace.inner_single_left, hij, Matrix.smul_apply, smul_eq_mul]
  change ENNReal.ofReal (weight y ^ 6) =
    ENNReal.ofReal (Real.sqrt (Matrix.det
      (fun i j : Fin 3 => g.inner (ULift.up y) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1))))
  rw [hmatrix, Matrix.det_smul, Matrix.det_one, mul_one]
  rw [show Fintype.card (Fin 3) = 3 by simp]
  rw [show (weight y ^ 4) ^ 3 = (weight y ^ 6) ^ 2 by ring]
  exact congrArg ENNReal.ofReal (Real.sqrt_sq (by positivity)).symm

theorem conformalGradient (g : MetricData.{u})
    (hg : ∀ (x : U) (v w : E), g.inner x v w = conformalInner x v w)
    {f : U → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : U) :
    S_mo_396410.gradientNormSquared g f x =
      (‖fderiv ℝ (fun y : E => f (ULift.up y)) x.down‖ * (weight x.down ^ 2)⁻¹) ^ 2 := by
  have hw : 0 < weight x.down := lt_of_lt_of_le (by norm_num) (weight_ge_half x.down)
  let a := weight x.down ^ 2
  have ha : 0 < a := pow_pos hw _
  have hnorm (v : E) : g.inner x v v ≤ 1 ↔ ‖v‖ ≤ a⁻¹ := by
    rw [hg, conformalInner_self, show weight x.down ^ 4 = a ^ 2 by
      dsimp [a]
      ring, ← mul_pow]
    rw [show (1 : ℝ) = 1 ^ 2 by norm_num]
    rw [sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg v)) (by norm_num)]
    rw [← one_div, le_div_iff₀ ha, mul_comm]
  let L : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
  have hL : L = fderiv ℝ (fun y : E => f (ULift.up y)) x.down :=
    function_mfderiv hf x
  change sSup {b : ℝ | ∃ v : E, g.inner x v v ≤ 1 ∧ b = (L v) ^ 2} = _
  rw [← hL]
  calc
    _ = sSup {b : ℝ | ∃ v : E, ‖v‖ ≤ a⁻¹ ∧ b = (L v) ^ 2} :=
      congrArg sSup (Set.ext fun _ => exists_congr fun v => and_congr_left' (hnorm v))
    _ = _ := dual_norm_on_ball L (inv_pos.mpr ha)

theorem conformal_integral (G : U → ℝ) :
    (∫ x, G x ∂conformalVolume) = ∫ y, weight y ^ 6 * G (ULift.up y) := by
  let e : E ≃ᵐ U := MeasurableEquiv.ulift.symm
  have he : MeasurableEmbedding (ULift.up : E → U) := e.measurableEmbedding
  unfold conformalVolume
  rw [he.integral_map, coordinateVolume, integral_withDensity_eq_integral_toReal_smul]
  · congr 1
    funext y
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · exact (weight_smooth.continuous.pow 6).measurable.ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

def ConformalEnergy : Prop :=
  ∀ (F : E → ℝ), ContDiff ℝ ∞ F → HasCompactSupport F →
    (∫ y, ‖fderiv ℝ (fun x => weight x * F x) y‖ ^ 2) ≤
      ∫ y, weight y ^ 2 * ‖fderiv ℝ F y‖ ^ 2

noncomputable abbrev axis (i : Fin 3) : E := EuclideanSpace.single i 1

noncomputable def axisDeriv (i : Fin 3) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (axis i)

theorem axisDeriv_contDiff (i : Fin 3) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (axisDeriv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem axisDeriv_add (i : Fin 3) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    axisDeriv i (fun y => f y + g y) x = axisDeriv i f x + axisDeriv i g x := by
  exact congrArg (fun L : E →L[ℝ] ℝ => L (axis i))
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv

theorem axisDeriv_sub (i : Fin 3) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    axisDeriv i (fun y => f y - g y) x = axisDeriv i f x - axisDeriv i g x := by
  exact congrArg (fun L : E →L[ℝ] ℝ => L (axis i))
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv

theorem axisDeriv_mul (i : Fin 3) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    axisDeriv i (fun y => f y * g y) x = f x * axisDeriv i g x + g x * axisDeriv i f x := by
  exact congrArg (fun L : E →L[ℝ] ℝ => L (axis i))
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv

theorem axisDeriv_pow (i : Fin 3) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (n : ℕ) :
    axisDeriv i (fun y => f y ^ n) x = (n : ℝ) * f x ^ (n - 1) * axisDeriv i f x := by
  simpa only [axisDeriv, smul_apply, smul_eq_mul, nsmul_eq_mul] using
    congrArg (fun L : E →L[ℝ] ℝ => L (axis i)) (hf.hasFDerivAt.pow n).fderiv

theorem axisDeriv_const (i : Fin 3) (c : ℝ) (x : E) :
    axisDeriv i (fun _ => c) x = 0 := by simp [axisDeriv]

theorem coordinate_diff (j : Fin 3) : Differentiable ℝ (fun x : E => x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable

theorem axisDeriv_coordinate (i j : Fin 3) (x : E) :
    axisDeriv i (fun y => y j) x = if j = i then 1 else 0 := by
  have H := congrArg (fun L : E →L[ℝ] ℝ => L (axis i))
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x)).fderiv
  exact H.trans (PiLp.single_apply 2 ℝ i 1 j)

def radialSq (x : E) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

def quadratic (x : E) : ℝ := x 0 ^ 2 - x 1 ^ 2

def quadraticSign (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then -1 else 0

theorem weight_polynomial (x : E) : weight x = 1 + quadratic x + radialSq x ^ 3 := by
  unfold weight quadratic radialSq
  rw [Fin.sum_univ_three]

theorem radialSq_diff : Differentiable ℝ radialSq :=
  (((coordinate_diff 0).pow 2).add ((coordinate_diff 1).pow 2)).add ((coordinate_diff 2).pow 2)

theorem quadratic_diff : Differentiable ℝ quadratic :=
  ((coordinate_diff 0).pow 2).sub ((coordinate_diff 1).pow 2)

theorem axisDeriv_radialSq (i : Fin 3) (x : E) :
    axisDeriv i radialSq x = 2 * x i := by
  unfold radialSq
  have hd (j : Fin 3) := coordinate_diff j x
  have hp (j : Fin 3) : DifferentiableAt ℝ (fun y : E => y j ^ 2) x := (hd j).pow 2
  have ha : DifferentiableAt ℝ (fun y : E => y 0 ^ 2 + y 1 ^ 2) x := (hp 0).add (hp 1)
  rw [axisDeriv_add i ha (hp 2), axisDeriv_add i (hp 0) (hp 1),
    axisDeriv_pow i (hd 0), axisDeriv_pow i (hd 1), axisDeriv_pow i (hd 2)]
  simp only [axisDeriv_coordinate]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;>
    norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

theorem axisDeriv_quadratic (i : Fin 3) (x : E) :
    axisDeriv i quadratic x = 2 * x i * quadraticSign i := by
  unfold quadratic quadraticSign
  have hd (j : Fin 3) := coordinate_diff j x
  have hp (j : Fin 3) : DifferentiableAt ℝ (fun y : E => y j ^ 2) x := (hd j).pow 2
  rw [axisDeriv_sub i (hp 0) (hp 1),
    axisDeriv_pow i (hd 0), axisDeriv_pow i (hd 1)]
  simp only [axisDeriv_coordinate]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;>
    norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

theorem axisDeriv_weight (i : Fin 3) (x : E) :
    axisDeriv i weight x = 2 * x i * (quadraticSign i + 3 * radialSq x ^ 2) := by
  have H : weight = fun y => 1 + quadratic y + radialSq y ^ 3 := funext weight_polynomial
  have h₁ : DifferentiableAt ℝ (fun _ : E => (1 : ℝ)) x := differentiableAt_const 1
  have ha : DifferentiableAt ℝ (fun y : E => 1 + quadratic y) x := h₁.add (quadratic_diff x)
  have hp : DifferentiableAt ℝ (fun y : E => radialSq y ^ 3) x := (radialSq_diff x).pow 3
  rw [H, axisDeriv_add i ha hp,
    axisDeriv_add i h₁ (quadratic_diff x),
    axisDeriv_pow i (radialSq_diff x), axisDeriv_const, axisDeriv_radialSq, axisDeriv_quadratic]
  norm_num
  ring

theorem axisDeriv_weight_second (i : Fin 3) (x : E) :
    axisDeriv i (axisDeriv i weight) x =
      2 * quadraticSign i + 6 * radialSq x ^ 2 + 24 * x i ^ 2 * radialSq x := by
  rw [funext (axisDeriv_weight i)]
  have hd := coordinate_diff i x
  have hr := radialSq_diff x
  have hsc : DifferentiableAt ℝ (fun _ : E => quadraticSign i) x := differentiableAt_const _
  have h₂ : DifferentiableAt ℝ (fun _ : E => (2 : ℝ)) x := differentiableAt_const _
  have h₃ : DifferentiableAt ℝ (fun _ : E => (3 : ℝ)) x := differentiableAt_const _
  have hp : DifferentiableAt ℝ (fun y => radialSq y ^ 2) x := hr.pow 2
  have hm : DifferentiableAt ℝ (fun y => 3 * radialSq y ^ 2) x := h₃.mul hp
  have ha : DifferentiableAt ℝ (fun y => quadraticSign i + 3 * radialSq y ^ 2) x := hsc.add hm
  have hb : DifferentiableAt ℝ (fun y : E => 2 * y i) x := h₂.mul hd
  rw [axisDeriv_mul i hb ha, axisDeriv_add i hsc hm, axisDeriv_mul i h₂ hd,
    axisDeriv_mul i h₃ hp, axisDeriv_pow i hr]
  simp only [axisDeriv_const, axisDeriv_coordinate, axisDeriv_radialSq]
  norm_num
  ring

theorem axisDeriv_weight_sum (x : E) :
    ∑ i : Fin 3, axisDeriv i (axisDeriv i weight) x = 42 * radialSq x ^ 2 := by
  simp only [axisDeriv_weight_second, Fin.sum_univ_three]
  unfold quadraticSign radialSq
  norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem compact_divergence_integral (G : Fin 3 → E → ℝ)
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hcs : ∀ i, HasCompactSupport (G i)) :
    (∫ x, ∑ i : Fin 3, axisDeriv i (G i) x) = 0 := by
  let P := Fin 3 → ℝ
  let e : E ≃L[ℝ] P := PiLp.continuousLinearEquiv 2 ℝ _
  let F : Fin 3 → P → ℝ := fun i => G i ∘ e.symm
  let J : P → ℝ := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hF (i : Fin 3) : ContDiff ℝ ∞ (F i) :=
    (hG i).comp e.symm.toContinuousLinearMap.contDiff
  have hFcs (i : Fin 3) : HasCompactSupport (F i) :=
    (hcs i).comp_homeomorph e.symm.toHomeomorph
  have heq (x : E) : J (e x) = ∑ i : Fin 3, axisDeriv i (G i) x := by
    apply Finset.sum_congr rfl
    intro i hi
    have H := ((hG i).differentiable (by simp) (e.symm (e x))).hasFDerivAt.comp (e x)
      (e.symm.toContinuousLinearMap.hasFDerivAt)
    have h := congrArg (fun L : P →L[ℝ] ℝ => L (Pi.single i 1)) H.fderiv
    have ha : e.symm (Pi.single i 1) = axis i := by
      change WithLp.toLp 2 (Pi.single i (1 : ℝ)) = axis i
      exact PiLp.toLp_single (β := fun _ : Fin 3 => ℝ) 2 i 1
    simpa only [e.symm_apply_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ha, axisDeriv] using h
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  simp_rw [← heq]
  rw [he.integral_comp e.toHomeomorph.measurableEmbedding J]
  let K := ⋃ i, tsupport (F i)
  have hK : IsCompact K := isCompact_iUnion hFcs
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : P)
  let r := max R 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound {x : P} (hx : x ∈ K) (i : Fin 3) : |x i| < r := by
    have hh := Metric.mem_ball.mp (hR hx)
    rw [dist_zero_right] at hh
    exact (norm_le_pi_norm x i).trans_lt (hh.trans_le (le_max_left _ _))
  have hJzero {x : P} (hx : x ∉ K) : J x = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hfz : fderiv ℝ (F i) x = 0 := by
      by_contra hfz
      apply hx
      exact Set.mem_iUnion.mpr ⟨i, tsupport_fderiv_subset ℝ (subset_closure hfz)⟩
    rw [hfz]
    rfl
  let a : P := fun _ => -r
  let b : P := fun _ => r
  have hab : a ≤ b := fun _ => by dsimp [a, b]; linarith
  have hKbox : K ⊆ Set.Icc a b := by
    intro x hx
    exact ⟨fun i => (abs_lt.mp (hbound hx i)).1.le,
      fun i => (abs_lt.mp (hbound hx i)).2.le⟩
  have hint : IntegrableOn J (Set.Icc a b) := by
    have hJcon : Continuous J := by
      apply continuous_finsetSum
      intro i hi
      exact ((hF i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hJcs : HasCompactSupport J := by
      apply hK.of_isClosed_subset isClosed_closure
      apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra ho
      exact hx (hJzero ho)
    exact (hJcon.integrable_of_hasCompactSupport hJcs).integrableOn
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b)
    (fun x hx => hJzero (fun hk => hx (hKbox hk)))]
  have H := integral_divergence_of_hasFDerivAt_off_countable' a b hab F
    (fun i => fderiv ℝ (F i)) ∅ Set.countable_empty (fun i => (hF i).continuous.continuousOn)
    (fun x hx i => ((hF i).differentiable (by simp) x).hasFDerivAt) hint
  change (∫ x in Set.Icc a b, J x) = _ at H
  rw [H]
  apply Finset.sum_eq_zero
  intro i hi
  have hface (z : ℝ) (y : Fin 2 → ℝ) (hz : r ≤ |z|) : F i (i.insertNth z y) = 0 := by
    by_contra hn
    have hm : i.insertNth z y ∈ K := Set.mem_iUnion.mpr ⟨i, subset_closure hn⟩
    exact (not_lt_of_ge hz) (by simpa only [Fin.insertNth_apply_same] using hbound hm i)
  simp only [a, b]
  simp_rw [hface r _ (by rw [abs_of_pos hr]), hface (-r) _ (by rw [abs_neg, abs_of_pos hr])]
  simp

theorem euclidean_dual_sq (L : E →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin 3, (L (axis i)) ^ 2 := by
  let e := InnerProductSpace.toDual ℝ E
  let z := e.symm L
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  calc
    ‖L‖ ^ 2 = ‖z‖ ^ 2 := congrArg (fun a : ℝ => a ^ 2) (e.symm.norm_map L).symm
    _ = ∑ i, ‖inner ℝ (b i) z‖ ^ 2 := (b.sum_sq_norm_inner_right z).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hb : b i = axis i := EuclideanSpace.basisFun_apply _ _ _
      rw [hb, real_inner_comm z (axis i), Real.norm_eq_abs, sq_abs]
      have h := InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E)
        (x := z) (y := axis i)
      exact congrArg (fun a : ℝ => a ^ 2)
        (h.symm.trans (congrArg (fun F : E →L[ℝ] ℝ => F (axis i)) (e.apply_symm_apply L)))

theorem conformalEnergy_proof : ConformalEnergy := by
  intro F hF hcs
  let A : E → ℝ := fun x => ‖fderiv ℝ (weight * F) x‖ ^ 2
  let B : E → ℝ := fun x => weight x ^ 2 * ‖fderiv ℝ F x‖ ^ 2
  let R : E → ℝ := fun x => weight x * F x ^ 2 * (42 * radialSq x ^ 2)
  let G : Fin 3 → E → ℝ := fun i => weight * (F * F) * axisDeriv i weight
  let D : E → ℝ := fun x => ∑ i : Fin 3, axisDeriv i (G i) x
  have hG (i : Fin 3) : ContDiff ℝ ∞ (G i) :=
    (weight_smooth.mul (hF.mul hF)).mul (axisDeriv_contDiff i weight_smooth)
  have hGcs (i : Fin 3) : HasCompactSupport (G i) := by
    refine hcs.mono ?_
    intro x hx hz
    exact hx (by simp [G, hz])
  have hD : ∫ x, D x = 0 := compact_divergence_integral G hG hGcs
  have hpt (x : E) : A x - B x = D x - R x := by
    change ‖fderiv ℝ (weight * F) x‖ ^ 2 - weight x ^ 2 * ‖fderiv ℝ F x‖ ^ 2 =
      (∑ i : Fin 3, axisDeriv i (G i) x) - R x
    rw [euclidean_dual_sq, euclidean_dual_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ i : Fin 3, (axisDeriv i (G i) x -
          weight x * F x ^ 2 * axisDeriv i (axisDeriv i weight) x) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact conformal_product_identity F hF x (axis i)
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, axisDeriv_weight_sum]
  have hAi : Integrable A := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((weight_smooth.mul hF).continuous_fderiv (by simp)).norm.pow _
    · refine (hcs.mul_left (f := weight) |>.fderiv ℝ).mono ?_
      intro x hx hz
      exact hx (by simp [A, hz])
  have hBi : Integrable B := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (weight_smooth.continuous.pow _).mul ((hF.continuous_fderiv (by simp)).norm.pow _)
    · refine (hcs.fderiv ℝ).mono ?_
      intro x hx hz
      exact hx (by simp [B, hz])
  have hRi : Integrable R := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (weight_smooth.continuous.mul (hF.continuous.pow _)).mul
        (continuous_const.mul (radialSq_diff.continuous.pow _))
    · refine hcs.mono ?_
      intro x hx hz
      exact hx (by simp [R, hz])
  have hDi : Integrable D := by
    have H : D = fun x => A x - B x + R x := funext fun x => by linarith [hpt x]
    rw [H]
    exact (hAi.sub hBi).add hRi
  have hR : 0 ≤ ∫ x, R x := integral_nonneg fun x =>
    mul_nonneg (mul_nonneg (le_trans (by norm_num) (weight_ge_half x)) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  change (∫ x, A x) ≤ ∫ x, B x
  suffices H : (∫ x, A x) - (∫ x, B x) = -(∫ x, R x) by linarith
  rw [← integral_sub hAi hBi]
  simp_rw [hpt]
  rw [integral_sub hDi hRi, hD, zero_sub]

theorem conformal_sobolev (g : MetricData.{u})
    (hg : ∀ (x : U) (v w : E), g.inner x v w = conformalInner x v w)
    (henergy : ConformalEnergy)
    {C : ℝ} (hC : 0 ≤ C) (he : S_mo_396410.EuclideanSobolevInequality 3 C) :
    S_mo_396410.SobolevInequality 3 C conformalVolume
      (fun f => ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f)
      (S_mo_396410.gradientNormSquared g) := by
  apply sobolev_transfer hC he
  intro f hf
  let F : E → ℝ := fun y => f (ULift.up y)
  have hc : ContDiff ℝ ∞ F := smooth_in_coordinates hf.1
  have hcs : HasCompactSupport F := hf.2.comp_homeomorph Homeomorph.ulift.symm
  refine ⟨fun y => weight y * F y, ⟨weight_smooth.mul hc, hcs.mul_left⟩, ?_, ?_⟩
  · rw [conformal_integral]
    congr 1
    funext y
    exact (pointwise_weight_power _ (lt_of_lt_of_le (by norm_num) (weight_ge_half y)) _).symm
  · apply (henergy F hc hcs).trans_eq
    rw [conformal_integral]
    congr 1
    funext y
    rw [conformalGradient g hg hf.1]
    change weight y ^ 2 * ‖fderiv ℝ F y‖ ^ 2 =
      weight y ^ 6 * (‖fderiv ℝ F y‖ * (weight y ^ 2)⁻¹) ^ 2
    have hw : weight y ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (weight_ge_half y))
    field_simp

open Manifold Bundle

theorem tangent_base (x y : U) :
    y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]
  exact Set.mem_univ y

theorem tangent_coords (x y : U) (v : TangentSpace 𝓘(ℝ, E) y) :
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x) ⟨y, v⟩).2 = (show E from v) := by
  rw [TangentBundle.trivializationAt_apply]
  change ((fderivWithin ℝ (fun z : E => z) (Set.range ⇑(𝓘(ℝ, E))) y.down) (show E from v)) = _
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact congrArg (fun L : E →L[ℝ] E => L v) (hasFDerivAt_id y.down).fderiv

theorem tangent_equiv (x y : U) :
    (Trivialization.continuousLinearEquivAt ℝ
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x) y (tangent_base x y)) =
      ContinuousLinearEquiv.refl ℝ E := by
  apply ContinuousLinearEquiv.ext
  funext v
  exact tangent_coords x y v

theorem cotangent_base (x y : U) :
    y ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun z : U => TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x).baseSet := by
  rw [hom_trivializationAt (RingHom.id ℝ)]
  exact ⟨tangent_base x y, Set.mem_univ y⟩

theorem cotangent_coords (x y : U) (L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) :
    ((trivializationAt (E →L[ℝ] ℝ)
      (fun z : U => TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x) ⟨y, L⟩).2 =
        (show E →L[ℝ] ℝ from L) := by
  rw [hom_trivializationAt_apply (RingHom.id ℝ)]
  have hR : y ∈ (trivializationAt ℝ (Bundle.Trivial U ℝ) x).baseSet := Set.mem_univ y
  rw [ContinuousLinearMap.inCoordinates_eq (tangent_base x y) hR]
  apply ContinuousLinearMap.ext
  intro v
  change _ = L v
  rw [tangent_equiv]
  rfl

theorem inner_coords (x y : U)
    (L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) :
    ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : U => TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x)
        ⟨y, L⟩).2 = (show E →L[ℝ] E →L[ℝ] ℝ from L) := by
  rw [hom_trivializationAt_apply (RingHom.id ℝ)]
  rw [ContinuousLinearMap.inCoordinates_eq (tangent_base x y) (cotangent_base x y)]
  apply ContinuousLinearMap.ext
  intro v
  rw [tangent_equiv]
  exact cotangent_coords x y (L v)

theorem smooth_smul_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (b : V) :
    ContDiff ℝ ∞ (fun x => f x • b) := hf.smul_const b

set_option synthInstance.maxHeartbeats 100000 in
noncomputable def modelMetric : MetricData.{u} where
  inner := conformalInner
  symm x v w := by
    exact congrArg (fun z : ℝ => weight x.down ^ 4 * z)
      ((innerSL_apply_apply (E := E) ℝ v w).trans <|
        (real_inner_comm (F := E) w v).trans (innerSL_apply_apply (E := E) ℝ w v).symm)
  pos x v hv := by
    change 0 < conformalInner x (show E from v) (show E from v)
    rw [conformalInner_self]
    exact mul_pos (pow_pos (lt_of_lt_of_le (by norm_num) (weight_ge_half _)) _)
      (pow_pos (norm_pos_iff.mpr (show (v : E) ≠ 0 from hv)) _)
  isVonNBounded := conformalInner_bounded
  contMDiff := by
    intro x
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have H (y : U) : _ = conformalInner y := inner_coords x y (conformalInner y)
    simp_rw [H]
    have hW : ContDiff ℝ ∞ fun y : E => weight y ^ 4 := weight_smooth.pow _
    have hS : ContDiff ℝ ∞ (fun y : E => weight y ^ 4 • standardInner) :=
      smooth_smul_const (V := E →L[ℝ] E →L[ℝ] ℝ) hW standardInner
    exact ((contMDiff_iff_contDiff.mpr hS).comp down_smooth).contMDiffAt

noncomputable abbrev intrinsicMetric (g : MetricData.{u}) : EMetricSpace U.{u} := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U.{u} → Type) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : U.{u} → Type) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) U.{u}

theorem intrinsicMetric_property (g : MetricData.{u}) :
    @IsRiemannianManifold E _ _ E _ 𝓘(ℝ, E) U.{u} _
      (intrinsicMetric g).toPseudoEMetricSpace conformalCharted ⟨g.toRiemannianMetric⟩ := by
  exact @IsRiemannianManifold.mk E _ _ E _ 𝓘(ℝ, E) U.{u} _
    (intrinsicMetric g).toPseudoEMetricSpace conformalCharted ⟨g.toRiemannianMetric⟩
    (fun _ _ => rfl)

section Distance

noncomputable local instance conformalBundle :
    Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U.{u} → Type) :=
  ⟨modelMetric.toRiemannianMetric⟩

theorem tangent_norm_weight (x : U.{u}) (v : TangentSpace 𝓘(ℝ, E) x) :
    ‖v‖ = weight x.down ^ 2 * ‖(show E from v)‖ := by
  rw [norm_eq_sqrt_real_inner]
  let w : E := v
  change Real.sqrt (conformalInner x w w) = weight x.down ^ 2 * ‖w‖
  rw [conformalInner_self, show weight x.down ^ 4 = (weight x.down ^ 2) ^ 2 by ring,
    ← mul_pow, Real.sqrt_sq (by positivity)]

theorem down_hasMFDerivAt (x : U.{u}) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (ULift.down : U.{u} → E) x
      (ContinuousLinearMap.id ℝ E) := by
  refine ⟨down_smooth (k := 1) |>.continuous.continuousAt, ?_⟩
  change HasFDerivWithinAt (fun z : E => z) (ContinuousLinearMap.id ℝ E) _ x.down
  exact (hasFDerivAt_id x.down).hasFDerivWithinAt

theorem conformal_path_dist {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : U.{u} → V} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 1 f)
    {K : ℝ≥0} (hK : K ≠ 0)
    (hbound : ∀ (x : U.{u}) (v : TangentSpace 𝓘(ℝ, E) x),
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x v‖ₑ ≤ (K : ℝ≥0∞) * ‖v‖ₑ)
    (x y : U.{u}) :
    edist (f x) (f y) ≤ (K : ℝ≥0∞) * riemannianEDist 𝓘(ℝ, E) x y := by
  by_contra! h
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
  have hKtop : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hh : riemannianEDist 𝓘(ℝ, E) x y < edist (f x) (f y) / (K : ℝ≥0∞) :=
    (ENNReal.lt_div_iff_mul_lt (.inl hK0) (.inl hKtop)).mpr (by simpa only [mul_comm] using h)
  obtain ⟨γ, h0, h1, hγ, hshort, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hh (show (0 : ℝ) < 1 by norm_num)
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) 1 (f ∘ γ) := hf.comp hγ
  have hdist : edist (f x) (f y) ≤ pathELength 𝓘(ℝ, V) (f ∘ γ) 0 1 := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, V))]
    exact riemannianEDist_le_pathELength hc.contMDiffOn
      (congrArg f h0) (congrArg f h1) zero_le_one
  have hlen : pathELength 𝓘(ℝ, V) (f ∘ γ) 0 1 ≤
      (K : ℝ≥0∞) * pathELength 𝓘(ℝ, E) γ 0 1 := by
    rw [pathELength_def, pathELength_def, ← lintegral_const_mul' _ _ hKtop]
    apply lintegral_mono
    intro t
    let L := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t
    let N := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f (γ t)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (f ∘ γ) t = N.comp L :=
      mfderiv_comp t (hf.mdifferentiable (by simp) _) (hγ.mdifferentiable (by simp) _)
    change ‖(mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (f ∘ γ) t) 1‖ₑ ≤ ↑K * ‖L 1‖ₑ
    rw [hcomp]
    exact hbound (γ t) (L 1)
  exact (not_lt_of_ge (hdist.trans hlen))
    (by simpa only [mul_comm] using (ENNReal.lt_div_iff_mul_lt (.inl hK0) (.inl hKtop)).mp hshort)

theorem conformal_down_dist (x y : U.{u}) :
    edist x.down y.down ≤ 4 * riemannianEDist 𝓘(ℝ, E) x y := by
  refine conformal_path_dist down_smooth (K := 4) (by norm_num) ?_ x y
  intro z v
  let w : E := v
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ULift.down : U.{u} → E) z =
      ContinuousLinearMap.id ℝ E := (down_hasMFDerivAt z).mfderiv
  have heq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ULift.down : U.{u} → E) z v = w :=
    congrArg (fun L : E →L[ℝ] E => L w) hmf
  rw [heq]
  let w' : TangentSpace 𝓘(ℝ, E) z.down := w
  change ‖w'‖ₑ ≤ (↑(4 : ℝ≥0) : ℝ≥0∞) * ‖v‖ₑ
  have hn : ‖w'‖ = ‖w‖ := by
    calc
      ‖w'‖ = Real.sqrt (inner ℝ w w) := norm_eq_sqrt_real_inner w'
      _ = ‖w‖ := (norm_eq_sqrt_real_inner w).symm
  rw [← ofReal_norm w', hn, ← ofReal_norm v, tangent_norm_weight]
  rw [show (↑(4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have h : (1 / 2 : ℝ) ^ 2 ≤ weight z.down ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (weight_ge_half z.down) 2
  have h4 : 1 ≤ 4 * weight z.down ^ 2 := by linarith
  calc
    ‖w‖ = 1 * ‖w‖ := (one_mul _).symm
    _ ≤ (4 * weight z.down ^ 2) * ‖w‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    _ = _ := by ring

theorem conformal_complete : @CompleteSpace U.{u} (intrinsicMetric modelMetric).toUniformSpace := by
  apply @EMetric.complete_of_cauchySeq_tendsto U.{u} (intrinsicMetric modelMetric).toPseudoEMetricSpace
  intro q hq
  have hL : @LipschitzWith U.{u} E (intrinsicMetric modelMetric).toPseudoEMetricSpace _ 4
      (ULift.down : U.{u} → E) := by
    intro x y
    exact conformal_down_dist x y
  have huc := @LipschitzWith.uniformContinuous U.{u} E
    (intrinsicMetric modelMetric).toPseudoEMetricSpace _ 4 (ULift.down : U.{u} → E) hL
  have hqc : CauchySeq (ULift.down ∘ q) :=
    @UniformContinuous.comp_cauchySeq U.{u} E (intrinsicMetric modelMetric).toUniformSpace
      ℕ _ _ (ULift.down : U.{u} → E) huc q hq
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hqc
  exact ⟨ULift.up z, (continuous_uliftUp.tendsto z).comp hz⟩

end Distance

section SmallBallCoordinates

open Set Filter Polynomial
open scoped Topology

def planarSq (x : E) : ℝ := x 0 ^ 2 + x 1 ^ 2

def planarSign (i : Fin 3) : ℝ := if i = 2 then 0 else 1

-- The coordinate map has cubic and quintic corrections. Their tangential components
-- make the leading surplus of its Jacobian independent of direction on the unit sphere.
noncomputable def cubicFactor (i : Fin 3) (x : E) : ℝ :=
  (14 / 9) * quadratic x - (8 / 9) * radialSq x * quadraticSign i

noncomputable def quinticFactor (i : Fin 3) (x : E) : ℝ :=
  (341 / 225) * quadratic x ^ 2 - (1984 / 2025) * radialSq x * planarSq x
    - (1 / 1000) * radialSq x ^ 2
    - (1504 / 2025) * radialSq x * quadratic x * quadraticSign i
    + (824 / 2025) * radialSq x ^ 2 * planarSign i

noncomputable def ballCoordinates (x : E) : E :=
  WithLp.toLp 2 fun i => x i + x i * cubicFactor i x + x i * quinticFactor i x

noncomputable def distanceQuartic (x : E) : ℝ := (4 / 3) * radialSq x * quadratic x

noncomputable def distanceSextic (x : E) : ℝ :=
  radialSq x * ((6 / 5) * quadratic x ^ 2 - (16 / 45) * radialSq x * planarSq x
    - (1 / 1000) * radialSq x ^ 2)

-- The degree-eight term ensures global nonnegativity and leaves the leading local
-- inequalities unchanged.
noncomputable def squaredDistanceBound (x : E) : ℝ :=
  radialSq x + distanceQuartic x + distanceSextic x + radialSq x ^ 4

noncomputable def quarticDerivative (i : Fin 3) (x : E) : ℝ :=
  x i * ((8 / 3) * (quadratic x + radialSq x * quadraticSign i))

noncomputable def sexticDerivative (i : Fin 3) (x : E) : ℝ :=
  x i * ((12 / 5) * (quadratic x ^ 2 + 2 * radialSq x * quadratic x * quadraticSign i)
    - (32 / 45) * (2 * radialSq x * planarSq x + radialSq x ^ 2 * planarSign i)
    - (3 / 500) * radialSq x ^ 2)

noncomputable def cubicJacobian (x : E) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  (if i = j then cubicFactor i x else 0) +
    x i * x j * ((28 / 9) * quadraticSign j - (16 / 9) * quadraticSign i)

noncomputable def quinticJacobian (x : E) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  (if i = j then quinticFactor i x else 0) +
    x i * x j * ((1364 / 225) * quadratic x * quadraticSign j
      - (3968 / 2025) * (planarSq x + radialSq x * planarSign j)
      - (1 / 250) * radialSq x
      - (3008 / 2025) * (quadratic x + radialSq x * quadraticSign j) * quadraticSign i
      + (3296 / 2025) * radialSq x * planarSign i)

theorem radialSq_norm (x : E) : radialSq x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [radialSq, Real.norm_eq_abs, sq_abs]

theorem ballCoordinates_zero : ballCoordinates 0 = 0 := by
  ext i
  simp [ballCoordinates]

theorem squaredDistanceBound_zero : squaredDistanceBound 0 = 0 := by
  norm_num [squaredDistanceBound, distanceQuartic, distanceSextic, radialSq, quadratic, planarSq]

theorem squaredDistanceBound_nonneg (x : E) : 0 ≤ squaredDistanceBound x := by
  let t := radialSq x
  let p := planarSq x
  let q := quadratic x
  have ht : 0 ≤ t := by dsimp [t, radialSq]; positivity
  have hp : p ≤ t := by dsimp [t, p, radialSq, planarSq]; linarith [sq_nonneg (x 2)]
  have hq : (17 / 27 : ℝ) ≤ 1 + (4 / 3) * q + (6 / 5) * q ^ 2 := by
    nlinarith [sq_nonneg (q + 5 / 9)]
  have htp : t * p ≤ t ^ 2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hp ht
  have hb : 0 ≤ 1 + (4 / 3) * q + (6 / 5) * q ^ 2 - (16 / 45) * t * p
      - (1 / 1000) * t ^ 2 + t ^ 3 := by
    by_cases h : t ≤ 1
    · have htt := mul_le_mul_of_nonneg_left h ht
      nlinarith [pow_nonneg ht 3]
    · have htt := mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg t)
      nlinarith
  calc
    0 ≤ t * (1 + (4 / 3) * q + (6 / 5) * q ^ 2 - (16 / 45) * t * p
        - (1 / 1000) * t ^ 2 + t ^ 3) := mul_nonneg ht hb
    _ = squaredDistanceBound x := by
      unfold squaredDistanceBound distanceQuartic distanceSextic t p q
      ring

theorem squaredDistanceBound_smooth : ContDiff ℝ ∞ squaredDistanceBound := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun x : E => x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  unfold squaredDistanceBound distanceQuartic distanceSextic radialSq quadratic planarSq
  fun_prop

theorem ballCoordinates_smooth : ContDiff ℝ ∞ ballCoordinates := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun x : E => x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  change ContDiff ℝ ∞ ((EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ _)
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ∞ (fun x : E => x i + x i * cubicFactor i x + x i * quinticFactor i x)
  unfold cubicFactor quinticFactor radialSq quadratic planarSq
  fun_prop

theorem axisDeriv_planarSq (i : Fin 3) (x : E) :
    axisDeriv i planarSq x = 2 * x i * planarSign i := by
  have hd (j : Fin 3) := coordinate_diff j x
  unfold planarSq planarSign
  have hp (j : Fin 3) : DifferentiableAt ℝ (fun y : E => y j ^ 2) x := (hd j).pow 2
  rw [axisDeriv_add i (hp 0) (hp 1), axisDeriv_pow i (hd 0), axisDeriv_pow i (hd 1)]
  simp only [axisDeriv_coordinate]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;>
    norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

theorem squaredDistanceBound_derivative (i : Fin 3) (x : E) :
    axisDeriv i squaredDistanceBound x =
      2 * x i + quarticDerivative i x + sexticDerivative i x + 8 * x i * radialSq x ^ 3 := by
  have hr : DifferentiableAt ℝ radialSq x := radialSq_diff x
  have hq : DifferentiableAt ℝ quadratic x := quadratic_diff x
  have hp : DifferentiableAt ℝ planarSq x :=
    ((coordinate_diff 0 x).pow 2).add ((coordinate_diff 1 x).pow 2)
  unfold squaredDistanceBound distanceQuartic distanceSextic quarticDerivative sexticDerivative
  simp (disch := fun_prop) only [axisDeriv_add, axisDeriv_sub, axisDeriv_mul, axisDeriv_pow,
    axisDeriv_const, axisDeriv_radialSq, axisDeriv_quadratic, axisDeriv_planarSq]
  norm_num
  ring

theorem ballCoordinates_derivative (i j : Fin 3) (x : E) :
    (fderiv ℝ ballCoordinates x (axis j) : E) i =
      (if i = j then 1 else 0) + cubicJacobian x i j + quinticJacobian x i j := by
  have hc : HasFDerivAt ballCoordinates (fderiv ℝ ballCoordinates x) x :=
    (ballCoordinates_smooth.differentiable (by simp) x).hasFDerivAt
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hc
  change HasFDerivAt (fun y : E => y i + y i * cubicFactor i y + y i * quinticFactor i y)
    _ x at hproj
  have he := congrArg (fun L : E →L[ℝ] ℝ => L (axis j)) hproj.fderiv
  change axisDeriv j (fun y : E => y i + y i * cubicFactor i y + y i * quinticFactor i y) x =
    (fderiv ℝ ballCoordinates x (axis j) : E) i at he
  rw [← he]
  have hr : DifferentiableAt ℝ radialSq x := radialSq_diff x
  have hq : DifferentiableAt ℝ quadratic x := quadratic_diff x
  have hp : DifferentiableAt ℝ planarSq x :=
    ((coordinate_diff 0 x).pow 2).add ((coordinate_diff 1 x).pow 2)
  have hcoord : DifferentiableAt ℝ (fun y : E => y i) x := coordinate_diff i x
  unfold cubicJacobian quinticJacobian cubicFactor quinticFactor
  simp (disch := fun_prop) only [axisDeriv_add, axisDeriv_sub, axisDeriv_mul, axisDeriv_pow,
    axisDeriv_const, axisDeriv_coordinate, axisDeriv_radialSq, axisDeriv_quadratic,
    axisDeriv_planarSq]
  split <;> norm_num <;> ring

end SmallBallCoordinates
section SmallBallPolynomials

open Set Filter Polynomial
open scoped Topology

-- For x = r • y with ‖y‖ = 1, use s = r² as the polynomial variable.
-- Continuous coefficients allow a uniform bound on the remainder over all directions.
abbrev BallPolynomial := Polynomial C(E, ℝ)

def ballCoeff (f : E → ℝ) (hf : Continuous f) : C(E, ℝ) := ⟨f, hf⟩

noncomputable def ballEval : BallPolynomial →+* C(ℝ × E, ℝ) :=
  Polynomial.eval₂RingHom
    (ContinuousMap.compRightAlgHom ℝ ℝ ContinuousMap.snd).toRingHom ContinuousMap.fst

theorem ballEval_C (a : C(E, ℝ)) (s : ℝ) (y : E) :
    ballEval (C a) (s, y) = a y := by
  simp [ballEval, Polynomial.eval₂RingHom, ContinuousMap.compRightAlgHom]

theorem ballEval_X (s : ℝ) (y : E) :
    ballEval (X : BallPolynomial) (s, y) = s := by
  simp [ballEval, Polynomial.eval₂RingHom]

noncomputable def ballPoly (a b c : C(E, ℝ)) : BallPolynomial :=
  C a + C b * X + C c * X ^ 2

theorem ballEval_poly (a b c : C(E, ℝ)) (s : ℝ) (y : E) :
    ballEval (ballPoly a b c) (s, y) = a y + b y * s + c y * s ^ 2 := by
  simp [ballPoly, ballEval_C, ballEval_X]

theorem ballPoly_coeff_zero (a b c : C(E, ℝ)) : (ballPoly a b c).coeff 0 = a := by
  simp [ballPoly, coeff_X_pow]

theorem ballPoly_coeff_one (a b c : C(E, ℝ)) : (ballPoly a b c).coeff 1 = b := by
  simp [ballPoly, coeff_X_pow]

theorem ballPoly_coeff_two (a b c : C(E, ℝ)) : (ballPoly a b c).coeff 2 = c := by
  simp [ballPoly, coeff_X_pow]

theorem ballCoeff_mul_zero (a b : BallPolynomial) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  simp [coeff_mul]

theorem ballCoeff_mul_one (a b : BallPolynomial) :
    (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
  rw [coeff_mul, show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} by decide]
  simp

theorem ballCoeff_mul_two (a b : BallPolynomial) :
    (a * b).coeff 2 = a.coeff 0 * b.coeff 2 + a.coeff 1 * b.coeff 1 + a.coeff 2 * b.coeff 0 := by
  rw [coeff_mul, show (Finset.HasAntidiagonal.antidiagonal 2 : Finset (ℕ × ℕ)) =
    {(0, 2), (1, 1), (2, 0)} by decide]
  simp [add_assoc]

theorem radialSq_continuous : Continuous radialSq := radialSq_diff.continuous

theorem planarSq_continuous : Continuous planarSq := by
  exact (((coordinate_diff 0).continuous.pow 2).add ((coordinate_diff 1).continuous.pow 2))

theorem quadratic_continuous : Continuous quadratic := quadratic_diff.continuous

theorem component_continuous (i : Fin 3) : Continuous (fun x : E => x i) :=
  (coordinate_diff i).continuous

noncomputable def weightPolynomial : BallPolynomial :=
  ballPoly 1 (ballCoeff quadratic quadratic_continuous) 0 +
    C (ballCoeff (fun x => radialSq x ^ 3) (radialSq_continuous.pow 3)) * X ^ 3

noncomputable def distancePolynomial : BallPolynomial :=
  ballPoly (ballCoeff radialSq radialSq_continuous)
    (ballCoeff distanceQuartic (by unfold distanceQuartic radialSq quadratic; fun_prop))
    (ballCoeff distanceSextic (by unfold distanceSextic radialSq quadratic planarSq; fun_prop)) +
      C (ballCoeff (fun x => radialSq x ^ 4) (radialSq_continuous.pow 4)) * X ^ 3

noncomputable def coordinatePolynomial (i : Fin 3) : BallPolynomial :=
  ballPoly (ballCoeff (fun x => x i) (component_continuous _))
    (ballCoeff (fun x => x i * cubicFactor i x) (by unfold cubicFactor radialSq quadratic; fun_prop))
    (ballCoeff (fun x => x i * quinticFactor i x) (by unfold quinticFactor radialSq quadratic planarSq; fun_prop))

noncomputable def gradientPolynomial (i : Fin 3) : BallPolynomial :=
  ballPoly (ballCoeff (fun x => 2 * x i) (by fun_prop))
    (ballCoeff (quarticDerivative i) (by unfold quarticDerivative radialSq quadratic; fun_prop))
    (ballCoeff (sexticDerivative i) (by unfold sexticDerivative radialSq quadratic planarSq; fun_prop)) +
      C (ballCoeff (fun x => 8 * x i * radialSq x ^ 3) (by unfold radialSq; fun_prop)) * X ^ 3

noncomputable def jacobianPolynomial (i j : Fin 3) : BallPolynomial :=
  ballPoly (if i = j then 1 else 0)
    (ballCoeff (fun x => cubicJacobian x i j) (by
      unfold cubicJacobian cubicFactor radialSq quadratic
      split <;> fun_prop))
    (ballCoeff (fun x => quinticJacobian x i j) (by
      unfold quinticJacobian quinticFactor radialSq quadratic planarSq
      split <;> fun_prop))

noncomputable def radialSurplus : BallPolynomial :=
  distancePolynomial - ∑ i : Fin 3, coordinatePolynomial i ^ 2

theorem ballFour_apply (y : E) : (4 : C(E, ℝ)) y = 4 := rfl

noncomputable def gradientSurplus : BallPolynomial :=
  C (4 : C(E, ℝ)) * weightPolynomial ^ 4 * distancePolynomial - ∑ i : Fin 3, gradientPolynomial i ^ 2

def ballDet {R : Type*} [CommRing R] (a : Matrix (Fin 3) (Fin 3) R) : R :=
  a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) -
    a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0) +
    a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0)

theorem ballDet_spec {R : Type*} [CommRing R] (a : Matrix (Fin 3) (Fin 3) R) :
    a.det = ballDet a := by
  rw [Matrix.det_fin_three]
  unfold ballDet
  ring

noncomputable def jacobianSurplus : BallPolynomial :=
  ballDet (fun i j => jacobianPolynomial i j) - weightPolynomial ^ 6

-- These three coefficient computations verify the radial, gradient, and Jacobian
-- inequalities through the first nonzero term.
theorem radialSurplus_low (n : ℕ) (hn : n < 3) (y : E) :
    radialSurplus.coeff n y = if n = 2 then (1 / 1000) * radialSq y ^ 3 else 0 := by
  interval_cases n <;>
    simp only [radialSurplus, coeff_sub, Fin.sum_univ_three, coeff_add, pow_two,
      ballCoeff_mul_zero, ballCoeff_mul_one, ballCoeff_mul_two, coordinatePolynomial,
      distancePolynomial, ballPoly_coeff_zero, ballPoly_coeff_one, ballPoly_coeff_two,
      coeff_C_mul, coeff_X_pow,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ballCoeff, ContinuousMap.coe_mk, distanceQuartic, distanceSextic,
      cubicFactor, quinticFactor, radialSq, quadratic, planarSq, quadraticSign, planarSign] <;>
    norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] <;> ring

theorem gradientSurplus_low (n : ℕ) (hn : n < 3) (y : E) :
    gradientSurplus.coeff n y = if n = 2 then (1 / 50) * radialSq y ^ 3 else 0 := by
  interval_cases n <;>
    simp only [gradientSurplus, coeff_sub, Fin.sum_univ_three, coeff_add, pow_succ, pow_zero,
      ballCoeff_mul_zero, ballCoeff_mul_one, ballCoeff_mul_two, gradientPolynomial,
      distancePolynomial, weightPolynomial, ballPoly_coeff_zero, ballPoly_coeff_one,
      ballPoly_coeff_two, coeff_C_mul, coeff_one,
      ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ContinuousMap.one_apply, ContinuousMap.zero_apply, ballFour_apply, ballCoeff, ContinuousMap.coe_mk,
      distanceQuartic, distanceSextic, quarticDerivative, sexticDerivative,
      radialSq, quadratic, planarSq, quadraticSign, planarSign] <;>
    norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] <;> ring

theorem jacobianSurplus_low (n : ℕ) (hn : n < 3) (y : E) :
    jacobianSurplus.coeff n y = if n = 2 then (451 / 27000) * radialSq y ^ 2 else 0 := by
  interval_cases n <;>
    simp only [jacobianSurplus, ballDet, coeff_sub, coeff_add, pow_succ, pow_zero,
      ballCoeff_mul_zero, ballCoeff_mul_one, ballCoeff_mul_two, jacobianPolynomial,
      weightPolynomial, ballPoly_coeff_zero, ballPoly_coeff_one, ballPoly_coeff_two,
      coeff_C_mul, coeff_one, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.mul_apply, ContinuousMap.one_apply, ContinuousMap.zero_apply,
      ballCoeff, ContinuousMap.coe_mk, cubicJacobian, quinticJacobian,
      cubicFactor, quinticFactor, radialSq, quadratic, planarSq, quadraticSign, planarSign] <;>
    norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide] <;> ring

theorem ballPolynomial_positive (P : BallPolynomial) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ n < 2, ∀ y : E, P.coeff n y = 0)
    (htwo : ∀ y : E, ‖y‖ = 1 → P.coeff 2 y = c) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → ∀ y : E, ‖y‖ = 1 → 0 < ballEval P (s, y) := by
  let a := P.coeff 2
  have hd : (X : BallPolynomial) ^ 3 ∣ P - C a * X ^ 2 := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    ext y
    rw [coeff_sub, coeff_C_mul, coeff_X_pow, ContinuousMap.sub_apply]
    by_cases h : n = 2
    · subst n
      simp [a]
    · rw [if_neg h, hlow n (by omega) y]
      simp
  obtain ⟨Q, hQ⟩ := hd
  have hP : P = C a * X ^ 2 + X ^ 3 * Q := by
    calc
      P = C a * X ^ 2 + (P - C a * X ^ 2) := by ring
      _ = _ := by rw [hQ]
  let K : Set (ℝ × E) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hne : K.Nonempty := ⟨(0, 0), by simp [K]⟩
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne (ballEval Q).continuous.abs.continuousOn
  let M := |ballEval Q p| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (c / (2 * M)), lt_min (by norm_num) (div_pos hc (by positivity)), ?_⟩
  intro s hs hsδ y hy
  have hδ := lt_min_iff.mp hsδ
  have hsy : (s, y) ∈ K := by
    simp [K, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs, hδ.1.le, hy]
  have hR : -M ≤ ballEval Q (s, y) := by
    have H := hmax hsy
    change |ballEval Q (s, y)| ≤ |ballEval Q p| at H
    dsimp [M]
    linarith [neg_abs_le (ballEval Q (s, y))]
  have hh : s * M < c / 2 := by
    have H := (lt_div_iff₀ (show 0 < 2 * M by positivity)).mp hδ.2
    linarith
  have hb : 0 < c + s * ballEval Q (s, y) := by
    have H := mul_le_mul_of_nonneg_left hR hs.le
    linarith
  rw [hP]
  simp only [map_add, map_mul, map_pow, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, ballEval_X, ballEval_C, a, htwo y hy]
  calc
    0 < s ^ 2 * (c + s * ballEval Q (s, y)) := mul_pos (pow_pos hs _) hb
    _ = _ := by ring

end SmallBallPolynomials
section SmallBallScaling

open Set Filter Polynomial
open scoped Topology

theorem radialSq_smul (r : ℝ) (y : E) : radialSq (r • y) = r ^ 2 * radialSq y := by
  change (r * y 0) ^ 2 + (r * y 1) ^ 2 + (r * y 2) ^ 2 = _
  unfold radialSq
  ring

theorem quadratic_smul (r : ℝ) (y : E) : quadratic (r • y) = r ^ 2 * quadratic y := by
  change (r * y 0) ^ 2 - (r * y 1) ^ 2 = _
  unfold quadratic
  ring

theorem planarSq_smul (r : ℝ) (y : E) : planarSq (r • y) = r ^ 2 * planarSq y := by
  change (r * y 0) ^ 2 + (r * y 1) ^ 2 = _
  unfold planarSq
  ring

theorem weight_eval (r : ℝ) (y : E) : weight (r • y) = ballEval weightPolynomial (r ^ 2, y) := by
  rw [weight_polynomial, quadratic_smul, radialSq_smul]
  simp only [weightPolynomial, map_add, map_mul, map_pow, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, ContinuousMap.pow_apply, ballEval_poly, ballEval_C, ballEval_X,
    ContinuousMap.one_apply, ContinuousMap.zero_apply, ballCoeff, ContinuousMap.coe_mk]
  ring

theorem distance_eval (r : ℝ) (y : E) :
    squaredDistanceBound (r • y) = r ^ 2 * ballEval distancePolynomial (r ^ 2, y) := by
  simp only [squaredDistanceBound, distancePolynomial, ballEval_poly, ballCoeff, ContinuousMap.coe_mk,
    distanceQuartic, distanceSextic, quadratic_smul, radialSq_smul, planarSq_smul,
    map_add, map_mul, map_pow, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, ballEval_C, ballEval_X]
  ring

theorem coordinate_eval (r : ℝ) (y : E) (i : Fin 3) :
    ballCoordinates (r • y) i = r * ballEval (coordinatePolynomial i) (r ^ 2, y) := by
  change r * y i + (r * y i) * cubicFactor i (r • y) + (r * y i) * quinticFactor i (r • y) = _
  simp only [coordinatePolynomial, ballEval_poly, ballCoeff, ContinuousMap.coe_mk, cubicFactor,
    quinticFactor, quadratic_smul, radialSq_smul, planarSq_smul]
  ring

theorem gradient_eval (r : ℝ) (y : E) (i : Fin 3) :
    axisDeriv i squaredDistanceBound (r • y) = r * ballEval (gradientPolynomial i) (r ^ 2, y) := by
  rw [squaredDistanceBound_derivative]
  change 2 * (r * y i) + quarticDerivative i (r • y) + sexticDerivative i (r • y) + 8 * (r * y i) * radialSq (r • y) ^ 3 = _
  unfold quarticDerivative sexticDerivative
  simp only [gradientPolynomial, ballEval_poly, ballCoeff, ContinuousMap.coe_mk,
    quadratic_smul, radialSq_smul, planarSq_smul, map_add, map_mul, map_pow,
    ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ballEval_C, ballEval_X]
  change 2 * (r * y i) + (r * y i) * _ + (r * y i) * _ + _ = _
  unfold quarticDerivative sexticDerivative
  ring

theorem jacobian_eval (r : ℝ) (y : E) (i j : Fin 3) :
    (fderiv ℝ ballCoordinates (r • y) (axis j) : E) i =
      ballEval (jacobianPolynomial i j) (r ^ 2, y) := by
  rw [ballCoordinates_derivative]
  unfold cubicJacobian quinticJacobian
  simp only [jacobianPolynomial, ballEval_poly, ballCoeff, ContinuousMap.coe_mk, cubicJacobian,
    quinticJacobian, cubicFactor, quinticFactor, quadratic_smul, radialSq_smul, planarSq_smul]
  split <;> simp only [ContinuousMap.one_apply, ContinuousMap.zero_apply] <;>
    change _ + (_ + (r * y i) * (r * y j) * _) +
      (_ + (r * y i) * (r * y j) * _) = _ <;> ring

theorem coordinateSurplus_eval (r : ℝ) (y : E) :
    squaredDistanceBound (r • y) - ‖ballCoordinates (r • y)‖ ^ 2 =
      r ^ 2 * ballEval radialSurplus (r ^ 2, y) := by
  rw [distance_eval, EuclideanSpace.norm_sq_eq]
  simp only [radialSurplus, map_sub, map_add, map_pow, ContinuousMap.sub_apply,
    ContinuousMap.add_apply, ContinuousMap.pow_apply, Real.norm_eq_abs, sq_abs,
    Fin.sum_univ_three, coordinate_eval]
  ring

theorem normGradientSurplus_eval (r : ℝ) (y : E) :
    4 * weight (r • y) ^ 4 * squaredDistanceBound (r • y)
      - ‖fderiv ℝ squaredDistanceBound (r • y)‖ ^ 2 =
      r ^ 2 * ballEval gradientSurplus (r ^ 2, y) := by
  rw [distance_eval, weight_eval, euclidean_dual_sq]
  simp only [gradientSurplus, map_sub, map_add, map_pow, map_mul, ballEval_C,
    ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.pow_apply,
    ContinuousMap.mul_apply, ballFour_apply, Fin.sum_univ_three]
  change _ - (axisDeriv 0 squaredDistanceBound (r • y) ^ 2 +
    axisDeriv 1 squaredDistanceBound (r • y) ^ 2 +
    axisDeriv 2 squaredDistanceBound (r • y) ^ 2) = _
  simp only [gradient_eval]
  ring

theorem determinantSurplus_eval (r : ℝ) (y : E) :
    (fderiv ℝ ballCoordinates (r • y)).det - weight (r • y) ^ 6 =
      ballEval jacobianSurplus (r ^ 2, y) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [weight_eval]
  change LinearMap.det (fderiv ℝ ballCoordinates (r • y)).toLinearMap
    - ballEval weightPolynomial (r ^ 2, y) ^ 6 = _
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hM : LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ ballCoordinates (r • y)).toLinearMap =
      Matrix.of (fun i j => ballEval (jacobianPolynomial i j) (r ^ 2, y)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, ← Module.Basis.equivFun_apply,
      OrthonormalBasis.coe_toBasis_repr, OrthonormalBasis.coe_toBasis]
    change (b.repr (fderiv ℝ ballCoordinates (r • y) (b j))).ofLp i = _
    rw [OrthonormalBasis.repr_apply_apply]
    change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (fderiv ℝ ballCoordinates (r • y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) = _
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simpa [axis] using jacobian_eval r y i j
  rw [hM, ballDet_spec]
  simp only [jacobianSurplus, ballDet, Matrix.of_apply, map_sub, map_mul, map_pow, map_add,
    ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.add_apply]

theorem local_ball_coordinates :
    ∃ ε > 0, ∀ x : E, ‖x‖ < ε →
      ‖ballCoordinates x‖ ^ 2 ≤ squaredDistanceBound x ∧
      ‖fderiv ℝ squaredDistanceBound x‖ ^ 2 ≤ 4 * weight x ^ 4 * squaredDistanceBound x ∧
      (x ≠ 0 → weight x ^ 6 < (fderiv ℝ ballCoordinates x).det) := by
  obtain ⟨a, ha, hA⟩ := ballPolynomial_positive radialSurplus (1 / 1000) (by norm_num)
    (fun n hn y => by simpa [show n ≠ 2 by omega] using radialSurplus_low n (by omega) y)
    (fun y hy => by rw [radialSurplus_low 2 (by decide), if_pos rfl, radialSq_norm, hy]; norm_num)
  obtain ⟨b, hb, hB⟩ := ballPolynomial_positive gradientSurplus (1 / 50) (by norm_num)
    (fun n hn y => by simpa [show n ≠ 2 by omega] using gradientSurplus_low n (by omega) y)
    (fun y hy => by rw [gradientSurplus_low 2 (by decide), if_pos rfl, radialSq_norm, hy]; norm_num)
  obtain ⟨c, hc, hC⟩ := ballPolynomial_positive jacobianSurplus (451 / 27000) (by norm_num)
    (fun n hn y => by simpa [show n ≠ 2 by omega] using jacobianSurplus_low n (by omega) y)
    (fun y hy => by rw [jacobianSurplus_low 2 (by decide), if_pos rfl, radialSq_norm, hy]; norm_num)
  refine ⟨min 1 (min a (min b c)), lt_min (by norm_num) (lt_min ha (lt_min hb hc)), ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    have hg : ‖fderiv ℝ squaredDistanceBound (0 : E)‖ ^ 2 = 0 := by
      rw [euclidean_dual_sq]
      change (∑ i : Fin 3, axisDeriv i squaredDistanceBound 0 ^ 2) = 0
      simp [squaredDistanceBound_derivative, quarticDerivative, sexticDerivative]
    simp [ballCoordinates_zero, squaredDistanceBound_zero, hg]
  · let r := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx0
    have hr1 := (lt_min_iff.mp hx).1
    have hrr : r ^ 2 ≤ r := by
      have H := mul_le_mul_of_nonneg_left hr1.le hr.le
      linarith
    have hs := lt_min_iff.mp (lt_min_iff.mp hx).2
    have hs' := lt_min_iff.mp hs.2
    let y : E := r⁻¹ • x
    have hy : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact inv_mul_cancel₀ (ne_of_gt hr)
    have hxy : r • y = x := by simp [y, smul_smul, ne_of_gt hr]
    have h1 := mul_pos (pow_pos hr 2) (hA (r ^ 2) (pow_pos hr 2) (hrr.trans_lt hs.1) y hy)
    have h2 := mul_pos (pow_pos hr 2) (hB (r ^ 2) (pow_pos hr 2) (hrr.trans_lt hs'.1) y hy)
    have h3 := hC (r ^ 2) (pow_pos hr 2) (hrr.trans_lt hs'.2) y hy
    rw [← coordinateSurplus_eval, hxy] at h1
    rw [← normGradientSurplus_eval, hxy] at h2
    rw [← determinantSurplus_eval, hxy] at h3
    exact ⟨(sub_pos.mp h1).le, (sub_pos.mp h2).le, fun _ => sub_pos.mp h3⟩

end SmallBallScaling
section SmallBallGeometry

open Set Filter
open scoped Topology

noncomputable local instance smallBallBundle :
    Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U.{u} → Type) :=
  ⟨modelMetric.toRiemannianMetric⟩

theorem ballCoordinates_mem_ball {ε r : ℝ} (hr : 0 < r) (hεr : 4 * r < ε)
    (hε : ∀ x : E, ‖x‖ < ε →
      ‖ballCoordinates x‖ ^ 2 ≤ squaredDistanceBound x ∧
      ‖fderiv ℝ squaredDistanceBound x‖ ^ 2 ≤ 4 * weight x ^ 4 * squaredDistanceBound x)
    {x : U.{u}} (hx : riemannianEDist 𝓘(ℝ, E) (ULift.up 0) x < ENNReal.ofReal r) :
    ballCoordinates x.down ∈ Metric.ball (0 : E) r := by
  obtain ⟨γ, h0, h1, hγ, hshort, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hx (show (0 : ℝ) < 1 by norm_num)
  let L := pathELength 𝓘(ℝ, E) γ 0 1
  have hL : L < ENNReal.ofReal r := hshort
  have hLtop : L ≠ ⊤ := ne_of_lt (hL.trans ENNReal.ofReal_lt_top)
  have hLr : L.toReal < r := by
    simpa [ENNReal.toReal_ofReal hr.le] using ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hL
  have hlocal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(γ t).down‖ < ε := by
    have hdist : riemannianEDist 𝓘(ℝ, E) (ULift.up 0) (γ t) ≤ pathELength 𝓘(ℝ, E) γ 0 t :=
      riemannianEDist_le_pathELength hγ.contMDiffOn h0 rfl ht.1
    have hsub := hdist.trans (pathELength_mono (I := 𝓘(ℝ, E)) (γ := γ) le_rfl ht.2)
    have hdown := conformal_down_dist (ULift.up 0) (γ t)
    have hdown' : edist (0 : E) (γ t).down ≤ 4 * ENNReal.ofReal r :=
      hdown.trans (by
        have hle := hsub.trans hL.le
        gcongr)
    rw [edist_comm, edist_dist, dist_zero_right, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)] at hdown'
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * r)).mp hdown').trans_lt hεr
  -- Regularize the square root at the center using half the path's spare length.
  let d := ((r - L.toReal) / 2) ^ 2
  have hd : 0 < d := by
    dsimp [d]
    exact pow_pos (by linarith) _
  let F : E → ℝ := fun y => Real.sqrt (squaredDistanceBound y + d)
  let f : U.{u} → ℝ := F ∘ ULift.down
  have hpos (y : E) : 0 < squaredDistanceBound y + d :=
    add_pos_of_nonneg_of_pos (squaredDistanceBound_nonneg y) hd
  have hF : ContDiff ℝ ∞ F :=
    (squaredDistanceBound_smooth.add contDiff_const).sqrt (fun y => (hpos y).ne')
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f :=
    (contMDiff_iff_contDiff.mpr hF).comp down_smooth
  have hnorm (y : E) (hy : ‖y‖ < ε) : ‖fderiv ℝ F y‖ ≤ weight y ^ 2 := by
    have hder := (squaredDistanceBound_smooth.differentiable (by simp) y).hasFDerivAt.add_const d
    have hder' := (hder.sqrt (hpos y).ne').fderiv
    change fderiv ℝ F y = (1 / (2 * F y)) • fderiv ℝ squaredDistanceBound y at hder'
    rw [hder', norm_smul, Real.norm_eq_abs]
    have hFy : 0 < F y := Real.sqrt_pos_of_pos (hpos y)
    rw [abs_of_pos (by positivity : 0 < 1 / (2 * F y)), one_div, inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * F y)).mpr
    have hsq : F y ^ 2 = squaredDistanceBound y + d := Real.sq_sqrt (hpos y).le
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      ‖fderiv ℝ squaredDistanceBound y‖ ^ 2 ≤ 4 * weight y ^ 4 * squaredDistanceBound y :=
        (hε y hy).2
      _ ≤ 4 * weight y ^ 4 * (squaredDistanceBound y + d) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd.le) (by positivity)
      _ = (weight y ^ 2 * (2 * F y)) ^ 2 := by
        rw [show (weight y ^ 2 * (2 * F y)) ^ 2 = 4 * weight y ^ 4 * (F y ^ 2) by ring, hsq]
  have hpoint (z : U.{u}) (hz : ‖z.down‖ < ε) (v : TangentSpace 𝓘(ℝ, E) z) :
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z v‖ₑ ≤ ‖v‖ₑ := by
    have he := function_mfderiv hf z
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z = fderiv ℝ F z.down at he
    rw [he, ← ofReal_norm, ← ofReal_norm v, tangent_norm_weight]
    apply ENNReal.ofReal_le_ofReal
    let w : TangentSpace 𝓘(ℝ, ℝ) (f z) := fderiv ℝ F z.down (show E from v)
    change ‖w‖ ≤ weight z.down ^ 2 * ‖(show E from v)‖
    have hw : ‖w‖ = ‖(show ℝ from w)‖ := by
      calc
        ‖w‖ = Real.sqrt (inner ℝ (show ℝ from w) (show ℝ from w)) :=
          norm_eq_sqrt_real_inner w
        _ = ‖(show ℝ from w)‖ := (norm_eq_sqrt_real_inner (show ℝ from w)).symm
    rw [hw]
    exact ((fderiv ℝ F z.down).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hnorm z.down hz) (norm_nonneg _))
  have hf1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f := hf.of_le (by simp)
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (f ∘ γ) := hf1.comp hγ
  have hdist : edist (f (ULift.up 0)) (f x) ≤ pathELength 𝓘(ℝ, ℝ) (f ∘ γ) 0 1 := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ))]
    exact riemannianEDist_le_pathELength hc.contMDiffOn
      (congrArg f h0) (congrArg f h1) zero_le_one
  have hlen : pathELength 𝓘(ℝ, ℝ) (f ∘ γ) 0 1 ≤ L := by
    change pathELength 𝓘(ℝ, ℝ) (f ∘ γ) 0 1 ≤ pathELength 𝓘(ℝ, E) γ 0 1
    simp only [pathELength_def]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with t ht
    have hcomp := mfderiv_comp t (hf1.mdifferentiable (by simp) (γ t)) (hγ.mdifferentiable (by simp) t)
    rw [hcomp]
    exact hpoint (γ t) (hlocal t ht) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1)
  have hdistReal : dist (F 0) (F x.down) ≤ L.toReal := by
    have H := hdist.trans hlen
    rw [edist_dist] at H
    simpa [f, ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hLtop H
  have hzero : F 0 = (r - L.toReal) / 2 := by
    dsimp [F, d]
    rw [squaredDistanceBound_zero, zero_add, Real.sqrt_sq (by linarith)]
  have hbound : F x.down < r := by
    rw [Real.dist_eq, abs_le] at hdistReal
    linarith [hdistReal.1]
  have hxlocal : ‖x.down‖ < ε := by simpa [h1] using hlocal 1 (by simp)
  have hnorm' : ‖ballCoordinates x.down‖ ≤ F x.down := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    change _ ≤ (Real.sqrt (squaredDistanceBound x.down + d)) ^ 2
    rw [Real.sq_sqrt (hpos _).le]
    exact (hε _ hxlocal).1.trans (le_add_of_nonneg_right hd.le)
  exact Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hnorm'.trans_lt hbound)

theorem ballCoordinates_hasFDerivAt_zero :
    HasFDerivAt ballCoordinates (ContinuousLinearMap.id ℝ E) 0 := by
  have h := (ballCoordinates_smooth.differentiable (by simp) 0).hasFDerivAt
  have H : (fderiv ℝ ballCoordinates (0 : E)).toLinearMap =
      (ContinuousLinearMap.id ℝ E).toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro j
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    ext i
    change (fderiv ℝ ballCoordinates 0 (axis j) : E) i = (axis j) i
    rw [ballCoordinates_derivative, PiLp.single_apply]
    simp [cubicJacobian, quinticJacobian, cubicFactor, quinticFactor, radialSq, quadratic, planarSq]
  have H' : fderiv ℝ ballCoordinates (0 : E) = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun H v
  rwa [H'] at h

theorem ballCoordinates_locally_injective :
    ∃ ε > 0, InjOn ballCoordinates (Metric.ball (0 : E) ε) := by
  have h : HasStrictFDerivAt ballCoordinates
      (↑(ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) 0 :=
    (ballCoordinates_smooth.contDiffAt (x := (0 : E))).hasStrictFDerivAt'
      ballCoordinates_hasFDerivAt_zero (by simp)
  obtain ⟨ε, hε, hleft⟩ := Metric.eventually_nhds_iff.mp
    (h.eventually_left_inverse (f := ballCoordinates) (f' := ContinuousLinearEquiv.refl ℝ E))
  refine ⟨ε, hε, fun x hx y hy he => ?_⟩
  exact (hleft hx).symm.trans ((congrArg _ he).trans (hleft hy))

theorem conformal_smallBall_volume :
    ∃ r : ℝ, 0 < r ∧
      conformalVolume (@Metric.eball U.{u} (intrinsicMetric modelMetric).toEDist
        (ULift.up 0) (ENNReal.ofReal r)) < volume (Metric.ball (0 : E) r) := by
  obtain ⟨ε, hε, hall⟩ := local_ball_coordinates
  obtain ⟨η, hη, hinj⟩ := ballCoordinates_locally_injective
  let r := min ε η / 8
  have hr : 0 < r := div_pos (lt_min hε hη) (by norm_num)
  have hrε : 4 * r < ε := by
    have H := min_le_left ε η
    dsimp [r]
    linarith
  have hrη : 4 * r < η := by
    have H := min_le_right ε η
    dsimp [r]
    linarith
  let B : Set U.{u} := @Metric.eball U.{u} (intrinsicMetric modelMetric).toEDist
    (ULift.up 0) (ENNReal.ofReal r)
  let A : Set E := (ULift.up : E → U.{u}) ⁻¹' B
  have hA (y : E) : y ∈ A ↔
      riemannianEDist 𝓘(ℝ, E) (ULift.up 0 : U.{u}) (ULift.up y) < ENNReal.ofReal r := by
    change @edist U.{u} (intrinsicMetric modelMetric).toEDist
      (ULift.up y) (ULift.up 0) < ENNReal.ofReal r ↔ _
    rw [@edist_comm U.{u} (intrinsicMetric modelMetric).toPseudoEMetricSpace]
    rfl
  have hsmall (y : E) (hy : y ∈ A) : ‖y‖ < min ε η := by
    have H := conformal_down_dist (ULift.up 0 : U.{u}) (ULift.up y)
    change edist (0 : E) y ≤ 4 * riemannianEDist 𝓘(ℝ, E) (ULift.up 0 : U.{u}) (ULift.up y) at H
    have H' : edist (0 : E) y ≤ 4 * ENNReal.ofReal r := H.trans (by
      have hh := ((hA y).mp hy).le
      gcongr)
    rw [edist_comm, edist_dist, dist_zero_right, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)] at H'
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * r)).mp H').trans_lt (lt_min hrε hrη)
  have hBopen : IsOpen B := @Metric.isOpen_eball U.{u} (intrinsicMetric modelMetric).toPseudoEMetricSpace _ _
  have hAopen : IsOpen A := hBopen.preimage continuous_uliftUp
  have hA0 : 0 ∈ A := by
    change @edist U.{u} (intrinsicMetric modelMetric).toEDist (ULift.up 0) (ULift.up 0) < _
    rw [@edist_self U.{u} (intrinsicMetric modelMetric).toPseudoEMetricSpace]
    exact ENNReal.ofReal_pos.mpr hr
  have himg : ballCoordinates '' A ⊆ Metric.ball (0 : E) r := by
    rintro z ⟨y, hy, rfl⟩
    exact ballCoordinates_mem_ball hr hrε (fun x hx => ⟨(hall x hx).1, (hall x hx).2.1⟩) ((hA y).mp hy)
  have hAinj : InjOn ballCoordinates A := hinj.mono fun y hy =>
    Metric.mem_ball.mpr (by simpa only [dist_zero_right] using (lt_min_iff.mp (hsmall y hy)).2)
  have hchange :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure E) hAopen.measurableSet
      (fun y _ => ((ballCoordinates_smooth.differentiable (by simp) y).hasFDerivAt).hasFDerivWithinAt)
      hAinj (fun _ => 1)
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at hchange
  have hle : (∫⁻ y in A, ENNReal.ofReal |(fderiv ℝ ballCoordinates y).det|) ≤
      volume (Metric.ball (0 : E) r) := by
    rw [← hchange]
    exact measure_mono himg
  have hmu : (volume : Measure E).restrict A ≠ 0 := by
    intro H
    have H' := congrArg (fun μ : Measure E => μ Set.univ) H
    have hz : (volume : Measure E) A = 0 := by simpa using H'
    exact (hAopen.measure_pos volume ⟨0, hA0⟩).ne' hz
  let a : E → ℝ≥0∞ := fun y => ENNReal.ofReal (weight y ^ 6)
  let b : E → ℝ≥0∞ := fun y => ENNReal.ofReal |(fderiv ℝ ballCoordinates y).det|
  have hne0 : ∀ᵐ y : E ∂((volume : Measure E).restrict A), y ≠ 0 := by
    rw [ae_iff]
    change (volume : Measure E).restrict A {y | ¬ y ≠ 0} = 0
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  have hlt : ∀ᵐ y ∂((volume : Measure E).restrict A), a y < b y := by
    filter_upwards [ae_restrict_mem hAopen.measurableSet, hne0] with y hy hy0
    have hd := (hall y ((lt_min_iff.mp (hsmall y hy)).1)).2.2 hy0
    have hp : 0 ≤ weight y ^ 6 := by positivity
    change ENNReal.ofReal (weight y ^ 6) < ENNReal.ofReal |(fderiv ℝ ballCoordinates y).det|
    exact (ENNReal.ofReal_lt_ofReal_iff (hp.trans_lt (hd.trans_le (le_abs_self _)))).mpr
      (hd.trans_le (le_abs_self _))
  have hbm : Measurable b := by
    have hcd := ballCoordinates_smooth.continuous_fderiv (by simp)
    exact (ENNReal.continuous_ofReal.comp (ContinuousLinearMap.continuous_det.comp hcd).abs).measurable
  have hai : (∫⁻ y in A, a y) ≠ ⊤ :=
    ne_of_lt ((lintegral_mono_ae (hlt.mono fun _ h => h.le)).trans_lt (hle.trans_lt measure_ball_lt_top))
  have hstrict := lintegral_strict_mono hmu hbm.aemeasurable hai hlt
  refine ⟨r, hr, ?_⟩
  change conformalVolume B < _
  have hup : Measurable (ULift.up : E → U.{u}) := MeasurableEquiv.ulift.symm.measurable
  rw [conformalVolume, Measure.map_apply hup hBopen.measurableSet,
    coordinateVolume, withDensity_apply _ hAopen.measurableSet]
  exact hstrict.trans_le hle

end SmallBallGeometry
def ConformalGeometry : Prop :=
  @CompleteSpace U.{u} (intrinsicMetric modelMetric).toUniformSpace ∧
    ∃ r : ℝ, 0 < r ∧
      conformalVolume (@Metric.eball U.{u} (intrinsicMetric modelMetric).toEDist
        (ULift.up 0) (ENNReal.ofReal r)) < volume (Metric.ball (0 : E) r)

def ConformalWitness (C : ℝ) : Prop :=
  ∃ (M : Type u) (metric : EMetricSpace M),
    letI := metric
    ∃ (_ : SecondCountableTopology M) (charted : ChartedSpace E M),
      letI := charted
      ∃ (smooth : IsManifold 𝓘(ℝ, E) ∞ M) (_ : CompleteSpace M)
          (_ : NoncompactSpace M) (measurable : MeasurableSpace M),
        letI := smooth
        letI := measurable
        ∃ (_ : BorelSpace M)
            (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
              (TangentSpace 𝓘(ℝ, E) : M → Type)),
          letI : Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type) :=
            ⟨g.toRiemannianMetric⟩
          ∃ (_ : IsRiemannianManifold 𝓘(ℝ, E) M) (dv : Measure M),
            S_mo_396410.HasRiemannianVolume g dv ∧
            S_mo_396410.SobolevInequality 3 C dv
              (fun f => ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f)
              (S_mo_396410.gradientNormSquared g) ∧
            ∃ (x : M) (r : ℝ), 0 < r ∧
              dv (Metric.eball x (ENNReal.ofReal r)) < volume (Metric.ball (0 : E) r)

theorem witness_of_geometry (henergy : ConformalEnergy)
    (hgeom : ConformalGeometry.{u}) {C : ℝ} (hC : 0 < C)
    (he : S_mo_396410.EuclideanSobolevInequality 3 C) : ConformalWitness.{u} C := by
  obtain ⟨hc, r, hr, hball⟩ := hgeom
  have hins : SecondCountableTopology U.{u} := Homeomorph.ulift.secondCountableTopology
  refine ⟨U.{u}, intrinsicMetric modelMetric, hins, conformalCharted, conformalSmooth,
    hc, ?_, (inferInstance : MeasurableSpace U.{u}), ULift.instBorelSpace,
    modelMetric, intrinsicMetric_property modelMetric,
    conformalVolume, conformalVolume_property modelMetric (fun _ _ _ => rfl),
    conformal_sobolev modelMetric (fun _ _ _ => rfl) henergy hC.le he,
    ULift.up 0, r, hr, hball⟩
  exact RealNormedSpace.noncompactSpace (ULift.{u} E)

theorem disproof_of_witness
    (hC : ∃ C : ℝ, 0 < C ∧ IsLeast {d | S_mo_396410.EuclideanSobolevInequality 3 d} C)
    (hw : ∀ C, 0 < C → S_mo_396410.EuclideanSobolevInequality 3 C → ConformalWitness.{u} C) :
    ¬ (type_of% @OMA.S_mo_396410.main.{u}) := by
  rintro h
  obtain ⟨C, hpos, hleast⟩ := hC
  obtain ⟨M, metric, second, charted, smooth, complete, noncompact, measurable, borel,
    g, riem, dv, hvol, hsob, x, r, hr, hlt⟩ := hw C hpos hleast.1
  exact hlt.not_ge (@h 3 (by decide) M metric second charted smooth complete noncompact
    measurable borel g riem dv hvol C hpos hleast hsob x r hr)

end OMA.Mo396410

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396410.main) := by
  apply OMA.Mo396410.disproof_of_witness
  · exact OMA.Mo396410.least_euclidean OMA.Mo396410.euclidean_admissible
  · suffices hg : OMA.Mo396410.ConformalGeometry by
      exact fun _ => OMA.Mo396410.witness_of_geometry
        OMA.Mo396410.conformalEnergy_proof hg
    refine ⟨OMA.Mo396410.conformal_complete, ?_⟩
    exact OMA.Mo396410.conformal_smallBall_volume
