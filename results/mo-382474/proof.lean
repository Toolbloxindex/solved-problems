-- sprint: S64
import OMAStatements.S_mo_382474
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.Basic

open OMA.S_mo_382474 MeasureTheory

abbrev Test := SchwartzMap Space ℝ

noncomputable def testDeriv (i : Fin 3) : Test →L[ℝ] Test :=
  (SchwartzMap.evalCLM ℝ Space ℝ (EuclideanSpace.single i 1)).comp
    (SchwartzMap.fderivCLM ℝ Space ℝ)

private noncomputable def transpose (A : Test →L[ℝ] Test) :
    ScalarDistribution →ₗ[ℝ] ScalarDistribution where
  toFun T := -T.comp A
  map_add' T R := by ext x; simp [ContinuousLinearMap.comp_apply, add_comm]
  map_smul' c T := by ext x; simp [ContinuousLinearMap.comp_apply, smul_neg]

private theorem transpose_apply (A : Test →L[ℝ] Test) (T : ScalarDistribution) (φ : Test) :
    transpose A T φ = -T (A φ) := rfl

private noncomputable def d (i : Fin 3) : ScalarDistribution →ₗ[ℝ] ScalarDistribution :=
  transpose (testDeriv i)

private theorem symmetry_of_curl_zero (f : VectorDistribution) (h : curl f = 0) :
    ∀ i j : Fin 3, d i (f j) = d j (f i) := by
  have h12 := congrFun h (0 : Fin 3)
  have h20 := congrFun h (1 : Fin 3)
  have h01 := congrFun h (2 : Fin 3)
  change d 1 (f 2) - d 2 (f 1) = 0 at h12
  change d 2 (f 0) - d 0 (f 2) = 0 at h20
  change d 0 (f 1) - d 1 (f 0) = 0 at h01
  intro i j
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact sub_eq_zero.mp h12
    | exact (sub_eq_zero.mp h12).symm
    | exact sub_eq_zero.mp h20
    | exact (sub_eq_zero.mp h20).symm
    | exact sub_eq_zero.mp h01
    | exact (sub_eq_zero.mp h01).symm

-- This is the radial fundamental theorem of calculus used by the compact part of a Fourier
-- construction. The space in the codomain can be real or complex.
theorem radial_ftc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : SchwartzMap Space F) (x : Space) :
    (∫ t in (0 : ℝ)..1, φ (t • x) + t • ((fderiv ℝ (⇑φ) (t • x)) x)) = φ x := by
  let g (t : ℝ) := t • φ (t • x)
  have hg (t : ℝ) : HasDerivAt g (φ (t • x) + t • ((fderiv ℝ (⇑φ) (t • x)) x)) t := by
    have hg₁ : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have hg₂ := ((φ.differentiable (t • x)).hasFDerivAt.comp_hasDerivAt t hg₁)
    have hp := (hasDerivAt_id t).smul hg₂
    change HasDerivAt g (t • ((fderiv ℝ (⇑φ) (t • x)) x) + (1 : ℝ) • φ (t • x)) t at hp
    simpa only [one_smul, add_comm] using hp
  have hφ : Continuous fun t : ℝ => φ (t • x) :=
    φ.continuous.comp (continuous_id.smul continuous_const)
  have hd : Continuous fun t : ℝ => (fderiv ℝ (⇑φ) (t • x)) x :=
    (SchwartzMap.evalCLM ℝ Space F x
      (SchwartzMap.fderivCLM ℝ Space F φ)).continuous.comp
        (continuous_id.smul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    ((hφ.add (continuous_id.smul hd)).intervalIntegrable 0 1)]
  simp [g]

-- Algebraic part of the Fourier-side construction. For a test operator A_i defined by
-- cut-off radial integration and far-field division, B and C_i are the two product-rule terms.
theorem from_radial_test_operators {𝕜 V ι : Type*}
    [NontriviallyNormedField 𝕜] [TopologicalSpace V] [AddCommGroup V] [Module 𝕜 V]
    [ContinuousAdd V] [ContinuousSMul 𝕜 V] [Fintype ι] [DecidableEq ι]
    (M A C : ι → V →L[𝕜] V) (B : V →L[𝕜] V)
    (productRule : ∀ i j φ, A i (M j φ) = (if i = j then B φ else 0) + M j (C i φ))
    (resolution : ∀ φ, B φ + ∑ i, M i (C i φ) = φ)
    (f : ι → V →L[𝕜] 𝕜) (closed : ∀ i j φ, f i (M j φ) = f j (M i φ)) :
    ∃ U : V →L[𝕜] 𝕜, ∀ j φ, U (M j φ) = f j φ := by
  refine ⟨∑ i, (f i).comp (A i), fun j φ => ?_⟩
  simp only [sum_apply, ContinuousLinearMap.comp_apply, productRule, map_add]
  rw [Finset.sum_add_distrib]
  have hfirst : (∑ i, f i (if i = j then B φ else 0)) = f j (B φ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  rw [hfirst]
  simp_rw [closed _ j]
  rw [← map_sum, ← map_add, resolution]

open scoped Topology ContDiff

noncomputable def radialAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (φ : SchwartzMap Space F) (x : Space) : F :=
  ∫ t in (0 : ℝ)..1, (t ^ m) • φ (t • x)

private theorem norm_fderiv_le_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : SchwartzMap Space F) (x : Space) :
    ‖fderiv ℝ (⇑φ) x‖ ≤ SchwartzMap.seminorm ℝ 0 1 φ := by
  simpa only [pow_zero, one_mul, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
    using SchwartzMap.le_seminorm ℝ 0 1 φ x

theorem hasFDerivAt_radialAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (m : ℕ) (φ : SchwartzMap Space F) (x : Space) :
    HasFDerivAt (radialAverage m φ)
      (radialAverage (m + 1) (SchwartzMap.fderivCLM ℝ Space F φ) x) x := by
  have hc (z : Space) (k : ℕ) : Continuous (fun t : ℝ => (t ^ k) • φ (t • z)) :=
    (continuous_id.pow k).smul (φ.continuous.comp (continuous_id.smul continuous_const))
  have hd (z : Space) : Continuous
      (fun t : ℝ => t ^ (m + 1) • fderiv ℝ (⇑φ) (t • z)) :=
    (continuous_id.pow (m + 1)).smul
      ((SchwartzMap.fderivCLM ℝ Space F φ).continuous.comp
        (continuous_id.smul continuous_const))
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z t => (t ^ m) • φ (t • z))
    (F' := fun z t => (t ^ (m + 1)) • fderiv ℝ (⇑φ) (t • z))
    (s := Set.univ) (bound := fun _ => SchwartzMap.seminorm ℝ 0 1 φ)
    Filter.univ_mem (Filter.Eventually.of_forall fun z => (hc z m).aestronglyMeasurable)
    ((hc x m).intervalIntegrable 0 1) (hd x).aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable 0 1) ?_
  · filter_upwards with t ht z _
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hpow : ‖t ^ (m + 1)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1.le _)]
      exact pow_le_one₀ ht.1.le ht.2
    rw [norm_smul]
    exact (mul_le_mul hpow (norm_fderiv_le_schwartz φ (t • z)) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · filter_upwards with t _ z _
    have ht := (hasFDerivAt_id (𝕜 := ℝ) z).const_smul t
    have hφ := (φ.differentiable (t • z)).hasFDerivAt.comp z ht
    convert hφ.const_smul (t ^ m) using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro y
    change t ^ (m + 1) • (fderiv ℝ (⇑φ) (t • z)) y =
      t ^ m • (fderiv ℝ (⇑φ) (t • z)) (t • y)
    rw [map_smul, smul_smul, pow_succ]

theorem fderiv_radialAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (m : ℕ) (φ : SchwartzMap Space F) :
    fderiv ℝ (radialAverage m φ) =
      radialAverage (m + 1) (SchwartzMap.fderivCLM ℝ Space F φ) :=
  funext fun x => (hasFDerivAt_radialAverage m φ x).fderiv

theorem contDiff_radialAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (m : ℕ) (φ : SchwartzMap Space F) :
    ContDiff ℝ ∞ (radialAverage m φ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F m with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_radialAverage m φ x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_radialAverage m φ x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [fderiv_radialAverage]
      exact ih _ _

theorem norm_iteratedFDeriv_radialAverage_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (n m : ℕ) (φ : SchwartzMap Space F) (x : Space) :
    ‖iteratedFDeriv ℝ n (radialAverage m φ) x‖ ≤ SchwartzMap.seminorm ℝ 0 n φ := by
  induction n generalizing F m with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    unfold radialAverage
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (f := fun t => (t ^ m) • φ (t • x))
      (C := SchwartzMap.seminorm ℝ 0 0 φ) (by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hpow : ‖t ^ m‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1.le _)]
          exact pow_le_one₀ ht.1.le ht.2
        have hφ : ‖φ (t • x)‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
          simpa using SchwartzMap.le_seminorm ℝ 0 0 φ (t • x)
        rw [norm_smul]
        exact (mul_le_mul hpow hφ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    simpa using h
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_radialAverage]
    refine (ih (m + 1) (SchwartzMap.fderivCLM ℝ Space F φ)).trans ?_
    apply SchwartzMap.seminorm_le_bound ℝ 0 n _ (by positivity)
    intro z
    change ‖z‖ ^ 0 * ‖iteratedFDeriv ℝ n (fderiv ℝ (⇑φ)) z‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv]
    exact SchwartzMap.le_seminorm ℝ 0 (n + 1) φ z

theorem radialAverage_temperate (m : ℕ) (φ : SchwartzMap Space ℝ) :
    (radialAverage m φ).HasTemperateGrowth := by
  refine ⟨contDiff_radialAverage m φ, fun n => ⟨0, SchwartzMap.seminorm ℝ 0 n φ, fun x => ?_⟩⟩
  simpa using norm_iteratedFDeriv_radialAverage_le n m φ x

private theorem radial_integrand_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (φ : SchwartzMap Space F) (x : Space) :
    Continuous (fun t : ℝ => (t ^ m) • φ (t • x)) :=
  (continuous_id.pow m).smul (φ.continuous.comp (continuous_id.smul continuous_const))

set_option maxHeartbeats 1500000 in
noncomputable def cutRadialAverage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (m : ℕ) (χ : SchwartzMap Space ℝ) :
    SchwartzMap Space F →L[ℝ] SchwartzMap Space F := by
  refine SchwartzMap.mkCLM (fun φ x => χ x • radialAverage m φ x) ?_ ?_ ?_ ?_
  · intro f g x
    simp only [radialAverage, SchwartzMap.add_apply, smul_add]
    rw [intervalIntegral.integral_add ((radial_integrand_continuous m f x).intervalIntegrable 0 1)
      ((radial_integrand_continuous m g x).intervalIntegrable 0 1), smul_add]
  · intro c f x
    simp only [radialAverage, SchwartzMap.smul_apply, smul_comm _ c]
    rw [intervalIntegral.integral_smul, smul_comm]
    rfl
  · intro f
    exact (χ.smooth ⊤).smul (contDiff_radialAverage m f)
  · rintro ⟨k, n⟩
    let s : Finset (ℕ × ℕ) := (Finset.range (n + 1)).image (fun i => (0, i))
    let C : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * SchwartzMap.seminorm ℝ k i χ
    refine ⟨s, C, by positivity, fun φ x => ?_⟩
    let p : ℝ := s.sup (schwartzSeminormFamily ℝ Space F) φ
    have hp (j : ℕ) (hj : j ≤ n) : SchwartzMap.seminorm ℝ 0 j φ ≤ p := by
      exact (Finset.le_sup (f := schwartzSeminormFamily ℝ Space F)
        (b := (0, j)) (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)) φ
    calc
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => χ x • radialAverage m φ x) x‖
          ≤ ‖x‖ ^ k * (∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑χ) x‖ *
                ‖iteratedFDeriv ℝ (n - i) (radialAverage m φ) x‖) := by
          gcongr
          exact norm_iteratedFDeriv_smul_le (N := ∞) (χ.smooth ⊤)
            (contDiff_radialAverage m φ) x (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))
      _ = ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * (‖x‖ ^ k * ‖iteratedFDeriv ℝ i (⇑χ) x‖) *
                ‖iteratedFDeriv ℝ (n - i) (radialAverage m φ) x‖ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ ≤ ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * SchwartzMap.seminorm ℝ k i χ * p := by
          apply Finset.sum_le_sum
          intro i _
          gcongr
          · exact SchwartzMap.le_seminorm ℝ k i χ x
          · exact (norm_iteratedFDeriv_radialAverage_le (n - i) m φ x).trans (hp _ (Nat.sub_le ..))
      _ = C * p := Finset.sum_mul .. |>.symm

private noncomputable def h : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private theorem h_zero : h 0 = 1 := by
  apply h.one_of_mem_closedBall
  simp [h]

private theorem h_vanish (u : ℝ) (hu : 2 < u) : h u = 0 := by
  by_contra hn
  have hm : u ∈ Function.support (⇑h) := hn
  rw [h.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hm
  exact (not_lt_of_ge hu.le) hm

private theorem h_deriv_vanish (u : ℝ) (hu : 2 < u) : deriv (⇑h) u = 0 := by
  have he : (⇑h) =ᶠ[nhds u] fun _ => 0 :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds (show u ∈ Set.Ioi (2 : ℝ) from hu))
      fun v hv => h_vanish v hv
  rw [Filter.EventuallyEq.deriv_eq he, deriv_const]

private theorem compact_of_normSq_aux (a : ℝ → ℝ) (ha : ∀ t > 2, a t = 0) :
    HasCompactSupport (fun x : Space => a (‖x‖ ^ 2)) := by
  apply (isCompact_closedBall (0 : Space) 2).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hbig
  exact hx (ha _ (by nlinarith [sq_nonneg (‖x‖ - 2)]))

private noncomputable def χ : Test :=
  (compact_of_normSq_aux h h_vanish).toSchwartzMap
    (h.contDiff.comp (Function.hasTemperateGrowth_norm_sq Space).1)

private noncomputable def η : Test :=
  (compact_of_normSq_aux (deriv (⇑h)) h_deriv_vanish).toSchwartzMap
    ((contDiff_infty_iff_deriv.mp h.contDiff).2.comp (Function.hasTemperateGrowth_norm_sq Space).1)

private noncomputable def tailWeight (x : Space) : ℝ := -2 * radialAverage 1 η x

private theorem tailWeight_temperate : tailWeight.HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const (-2 : ℝ)).mul (radialAverage_temperate 1 η)

private theorem tailWeight_identity (x : Space) : ‖x‖ ^ 2 * tailWeight x = 1 - χ x := by
  let c : ℝ := ‖x‖ ^ 2
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => h (s ^ 2 * c))
      (deriv (⇑h) (t ^ 2 * c) * ((2 * t) * c)) t := by
    refine (((h.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt).comp t ?_
    simpa using ((hasDerivAt_id t).pow 2).mul_const c
  have hcont : Continuous fun t : ℝ => deriv (⇑h) (t ^ 2 * c) * ((2 * t) * c) := by
    have hc := (contDiff_infty_iff_deriv.mp h.contDiff).2.continuous
    exact (hc.comp ((continuous_id.pow 2).mul continuous_const)).mul
      ((continuous_const.mul continuous_id).mul continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable 0 1)
  simp only [one_pow, one_mul, zero_pow (by decide : 2 ≠ 0), zero_mul, h_zero] at he
  have hi : (∫ t in (0 : ℝ)..1, deriv (⇑h) (t ^ 2 * c) * ((2 * t) * c)) =
      (2 * c) * radialAverage 1 η x := by
    unfold radialAverage
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    change _ = (2 * c) * (t ^ 1 * deriv (⇑h) (‖t • x‖ ^ 2))
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [c, pow_one]
    ring
  change c * (-2 * radialAverage 1 η x) = 1 - h c
  rw [hi] at he
  linarith

private noncomputable def basisVec (i : Fin 3) : Space := EuclideanSpace.single i 1

private noncomputable def coord (i : Fin 3) : Space →L[ℝ] ℝ :=
  (innerSL ℝ).flip (basisVec i)

private theorem coord_apply (i : Fin 3) (x : Space) : coord i x = x i := by
  change inner ℝ x (EuclideanSpace.single i 1) = _
  simp [EuclideanSpace.inner_single_right]

private theorem coord_basisVec (i j : Fin 3) :
    coord j (basisVec i) = if i = j then 1 else 0 := by
  rw [coord_apply]
  simp [basisVec, EuclideanSpace.single_apply, eq_comm]

private theorem sum_coord_basisVec (x : Space) : ∑ i, coord i x • basisVec i = x := by
  ext j
  change (∑ i, coord i x • basisVec i) j = x j
  rw [← coord_apply j, ← coord_apply j, map_sum]
  simp only [map_smul, smul_eq_mul, coord_basisVec, mul_ite, mul_one, mul_zero]
  simp

private theorem sum_coord_sq (x : Space) : ∑ i, coord i x * coord i x = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [coord_apply, Real.norm_eq_abs, sq_abs, pow_two]

private noncomputable def complexDeriv (i : Fin 3) :
    SchwartzMap Space ℂ →L[ℝ] SchwartzMap Space ℂ :=
  (SchwartzMap.evalCLM ℝ Space ℂ (basisVec i)).comp
    (SchwartzMap.fderivCLM ℝ Space ℂ)

private noncomputable def M (i : Fin 3) : SchwartzMap Space ℂ →L[ℝ] SchwartzMap Space ℂ :=
  SchwartzMap.smulLeftCLM ℂ (coord i)

private theorem M_apply (i : Fin 3) (φ : SchwartzMap Space ℂ) (x : Space) :
    M i φ x = coord i x • φ x :=
  SchwartzMap.smulLeftCLM_apply_apply (coord i).hasTemperateGrowth φ x

private noncomputable def far (i : Fin 3) : SchwartzMap Space ℂ →L[ℝ] SchwartzMap Space ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x => tailWeight x * coord i x)

private theorem far_apply (i : Fin 3) (φ : SchwartzMap Space ℂ) (x : Space) :
    far i φ x = (tailWeight x * coord i x) • φ x :=
  SchwartzMap.smulLeftCLM_apply_apply
    (tailWeight_temperate.mul (coord i).hasTemperateGrowth) φ x

private noncomputable def A (i : Fin 3) : SchwartzMap Space ℂ →L[ℝ] SchwartzMap Space ℂ :=
  (cutRadialAverage 0 χ).comp (complexDeriv i) + far i

private noncomputable def C (i : Fin 3) : SchwartzMap Space ℂ →L[ℝ] SchwartzMap Space ℂ :=
  (cutRadialAverage 1 χ).comp (complexDeriv i) + far i

private noncomputable def B : SchwartzMap Space ℂ →L[ℝ] SchwartzMap Space ℂ :=
  cutRadialAverage 0 χ

private theorem complexDeriv_mul (i j : Fin 3) (φ : SchwartzMap Space ℂ) (x : Space) :
    complexDeriv i (M j φ) x =
      (if i = j then φ x else 0) + coord j x • complexDeriv i φ x := by
  have he : ⇑(M j φ) = fun z => coord j z • φ z := funext (M_apply j φ)
  change fderiv ℝ (⇑(M j φ)) x (basisVec i) = _
  rw [he, fderiv_fun_smul (coord j).differentiableAt (φ.differentiable x)]
  simp [complexDeriv, coord_basisVec, add_comm, apply_ite]

set_option maxHeartbeats 1500000 in
private theorem productRule (i j : Fin 3) (φ : SchwartzMap Space ℂ) :
    A i (M j φ) = (if i = j then B φ else 0) + M j (C i φ) := by
  ext x
  have he : ∀ t : ℝ, (complexDeriv i (M j φ)) (t • x) =
      (if i = j then φ (t • x) else 0) + coord j x • (t • complexDeriv i φ (t • x)) := by
    intro t
    rw [complexDeriv_mul, (coord j).map_smul]
    change _ + (t * coord j x) • _ = _
    rw [mul_comm t, mul_smul]
  have hi : IntervalIntegrable (fun t : ℝ => if i = j then φ (t • x) else 0)
      MeasureTheory.volume 0 1 := by
    split_ifs
    · exact (φ.continuous.comp (continuous_id.smul continuous_const)).intervalIntegrable 0 1
    · exact intervalIntegrable_const
  have hc : Continuous (fun t : ℝ => t • complexDeriv i φ (t • x)) := by
    simpa only [pow_one] using radial_integrand_continuous 1 (complexDeriv i φ) x
  have hj : IntervalIntegrable (fun t : ℝ => coord j x • (t • complexDeriv i φ (t • x)))
      MeasureTheory.volume 0 1 :=
    (continuous_const (y := coord j x) |>.smul hc).intervalIntegrable 0 1
  have hsplit : radialAverage 0 (complexDeriv i (M j φ)) x =
      (if i = j then radialAverage 0 φ x else 0) +
        coord j x • radialAverage 1 (complexDeriv i φ) x := by
    simp only [radialAverage, pow_zero, pow_one, one_smul, he]
    rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_smul]
    split_ifs <;> simp
  change χ x • radialAverage 0 (complexDeriv i (M j φ)) x + far i (M j φ) x =
    (if i = j then B φ else 0) x + M j (C i φ) x
  rw [hsplit, far_apply, M_apply, M_apply]
  change χ x • ((if i = j then radialAverage 0 φ x else 0) +
      coord j x • radialAverage 1 (complexDeriv i φ) x) +
      (tailWeight x * coord i x) • (coord j x • φ x) =
    (if i = j then B φ else 0) x +
      coord j x • (χ x • radialAverage 1 (complexDeriv i φ) x + far i φ x)
  rw [far_apply]
  have hb : (if i = j then B φ else 0) x =
      χ x • (if i = j then radialAverage 0 φ x else 0) := by
    split_ifs
    · rfl
    · simp
  rw [hb]
  simp only [smul_add,
    smul_comm (χ x) (coord j x), smul_comm (tailWeight x * coord i x) (coord j x)]
  abel

set_option maxHeartbeats 1500000 in
private theorem resolution (φ : SchwartzMap Space ℂ) : B φ + ∑ i, M i (C i φ) = φ := by
  ext x
  simp only [add_apply, sum_apply, M_apply]
  change χ x • radialAverage 0 φ x +
    ∑ i, coord i x • (χ x • radialAverage 1 (complexDeriv i φ) x + far i φ x) = φ x
  simp only [smul_add, far_apply, Finset.sum_add_distrib]
  have hnear : (∑ i, coord i x • (χ x • radialAverage 1 (complexDeriv i φ) x)) =
      χ x • ∫ t in (0 : ℝ)..1, t • fderiv ℝ (⇑φ) (t • x) x := by
    have hi (i : Fin 3) : Continuous (fun t : ℝ => t • complexDeriv i φ (t • x)) := by
      simpa only [pow_one] using radial_integrand_continuous 1 (complexDeriv i φ) x
    calc
      _ = χ x • ∑ i, coord i x • radialAverage 1 (complexDeriv i φ) x := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm (coord i x) (χ x) _
      _ = χ x • ∑ i, ∫ t in (0 : ℝ)..1, coord i x • (t • complexDeriv i φ (t • x)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp only [radialAverage, pow_one, intervalIntegral.integral_smul]
      _ = _ := by
        congr 1
        rw [← intervalIntegral.integral_finsetSum]
        · apply congrArg (fun g : ℝ → ℂ => ∫ t in (0 : ℝ)..1, g t)
          funext t
          calc
            _ = t • ∑ i, coord i x • complexDeriv i φ (t • x) := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ => smul_comm (coord i x) t _
            _ = _ := by
              congr 1
              symm
              conv_lhs => arg 2; rw [← sum_coord_basisVec x]
              simp only [map_sum, map_smul]
              rfl
        · intro i _
          exact (continuous_const (y := coord i x) |>.smul (hi i)).intervalIntegrable 0 1
  have hfar : (∑ i, coord i x • ((tailWeight x * coord i x) • φ x)) =
      (1 - χ x) • φ x := by
    simp_rw [smul_smul, show ∀ i, coord i x * (tailWeight x * coord i x) =
      (coord i x * coord i x) * tailWeight x from fun i => by ring, ← Finset.sum_smul,
      ← Finset.sum_mul, sum_coord_sq, tailWeight_identity]
  rw [hnear, hfar, ← add_assoc, ← smul_add]
  have hcombine : radialAverage 0 φ x + (∫ t in (0 : ℝ)..1, t • fderiv ℝ (⇑φ) (t • x) x) = φ x := by
    simp only [radialAverage, pow_zero, one_smul]
    rw [← intervalIntegral.integral_add]
    · exact radial_ftc φ x
    · exact (φ.continuous.comp (continuous_id.smul continuous_const)).intervalIntegrable 0 1
    · exact (continuous_id.smul ((SchwartzMap.evalCLM ℝ Space ℂ x
        (SchwartzMap.fderivCLM ℝ Space ℂ φ)).continuous.comp
          (continuous_id.smul continuous_const))).intervalIntegrable 0 1
  rw [hcombine, ← add_smul]
  simp

open scoped FourierTransform LineDeriv

private abbrev ComplexTest := SchwartzMap Space ℂ

private noncomputable def takeReal : ComplexTest →L[ℝ] Test :=
  SchwartzMap.postcompCLM Complex.reCLM

private noncomputable def includeReal : Test →L[ℝ] ComplexTest :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

private theorem takeReal_includeReal (φ : Test) : takeReal (includeReal φ) = φ := by
  ext x
  exact Complex.ofReal_re (φ x)

private theorem postcomp_direction (i : Fin 3) {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (φ : SchwartzMap Space F) (x : Space) :
    fderiv ℝ (⇑(SchwartzMap.postcompCLM L φ)) x (basisVec i) =
      L ((fderiv ℝ (⇑φ) x) (basisVec i)) := by
  change fderiv ℝ (L ∘ ⇑φ) x (basisVec i) = _
  exact congrArg (fun D : Space →L[ℝ] G => D (basisVec i))
    (L.hasFDerivAt.comp x (φ.differentiable x).hasFDerivAt).fderiv

private theorem takeReal_deriv (i : Fin 3) (ψ : ComplexTest) :
    takeReal (complexDeriv i ψ) = testDeriv i (takeReal ψ) := by
  ext x
  exact (postcomp_direction i Complex.reCLM ψ x).symm

private theorem includeReal_deriv (i : Fin 3) (φ : Test) :
    includeReal (testDeriv i φ) = complexDeriv i (includeReal φ) := by
  ext x
  exact (postcomp_direction i Complex.ofRealCLM φ x).symm

private noncomputable def FT : ComplexTest ≃L[ℝ] ComplexTest :=
  FourierTransform.fourierCLE ℝ ComplexTest

private noncomputable def a : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem a_ne_zero : a ≠ 0 := by
  unfold a
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem M_complex_smul (j : Fin 3) (z : ℂ) (ψ : ComplexTest) :
    M j (z • ψ) = z • M j ψ := by
  ext x
  rw [M_apply]
  change coord j x • (z • ψ x) = z • M j ψ x
  rw [M_apply, smul_comm]

private theorem FT_deriv (j : Fin 3) (ψ : ComplexTest) :
    FT (complexDeriv j ψ) = a • M j (FT ψ) := by
  change 𝓕 (∂_{basisVec j} ψ) = _
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  rfl

private theorem inverse_mult (j : Fin 3) (ψ : ComplexTest) :
    FT.symm (M j ψ) = complexDeriv j (FT.symm (a⁻¹ • ψ)) := by
  apply FT.injective
  rw [FT.apply_symm_apply, FT_deriv, FT.apply_symm_apply, M_complex_smul,
    smul_smul, mul_inv_cancel₀ a_ne_zero, one_smul]

private noncomputable def inverseScale : ComplexTest →L[ℝ] ComplexTest :=
  (a⁻¹ • ContinuousLinearMap.id ℂ ComplexTest).restrictScalars ℝ

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_382474.main := by
  intro f h
  have hsym := symmetry_of_curl_zero f h
  let G (j : Fin 3) : ComplexTest →L[ℝ] ℝ :=
    (f j).comp (takeReal.comp FT.symm.toContinuousLinearMap)
  have hG (i j : Fin 3) (ψ : ComplexTest) : G i (M j ψ) = G j (M i ψ) := by
    change f i (takeReal (FT.symm (M j ψ))) = f j (takeReal (FT.symm (M i ψ)))
    rw [inverse_mult, inverse_mult, takeReal_deriv, takeReal_deriv]
    let φ := takeReal (FT.symm (a⁻¹ • ψ))
    have hh := DFunLike.congr_fun (hsym j i) φ
    change -f i (testDeriv j φ) = -f j (testDeriv i φ) at hh
    exact neg_injective hh
  obtain ⟨V, hV⟩ := from_radial_test_operators M A C B productRule resolution G hG
  refine ⟨-(V.comp (inverseScale.comp (FT.toContinuousLinearMap.comp includeReal))), ?_⟩
  ext j φ
  change -(-V (a⁻¹ • FT (includeReal (testDeriv j φ)))) = f j φ
  rw [neg_neg, includeReal_deriv, FT_deriv, smul_smul, inv_mul_cancel₀ a_ne_zero,
    one_smul, hV]
  change f j (takeReal (FT.symm (FT (includeReal φ)))) = _
  rw [FT.symm_apply_apply, takeReal_includeReal]
