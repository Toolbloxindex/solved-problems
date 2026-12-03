import OMAStatements.S_mo_172342

-- Credit: @Toolbloxindex

open Filter Set
open scoped Topology

namespace OMA.ReciprocalGamma

noncomputable def logGamma (x : ℝ) : ℝ := Real.log (Real.Gamma x)

lemma gammaDiffR (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma fun m hm => by
    have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

lemma logGammaDiff (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ logGamma x :=
  (gammaDiffR x hx).log (Real.Gamma_pos_of_pos hx).ne'

lemma logGammaStep (x : ℝ) (hx : 0 < x) :
    logGamma (x + 1) = Real.log x + logGamma x := by
  unfold logGamma
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

lemma derivLogGammaStep (x : ℝ) (hx : 0 < x) :
    deriv logGamma (x + 1) = x⁻¹ + deriv logGamma x := by
  have ha := ((logGammaDiff (x + 1) (by linarith)).hasDerivAt).comp_add_const x 1
  have hb := (Real.hasDerivAt_log hx.ne').add (logGammaDiff x hx).hasDerivAt
  have he : (fun y : ℝ => logGamma (y + 1)) =ᶠ[𝓝 x]
      (fun y => Real.log y + logGamma y) :=
    (eventually_gt_nhds hx).mono fun y hy => logGammaStep y hy
  exact ha.unique (hb.congr_of_eventuallyEq he)

lemma derivLogGammaNat (n : ℕ) :
    deriv logGamma ((n : ℝ) + 1) = deriv logGamma 1 + (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, derivLogGammaStep _ (by positivity), ih, harmonic_succ]
    push_cast
    ring

lemma slopeLogGamma (x : ℝ) (hx : 0 < x) :
    slope logGamma x (x+1) = Real.log x := by
  rw [slope_def_field, logGammaStep x hx]
  ring

-- Adjacent secants of log Gamma bound the derivative at each positive integer.
lemma derivLogGammaOne : deriv logGamma 1 = -Real.eulerMascheroniConstant := by
  have hconv : ConvexOn ℝ (Ioi 0) logGamma := Real.convexOn_log_Gamma
  have hlow (n : ℕ) (hn : 0 < n) :
      Real.log (n : ℝ) - (harmonic n : ℝ) ≤ deriv logGamma 1 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := hconv.slope_le_deriv (show (n : ℝ) ∈ Ioi 0 from hn')
      (show (n : ℝ) + 1 ∈ Ioi 0 by exact show 0 < (n : ℝ) + 1 by linarith)
      (by linarith) (logGammaDiff _ (by linarith))
    rw [slopeLogGamma _ hn', derivLogGammaNat] at h
    linarith
  have hupp (n : ℕ) :
      deriv logGamma 1 ≤ Real.log ((n : ℝ) + 1) - (harmonic n : ℝ) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have h := hconv.deriv_le_slope (show (n : ℝ) + 1 ∈ Ioi 0 from hn)
      (show ((n : ℝ) + 1) + 1 ∈ Ioi 0 by exact show 0 < ((n : ℝ) + 1) + 1 by linarith)
      (by linarith) (logGammaDiff _ hn)
    rw [slopeLogGamma _ hn, derivLogGammaNat] at h
    linarith
  apply le_antisymm
  · have hu : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) - (harmonic n : ℝ))
        atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
      simpa [neg_sub, Nat.cast_add] using Real.tendsto_harmonic_sub_log_add_one.neg
    exact ge_of_tendsto hu (Eventually.of_forall hupp)
  · have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ) - (harmonic n : ℝ))
        atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
      simpa [neg_sub] using Real.tendsto_harmonic_sub_log.neg
    exact le_of_tendsto hl ((eventually_gt_atTop 0).mono fun n hn => hlow n hn)

lemma derivGammaOneR :
    HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) 1 := by
  have hg := (gammaDiffR 1 (by norm_num)).hasDerivAt
  have hl := hg.log (by simp [Real.Gamma_one])
  change HasDerivAt logGamma _ 1 at hl
  have he := hl.deriv
  simp only [Real.Gamma_one, div_one] at he
  rwa [← he, derivLogGammaOne] at hg


lemma derivGammaOneC :
    HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) 1 := by
  have hc := Complex.differentiableAt_Gamma_one.hasDerivAt
  have hc' : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) ((1 : ℝ) : ℂ) := by
    simpa using hc
  have he := hc'.comp_ofReal.unique (by
    simpa only [Complex.Gamma_ofReal] using derivGammaOneR.ofReal_comp)
  simpa [he] using hc

noncomputable def reciprocal (z : ℂ) : ℂ := (Complex.Gamma z)⁻¹

noncomputable def shifted (z : ℂ) : ℂ := reciprocal (z + 1)

lemma reciprocalZero : reciprocal 0 = 0 := by
  simp [reciprocal, Complex.Gamma_zero]

lemma shiftedZero : shifted 0 = 1 := by
  simp [shifted, reciprocal, Complex.Gamma_one]

lemma reciprocalStep : reciprocal = id * shifted := by
  funext z
  simpa [reciprocal, shifted, div_eq_mul_inv] using
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z

lemma reciprocalSmooth {n : WithTop ℕ∞} : ContDiff ℂ n reciprocal := by
  change ContDiff ℂ n (fun z => (Complex.Gamma z)⁻¹)
  exact Complex.differentiable_one_div_Gamma.contDiff

lemma shiftedSmooth {n : WithTop ℕ∞} : ContDiff ℂ n shifted :=
  reciprocalSmooth.comp (contDiff_id.add contDiff_const)

lemma shiftedOne : iteratedDeriv 1 shifted 0 = (Real.eulerMascheroniConstant : ℂ) := by
  have h : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) ((0 : ℂ) + 1) := by
    simpa using derivGammaOneC
  have hi := (h.comp_add_const 0 1).inv (by simp [Complex.Gamma_one])
  rw [iteratedDeriv_one]
  have he := hi.deriv
  simp only [zero_add, Complex.Gamma_one, one_pow, div_one, neg_neg] at he
  exact he

lemma reciprocalOne : iteratedDeriv 1 reciprocal 0 = 1 := by
  rw [reciprocalStep, iteratedDeriv_mul contDiff_id.contDiffAt shiftedSmooth.contDiffAt]
  norm_num [Finset.sum_range_succ, iteratedDeriv_id, iteratedDeriv_zero, shiftedZero]

lemma reciprocalTwo : iteratedDeriv 2 reciprocal 0 = 2 * (Real.eulerMascheroniConstant : ℂ) := by
  rw [reciprocalStep, iteratedDeriv_mul contDiff_id.contDiffAt shiftedSmooth.contDiffAt]
  norm_num [Finset.sum_range_succ, iteratedDeriv_id, Nat.choose, shiftedOne]

noncomputable def reflectionSine (z : ℂ) : ℂ :=
  -(Real.pi : ℂ)⁻¹ * Complex.sin ((Real.pi : ℂ) * z)

lemma reciprocalReflection :
    reciprocal * (fun z => reciprocal (-z)) = id * reflectionSine := by
  have hreflect (z : ℂ) : reciprocal z * shifted (-z) =
      Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by
    change (Complex.Gamma z)⁻¹ * (Complex.Gamma (-z + 1))⁻¹ = _
    rw [← mul_inv, neg_add_eq_sub, Complex.Gamma_mul_Gamma_one_sub, inv_div]
  funext z
  change reciprocal z * reciprocal (-z) = z * reflectionSine z
  calc
    _ = (-z) * (reciprocal z * shifted (-z)) := by
      rw [congrFun reciprocalStep (-z)]
      change _ * ((-z) * _) = _
      ring
    _ = _ := by
      rw [hreflect]
      unfold reflectionSine
      ring

lemma scaledSineSmooth {n : WithTop ℕ∞} :
    ContDiff ℂ n (fun z => Complex.sin ((Real.pi : ℂ) * z)) :=
  Complex.contDiff_sin.comp (contDiff_const.mul contDiff_id)

lemma reflectionSineSmooth {n : WithTop ℕ∞} : ContDiff ℂ n reflectionSine :=
  contDiff_const.mul scaledSineSmooth

lemma reflectionSineThird :
    iteratedDeriv 3 reflectionSine 0 = (Real.pi : ℂ) ^ 2 := by
  have hs : iteratedDeriv 3 Complex.sin (0 : ℂ) = -1 := by
    simp [iteratedDeriv_succ, iteratedDeriv_zero, Complex.deriv_sin]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold reflectionSine
  rw [iteratedDeriv_const_mul _ scaledSineSmooth.contDiffAt,
    iteratedDeriv_comp_const_mul Complex.contDiff_sin]
  simp only [mul_zero, hs]
  field_simp

-- The fourth derivative of the reflection identity determines the cubic term.
lemma reciprocalThree :
    iteratedDeriv 3 reciprocal 0 =
      3 * (Real.eulerMascheroniConstant : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 / 2 := by
  have hneg : ContDiff ℂ (4 : WithTop ℕ∞) (fun z => reciprocal (-z)) :=
    reciprocalSmooth.comp contDiff_id.neg
  have h := iteratedDeriv_mul (n := 4) (x := (0 : ℂ)) reciprocalSmooth.contDiffAt hneg.contDiffAt
  rw [reciprocalReflection, iteratedDeriv_mul contDiff_id.contDiffAt
    reflectionSineSmooth.contDiffAt] at h
  norm_num [Finset.sum_range_succ, iteratedDeriv_id, Nat.choose, iteratedDeriv_zero,
    reflectionSineThird, iteratedDeriv_comp_neg, smul_eq_mul, reciprocalZero,
    reciprocalOne, reciprocalTwo] at h
  linear_combination h / 8

end OMA.ReciprocalGamma

open OMA.ReciprocalGamma

theorem OMA.solution : type_of% @OMA.S_mo_172342.main := by
  change iteratedDeriv 0 reciprocal 0 / _ = 0 ∧
    iteratedDeriv 1 reciprocal 0 / _ = 1 ∧
    iteratedDeriv 2 reciprocal 0 / _ = (Real.eulerMascheroniConstant : ℂ) ∧
    iteratedDeriv 3 reciprocal 0 / _ = _
  rw [iteratedDeriv_zero, reciprocalZero, reciprocalOne, reciprocalTwo, reciprocalThree]
  norm_num [Nat.factorial]
  ring
