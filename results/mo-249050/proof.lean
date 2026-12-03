-- sprint: S100
-- model: gpt-6.2-sol
import OMAStatements.S_mo_249050

noncomputable section
open Complex MeasureTheory Set Filter Metric
open scoped Interval Topology

namespace S100.CauchyGreen

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem continuous_interval (f : E → ℝ → F)
    (hf : Continuous (Function.uncurry f)) {a b : ℝ} (hab : a ≤ b) :
    Continuous (fun x => ∫ t in a..b, f x t) := by
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous hf isCompact_Icc

private theorem derivative_interval (f : E → ℝ → F) (D : E → ℝ → E →L[ℝ] F)
    (hf : Continuous (Function.uncurry f)) (hD : Continuous (Function.uncurry D))
    (h : ∀ x t, HasFDerivAt (fun z => f z t) (D x t) x) (x : E) (a b : ℝ) :
    HasFDerivAt (fun z => ∫ t in a..b, f z t) (∫ t in a..b, D x t) x := by
  let S := closedBall x 1 ×ˢ uIcc a b
  have hc : IsCompact S := (isCompact_closedBall _ _).prod isCompact_uIcc
  obtain ⟨B,hB⟩ := (hc.image hD.norm).bddAbove
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (bound := fun _ => B)
    (closedBall_mem_nhds x zero_lt_one)
  · exact Eventually.of_forall fun z =>
      (show Continuous (f z) from hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (show Continuous (f x) from hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (show Continuous (D x) from hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_uIoc]
    exact Eventually.of_forall fun t ht z hz =>
      hB (mem_image_of_mem _ (show (z,t) ∈ S from ⟨hz,uIoc_subset_uIcc ht⟩))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t z _ => h z t

private theorem interval_deriv [CompleteSpace F] (f d : ℝ → ℝ → F)
    (hf : Continuous (Function.uncurry f)) (hd : Continuous (Function.uncurry d))
    (h : ∀ x t, HasDerivAt (fun z => f z t) (d x t) x) (x a b : ℝ) :
    HasDerivAt (fun z => ∫ t in a..b, f z t) (∫ t in a..b, d x t) x := by
  let CL := ContinuousLinearMap.smulRightL ℝ ℝ F (1 : ℝ →L[ℝ] ℝ)
  have hc : Continuous (fun p : ℝ × ℝ => CL (d p.1 p.2)) := CL.continuous.comp hd
  have HH := (derivative_interval f (fun x t => CL (d x t)) hf hc
    (fun x t => (h x t).hasFDerivAt) x a b).hasDerivAt
  have hi : IntervalIntegrable (d x) volume a b := (hd.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [CL.intervalIntegral_comp_comm hi] at HH
  simpa [CL] using HH

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Twice the antiholomorphic directional derivative in a complex line. -/
def dbar (v : E) (f : E → ℂ) (z : E) : ℂ :=
  fderiv ℝ f z v + I * fderiv ℝ f z (I • v)

private def step (r θ : ℝ) : ℂ := circleMap 0 r θ
private def unit (θ : ℝ) : ℂ := step 1 θ

def solve (v : E) (R : ℝ) (f : E → ℂ) (z : E) : ℂ :=
  -(2 * (Real.pi : ℂ))⁻¹ *
    (∫ r in (0:ℝ)..R, ∫ θ in (0:ℝ)..(2*Real.pi),
      star (unit θ) * f (z + step r θ • v))

private theorem step_eq (r θ : ℝ) : step r θ = (r:ℂ)*unit θ := by
  simp [step,unit,circleMap]

private theorem anti_scale (L : E →L[ℝ] ℂ) (v : E) (w : ℂ) :
    L (w • v) + I * L (I • (w • v)) = star w * (L v + I * L (I • v)) := by
  have scalar (x : ℝ) (y : E) : (x:ℂ) • y = x • y := by
    rw [show (x:ℂ) = x • (1:ℂ) by simp [Complex.real_smul], smul_assoc, one_smul]
  have A : w • v = w.re • v + w.im • (I • v) := by
    conv_lhs => rw [← re_add_im w]
    rw [add_smul, mul_smul, scalar, scalar]
  have B : I • (w • v) = w.re • (I • v) - w.im • v := by
    calc
      I • (w • v) = (I*w) • v := (mul_smul ..).symm
      _ = ((w.re:ℂ)*I + -(w.im:ℂ)) • v := by
        congr 1
        conv_lhs => rw [← re_add_im w]
        rw [mul_add,mul_comm I (w.re:ℂ), ← mul_assoc, mul_comm I (w.im:ℂ),
          mul_assoc,I_mul_I,mul_neg,mul_one]
      _ = w.re • (I • v) - w.im • v := by
        rw [add_smul,mul_smul,neg_smul,scalar,scalar,sub_eq_add_neg]
  rw [B,A,map_add,map_sub]
  simp only [map_smul, Complex.real_smul]
  rw [← re_add_im (star w)]
  simp only [Complex.star_def, conj_re, conj_im, ofReal_neg]
  ring_nf
  simp [I_sq]

private theorem continuous_step : Continuous (fun p : ℝ × ℝ => step p.1 p.2) := by
  unfold step
  simp only [circleMap,zero_add]
  fun_prop

private theorem hasDerivAt_step_radial (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => step s θ) (unit θ) r := by
  simp_rw [step_eq _ θ]
  simpa only [ofRealCLM_apply,ofReal_one,one_mul] using (ofRealCLM.hasDerivAt (x := r)).mul_const (unit θ)

private theorem anti_relation (L : E →L[ℝ] ℂ) (v : E) (r θ : ℝ) (hr : r ≠ 0) :
    star (unit θ) * (L v + I * L (I • v)) =
      L (unit θ • v) + (I / (r:ℂ)) * L ((step r θ * I) • v) := by
  rw [← anti_scale L v (unit θ)]
  have H' : (step r θ * I) • v = r • (I • (unit θ • v)) := by
    rw [step_eq, mul_assoc, mul_comm (unit θ) I, mul_smul, mul_smul]
    rw [show (r:ℂ) = r • (1:ℂ) by simp [Complex.real_smul], smul_assoc, one_smul]
  rw [H',L.map_smul (r:ℝ),real_smul]
  have H : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  field_simp [H]

private theorem continuous_slice (f : E → ℂ) (hf : Continuous f) (z v : E) :
    Continuous (fun p : ℝ × ℝ => f (z+step p.1 p.2 • v)) :=
  hf.comp (continuous_const.add (continuous_step.smul continuous_const))

private theorem angular_integral_zero (f : E → ℂ) (hf : ContDiff ℝ 1 f) (z v : E) (r : ℝ) :
    (∫ θ in (0:ℝ)..(2*Real.pi), fderiv ℝ f (z+step r θ • v) ((step r θ * I) • v)) = 0 := by
  have hd (θ : ℝ) : HasDerivAt (fun t => f (z+step r t • v))
      (fderiv ℝ f (z+step r θ • v) ((step r θ * I) • v)) θ :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ
      (((hasDerivAt_circleMap 0 r θ).smul_const v).const_add z)
  have hc : Continuous (fun θ : ℝ => fderiv ℝ f (z+step r θ • v) ((step r θ * I) • v)) :=
    (hf.continuous_fderiv one_ne_zero |>.comp (continuous_const.add
      ((continuous_step.comp (continuous_const.prodMk continuous_id)).smul continuous_const))).clm_apply
      ((((continuous_step.comp (continuous_const.prodMk continuous_id)).mul continuous_const)).smul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (hc.intervalIntegrable _ _)]
  rw [show step r (2*Real.pi) = step r 0 from by
    simpa [step] using (periodic_circleMap 0 r (0:ℝ))]
  exact sub_self _

private theorem radial_integral (f : E → ℂ) (hf : ContDiff ℝ 1 f) (z v : E) (R : ℝ)
    (outside : ∀ θ, f (z + step R θ • v) = 0) :
    (∫ r in (0:ℝ)..R, ∫ θ in (0:ℝ)..(2*Real.pi),
      fderiv ℝ f (z+step r θ • v) (unit θ • v)) = -(2 * (Real.pi : ℂ)) * f z := by
  let F' := fun r θ => fderiv ℝ f (z+step r θ • v) (unit θ • v)
  have hc : Continuous (Function.uncurry F') := by
    exact ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.add
      (continuous_step.smul continuous_const))).clm_apply
      ((continuous_step.comp (continuous_const.prodMk continuous_snd)).smul continuous_const)
  have hi : Continuous (fun r : ℝ => ∫ θ in (0:ℝ)..(2*Real.pi), F' r θ) :=
    continuous_interval F' hc Real.two_pi_pos.le
  have hd (r θ : ℝ) : HasDerivAt (fun s => f (z+step s θ • v)) (F' r θ) r :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r
      (((hasDerivAt_step_radial r θ).smul_const v).const_add z)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => interval_deriv (fun r θ => f (z+step r θ • v)) F' (continuous_slice f hf.continuous z v) hc hd r _ _)
    (hi.intervalIntegrable _ _)]
  simp only [outside,intervalIntegral.integral_zero]
  simp only [step_eq,ofReal_zero,zero_mul,zero_smul,add_zero,
    intervalIntegral.integral_const,sub_zero,zero_sub,real_smul,ofReal_mul,ofReal_ofNat]
  ring

set_option maxHeartbeats 1400000 in
/-- The polar integral differentiates in every direction by differentiating
the integrand. This form also gives commutation with other partial derivatives. -/
theorem derivative_solve_aux (v : E) {R : ℝ} (hR : 0 ≤ R) (f : E → ℂ) (hf : ContDiff ℝ 1 f)
    (z : E) : DifferentiableAt ℝ (solve v R f) z ∧ ∀ w : E, fderiv ℝ (solve v R f) z w =
    solve v R (fun x => fderiv ℝ f x w) z := by
  let P := fun (q : E × ℝ) (θ : ℝ) => star (unit θ) * f (q.1 + step q.2 θ • v)
  let L := fun (q : E × ℝ) (θ : ℝ) =>
    (star (unit θ)) • fderiv ℝ f (q.1 + step q.2 θ • v)
  have cpos : Continuous (fun p : (E × ℝ) × ℝ => p.1.1 + step p.1.2 p.2 • v) :=
    continuous_fst.fst.add ((continuous_step.comp (continuous_fst.snd.prodMk continuous_snd)).smul continuous_const)
  have cunit : Continuous (fun θ : ℝ => star (unit θ)) :=
    (continuous_step.comp (continuous_const.prodMk continuous_id)).star
  have cp : Continuous (Function.uncurry P) := (cunit.comp continuous_snd).mul (hf.continuous.comp cpos)
  have cl : Continuous (Function.uncurry L) :=
    (cunit.comp continuous_snd).smul ((hf.continuous_fderiv one_ne_zero).comp cpos)
  have dh (r : ℝ) (z : E) :
      HasFDerivAt (fun x => ∫ θ in (0:ℝ)..(2*Real.pi), P (x,r) θ)
        (∫ θ in (0:ℝ)..(2*Real.pi), L (z,r) θ) z := by
    have H (θ : ℝ) (x : E) : HasFDerivAt (fun y => P (y,r) θ) (L (x,r) θ) x := by
      exact (((hf.differentiable one_ne_zero _).hasFDerivAt).comp x
        ((hasFDerivAt_id x).add_const (step r θ • v))).const_smul (star (unit θ))
    have e : Continuous (fun p : E × ℝ => ((p.1,r),p.2)) :=
      (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    have cp' : Continuous (Function.uncurry (fun (x : E) (θ : ℝ) => P (x,r) θ)) := by
      change Continuous (Function.uncurry P ∘ fun p : E × ℝ => ((p.1,r),p.2))
      exact cp.comp e
    have cl' : Continuous (Function.uncurry (fun (x : E) (θ : ℝ) => L (x,r) θ)) := by
      change Continuous (Function.uncurry L ∘ fun p : E × ℝ => ((p.1,r),p.2))
      exact cl.comp e
    exact @derivative_interval E ℂ _ _ _ _ _ (fun x θ => P (x,r) θ) (fun x θ => L (x,r) θ)
      cp' cl' (fun x θ => H θ x) z 0 (2*Real.pi)
  let P' : E → ℝ → ℂ := fun x r => ∫ θ in (0:ℝ)..(2*Real.pi), P (x,r) θ
  let L' : E → ℝ → E →L[ℝ] ℂ := fun x r => ∫ θ in (0:ℝ)..(2*Real.pi), L (x,r) θ
  have P'C : Continuous (Function.uncurry P') := by
    change Continuous (fun p : E × ℝ => ∫ θ in (0:ℝ)..(2*Real.pi), P p θ)
    exact continuous_interval P cp Real.two_pi_pos.le
  have L'C : Continuous (Function.uncurry L') := by
    change Continuous (fun p : E × ℝ => ∫ θ in (0:ℝ)..(2*Real.pi), L p θ)
    exact continuous_interval L cl Real.two_pi_pos.le
  have Dr := @derivative_interval E ℂ _ _ _ _ _ P' L' P'C L'C (fun x r => dh r x) z 0 R
  let a := -(2 * (Real.pi : ℂ))⁻¹
  have D := Dr.const_smul a
  refine ⟨D.differentiableAt,?_⟩
  have df := D.fderiv
  intro w
  have H := congrArg (fun h : E →L[ℝ] ℂ => h w) df
  change fderiv ℝ (solve v R f) z w =
    a * ((∫ r in (0:ℝ)..R, ∫ θ in (0:ℝ)..(2*Real.pi), L (z,r) θ) w) at H
  rw [H]
  unfold solve
  congr 1
  have H1 : IntervalIntegrable (fun r => ∫ θ in (0:ℝ)..(2*Real.pi), L (z,r) θ) volume 0 R :=
    ((continuous_interval L cl Real.two_pi_pos.le).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [ContinuousLinearMap.intervalIntegral_apply H1]
  apply intervalIntegral.integral_congr
  intro r _
  have H2 : IntervalIntegrable (L (z,r)) volume 0 (2*Real.pi) :=
    (cl.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  change ((∫ θ in (0:ℝ)..(2*Real.pi), L (z,r) θ) w) = _
  rw [ContinuousLinearMap.intervalIntegral_apply H2]
  rfl

theorem derivative_solve (v : E) {R : ℝ} (hR : 0 ≤ R) (f : E → ℂ) (hf : ContDiff ℝ 1 f)
    (z w : E) : fderiv ℝ (solve v R f) z w = solve v R (fun x => fderiv ℝ f x w) z :=
  (derivative_solve_aux v hR f hf z).2 w

set_option maxHeartbeats 1400000 in
theorem solve_dbar (v : E) {R : ℝ} (hR : 0 ≤ R) (f : E → ℂ) (hf : ContDiff ℝ 1 f)
    (z : E) (outside : ∀ θ, f (z + step R θ • v) = 0) :
    dbar v (solve v R f) z = f z := by
  let F' := fun (w : E) (r θ : ℝ) => star (unit θ) * fderiv ℝ f (z+step r θ • v) w
  have cF (w : E) : Continuous (Function.uncurry (F' w)) :=
    ((continuous_step.comp (continuous_const.prodMk continuous_snd)).star).mul
      (((hf.continuous_fderiv one_ne_zero).comp
        (continuous_const.add (continuous_step.smul continuous_const))).clm_apply continuous_const)
  let a := -(2 * (Real.pi : ℂ))⁻¹
  unfold dbar
  rw [derivative_solve v hR f hf z v, derivative_solve v hR f hf z (I • v)]
  change a * (∫ r in (0:ℝ)..R, ∫ θ in (0:ℝ)..(2*Real.pi), F' v r θ) +
    I * (a * (∫ r in (0:ℝ)..R, ∫ θ in (0:ℝ)..(2*Real.pi), F' (I • v) r θ)) = f z
  rw [mul_left_comm I a, ← mul_add, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((continuous_interval _ (cF v) Real.two_pi_pos.le).intervalIntegrable _ _)
      (((continuous_interval _ (cF (I • v)) Real.two_pi_pos.le).const_mul I).intervalIntegrable _ _)]
  have he : (∫ r in (0:ℝ)..R, ((∫ θ in (0:ℝ)..(2*Real.pi), F' v r θ) +
      I * (∫ θ in (0:ℝ)..(2*Real.pi), F' (I • v) r θ))) =
    ∫ r in (0:ℝ)..R, ∫ θ in (0:ℝ)..(2*Real.pi), fderiv ℝ f (z+step r θ • v) (unit θ • v) := by
    apply intervalIntegral.integral_congr_ae'
    · filter_upwards with r hr
      have hr' : r ≠ 0 := ne_of_gt hr.1
      have hs (w : E) : Continuous (F' w r) := (cF w).comp (continuous_const.prodMk continuous_id)
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hs v).intervalIntegrable _ _)
          (((hs (I • v)).const_mul I).intervalIntegrable _ _)]
      let g := fun θ : ℝ => fderiv ℝ f (z+step r θ • v) (unit θ • v)
      let k := fun θ : ℝ => fderiv ℝ f (z+step r θ • v) ((step r θ * I) • v)
      have c0 : Continuous (step r) := continuous_step.comp (continuous_const.prodMk continuous_id)
      have cD : Continuous (fun θ : ℝ => fderiv ℝ f (z+step r θ • v)) :=
        (hf.continuous_fderiv one_ne_zero).comp (continuous_const.add (c0.smul continuous_const))
      have hg : Continuous g := cD.clm_apply
        ((continuous_step.comp (continuous_const.prodMk continuous_id)).smul continuous_const)
      have hk : Continuous k := cD.clm_apply ((c0.mul continuous_const).smul continuous_const)
      have ee (θ : ℝ) : F' v r θ + I * F' (I • v) r θ = g θ + (I / (r:ℂ)) * k θ := by
        dsimp only [F',g,k]
        rw [mul_left_comm I, ← mul_add, anti_relation _ v r θ hr']
      simp_rw [ee]
      rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _)
        ((hk.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        angular_integral_zero f hf z v r, mul_zero, add_zero]
    · exact Eventually.of_forall fun r hr => (not_lt_of_ge (hr.2.trans hR) hr.1).elim
  rw [he, radial_integral f hf z v R outside]
  dsimp [a]
  have hn : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hn]

end S100.CauchyGreen


noncomputable section
open Complex MeasureTheory Set Filter Metric
open scoped Interval Topology ContDiff

namespace S100.CauchyGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

set_option maxHeartbeats 1400000 in
theorem dbar_solve_comm (v w : E) {R : ℝ} (hR : 0 ≤ R) (f : E → ℂ) (hf : ContDiff ℝ 1 f)
    (z : E) : dbar w (solve v R f) z = solve v R (dbar w f) z := by
  have C (e : E) : Continuous (fun p : ℝ × ℝ =>
      star (unit p.2) * (fderiv ℝ f (z + step p.1 p.2 • v)) e) :=
    ((continuous_step.comp (continuous_const.prodMk continuous_snd)).star).mul
      (((hf.continuous_fderiv one_ne_zero).comp (continuous_const.add
        (continuous_step.smul continuous_const))).clm_apply continuous_const)
  simp only [dbar, derivative_solve _ hR _ hf, solve]
  let a := -(2 * (Real.pi : ℂ))⁻¹
  rw [mul_left_comm I a, ← mul_add, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((continuous_interval _ (C w) Real.two_pi_pos.le).intervalIntegrable _ _)
      (((continuous_interval _ (C (I • w)) Real.two_pi_pos.le).const_mul I).intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  have cs (e : E) : Continuous (fun θ : ℝ => star (unit θ) * (fderiv ℝ f (z + step r θ • v)) e) :=
    (C e).comp (continuous_const.prodMk continuous_id)
  dsimp only
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((cs w).intervalIntegrable _ _)
      (((cs (I • w)).const_mul I).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro θ _
  ring

theorem smooth_solve [FiniteDimensional ℝ E] (v : E) {R : ℝ} (hR : 0 ≤ R)
    (f : E → ℂ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (solve v R f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    have D : Differentiable ℝ (solve v R f) := fun z => (derivative_solve_aux v hR f (hf.of_le (by simp)) z).1
    exact contDiff_zero.mpr D.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun z => (derivative_solve_aux v hR f (hf.of_le (by simp)) z).1, by simp, ?_⟩
    intro w
    have A : (fun z => fderiv ℝ (solve v R f) z w) = solve v R (fun z => fderiv ℝ f z w) :=
      funext (fun z => derivative_solve v hR f (hf.of_le (by simp)) z w)
    rw [A]
    have H := (contDiff_infty_iff_fderiv.mp hf).2
    exact ih _ (H.clm_apply contDiff_const)

theorem dbar_congr {f g : E → ℂ} {z : E} (h : f =ᶠ[𝓝 z] g) (v : E) :
    dbar v f z = dbar v g z := by unfold dbar; rw [h.fderiv_eq]

theorem dbar_add (v : E) {f g : E → ℂ} {z : E} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar v (f+g) z = dbar v f z + dbar v g z := by
  simp only [dbar,fderiv_add hf hg,ContinuousLinearMap.add_apply]
  ring

theorem dbar_sub (v : E) {f g : E → ℂ} {z : E} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar v (f-g) z = dbar v f z - dbar v g z := by
  simp only [dbar,fderiv_sub hf hg,ContinuousLinearMap.sub_apply]
  ring

theorem smoothOn_dbar (v : E) {f : E → ℂ} {D : Set E} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f D) : ContDiffOn ℝ ∞ (dbar v f) D := by
  have h := (contDiffOn_infty_iff_fderiv_of_isOpen hD).mp hf
  unfold dbar
  exact (h.2.clm_apply contDiffOn_const).add (contDiffOn_const.mul (h.2.clm_apply contDiffOn_const))

theorem dbar_dbar_comm (v w : E) {f : E → ℂ} {z : E} (hf : ContDiffAt ℝ ∞ f z) :
    dbar v (dbar w f) z = dbar w (dbar v f) z := by
  have h₂ : ContDiffAt ℝ 2 f z := hf.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have D : DifferentiableAt ℝ (fderiv ℝ f) z := by
    obtain ⟨s,hs,hh⟩ := h₂.contDiffOn (m:=2) le_rfl (by intro h; exact ((by decide : (2:ℕ∞ω) ≠ ∞) h).elim)
    obtain ⟨t,ht,hto,hzt⟩ := _root_.mem_nhds_iff.mp hs
    have H := (contDiffOn_succ_iff_fderiv_of_isOpen (n:=1) hto).mp
      (show ContDiffOn ℝ (1+1) f t from hh.mono ht)
    exact (H.2.2.contDiffAt (hto.mem_nhds hzt)).differentiableAt one_ne_zero
  have hS := h₂.isSymmSndFDerivAt (by simp [minSmoothness])
  let L := fderiv ℝ (fderiv ℝ f) z
  have H (a b : E) : fderiv ℝ (dbar a f) z b = (L b) a + I * (L b) (I • a) := by
    have A (a : E) : HasFDerivAt (fun x => fderiv ℝ f x a) ((ContinuousLinearMap.apply ℝ ℂ a).comp L) z :=
      (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp z D.hasFDerivAt
    have K := (A a).add ((A (I • a)).const_smul I)
    exact congrArg (fun T : E →L[ℝ] ℂ => T b) K.fderiv
  unfold dbar at ⊢
  change fderiv ℝ (dbar w f) z v + I*fderiv ℝ (dbar w f) z (I • v) =
    fderiv ℝ (dbar v f) z w + I*fderiv ℝ (dbar v f) z (I • w)
  rw [H w v, H w (I • v), H v w, H v (I • w)]
  change IsSymmSndFDerivAt ℝ f z at hS
  have hs (a b : E) : (L a) b = (L b) a := hS a b
  rw [hs v w, hs v (I • w), hs (I • v) w, hs (I • v) (I • w)]
  ring

theorem dbar_analytic (v : E) {f : E → ℂ} {z : E} (hf : DifferentiableAt ℂ f z) :
    dbar v f z = 0 := by
  have hh := hf.fderiv_restrictScalars (𝕜 := ℝ)
  simp [dbar,hh,map_smul,I_mul_I,← mul_assoc]

theorem differentiableAt_of_dbar_pair {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (h : DifferentiableAt ℝ f z) (h₁ : dbar (1,0) f z = 0) (h₂ : dbar (0,1) f z = 0) :
    DifferentiableAt ℂ f z := by
  let L := fderiv ℝ f z
  have linear (v : ℂ × ℂ) : L (I • v) = I * L v := by
    have eq (a : ℂ) (u : ℂ × ℂ) (H : L u + I * L (I • u) = 0) :
        L (I • (a • u)) = I * L (a • u) := by
      have E := anti_scale L u a
      rw [H,mul_zero] at E
      have H' := congrArg (fun x : ℂ => I * x) E
      rw [mul_add, ← mul_assoc, I_mul_I, neg_one_mul, mul_zero] at H'
      exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using H')).symm
    have he : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
    rw [he,smul_add,map_add,map_add,eq v.1 _ h₁,eq v.2 _ h₂,mul_add]
  have scal (a : ℂ) (v : ℂ × ℂ) : L (a • v) = a • L v := by
    have sr (x : ℝ) (u : ℂ × ℂ) : (x:ℂ) • u = x • u := by
      rw [show (x:ℂ) = x • (1:ℂ) by simp [Complex.real_smul],smul_assoc,one_smul]
    conv_lhs => rw [← re_add_im a]
    rw [add_smul,mul_smul,sr,sr,map_add,L.map_smul,L.map_smul,linear]
    change a.re • L v + a.im • (I * L v) = a * L v
    rw [Complex.real_smul,Complex.real_smul,←mul_assoc,←add_mul,re_add_im]
  let M : ℂ × ℂ →L[ℂ] ℂ :=
    { toLinearMap := { toFun := L, map_add' := L.map_add, map_smul' := scal }
      cont := L.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := M) h.hasFDerivAt rfl).differentiableAt

end S100.CauchyGreen

noncomputable section
open Complex MeasureTheory Set Filter Metric
open scoped Interval Topology ContDiff

namespace S100.CauchyGreen

private abbrev Z := ℂ × ℂ
private abbrev ex : Z := (1,0)
private abbrev ey : Z := (0,1)

abbrev bidisk (r : ℝ) : Set Z := ball 0 r

private theorem multiply_cutoff {f χ : Z → ℂ} {D : Set Z} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f D) (hχ : ContDiff ℝ ∞ χ)
    (supp : tsupport χ ⊆ D) : ContDiff ℝ ∞ (χ * f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases h : z ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hD.mem_nhds (supp h)))
  · have H : χ * f =ᶠ[𝓝 z] fun _ : Z => (0:ℂ) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
      change χ y * f y = 0
      rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport χ from hy), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq H

private theorem complex_norm_step (r θ : ℝ) : ‖step r θ‖ = |r| := norm_circleMap_zero _ _

private theorem step_first (z : Z) (r θ : ℝ) :
    z + step r θ • ex = (z.1+step r θ,z.2) := by ext <;> simp [ex]

private theorem step_second (z : Z) (r θ : ℝ) :
    z + step r θ • ey = (z.1,z.2+step r θ) := by ext <;> simp [ey]

private theorem out_first {z : Z} {s : ℝ} (hz : z ∈ bidisk s) (hs : 0 ≤ s)
    (θ : ℝ) : s < ‖(z + step (4*s+1) θ • ex).1‖ := by
  have B : ‖z.1‖ < s := (norm_fst_le z).trans_lt (by simpa using hz)
  rw [step_first]
  have C := norm_sub_le (z.1 + step (4*s+1) θ) z.1
  rw [add_sub_cancel_left,complex_norm_step,abs_of_nonneg (by linarith : 0 ≤ 4*s+1)] at C
  linarith

private theorem out_second {z : Z} {s : ℝ} (hz : z ∈ bidisk s) (hs : 0 ≤ s)
    (θ : ℝ) : s < ‖(z + step (4*s+1) θ • ey).2‖ := by
  have B : ‖z.2‖ < s := (norm_snd_le z).trans_lt (by simpa using hz)
  rw [step_second]
  have C := norm_sub_le (z.2 + step (4*s+1) θ) z.2
  rw [add_sub_cancel_left,complex_norm_step,abs_of_nonneg (by linarith : 0 ≤ 4*s+1)] at C
  linarith

set_option maxHeartbeats 1500000 in
/-- Solve the closed inhomogeneous Cauchy--Riemann equations on any smaller bidisk. -/
theorem solve_on_bidisk {r s : ℝ} (hr : 0 < r) (hrs : r < s) (f g : Z → ℂ)
    (hf : ContDiffOn ℝ ∞ f (bidisk s)) (hg : ContDiffOn ℝ ∞ g (bidisk s))
    (closed : ∀ z ∈ bidisk s, dbar ex g z = dbar ey f z) :
    ∃ h : Z → ℂ, ContDiff ℝ ∞ h ∧
      ∀ z ∈ bidisk r, dbar ex h z = f z ∧ dbar ey h z = g z := by
  let t := (r+s)/2
  have hr_t : r < t := by dsimp [t]; linarith
  have ht_s : t < s := by dsimp [t]; linarith
  have ht : 0 < t := hr.trans hr_t
  have hs : 0 ≤ s := (hr.trans hrs).le
  let R := 4*s+1
  have hR : 0 ≤ R := by dsimp [R]; linarith
  let φ : ContDiffBump (0:Z) := ⟨t,(t+s)/2,ht,by linarith⟩
  let χ : Z → ℂ := fun z => ↑(φ z)
  have hc : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp φ.contDiff
  have supp : tsupport χ ⊆ bidisk s := by
    have H : Function.support χ = Function.support φ := by
      ext z
      simp [χ,Function.mem_support]
    rw [tsupport,H,←tsupport,φ.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [φ]; linarith)
  let F := χ * f
  have Fs : ContDiff ℝ ∞ F := multiply_cutoff isOpen_ball hf hc supp
  let h₁ := solve ex R F
  have h₁s : ContDiff ℝ ∞ h₁ := smooth_solve ex hR F Fs
  have eq₁ (z : Z) (hz : z ∈ bidisk t) : dbar ex h₁ z = f z := by
    have zS := ball_subset_ball ht_s.le hz
    have outside (θ : ℝ) : F (z+step R θ • ex) = 0 := by
      have hh := out_first zS hs θ
      have H : z+step R θ • ex ∉ Metric.closedBall (0:Z) φ.rOut := by
        intro h
        have hn : ‖z+step R θ • ex‖ ≤ φ.rOut := by simpa using h
        have := (norm_fst_le (z+step R θ • ex)).trans hn
        dsimp [φ] at this
        dsimp [R] at this
        rw [step_first] at hh
        simp only [mul_one] at this
        linarith
      change (φ (z+step R θ • ex) : ℂ) * f (z+step R θ • ex) = 0
      rw [φ.zero_of_le_dist (not_lt.mp (fun h => H (mem_closedBall.mpr h.le))),ofReal_zero,zero_mul]
    rw [solve_dbar ex hR F (Fs.of_le (by simp)) z outside]
    change (φ z : ℂ) * f z = f z
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hz),ofReal_one,one_mul]
  let G := g - dbar ey h₁
  have Gs : ContDiffOn ℝ ∞ G (bidisk s) :=
    hg.sub (smoothOn_dbar ey isOpen_ball h₁s.contDiffOn)
  have Gx (z : Z) (hz : z ∈ bidisk t) : dbar ex G z = 0 := by
    have hzs := ball_subset_ball ht_s.le hz
    have hg' := (hg.contDiffAt (isOpen_ball.mem_nhds hzs)).differentiableAt (by simp)
    have h1' := ((smoothOn_dbar ey isOpen_ball h₁s.contDiffOn).contDiffAt
      (isOpen_ball.mem_nhds hzs)).differentiableAt (by simp)
    have E : dbar ex h₁ =ᶠ[𝓝 z] f :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hz) (fun x hx => eq₁ x hx)
    change dbar ex (g-dbar ey h₁) z = 0
    rw [dbar_sub ex hg' h1', dbar_dbar_comm ex ey h₁s.contDiffAt, dbar_congr E,
      closed z hzs, sub_self]
  let ψ : ContDiffBump (0:ℂ) := ⟨r,(r+t)/2,hr,by linarith⟩
  let α : Z → ℂ := fun z => ↑(ψ z.1)
  let β : Z → ℂ := fun z => ↑(ψ z.2)
  have ψs : ContDiff ℝ ∞ (fun z : ℂ => (ψ z : ℂ)) := ofRealCLM.contDiff.comp ψ.contDiff
  have as' : ContDiff ℝ ∞ α := ψs.comp contDiff_fst
  have bs : ContDiff ℝ ∞ β := ψs.comp contDiff_snd
  have ψ_out : ψ.rOut < t := by dsimp [ψ]; linarith
  have ψr : ψ.rOut < s := ψ_out.trans ht_s
  have memD {z : Z} (a : ‖z.1‖ ≤ ψ.rOut) (b : ‖z.2‖ ≤ ψ.rOut) : z ∈ bidisk t := by
    change dist z 0 < t
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt (a.trans_lt ψ_out) (b.trans_lt ψ_out)
  have asupp : tsupport (α * β) ⊆ bidisk t := by
    let W := {z : Z | ‖z.1‖ ≤ ψ.rOut ∧ ‖z.2‖ ≤ ψ.rOut}
    have Wc : IsClosed W :=
      (isClosed_Iic.preimage continuous_fst.norm).inter (isClosed_Iic.preimage continuous_snd.norm)
    have S : Function.support (α * β) ⊆ W := by
      intro z hz
      have hA : α z ≠ 0 := fun h => hz (by simp [Pi.mul_apply,h])
      have hB : β z ≠ 0 := fun h => hz (by simp [Pi.mul_apply,h])
      have hf' : ‖z.1‖ < ψ.rOut := by
        apply lt_of_not_ge
        intro h
        exact hA (by simp [α,ψ.zero_of_le_dist (by simpa using h)])
      have hg' : ‖z.2‖ < ψ.rOut := by
        apply lt_of_not_ge
        intro h
        exact hB (by simp [β,ψ.zero_of_le_dist (by simpa using h)])
      exact ⟨hf'.le,hg'.le⟩
    exact (closure_minimal S Wc).trans (fun z hz => memD hz.1 hz.2)
  let H := α * β * G
  have Hs : ContDiff ℝ ∞ H :=
    multiply_cutoff isOpen_ball (Gs.mono (ball_subset_ball ht_s.le)) (as'.mul bs) asupp
  let h₂ := solve ey R H
  have h₂s : ContDiff ℝ ∞ h₂ := smooth_solve ey hR H Hs
  have Hx (z : Z) (hz : ‖z.1‖ < r) : dbar ex H z = 0 := by
    have A : α =ᶠ[𝓝 z] (fun _ => 1) := by
      filter_upwards [continuous_fst.norm.continuousAt.eventually_lt continuousAt_const hz] with y hy
      change (ψ y.1 : ℂ) = 1
      rw [ψ.one_of_mem_closedBall (by simpa using le_of_lt hy),ofReal_one]
    by_cases hz2 : ‖z.2‖ ≤ ψ.rOut
    · have hzt : z ∈ bidisk t := memD (hz.le.trans (le_of_lt ψ.rIn_lt_rOut)) hz2
      have hG := (Gs.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball ht_s.le hzt))).differentiableAt (by simp)
      have hd : fderiv ℝ β z ex = 0 ∧ fderiv ℝ β z (I • ex) = 0 := by
        have dd := (ψs.differentiable (by simp) z.2).hasFDerivAt.comp z
          (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
        have ee : fderiv ℝ β z = _ := dd.fderiv
        rw [ee]
        simp [ex]
      have E : H =ᶠ[𝓝 z] β * G := by
        filter_upwards [A] with y hy
        simp [H,hy]
      rw [dbar_congr E]
      simp only [dbar,fderiv_mul (bs.differentiable (by simp) z) hG,
        ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hd.1,hd.2,
        mul_zero,add_zero,zero_add]
      have HX := Gx z hzt
      unfold dbar at HX
      rw [mul_left_comm I, ← mul_add, HX, mul_zero]
    · have E : H =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [continuousAt_const.eventually_lt continuous_snd.norm.continuousAt (lt_of_not_ge hz2)] with y hy
        have b0 : β y = 0 := by simp [β,ψ.zero_of_le_dist (by simpa using le_of_lt hy)]
        change α y * β y * G y = 0
        rw [b0,mul_zero,zero_mul]
      rw [dbar_congr E]
      simp [dbar]
  refine ⟨h₁+h₂,h₁s.add h₂s,?_⟩
  intro z hz
  have hz1 : ‖z.1‖ < r := (norm_fst_le z).trans_lt (by simpa using hz)
  have hz2 : ‖z.2‖ < r := (norm_snd_le z).trans_lt (by simpa using hz)
  have hx₂ : dbar ex h₂ z = 0 := by
    rw [dbar_solve_comm ey ex hR H (Hs.of_le (by simp))]
    have E (ρ θ : ℝ) : dbar ex H (z+step ρ θ • ey) = 0 := by
      apply Hx
      rw [step_second]
      exact hz1
    unfold solve
    simp only [E,mul_zero,intervalIntegral.integral_zero]
  have hy₂ : dbar ey h₂ z = G z := by
    apply (solve_dbar ey hR H (Hs.of_le (by simp)) z ?_).trans
    · have a1 : α z = 1 := by
        change (ψ z.1 : ℂ) = 1
        rw [ψ.one_of_mem_closedBall (by simpa using le_of_lt hz1),ofReal_one]
      have b1 : β z = 1 := by
        change (ψ z.2 : ℂ) = 1
        rw [ψ.one_of_mem_closedBall (by simpa using le_of_lt hz2),ofReal_one]
      change α z * β z * G z = G z
      rw [a1,b1,one_mul,one_mul]
    · intro θ
      have out := out_second (ball_subset_ball hrs.le hz) hs θ
      have b0 : β (z+step R θ • ey) = 0 := by
        simp only [β,ofReal_eq_zero]
        exact ψ.zero_of_le_dist (by simpa using ψr.le.trans out.le)
      change α (z+step R θ • ey) * β (z+step R θ • ey) * G (z+step R θ • ey) = 0
      rw [b0,mul_zero,zero_mul]
  have h₁d := h₁s.differentiable (by simp) z
  have h₂d := h₂s.differentiable (by simp) z
  rw [dbar_add ex h₁d h₂d, dbar_add ey h₁d h₂d, hx₂, hy₂, eq₁ z (ball_subset_ball hr_t.le hz), add_zero]
  refine ⟨rfl,?_⟩
  change dbar ey h₁ z + (g z - dbar ey h₁ z) = g z
  ring

end S100.CauchyGreen

noncomputable section
open Complex MeasureTheory Set Filter Metric
open scoped Interval Topology Manifold ContDiff

namespace S100.CauchyGreen

set_option maxHeartbeats 1500000 in
/-- An additive cocycle on an arbitrary open cover of a bidisk splits on any
strictly smaller concentric bidisk. The functions are defined off the cover
for convenience, and the equations only use their restrictions. -/
theorem split_cocycle_on_bidisk {ι : Type*} (U : ι → Set Z) (hU : ∀ i, IsOpen (U i))
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) (cover : bidisk s ⊆ ⋃ i, U i)
    (c : ι → ι → Z → ℂ)
    (analytic : ∀ i j, AnalyticOnNhd ℂ (c i j) (U i ∩ U j))
    (cocycle : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k →
      c i j z + c j k z = c i k z) :
    ∃ b : ι → Z → ℂ, (∀ i, DifferentiableOn ℂ (b i) (bidisk r ∩ U i)) ∧
      ∀ i j z, z ∈ bidisk r → z ∈ U i → z ∈ U j → b j z - b i z = c i j z := by
  classical
  let t := (r+s)/2
  have tr : r < t := by dsimp [t]; linarith
  have ts : t < s := by dsimp [t]; linarith
  have cb : closedBall (0:Z) t ⊆ ⋃ i, U i := (closedBall_subset_ball ts).trans cover
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Z) isClosed_closedBall U hU cb
  let b₀ : ι → Z → ℂ := fun i z => ∑ᶠ j, ρ j z • c j i z
  have smooth_b (i : ι) {z : Z} (hz : z ∈ U i) : ContDiffAt ℝ ∞ (b₀ i) z := by
    apply ρ.contDiffAt_finsum
    intro j h
    exact (show ContDiffAt ℂ ∞ (c j i) z from (analytic j i z ⟨hρ j h,hz⟩).contDiffAt).restrict_scalars ℝ
  have delta (i j : ι) {z : Z} (hz : z ∈ bidisk t) (hi : z ∈ U i) (hj : z ∈ U j) :
      b₀ j z - b₀ i z = c i j z := by
    have H (k) (hk : k ∈ ρ.finsupport z) : c k j z = c k i z + c i j z :=
      (cocycle k i j z (hρ _ (subset_tsupport _ (((ρ.mem_finsupport z).mp hk)))) hi hj).symm
    unfold b₀
    rw [← ρ.sum_finsupport_smul_eq_finsum, ← ρ.sum_finsupport_smul_eq_finsum]
    calc
      (∑ k ∈ ρ.finsupport z, ρ k z • c k j z) - (∑ k ∈ ρ.finsupport z, ρ k z • c k i z) =
          (∑ k ∈ ρ.finsupport z, ρ k z • c i j z) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [H k hk,smul_add,add_sub_cancel_left]
      _ = c i j z := by rw [← Finset.sum_smul, ρ.sum_finsupport z (ball_subset_closedBall hz), one_smul]
  have equal_dbar (v : Z) (i j : ι) {z : Z} (hz : z ∈ bidisk t) (hi : z ∈ U i) (hj : z ∈ U j) :
      dbar v (b₀ i) z = dbar v (b₀ j) z := by
    have E : b₀ j - b₀ i =ᶠ[𝓝 z] c i j :=
      Filter.Eventually.mono ((isOpen_ball.inter ((hU i).inter (hU j))).mem_nhds ⟨hz,hi,hj⟩)
        (fun y hy => delta i j hy.1 hy.2.1 hy.2.2)
    have H := dbar_congr E v
    rw [dbar_sub v ((smooth_b j hj).differentiableAt (by simp))
      ((smooth_b i hi).differentiableAt (by simp)),
      dbar_analytic v ((analytic i j z ⟨hi,hj⟩).differentiableAt)] at H
    exact (sub_eq_zero.mp H).symm
  have chart (z : Z) (hz : z ∈ bidisk t) : ∃ i, z ∈ U i :=
    mem_iUnion.mp (cover (ball_subset_ball ts.le hz))
  let coef (v : Z) (z : Z) : ℂ :=
    if h : z ∈ bidisk t then dbar v (b₀ (Classical.choose (chart z h))) z else 0
  have cval (v : Z) (i : ι) (z : Z) (hz : z ∈ bidisk t) (hi : z ∈ U i) :
      coef v z = dbar v (b₀ i) z := by
    dsimp only [coef]
    rw [dif_pos hz]
    exact equal_dbar v _ i hz (Classical.choose_spec (chart z hz)) hi
  have cevent (v : Z) (i : ι) {z : Z} (hz : z ∈ bidisk t) (hi : z ∈ U i) :
      coef v =ᶠ[𝓝 z] dbar v (b₀ i) :=
    Filter.Eventually.mono ((isOpen_ball.inter (hU i)).mem_nhds ⟨hz,hi⟩) (fun y hy => cval v i y hy.1 hy.2)
  have csmooth (v : Z) : ContDiffOn ℝ ∞ (coef v) (bidisk t) := by
    intro z hz
    obtain ⟨i,hi⟩ := chart z hz
    have hb : ContDiffOn ℝ ∞ (b₀ i) (U i) := fun x hx => (smooth_b i hx).contDiffWithinAt
    have h := (smoothOn_dbar v (hU i) hb).contDiffAt ((hU i).mem_nhds hi)
    exact (h.congr_of_eventuallyEq (cevent v i hz hi)).contDiffWithinAt
  have closed (z : Z) (hz : z ∈ bidisk t) : dbar ex (coef ey) z = dbar ey (coef ex) z := by
    obtain ⟨i,hi⟩ := chart z hz
    rw [dbar_congr (cevent ey i hz hi),dbar_congr (cevent ex i hz hi)]
    exact dbar_dbar_comm ex ey (smooth_b i hi)
  obtain ⟨h,hh,eq⟩ := solve_on_bidisk hr tr (coef ex) (coef ey) (csmooth ex) (csmooth ey) closed
  refine ⟨fun i => b₀ i - h,?_ ,?_⟩
  · intro i z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_of_dbar_pair
    · exact ((smooth_b i hz.2).differentiableAt (by simp)).sub (hh.differentiable (by simp) z)
    · rw [dbar_sub _ ((smooth_b i hz.2).differentiableAt (by simp))
        (hh.differentiable (by simp) z), (eq z hz.1).1,
        cval ex i z (ball_subset_ball tr.le hz.1) hz.2, sub_self]
    · rw [dbar_sub _ ((smooth_b i hz.2).differentiableAt (by simp))
        (hh.differentiable (by simp) z), (eq z hz.1).2,
        cval ey i z (ball_subset_ball tr.le hz.1) hz.2, sub_self]
  · intro i j z hz hi hj
    change (b₀ j z - h z) - (b₀ i z - h z) = c i j z
    rw [sub_sub_sub_cancel_right]
    exact delta i j (ball_subset_ball tr.le hz) hi hj

end S100.CauchyGreen

noncomputable section
open Complex Set Filter Metric
open scoped Topology

namespace S100.CauchyGreen

/-- Two local frame covers, with normalized first-jet transitions, give one
holomorphic edge correction after the chart cocycles are split. -/
theorem glue_edge {ι κ : Type*} (U : ι → Set Z) (V : κ → Set Z)
    (uOpen : ∀ i, IsOpen (U i)) (vOpen : ∀ j, IsOpen (V j))
    (W W' : Set Z) (wOpen : IsOpen W)
    (φ : Z → Z) (scale : Z → ℂ) (hφ : DifferentiableOn ℂ φ W)
    (hScale : DifferentiableOn ℂ scale W) (hφW : MapsTo φ W W')
    (coverU : W ⊆ ⋃ i, U i) (coverV : W' ⊆ ⋃ j, V j)
    (c : ι → ι → Z → ℂ) (d : κ → κ → Z → ℂ)
    (b : ι → Z → ℂ) (b' : κ → Z → ℂ)
    (hb : ∀ i, DifferentiableOn ℂ (b i) (W ∩ U i))
    (hb' : ∀ i, DifferentiableOn ℂ (b' i) (W' ∩ V i))
    (splitU : ∀ i i' z, z ∈ W → z ∈ U i → z ∈ U i' → b i' z - b i z = c i i' z)
    (splitV : ∀ j j' z, z ∈ W' → z ∈ V j → z ∈ V j' → b' j' z - b' j z = d j j' z)
    (edge : ι → κ → Z → ℂ)
    (edgeDiff : ∀ i j, DifferentiableOn ℂ (edge i j) (W ∩ U i ∩ (φ ⁻¹' V j)))
    (changeFrame : ∀ i i' j j' z, z ∈ W → z ∈ U i → z ∈ U i' →
      φ z ∈ V j → φ z ∈ V j' →
      edge i' j' z = edge i j z - c i i' z + scale z * d j j' (φ z)) :
    ∃ e : Z → ℂ, DifferentiableOn ℂ e W ∧
      ∀ i j z, z ∈ W → z ∈ U i → φ z ∈ V j →
        e z = edge i j z + b i z - scale z * b' j (φ z) := by
  classical
  have I (z) (hz : z ∈ W) : ∃ i, z ∈ U i := mem_iUnion.mp (coverU hz)
  have J (z) (hz : z ∈ W) : ∃ j, φ z ∈ V j := mem_iUnion.mp (coverV (hφW hz))
  let corr (i : ι) (j : κ) (z : Z) := edge i j z + b i z - scale z * b' j (φ z)
  let e (z : Z) := if h : z ∈ W then corr (I z h).choose (J z h).choose z else 0
  have eq (i j z) (hz : z ∈ W) (hi : z ∈ U i) (hj : φ z ∈ V j) :
      e z = corr i j z := by
    dsimp only [e]
    rw [dif_pos hz]
    have hI := (I z hz).choose_spec
    have hJ := (J z hz).choose_spec
    dsimp only [corr]
    rw [changeFrame i _ j _ z hz hi hI hj hJ, ← splitU i _ z hz hi hI,
      ← splitV j _ (φ z) (hφW hz) hj hJ]
    ring
  refine ⟨e,?_,eq⟩
  intro z hz
  obtain ⟨i,hi⟩ := I z hz
  obtain ⟨j,hj⟩ := J z hz
  have hφz := (hφ z hz).differentiableAt (wOpen.mem_nhds hz)
  have A : W ∩ U i ∩ (φ ⁻¹' V j) ∈ 𝓝 z :=
    inter_mem (inter_mem (wOpen.mem_nhds hz) ((uOpen i).mem_nhds hi))
      (hφz.continuousAt.preimage_mem_nhds ((vOpen j).mem_nhds hj))
  have B : e =ᶠ[𝓝 z] corr i j :=
    Filter.Eventually.mono A (fun w hw => eq i j w hw.1.1 hw.1.2 hw.2)
  have eD := (edgeDiff i j z ⟨⟨hz,hi⟩,hj⟩).differentiableAt A
  have bD := (hb i z ⟨hz,hi⟩).differentiableAt ((wOpen.inter (uOpen i)).mem_nhds ⟨hz,hi⟩)
  have b'D' : DifferentiableAt ℂ (fun w => b' j (φ w)) z := by
    have Hφ : DifferentiableWithinAt ℂ φ (W ∩ U i ∩ (φ ⁻¹' V j)) z :=
      hφz.differentiableWithinAt
    have m : MapsTo φ (W ∩ U i ∩ (φ ⁻¹' V j)) (W' ∩ V j) :=
      fun x hx => ⟨hφW hx.1.1,hx.2⟩
    exact (((hb' j) (φ z) ⟨hφW hz,hj⟩).comp z Hφ m).differentiableAt A
  have lD := (hScale z hz).differentiableAt (wOpen.mem_nhds hz)
  exact ((eD.add bD).sub (lD.mul b'D')).congr_of_eventuallyEq B |>.differentiableWithinAt

end S100.CauchyGreen

noncomputable section
open Complex Set Filter
open scoped Topology ContDiff

namespace S100.Jets

def logarithmicJet (f : ℂ → ℂ) : ℂ := deriv f 0 / f 0

theorem logarithmicJet_mul {f g : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0)
    (hg : DifferentiableAt ℂ g 0) (f0 : f 0 ≠ 0) (g0 : g 0 ≠ 0) :
    logarithmicJet (fun t => f t * g t) = logarithmicJet f + logarithmicJet g := by
  change logarithmicJet (f*g) = _
  unfold logarithmicJet
  rw [(hf.hasDerivAt.mul hg.hasDerivAt).deriv]
  simp only [Pi.mul_apply,Pi.div_apply]
  field_simp [f0,g0]
  <;> ring

theorem logarithmicJet_div {f g : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0)
    (hg : DifferentiableAt ℂ g 0) (f0 : f 0 ≠ 0) (g0 : g 0 ≠ 0) :
    logarithmicJet (fun t => f t / g t) = logarithmicJet f - logarithmicJet g := by
  change logarithmicJet (f/g) = _
  unfold logarithmicJet
  rw [(hf.hasDerivAt.div hg.hasDerivAt g0).deriv]
  simp only [Pi.mul_apply,Pi.div_apply]
  field_simp [f0,g0]
  <;> ring

theorem logarithmicJet_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    logarithmicJet f = logarithmicJet g := by
  rw [logarithmicJet,logarithmicJet,h.deriv_eq,h.eq_of_nhds]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

def normalJet (F : B × ℂ → ℂ) (z : B) : ℂ := fderiv ℂ F (z,0) (0,1)

theorem normalJet_analytic {F : B × ℂ → ℂ} {z : B} (h : AnalyticAt ℂ F (z,0)) :
    AnalyticAt ℂ (normalJet F) z := by
  let e : B →L[ℂ] B × ℂ := ContinuousLinearMap.inl ℂ B ℂ
  let p : (B × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0,1)
  have H : AnalyticAt ℂ (fderiv ℂ F) (e z) := h.fderiv
  have K : AnalyticAt ℂ ((fderiv ℂ F) ∘ e) z := H.comp (e.analyticAt z)
  exact (p.analyticAt _).comp K

theorem normalJet_fixed {F : B × ℂ → ℂ} {z : B} (h : DifferentiableAt ℂ F (z,0)) :
    HasDerivAt (fun t => F (z,t)) (normalJet F z) 0 :=
  h.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℂ) z).prodMk (hasDerivAt_id 0))

/-- If a ratio is one along the central submanifold, varying tangential
coordinates creates no first-order contribution to that ratio. -/
theorem normalJet_change {F : B × ℂ → ℂ} {z : B}
    (h : DifferentiableAt ℂ F (z,0))
    (hconst : (fun y => F (y,0)) =ᶠ[𝓝 z] fun _ => 1)
    {q : ℂ → B} {u : ℂ → ℂ} {q' : B} {u' : ℂ}
    (q0 : q 0 = z) (u0 : u 0 = 0)
    (hq : HasDerivAt q q' 0) (hu : HasDerivAt u u' 0) :
    HasDerivAt (fun t => F (q t,u t)) (u' * normalJet F z) 0 := by
  let L := fderiv ℂ F (z,0)
  have tangent : L (q',0) = 0 := by
    have hz : (fun t : ℂ => F (z+t • q',0)) =ᶠ[𝓝 (0:ℂ)] fun _ => 1 := by
      have E : ContinuousAt (fun t : ℂ => z + t • q') (0:ℂ) := by fun_prop
      have T : Tendsto (fun t : ℂ => z + t • q') (𝓝 0) (𝓝 z) := by simpa using E.tendsto
      exact T.eventually hconst
    let line : ℂ → B × ℂ := fun t => (z+t • q',0)
    have hd : HasDerivAt line (q',0) 0 := by
      simpa only [line,id_eq,one_smul] using
        ((((hasDerivAt_id (0:ℂ)).smul_const q').const_add z).prodMk (hasDerivAt_const (0:ℂ) (0:ℂ)))
    have hh : HasFDerivAt F L (line 0) := by simpa [line] using h.hasFDerivAt
    have H' := hh.comp_hasDerivAt 0 hd
    have he : HasDerivAt (fun t : ℂ => F (z+t • q',0)) (L (q',0)) 0 := H'
    exact he.unique ((hasDerivAt_const (0:ℂ) (1:ℂ)).congr_of_eventuallyEq hz)
  have H : HasDerivAt (fun t => F (q t,u t)) (L (q',u')) 0 :=
    (show HasFDerivAt F L (q 0,u 0) from by rw [q0,u0]; exact h.hasFDerivAt).comp_hasDerivAt 0
      (hq.prodMk hu)
  have e : (q',u') = (q',0) + u' • (0,1) := by ext <;> simp
  rw [e,L.map_add,tangent,zero_add,L.map_smul,smul_eq_mul] at H
  exact H

theorem normalJet_additive {F G K : B × ℂ → ℂ} {z : B}
    (hF : DifferentiableAt ℂ F (z,0)) (hG : DifferentiableAt ℂ G (z,0))
    (F1 : F (z,0) = 1) (G1 : G (z,0) = 1)
    (eq : (fun t => F (z,t) * G (z,t)) =ᶠ[𝓝 (0:ℂ)] fun t => K (z,t))
    (hK : DifferentiableAt ℂ K (z,0)) : normalJet F z + normalJet G z = normalJet K z := by
  have H := (normalJet_fixed hF).mul (normalJet_fixed hG)
  rw [F1,G1,one_mul,mul_one] at H
  exact (H.congr_of_eventuallyEq eq.symm).unique (normalJet_fixed hK)


end S100.Jets

-- Quadric residue calculation from S79.

open Complex Real Set MeasureTheory Metric
open scoped Interval

namespace S79.Quadric

/-- Ratio of the two standard extensions of the determinant transition around a
square of the quadric. The two ruling degrees are 2 and 3. -/
theorem square_ratio (x y t : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (ht : x*y+t ≠ 0) :
    (x^2 * ((x*y+t)/x)^3) / (y^3 * ((x*y+t)/y)^2) = 1+t/(x*y) := by
  field_simp

theorem square_deriv (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun t : ℂ => (x^2 * ((x*y+t)/x)^3) / (y^3 * ((x*y+t)/y)^2))
      (1 / (x*y)) 0 := by
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t : ℂ => 1+t/(x*y))
  · simpa using (((hasDerivAt_id (0 : ℂ)).div_const (x*y)).const_add 1)
  · filter_upwards [((isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
        (show x*y+(0:ℂ) ≠ 0 by simpa using mul_ne_zero hx hy))] with t ht
    exact square_ratio x y t hx hy ht

noncomputable abbrev z (t : ℝ) : ℂ := circleMap 0 1 t
noncomputable abbrev dz (t : ℝ) : ℂ := z t * I

lemma z_ne (t : ℝ) : z t ≠ 0 := by simp [z, circleMap_zero]

lemma z_disk (t : ℝ) : z t ∈ ball (0:ℂ) 2 := by simp [z, mem_ball, dist_zero_right]
lemma iz_disk (t : ℝ) : (z t)⁻¹ ∈ ball (0:ℂ) 2 := by simp [z, mem_ball, dist_zero_right]

lemma int_loop_deriv (F g : ℂ → ℂ) (hg : ∀ t : ℝ, HasDerivAt F (g (z t)) (z t))
    (hc : Continuous (fun t : ℝ => dz t * g (z t))) :
    (∫ t in (0:ℝ)..2*π, dz t * g (z t)) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (z t))]
  · have h := periodic_circleMap 0 1 0
    simpa [z] using congrArg (fun w : ℂ => F w - F (circleMap 0 1 0)) h
  · intro t _
    simpa [dz, z, Function.comp_def, mul_comm, smul_eq_mul] using
      (hg t).scomp t (hasDerivAt_circleMap 0 1 t)
  · exact hc.intervalIntegrable _ _

lemma inside (f : ℂ → ℂ) (h : DifferentiableOn ℂ f (ball 0 2)) :
    (∫ t in (0:ℝ)..2*π, dz t * f (z t)) = 0 := by
  obtain ⟨F,hF⟩ := h.isExactOn_ball
  apply int_loop_deriv F _ (fun t => hF _ (z_disk t))
  exact ((continuous_circleMap _ _).mul continuous_const).mul
    (h.continuousOn.comp_continuous (continuous_circleMap _ _) z_disk)

lemma outside (f : ℂ → ℂ) (h : DifferentiableOn ℂ f (ball 0 2)) :
    (∫ t in (0:ℝ)..2*π, dz t * ((z t)⁻¹ ^ 2 * f ((z t)⁻¹))) = 0 := by
  obtain ⟨F,hF⟩ := h.isExactOn_ball
  apply int_loop_deriv (fun w => -(F (w⁻¹))) (fun w => w⁻¹ ^ 2 * f (w⁻¹))
  · intro t
    simpa [Function.comp_def, inv_pow, mul_comm, Pi.neg_def] using! ((hF _ (iz_disk t)).comp _ (hasDerivAt_inv (z_ne t))).neg
  · have hi : Continuous (fun t : ℝ => (z t)⁻¹) :=
      (continuous_circleMap _ _).inv₀ z_ne
    exact ((continuous_circleMap _ _).mul continuous_const).mul
      ((hi.pow 2).mul (h.continuousOn.comp_continuous hi iz_disk))

/-- A horizontal and a vertical holomorphic correction have zero joint
residue. The nonzero coefficient of 1/(xy) cannot be their sum. -/
theorem incompatible (H V : ℝ → ℝ → ℂ) (hV : Continuous V.uncurry)
    (hH : Continuous H.uncurry)
    (hrow : ∀ t, (∫ s in (0:ℝ)..2*π, H t s) = 0)
    (hcol : ∀ s, (∫ t in (0:ℝ)..2*π, V t s) = 0)
    (he : ∀ t s, H t s + V t s = -1) : False := by
  let L : ℝ := 2*π
  have intV (t : ℝ) : (∫ s in (0:ℝ)..L, V t s) = -(L:ℂ) := by
    have e := congrArg (fun f : ℝ → ℂ => ∫ s in (0:ℝ)..L, f s) (funext (he t))
    change (∫ s in (0:ℝ)..L, H t s + V t s) = (∫ _s in (0:ℝ)..L, (-1:ℂ)) at e
    rw [intervalIntegral.integral_add, hrow] at e
    · simpa [intervalIntegral.integral_const, Algebra.smul_def] using e
    · exact (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact (hV.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hi : IntegrableOn V.uncurry (uIoc 0 L ×ˢ uIoc 0 L) := by
    apply (hV.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  have hswap := intervalIntegral_intervalIntegral_swap hi
  change (∫ t in (0:ℝ)..L, ∫ s in (0:ℝ)..L, V t s) = (∫ s in (0:ℝ)..L, ∫ t in (0:ℝ)..L, V t s) at hswap
  simp_rw [intV] at hswap
  simp_rw [show ∀ s, (∫ t in (0:ℝ)..L, V t s) = 0 from hcol] at hswap
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  simpa [intervalIntegral.integral_const, Algebra.smul_def, hn] using hswap

theorem weighted_coefficient (t s : ℝ) :
    dz t * dz s * (1 / (z t * z s)) = -1 := by
  field_simp [dz,z_ne]
  ring_nf
  simp [Complex.I_sq]

theorem edge_vanish (f g : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 2))
    (hg : DifferentiableOn ℂ g (ball 0 2)) :
    (∫ t in (0:ℝ)..2*π, dz t * (f (z t) + (z t)⁻¹ ^ 2 * g ((z t)⁻¹))) = 0 := by
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add, inside _ hf, outside _ hg, add_zero]
  · exact (((continuous_circleMap _ _).mul continuous_const).mul
      (hf.continuousOn.comp_continuous (continuous_circleMap _ _) z_disk)).intervalIntegrable _ _
  · have hi := (continuous_circleMap 0 1).inv₀ z_ne
    exact (((continuous_circleMap _ _).mul continuous_const).mul
      ((hi.pow 2).mul (hg.continuousOn.comp_continuous hi iz_disk))).intervalIntegrable _ _

/-- No four edge corrections with holomorphic disk slices can remove the
first-order discrepancy. Arguments of a vertical edge are ordered (y,x). -/
theorem no_four_edges (A B C D : ℂ → ℂ → ℂ)
    (hA : ∀ t, DifferentiableOn ℂ (A (z t)) (ball 0 2))
    (hB : ∀ t, DifferentiableOn ℂ (B (z t)) (ball 0 2))
    (hC : ∀ s, DifferentiableOn ℂ (C (z s)) (ball 0 2))
    (hD : ∀ s, DifferentiableOn ℂ (D (z s)) (ball 0 2))
    (hH : Continuous (fun p : ℝ × ℝ => A (z p.1) (z p.2) + (z p.2)⁻¹ ^ 2 * B (z p.1) ((z p.2)⁻¹)))
    (hV : Continuous (fun p : ℝ × ℝ => C (z p.2) (z p.1) + (z p.1)⁻¹ ^ 2 * D (z p.2) ((z p.1)⁻¹)))
    (he : ∀ t s, A (z t) (z s) + (z s)⁻¹ ^ 2 * B (z t) ((z s)⁻¹) +
      (C (z s) (z t) + (z t)⁻¹ ^ 2 * D (z s) ((z t)⁻¹)) = 1/(z t * z s)) : False := by
  let H := fun t s => dz t * (dz s * (A (z t) (z s) + (z s)⁻¹ ^ 2 * B (z t) ((z s)⁻¹)))
  let V := fun t s => dz s * (dz t * (C (z s) (z t) + (z t)⁻¹ ^ 2 * D (z s) ((z t)⁻¹)))
  have hc : Continuous dz := (continuous_circleMap _ _).mul continuous_const
  apply incompatible H V
  · exact (hc.comp continuous_snd).mul ((hc.comp continuous_fst).mul hV)
  · exact (hc.comp continuous_fst).mul ((hc.comp continuous_snd).mul hH)
  · intro t
    simp only [H, intervalIntegral.integral_const_mul, edge_vanish _ _ (hA t) (hB t), mul_zero]
  · intro s
    simp only [V, intervalIntegral.integral_const_mul, edge_vanish _ _ (hC s) (hD s), mul_zero]
  · intro t s
    dsimp only [H,V]
    rw [← weighted_coefficient t s, ← he t s]
    ring

end S79.Quadric

noncomputable section
open Complex Set Filter Metric
open scoped Topology ContDiff

namespace S100.CauchyGreen
open S79.Quadric

private def flipRow (p : Z) : Z := (p.1⁻¹,p.2)
private def flipCol (p : Z) : Z := (p.1,p.2⁻¹)
private def rowScale (p : Z) : ℂ := -(p.1⁻¹)^2
private def colScale (p : Z) : ℂ := -(p.2⁻¹)^2
private def rowOverlap : Set Z :=
  {p | p.1 ≠ 0} ∩ (bidisk 2 ∩ flipRow ⁻¹' bidisk 2)
private def colOverlap : Set Z :=
  {p | p.2 ≠ 0} ∩ (bidisk 2 ∩ flipCol ⁻¹' bidisk 2)

private theorem rowOpen : IsOpen rowOverlap := by
  have U : IsOpen {p : Z | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  have h : ContinuousOn flipRow {p : Z | p.1 ≠ 0} :=
    (continuous_fst.continuousOn.inv₀ (fun _ hx => hx)).prodMk continuous_snd.continuousOn
  have H := h.isOpen_inter_preimage (t := bidisk 2) U isOpen_ball
  convert H.inter (isOpen_ball (x := (0:Z)) (ε := 2)) using 1
  ext p
  simp only [rowOverlap,mem_inter_iff]
  tauto

private theorem colOpen : IsOpen colOverlap := by
  have U : IsOpen {p : Z | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have h : ContinuousOn flipCol {p : Z | p.2 ≠ 0} :=
    continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.inv₀ (fun _ hx => hx))
  have H := h.isOpen_inter_preimage (t := bidisk 2) U isOpen_ball
  convert H.inter (isOpen_ball (x := (0:Z)) (ε := 2)) using 1
  ext p
  simp only [colOverlap,mem_inter_iff]
  tauto

private theorem rowDiff : DifferentiableOn ℂ flipRow rowOverlap := by
  intro p hp
  exact ((differentiableAt_fst.inv hp.1).prodMk differentiableAt_snd).differentiableWithinAt

private theorem colDiff : DifferentiableOn ℂ flipCol colOverlap := by
  intro p hp
  exact (differentiableAt_fst.prodMk (differentiableAt_snd.inv hp.1)).differentiableWithinAt

private theorem rowScaleDiff : DifferentiableOn ℂ rowScale rowOverlap := by
  intro p hp
  exact ((differentiableAt_fst.inv hp.1).pow 2).neg.differentiableWithinAt

private theorem colScaleDiff : DifferentiableOn ℂ colScale colOverlap := by
  intro p hp
  exact ((differentiableAt_snd.inv hp.1).pow 2).neg.differentiableWithinAt

private theorem mem_bidisk_pair {x y : ℂ} (hx : x ∈ ball (0:ℂ) 2) (hy : y ∈ ball (0:ℂ) 2) :
    (x,y) ∈ bidisk 2 := by
  simpa only [bidisk,Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,max_lt_iff] using And.intro hx hy

private theorem row_unit {t : ℝ} {y : ℂ} (hy : y ∈ ball (0:ℂ) 2) : (z t,y) ∈ rowOverlap :=
  ⟨z_ne t,mem_bidisk_pair (z_disk t) hy,mem_bidisk_pair (iz_disk t) hy⟩

private theorem col_unit {s : ℝ} {x : ℂ} (hx : x ∈ ball (0:ℂ) 2) : (x,z s) ∈ colOverlap :=
  ⟨z_ne s,mem_bidisk_pair hx (z_disk s),mem_bidisk_pair hx (iz_disk s)⟩

universe v

/-- Each corner has a cover by the determinant trivializations restricted to
that quadric chart, and an additive first-normal-jet cocycle. -/
structure Corner where
  Index : Type v
  U : Index → Set Z
  openU : ∀ i, IsOpen (U i)
  covered : bidisk 3 ⊆ ⋃ i, U i
  c : Index → Index → Z → ℂ
  analytic : ∀ i j, AnalyticOnNhd ℂ (c i j) (U i ∩ U j)
  cocycle : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k →
    c i j z + c j k z = c i k z

structure Edge (a b : Corner.{v}) (W : Set Z) (φ : Z → Z) (k : Z → ℂ) where
  f : a.Index → b.Index → Z → ℂ
  fDiff : ∀ i j, DifferentiableOn ℂ (f i j) (W ∩ a.U i ∩ φ ⁻¹' b.U j)
  changeFrame : ∀ i i' j j' z, z ∈ W → z ∈ a.U i → z ∈ a.U i' →
    φ z ∈ b.U j → φ z ∈ b.U j' →
    f i' j' z = f i j z - a.c i i' z + k z * b.c j j' (φ z)

structure NormalizedSquare where
  c00 : Corner.{v}
  c10 : Corner.{v}
  c01 : Corner.{v}
  c11 : Corner.{v}
  row0 : Edge c00 c10 rowOverlap flipRow rowScale
  row1 : Edge c01 c11 rowOverlap flipRow rowScale
  col0 : Edge c00 c01 colOverlap flipCol colScale
  col1 : Edge c10 c11 colOverlap flipCol colScale
  square : ∀ t s : ℝ, ∀ i j k l,
    let p : Z := (z t,z s)
    p ∈ c00.U i → flipRow p ∈ c10.U j → flipCol p ∈ c01.U k →
    flipCol (flipRow p) ∈ c11.U l →
    row0.f i j p + rowScale p * col1.f j l (flipRow p) -
      col0.f i k p - colScale p * row1.f k l (flipCol p) = -(1 / (p.1*p.2))

private theorem solve_corner (a : Corner.{v}) :
    ∃ b : a.Index → Z → ℂ, (∀ i, DifferentiableOn ℂ (b i) (bidisk 2 ∩ a.U i)) ∧
      ∀ i j z, z ∈ bidisk 2 → z ∈ a.U i → z ∈ a.U j → b j z - b i z = a.c i j z :=
  split_cocycle_on_bidisk a.U a.openU (by norm_num) (by norm_num) a.covered a.c a.analytic a.cocycle

private theorem solve_edge {a b : Corner.{v}} {W : Set Z} {φ : Z → Z} {k : Z → ℂ}
    (R : Edge a b W φ k) (openW : IsOpen W) (hφ : DifferentiableOn ℂ φ W)
    (hk : DifferentiableOn ℂ k W) (dom : W ⊆ bidisk 2) (ran : MapsTo φ W (bidisk 2))
    (p : a.Index → Z → ℂ) (q : b.Index → Z → ℂ)
    (pDiff : ∀ i, DifferentiableOn ℂ (p i) (bidisk 2 ∩ a.U i))
    (qDiff : ∀ i, DifferentiableOn ℂ (q i) (bidisk 2 ∩ b.U i))
    (dp : ∀ i j z, z ∈ bidisk 2 → z ∈ a.U i → z ∈ a.U j → p j z - p i z = a.c i j z)
    (dq : ∀ i j z, z ∈ bidisk 2 → z ∈ b.U i → z ∈ b.U j → q j z - q i z = b.c i j z) :
    ∃ e : Z → ℂ, DifferentiableOn ℂ e W ∧
      ∀ i j z, z ∈ W → z ∈ a.U i → φ z ∈ b.U j →
         e z = R.f i j z + p i z - k z * q j (φ z) :=
  glue_edge a.U b.U a.openU b.openU W (bidisk 2) openW φ k hφ hk ran
    (dom.trans ((ball_subset_ball (by norm_num)).trans a.covered))
    ((ball_subset_ball (by norm_num)).trans b.covered)
    a.c b.c p q (fun i => (pDiff i).mono (inter_subset_inter_left _ dom)) qDiff
    (fun i j z hz => dp i j z (dom hz)) dq R.f R.fDiff R.changeFrame

set_option maxHeartbeats 1300000 in
theorem no_normalized_square (F : NormalizedSquare.{v}) : False := by
  obtain ⟨b₀,d₀,j₀⟩ := solve_corner F.c00
  obtain ⟨b₁,d₁,j₁⟩ := solve_corner F.c10
  obtain ⟨b₂,d₂,j₂⟩ := solve_corner F.c01
  obtain ⟨b₃,d₃,j₃⟩ := solve_corner F.c11
  obtain ⟨a,ha,ea⟩ := solve_edge F.row0 rowOpen rowDiff rowScaleDiff
    (fun _ h => h.2.1) (fun _ h => h.2.2) b₀ b₁ d₀ d₁ j₀ j₁
  obtain ⟨b,hb,eb⟩ := solve_edge F.row1 rowOpen rowDiff rowScaleDiff
    (fun _ h => h.2.1) (fun _ h => h.2.2) b₂ b₃ d₂ d₃ j₂ j₃
  obtain ⟨c,hc,ec⟩ := solve_edge F.col0 colOpen colDiff colScaleDiff
    (fun _ h => h.2.1) (fun _ h => h.2.2) b₀ b₂ d₀ d₂ j₀ j₂
  obtain ⟨d,hd,ed⟩ := solve_edge F.col1 colOpen colDiff colScaleDiff
    (fun _ h => h.2.1) (fun _ h => h.2.2) b₁ b₃ d₁ d₃ j₁ j₃
  let A := fun x y => -a (x,y)
  let B := fun x y => -b (x,y)
  let C := fun y x => c (x,y)
  let D := fun y x => d (x,y)
  have f₁ (x : ℂ) : Differentiable ℂ (fun y : ℂ => (x,y)) :=
    (differentiable_const x).prodMk differentiable_id
  have f₂ (y : ℂ) : Differentiable ℂ (fun x : ℂ => (x,y)) :=
    differentiable_id.prodMk (differentiable_const y)
  have hnormal := no_four_edges A B C D
  apply hnormal
  · intro t
    exact (ha.comp (f₁ _).differentiableOn (fun _ hy => row_unit hy)).neg
  · intro t
    exact (hb.comp (f₁ _).differentiableOn (fun _ hy => row_unit hy)).neg
  · intro s
    exact hc.comp (f₂ _).differentiableOn (fun _ hx => col_unit hx)
  · intro s
    exact hd.comp (f₂ _).differentiableOn (fun _ hx => col_unit hx)
  · have hcont := continuous_circleMap 0 1
    have iz := hcont.inv₀ z_ne
    have p : Continuous (fun q : ℝ × ℝ => (z q.1,z q.2)) :=
      (hcont.comp continuous_fst).prodMk (hcont.comp continuous_snd)
    have q : Continuous (fun q : ℝ × ℝ => (z q.1,(z q.2)⁻¹)) :=
      (hcont.comp continuous_fst).prodMk (iz.comp continuous_snd)
    exact (ha.continuousOn.comp_continuous p (fun q => row_unit (z_disk q.2))).neg.add
      (((iz.comp continuous_snd).pow 2).mul
        (hb.continuousOn.comp_continuous q (fun q => row_unit (iz_disk q.2))).neg)
  · have hcont := continuous_circleMap 0 1
    have iz := hcont.inv₀ z_ne
    have p : Continuous (fun q : ℝ × ℝ => (z q.1,z q.2)) :=
      (hcont.comp continuous_fst).prodMk (hcont.comp continuous_snd)
    have q : Continuous (fun q : ℝ × ℝ => ((z q.1)⁻¹,z q.2)) :=
      (iz.comp continuous_fst).prodMk (hcont.comp continuous_snd)
    exact (hc.continuousOn.comp_continuous p (fun q => col_unit (z_disk q.1))).add
      (((iz.comp continuous_fst).pow 2).mul
        (hd.continuousOn.comp_continuous q (fun q => col_unit (iz_disk q.1))))
  · intro t s
    let p : Z := (z t,z s)
    have hp : p ∈ bidisk 2 := mem_bidisk_pair (z_disk t) (z_disk s)
    have hR : p ∈ rowOverlap := row_unit (z_disk s)
    have hC : p ∈ colOverlap := col_unit (z_disk t)
    have hRC : flipRow p ∈ colOverlap := col_unit (iz_disk t)
    have hCR : flipCol p ∈ rowOverlap := row_unit (iz_disk s)
    have hqq : flipRow (flipCol p) = flipCol (flipRow p) := rfl
    have idx (w : Corner) {q : Z} (hq : q ∈ bidisk 2) : ∃ i, q ∈ w.U i :=
      mem_iUnion.mp (w.covered (ball_subset_ball (by norm_num) hq))
    obtain ⟨i,hi⟩ := idx F.c00 hp
    obtain ⟨j,hj⟩ := idx F.c10 hR.2.2
    obtain ⟨k,hk⟩ := idx F.c01 hC.2.2
    obtain ⟨l,hl⟩ := idx F.c11 hRC.2.2
    have E₀ := F.square t s i j k l hi hj hk hl
    have E₁ := ea i j p hR hi hj
    have E₂ := eb k l (flipCol p) hCR hk (hqq.symm ▸ hl)
    have E₃ := ec i k p hC hi hk
    have E₄ := ed j l (flipRow p) hRC hj hl
    rw [hqq] at E₂
    change -a p + p.2⁻¹ ^ 2 * -b (flipCol p) +
      (c p + p.1⁻¹ ^ 2 * d (flipRow p)) = 1 / (p.1*p.2)
    rw [E₁,E₂,E₃,E₄]
    dsimp [rowScale,colScale,flipRow,flipCol,p] at E₀ ⊢
    linear_combination -E₀

end S100.CauchyGreen

noncomputable section
open Complex Filter Set
open scoped Topology

namespace S100.Jets

/-- Differentiating the ordinary equality between the two chart paths gives
the additive square relation for the four normalized ratios. -/
theorem square_of_ratios (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (F G H J : ℂ → ℂ) (f g h j : ℂ)
    (fD : HasDerivAt F f 0) (gD : HasDerivAt G g 0)
    (hD : HasDerivAt H h 0) (jD : HasDerivAt J j 0)
    (f₀ : F 0 = 1) (g₀ : G 0 = 1) (h₀ : H 0 = 1) (j₀ : J 0 = 1)
    (eq : (fun t => (x^2 * ((x*y+t)/x)^3) * (F t * G t)) =ᶠ[𝓝 (0:ℂ)]
      fun t => (y^3 * ((x*y+t)/y)^2) * (H t * J t)) :
    f + g - h - j = -(1/(x*y)) := by
  let R := fun t : ℂ => (x^2 * ((x*y+t)/x)^3)/(y^3 * ((x*y+t)/y)^2)
  have hR : HasDerivAt R (1/(x*y)) 0 := S79.Quadric.square_deriv x y hx hy
  have R₀ : R 0 = 1 := by
    change (x^2 * ((x*y+0)/x)^3)/(y^3 * ((x*y+0)/y)^2) = 1
    rw [S79.Quadric.square_ratio x y 0 hx hy (by simpa using mul_ne_zero hx hy)]
    simp
  have n₀ : y^3 * ((x*y+0)/y)^2 ≠ 0 := by exact mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ (div_ne_zero (by simpa using mul_ne_zero hx hy) hy))
  have n := (((isOpen_ne.preimage (show Continuous (fun t : ℂ => y^3 * ((x*y+t)/y)^2) from by
    fun_prop))).mem_nhds n₀)
  have e : (fun t => R t * (F t * G t)) =ᶠ[𝓝 (0:ℂ)] fun t => H t * J t := by
    filter_upwards [n,eq] with t hn he
    change _ / (y^3 * ((x*y+t)/y)^2) * (F t * G t) = H t * J t
    rw [div_mul_eq_mul_div, div_eq_iff hn]
    exact he.trans (mul_comm _ _)
  have P := hR.mul (fD.mul gD)
  have Q := hD.mul jD
  simp only [Pi.mul_apply,f₀,g₀,R₀,one_mul,mul_one] at P
  simp only [h₀,j₀,one_mul,mul_one] at Q
  have E := (P.congr_of_eventuallyEq e.symm).unique Q
  linear_combination E

theorem change_frame_jet (F G C D : ℂ → ℂ) (f g c d : ℂ)
    (hF : HasDerivAt F f 0) (hG : HasDerivAt G g 0)
    (hC : HasDerivAt C c 0) (hD : HasDerivAt D d 0)
    (f₀ : F 0 = 1) (g₀ : G 0 = 1) (c₀ : C 0 = 1) (d₀ : D 0 = 1)
    (eq : (fun t => C t * G t) =ᶠ[𝓝 (0:ℂ)] fun t => F t * D t) :
    g = f - c + d := by
  have P := hC.mul hG
  have Q := hF.mul hD
  simp only [c₀,g₀,one_mul,mul_one] at P
  simp only [f₀,d₀,one_mul,mul_one] at Q
  have E := (P.congr_of_eventuallyEq eq.symm).unique Q
  linear_combination E

end S100.Jets

noncomputable section
open Complex Set Filter Metric
open scoped Topology ContDiff

namespace S100.CauchyGreen
open S100.Jets

private abbrev Q := Z × ℂ

universe u

/-- Scalar transition functions normalized using the given determinant
on the central submanifold. Their actual ambient cocycle holds as germs. -/
structure CornerRatios where
  Index : Type u
  U : Index → Set Z
  openU : ∀ i, IsOpen (U i)
  covered : bidisk 3 ⊆ ⋃ i, U i
  r : Index → Index → Q → ℂ
  analytic : ∀ i j z, z ∈ U i → z ∈ U j → AnalyticAt ℂ (r i j) (z,0)
  one : ∀ i j z, z ∈ U i → z ∈ U j → r i j (z,0) = 1
  cocycle : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k →
    (fun t => r i j (z,t) * r j k (z,t)) =ᶠ[𝓝 (0:ℂ)] fun t => r i k (z,t)

def CornerRatios.toCorner (a : CornerRatios.{u}) : Corner.{u} where
  Index := a.Index
  U := a.U
  openU := a.openU
  covered := a.covered
  c i j := normalJet (a.r i j)
  analytic i j z hz := normalJet_analytic (a.analytic i j z hz.1 hz.2)
  cocycle i j k z hi hj hk := normalJet_additive (a.analytic i j z hi hj).differentiableAt
    (a.analytic j k z hj hk).differentiableAt (a.one i j z hi hj) (a.one j k z hj hk)
    (a.cocycle i j k z hi hj hk) (a.analytic i k z hi hk).differentiableAt

structure EdgeRatios (a b : CornerRatios.{u}) (W : Set Z) (φ : Z → Z) (s : Z → ℂ) where
  curve : Z → ℂ → Q
  atZero : ∀ z ∈ W, curve z 0 = (φ z,0)
  dBase : ∀ z ∈ W, DifferentiableAt ℂ (fun t => (curve z t).1) 0
  dNormal : ∀ z ∈ W, HasDerivAt (fun t => (curve z t).2) (s z) 0
  r : a.Index → b.Index → Q → ℂ
  analytic : ∀ i j z, z ∈ W → z ∈ a.U i → φ z ∈ b.U j → AnalyticAt ℂ (r i j) (z,0)
  one : ∀ i j z, z ∈ W → z ∈ a.U i → φ z ∈ b.U j → r i j (z,0) = 1
  frames : ∀ i i' j j' z, z ∈ W → z ∈ a.U i → z ∈ a.U i' →
    φ z ∈ b.U j → φ z ∈ b.U j' →
    (fun t => a.r i i' (z,t) * r i' j' (z,t)) =ᶠ[𝓝 (0:ℂ)]
      fun t => r i j (z,t) * b.r j j' (curve z t)

theorem EdgeRatios.corner_deriv {a b : CornerRatios.{u}} {W : Set Z} {φ : Z → Z} {s : Z → ℂ}
    (R : EdgeRatios a b W φ s) {z : Z} (hz : z ∈ W) {i j : b.Index}
    (hi : φ z ∈ b.U i) (hj : φ z ∈ b.U j) :
    HasDerivAt (fun t => b.r i j (R.curve z t)) (s z * normalJet (b.r i j) (φ z)) 0 := by
  have E : (fun y => b.r i j (y,0)) =ᶠ[𝓝 (φ z)] fun _ => 1 :=
    Filter.Eventually.mono (((b.openU i).inter (b.openU j)).mem_nhds ⟨hi,hj⟩)
      (fun y hy => b.one i j y hy.1 hy.2)
  exact normalJet_change (b.analytic i j _ hi hj).differentiableAt E
    (congrArg Prod.fst (R.atZero z hz)) (congrArg Prod.snd (R.atZero z hz))
    (R.dBase z hz).hasDerivAt (R.dNormal z hz)

def EdgeRatios.toEdge {a b : CornerRatios.{u}} {W : Set Z} {φ : Z → Z} {s : Z → ℂ}
    (R : EdgeRatios a b W φ s) : Edge a.toCorner b.toCorner W φ s where
  f i j := normalJet (R.r i j)
  fDiff i j z hz := (normalJet_analytic (R.analytic i j z hz.1.1 hz.1.2 hz.2)).differentiableAt.differentiableWithinAt
  changeFrame i i' j j' z hz hi hi' hj hj' := by
    have H := R.corner_deriv hz hj hj'
    have h₀ : b.r j j' (R.curve z 0) = 1 := by rw [R.atZero z hz]; exact b.one j j' _ hj hj'
    exact change_frame_jet _ _ _ _ _ _ _ _
      (normalJet_fixed (R.analytic i j z hz hi hj).differentiableAt)
      (normalJet_fixed (R.analytic i' j' z hz hi' hj').differentiableAt)
      (normalJet_fixed (a.analytic i i' z hi hi').differentiableAt) H
      (R.one i j z hz hi hj) (R.one i' j' z hz hi' hj')
      (a.one i i' z hi hi') h₀ (R.frames i i' j j' z hz hi hi' hj hj')


end S100.CauchyGreen

noncomputable section
open Complex Set Filter Metric
open scoped Topology ContDiff

namespace S100.CauchyGreen
open S100.Jets S79.Quadric

universe v

/-- Raw determinant transition ratios. The square identity is the usual
multiplicative cocycle identity, with the canonical degrees factored out. -/
structure RawSquare where
  c00 : CornerRatios.{v}
  c10 : CornerRatios.{v}
  c01 : CornerRatios.{v}
  c11 : CornerRatios.{v}
  row0 : EdgeRatios c00 c10 rowOverlap flipRow rowScale
  row1 : EdgeRatios c01 c11 rowOverlap flipRow rowScale
  col0 : EdgeRatios c00 c01 colOverlap flipCol colScale
  col1 : EdgeRatios c10 c11 colOverlap flipCol colScale
  square : ∀ t s : ℝ, ∀ i j k l,
    let p : Z := (z t,z s)
    p ∈ c00.U i → flipRow p ∈ c10.U j → flipCol p ∈ c01.U k →
    flipCol (flipRow p) ∈ c11.U l →
    (fun r : ℂ => (p.1^2 * ((p.1*p.2+r)/p.1)^3) *
      (row0.r i j (p,r) * col1.r j l (row0.curve p r))) =ᶠ[𝓝 (0:ℂ)]
    fun r : ℂ => (p.2^3 * ((p.1*p.2+r)/p.2)^2) *
      (col0.r i k (p,r) * row1.r k l (col0.curve p r))

private theorem EdgeRatios.edge_deriv {a b d : CornerRatios.{v}}
    {W W' : Set Z} {φ φ' : Z → Z} {k k' : Z → ℂ}
    (R : EdgeRatios a b W φ k) (T : EdgeRatios b d W' φ' k')
    {z : Z} (hz : z ∈ W) (hz' : φ z ∈ W') (openW' : IsOpen W')
    (i : b.Index) (j : d.Index) (hi : φ z ∈ b.U i) (hj : φ' (φ z) ∈ d.U j)
    (diff : ContinuousAt φ' (φ z)) :
    HasDerivAt (fun t => T.r i j (R.curve z t))
      (k z * normalJet (T.r i j) (φ z)) 0 := by
  have E : (fun y => T.r i j (y,0)) =ᶠ[𝓝 (φ z)] fun _ => 1 := by
    filter_upwards [openW'.mem_nhds hz', (b.openU i).mem_nhds hi,
      diff.preimage_mem_nhds ((d.openU j).mem_nhds hj)] with y h1 h2 h3
    exact T.one i j y h1 h2 h3
  exact normalJet_change (T.analytic i j _ hz' hi hj).differentiableAt E
    (congrArg Prod.fst (R.atZero z hz)) (congrArg Prod.snd (R.atZero z hz))
    (R.dBase z hz).hasDerivAt (R.dNormal z hz)

def RawSquare.toNormalized (R : RawSquare.{v}) : NormalizedSquare.{v} where
  c00 := R.c00.toCorner
  c10 := R.c10.toCorner
  c01 := R.c01.toCorner
  c11 := R.c11.toCorner
  row0 := R.row0.toEdge
  row1 := R.row1.toEdge
  col0 := R.col0.toEdge
  col1 := R.col1.toEdge
  square t s i j k l hi hj hk hl := by
    let p : Z := (z t,z s)
    have hR : p ∈ rowOverlap := row_unit (z_disk s)
    have hC : p ∈ colOverlap := col_unit (z_disk t)
    have hRC : flipRow p ∈ colOverlap := col_unit (iz_disk t)
    have hCR : flipCol p ∈ rowOverlap := row_unit (iz_disk s)
    have hqq : flipRow (flipCol p) = flipCol (flipRow p) := rfl
    have dC := ((colDiff _ hRC).differentiableAt (colOpen.mem_nhds hRC)).continuousAt
    have dR := ((rowDiff _ hCR).differentiableAt (rowOpen.mem_nhds hCR)).continuousAt
    have h₁ := normalJet_fixed (R.row0.analytic i j p hR hi hj).differentiableAt
    have h₂ := R.row0.edge_deriv R.col1 hR hRC colOpen j l hj hl dC
    have h₃ := normalJet_fixed (R.col0.analytic i k p hC hi hk).differentiableAt
    have hl' : flipRow (flipCol p) ∈ R.c11.U l := hqq.symm ▸ hl
    have h₄ := R.col0.edge_deriv R.row1 hC hCR rowOpen k l hk hl' dR
    have e₁ := R.row0.one i j p hR hi hj
    have e₂ : R.col1.r j l (R.row0.curve p 0) = 1 := by
      rw [R.row0.atZero p hR]
      exact R.col1.one j l _ hRC hj hl
    have e₃ := R.col0.one i k p hC hi hk
    have e₄ : R.row1.r k l (R.col0.curve p 0) = 1 := by
      rw [R.col0.atZero p hC]
      exact R.row1.one k l _ hCR hk hl'
    exact square_of_ratios _ _ (z_ne t) (z_ne s) _ _ _ _ _ _ _ _
      h₁ h₂ h₃ h₄ e₁ e₂ e₃ e₄ (R.square t s i j k l hi hj hk hl)

theorem no_raw_square (R : RawSquare.{v}) : False := no_normalized_square R.toNormalized

end S100.CauchyGreen

-- Projective and Segre atlas construction and pivot determinants from S77.

open Filter
open scoped Topology

noncomputable def OMA.mo249050_logDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E → ℂ) (x : E) : E →L[ℂ] ℂ :=
  (g x)⁻¹ • fderiv ℂ g x

lemma OMA.mo249050_logDiff_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x)
    (hfx : f x ≠ 0) (hgx : g x ≠ 0) :
    OMA.mo249050_logDiff (fun z => f z * g z) x =
      OMA.mo249050_logDiff f x + OMA.mo249050_logDiff g x := by
  unfold OMA.mo249050_logDiff
  rw [fderiv_fun_mul hf hg]
  simp only [smul_add, smul_smul]
  have hfg : (f x * g x)⁻¹ * f x = (g x)⁻¹ := by field_simp [hfx, hgx]
  have hgf : (f x * g x)⁻¹ * g x = (f x)⁻¹ := by field_simp [hfx, hgx]
  rw [hfg, hgf, add_comm]

lemma OMA.mo249050_logDiff_cocycle {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : ι → Set E} (hU : ∀ i, IsOpen (U i)) {g : ι → ι → E → ℂ}
    (hdiff : ∀ i j, DifferentiableOn ℂ (g i j) (U i ∩ U j))
    (hunit : ∀ i j x, x ∈ U i ∩ U j → g i j x ≠ 0)
    (hc : ∀ i j k x, x ∈ U i ∩ U j ∩ U k → g i j x * g j k x = g i k x)
    {i j k : ι} {x : E} (hx : x ∈ U i ∩ U j ∩ U k) :
    OMA.mo249050_logDiff (g i k) x =
      OMA.mo249050_logDiff (g i j) x + OMA.mo249050_logDiff (g j k) x := by
  have hij := hx.1
  have hjk : x ∈ U j ∩ U k := ⟨hx.1.2, hx.2⟩
  have heq : (fun z => g i j z * g j k z) =ᶠ[𝓝 x] g i k :=
    Filter.eventually_of_mem ((((hU i).inter (hU j)).inter (hU k)).mem_nhds hx) (hc i j k)
  calc
    _ = OMA.mo249050_logDiff (fun z => g i j z * g j k z) x := by
      unfold OMA.mo249050_logDiff
      have he : (fun z => g i j z * g j k z) x = g i k x := heq.eq_of_nhds
      rw [he, heq.fderiv_eq]
    _ = _ := OMA.mo249050_logDiff_product
      ((hdiff i j).differentiableAt (((hU i).inter (hU j)).mem_nhds hij))
      ((hdiff j k).differentiableAt (((hU j).inter (hU k)).mem_nhds hjk))
      (hunit i j x hij) (hunit j k x hjk)

lemma OMA.mo249050_logDiff_restrict {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {j : E → F} {f : F → ℂ} {x : E} (hj : DifferentiableAt ℂ j x)
    (hf : DifferentiableAt ℂ f (j x)) :
    OMA.mo249050_logDiff (f ∘ j) x =
      (OMA.mo249050_logDiff f (j x)).comp (fderiv ℂ j x) := by
  unfold OMA.mo249050_logDiff
  rw [fderiv_comp x hf hj]
  rfl

open scoped BigOperators

lemma OMA.mo249050_nonnegative_exponent {r : ℕ} (a : Fin (r + 2) → ℤ)
    (ha : ∑ i, a i = -1) : ∃ i, 0 ≤ a i := by
  by_contra! h
  have hsum : ∑ i, a i ≤ ∑ _ : Fin (r + 2), (-1 : ℤ) :=
    Finset.sum_le_sum (fun i _ => by have hi := h i; omega)
  rw [ha] at hsum
  simp at hsum
  omega

lemma OMA.mo249050_segre_monomial_coboundary {K : Type*} [AddCommGroup K]
    (a : Fin 2 → ℤ) (b : Fin 3 → ℤ)
    (ha : ∑ i, a i = -1) (hb : ∑ j, b j = -1)
    (c : (Fin 2 × Fin 3) → (Fin 2 × Fin 3) → K)
    (hc : ∀ i j k, c i j + c j k = c i k)
    (hs : ∀ i j, c i j ≠ 0 →
      (∀ s, a s < 0 → s = i.1 ∨ s = j.1) ∧ (∀ t, b t < 0 → t = i.2 ∨ t = j.2)) :
    ∃ w : (Fin 2 × Fin 3) → K, (∀ i j, c i j = w j - w i) ∧
      ∀ i, w i ≠ 0 → (∀ s, a s < 0 → s = i.1) ∧ (∀ t, b t < 0 → t = i.2) := by
  obtain ⟨p, hp⟩ := OMA.mo249050_nonnegative_exponent (r := 0) a ha
  obtain ⟨q, hq⟩ := OMA.mo249050_nonnegative_exponent (r := 1) b hb
  refine ⟨c (p, q), ?_, ?_⟩
  · intro i j
    rw [eq_sub_iff_add_eq, add_comm]
    exact hc (p, q) i j
  · intro i hi
    obtain ⟨hs₁, hs₂⟩ := hs (p, q) i hi
    refine ⟨?_, ?_⟩
    · intro s hsa
      rcases hs₁ s hsa with rfl | hin
      · exact (not_lt_of_ge hp hsa).elim
      · exact hin
    · intro t htb
      rcases hs₂ t htb with rfl | hin
      · exact (not_lt_of_ge hq htb).elim
      · exact hin


open Complex

noncomputable def OMA.mo249050_monomialLogPeriod (d : ℤ) : ℂ :=
  circleIntegral (fun z : ℂ => deriv (fun w : ℂ => -(w ^ (-d))) z / -(z ^ (-d))) 0 1

lemma OMA.mo249050_monomial_log_period (d : ℤ) :
    OMA.mo249050_monomialLogPeriod d =
      -(d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
  unfold OMA.mo249050_monomialLogPeriod
  calc
    _ = circleIntegral (fun z : ℂ => -(d : ℂ) * z⁻¹) 0 1 := by
      apply circleIntegral.integral_congr (by norm_num)
      intro z hz
      have hz0 : z ≠ 0 := by
        intro h
        subst z
        simp at hz
      change deriv (fun w : ℂ => -(w ^ (-d))) z / -(z ^ (-d)) = -(d : ℂ) * z⁻¹
      rw [deriv.fun_neg (f := fun w : ℂ => w ^ (-d)), deriv_zpow,
        show -d - 1 = -d + (-1) by omega,
        zpow_add₀ hz0, zpow_neg_one, Int.cast_neg]
      field_simp [zpow_ne_zero (-d) hz0, hz0]
    _ = _ := by
      rw [circleIntegral.integral_const_mul]
      congr 1
      simpa only [sub_zero] using
        circleIntegral.integral_sub_center_inv (0 : ℂ) (R := 1) (by norm_num)


open OMA.S_mo_249050
open scoped Manifold ContDiff

lemma OMA.mo249050_euler_periods {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [Subsingleton B]
    (boundary : ℂ →ₗ[ℂ] A) (next : A →ₗ[ℂ] B) (hExact : Function.Exact boundary next)
    (periods : A →ₗ[ℂ] ℂ × ℂ) (hHyperplane : (periods (boundary 1)).1 = (periods (boundary 1)).2)
    (a : A) : (periods a).1 = (periods a).2 := by
  obtain ⟨z, rfl⟩ := (hExact a).mp (Subsingleton.elim _ _)
  have hz : boundary z = z • boundary 1 := by
    rw [← map_smul]
    simp
  rw [hz, map_smul]
  exact congrArg (z • ·) hHyperplane


open Complex OMA.S_mo_249050
open scoped Manifold ContDiff ComplexConjugate BigOperators

namespace OMA.Mo249050Projective

abbrev Vec (n : ℕ) := Fin (n + 1) → ℂ
abbrev Mat (n : ℕ) := Fin (n + 1) → Fin (n + 1) → ℂ

noncomputable def normSqSum {n : ℕ} (v : Vec n) : ℝ :=
  ∑ i, Complex.normSq (v i)

lemma normSqSum_pos {n : ℕ} {v : Vec n} (hv : v ≠ 0) : 0 < normSqSum v := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    apply hv
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (v j))
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

lemma continuous_normSqSum (n : ℕ) : Continuous (normSqSum (n := n)) := by
  exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

noncomputable def projection {n : ℕ} (v : Vec n) : Mat n :=
  fun i j => v i * conj (v j) / (normSqSum v : ℂ)

lemma projection_smul {n : ℕ} {v : Vec n} (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    projection (c • v) = projection v := by
  have hn : normSqSum (c • v) = Complex.normSq c * normSqSum v := by
    simp only [normSqSum, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]
  have hn0 : (normSqSum v : ℂ) ≠ 0 := ofReal_ne_zero.mpr (normSqSum_pos hv).ne'
  have hc' : conj c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc
  funext i j
  change (c * v i) * conj (c * v j) / (normSqSum (c • v) : ℂ) =
    v i * conj (v j) / (normSqSum v : ℂ)
  rw [hn, Complex.ofReal_mul, ← Complex.mul_conj c, map_mul]
  field_simp [hc, hc', hn0]

lemma continuousOn_projection {n : ℕ} :
    ContinuousOn (projection (n := n)) {v : Vec n | v ≠ 0} := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  apply ((continuous_apply i).mul (Complex.continuous_conj.comp (continuous_apply j))).continuousOn.div
  · exact (Complex.continuous_ofReal.comp (continuous_normSqSum n)).continuousOn
  · intro v hv
    exact Complex.ofReal_ne_zero.mpr (normSqSum_pos hv).ne'

abbrev Space (n : ℕ) := { A : Mat n // A ∈ Set.range (fun v : {v : Vec n // v ≠ 0} => projection v.val) }

noncomputable def mk {n : ℕ} (v : Vec n) (hv : v ≠ 0) : Space n :=
  ⟨projection v, ⟨⟨v, hv⟩, rfl⟩⟩

lemma compact_space (n : ℕ) : CompactSpace (Space n) := by
  apply isCompact_iff_compactSpace.mp
  have hset : Set.range (fun v : {v : Vec n // v ≠ 0} => projection v.val) =
      projection '' Metric.sphere (0 : Vec n) 1 := by
    ext A
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      let c : ℂ := (‖v‖ : ℂ)⁻¹
      have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hvnorm)
      refine ⟨c • v, ?_, projection_smul hv hc⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul]
      have hn : ‖c‖ = ‖v‖⁻¹ := by simp [c, Complex.norm_real]
      rw [hn, inv_mul_cancel₀ hvnorm]
    · rintro ⟨v, hv, rfl⟩
      have hv0 : v ≠ (0 : Vec n) := by
        intro h
        subst v
        simp at hv
      exact ⟨⟨v, hv0⟩, rfl⟩
  rw [hset]
  apply (isCompact_sphere _ _).image_of_continuousOn
  apply continuousOn_projection.mono
  intro v hv h
  subst v
  simp at hv

lemma diag_ne_zero_iff {n : ℕ} {v : Vec n} (hv : v ≠ 0) (i : Fin (n + 1)) :
    projection v i i ≠ 0 ↔ v i ≠ 0 := by
  have hnorm : (normSqSum v : ℂ) ≠ 0 := ofReal_ne_zero.mpr (normSqSum_pos hv).ne'
  change v i * conj (v i) / (normSqSum v : ℂ) ≠ 0 ↔ v i ≠ 0
  simp [div_eq_zero_iff, hnorm]

lemma exists_diag_ne_zero {n : ℕ} (A : Space n) : ∃ i, A.val i i ≠ 0 := by
  rcases A.property with ⟨⟨v, hv⟩, hh⟩
  by_contra! h
  apply hv
  funext i
  have hzero := h i
  rw [← hh] at hzero
  by_contra hi
  exact ((diag_ne_zero_iff hv i).mpr hi) hzero

noncomputable def insertCoord {n : ℕ} (i : Fin (n + 1)) (w : ComplexModel n) : Vec n :=
  Fin.succAboveCases i 1 (EuclideanSpace.equiv (Fin n) ℂ w)

@[simp] lemma insertCoord_pivot {n : ℕ} (i : Fin (n + 1)) (w : ComplexModel n) :
    insertCoord i w i = 1 := by
  simp [insertCoord]

@[simp] lemma insertCoord_other {n : ℕ} (i : Fin (n + 1)) (w : ComplexModel n) (j : Fin n) :
    insertCoord i w (i.succAbove j) = EuclideanSpace.equiv (Fin n) ℂ w j := by
  simp [insertCoord]

lemma insertCoord_ne_zero {n : ℕ} (i : Fin (n + 1)) (w : ComplexModel n) :
    insertCoord i w ≠ 0 := by
  intro h
  have h1 := congrFun h i
  simp at h1

lemma continuous_insertCoord {n : ℕ} (i : Fin (n + 1)) : Continuous (insertCoord i) := by
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [insertCoord_pivot] using (continuous_const : Continuous (fun _ : ComplexModel n => (1 : ℂ)))
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [show (fun w : ComplexModel n => insertCoord i w (i.succAbove k)) =
        (fun v : Fin n → ℂ => v k) ∘ (EuclideanSpace.equiv (Fin n) ℂ) by
          funext w
          exact insertCoord_other i w k]
    exact (continuous_apply k).comp (EuclideanSpace.equiv (Fin n) ℂ).continuous

noncomputable def chartFn {n : ℕ} (i : Fin (n + 1)) (A : Space n) : ComplexModel n :=
  (EuclideanSpace.equiv (Fin n) ℂ).symm (fun j => A.val (i.succAbove j) i / A.val i i)

noncomputable def chartInv {n : ℕ} (i : Fin (n + 1)) (w : ComplexModel n) : Space n :=
  mk (insertCoord i w) (insertCoord_ne_zero i w)

lemma projection_ratio {n : ℕ} {v : Vec n} (hv : v ≠ 0)
    {i : Fin (n + 1)} (hi : v i ≠ 0) (j : Fin (n + 1)) :
    projection v j i / projection v i i = v j / v i := by
  have hn : (normSqSum v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normSqSum_pos hv).ne'
  have hic : conj (v i) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hi
  unfold projection
  field_simp [hn, hi, hic]

lemma chartFn_mk {n : ℕ} {v : Vec n} (hv : v ≠ 0) (i : Fin (n + 1)) (hi : v i ≠ 0) :
    chartFn i (mk v hv) = (EuclideanSpace.equiv (Fin n) ℂ).symm (fun j => v (i.succAbove j) / v i) := by
  unfold chartFn mk
  congr 1
  funext j
  exact projection_ratio hv hi _

lemma chartFn_chartInv {n : ℕ} (i : Fin (n + 1)) (w : ComplexModel n) : chartFn i (chartInv i w) = w := by
  rw [chartInv, chartFn_mk _ i (by simp)]
  simp

lemma chartInv_chartFn {n : ℕ} (i : Fin (n + 1)) (A : Space n) (hA : A.val i i ≠ 0) :
    chartInv i (chartFn i A) = A := by
  obtain ⟨⟨v, hv⟩, hvA⟩ := A.property
  have heq : A = mk v hv := Subtype.ext hvA.symm
  have hi : v i ≠ 0 := (diag_ne_zero_iff hv i).mp (by rwa [← hvA] at hA)
  have hin : insertCoord i ((EuclideanSpace.equiv (Fin n) ℂ).symm
      (fun j => v (i.succAbove j) / v i)) = (v i)⁻¹ • v := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [Pi.smul_apply, inv_mul_cancel₀ hi]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Pi.smul_apply, div_eq_mul_inv, mul_comm]
  apply Subtype.ext
  change projection (insertCoord i (chartFn i A)) = A.val
  rw [heq, chartFn_mk hv i hi, hin, projection_smul hv (inv_ne_zero hi)]
  rfl

lemma continuous_entry {n : ℕ} (i j : Fin (n + 1)) : Continuous (fun A : Space n => A.val i j) := by
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

lemma chartFn_continuousOn {n : ℕ} (i : Fin (n + 1)) :
    ContinuousOn (chartFn i) {A : Space n | A.val i i ≠ 0} := by
  apply (EuclideanSpace.equiv (Fin n) ℂ).symm.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro j
  exact (continuous_entry (i.succAbove j) i).continuousOn.div (continuous_entry i i).continuousOn
    (fun _ h => h)

lemma chartInv_continuous {n : ℕ} (i : Fin (n + 1)) : Continuous (chartInv i) := by
  have hc : Continuous (fun w : ComplexModel n => projection (insertCoord i w)) := by
    apply continuousOn_univ.mp
    exact continuousOn_projection.comp (continuous_insertCoord i).continuousOn
      (fun w _ => insertCoord_ne_zero i w)
  exact hc.subtype_mk _

noncomputable def chart {n : ℕ} (i : Fin (n + 1)) : OpenPartialHomeomorph (Space n) (ComplexModel n) where
  toFun := chartFn i
  invFun := chartInv i
  source := {A : Space n | A.val i i ≠ 0}
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun w _ => (diag_ne_zero_iff (insertCoord_ne_zero i w) i).mpr (by simp)
  left_inv' := chartInv_chartFn i
  right_inv' := fun _ _ => chartFn_chartInv _ _
  continuousOn_toFun := chartFn_continuousOn i
  continuousOn_invFun := (chartInv_continuous i).continuousOn
  open_source := (isOpen_ne (x := (0 : ℂ))).preimage (continuous_entry i i)
  open_target := isOpen_univ

noncomputable instance chartedSpace (n : ℕ) : ChartedSpace (ComplexModel n) (Space n) where
  atlas := Set.range chart
  chartAt := fun A => chart (Classical.choose (exists_diag_ne_zero A))
  mem_chart_source := fun A => Classical.choose_spec (exists_diag_ne_zero A)
  chart_mem_atlas := fun _ => Set.mem_range_self _

lemma contDiff_insertCoord_component {n : ℕ} (i j : Fin (n + 1)) :
    ContDiff ℂ ω (fun w : ComplexModel n => insertCoord i w j) := by
  by_cases hj : j = i
  · subst j
    simpa only [insertCoord_pivot] using (contDiff_const : ContDiff ℂ ω (fun _ : ComplexModel n => (1 : ℂ)))
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [show (fun w : ComplexModel n => insertCoord i w (i.succAbove k)) =
        (EuclideanSpace.proj (𝕜 := ℂ) k : ComplexModel n → ℂ) by
          funext w
          exact insertCoord_other i w k]
    exact (EuclideanSpace.proj (𝕜 := ℂ) k).contDiff

lemma chart_transition {n : ℕ} (i j : Fin (n + 1)) :
    ContDiffOn ℂ ω ((chart i).symm ≫ₕ chart j)
      ((chart i).symm ≫ₕ chart j).source := by
  have hnonzero : ∀ w ∈ ((chart i).symm ≫ₕ chart j).source, insertCoord i w j ≠ 0 := by
    intro w hw
    have hb : projection (insertCoord i w) j j ≠ 0 := hw.2
    exact (diag_ne_zero_iff (insertCoord_ne_zero i w) j).mp hb
  have hratios : ContDiffOn ℂ ω
      (fun w : ComplexModel n => fun k : Fin n => insertCoord i w (j.succAbove k) / insertCoord i w j)
      ((chart i).symm ≫ₕ chart j).source := by
    apply contDiffOn_pi.mpr
    intro k
    exact (contDiff_insertCoord_component i (j.succAbove k)).contDiffOn.fun_div
      (contDiff_insertCoord_component i j).contDiffOn hnonzero
  refine ((EuclideanSpace.equiv (Fin n) ℂ).symm.contDiff.comp_contDiffOn hratios).congr ?_
  intro w hw
  exact chartFn_mk (insertCoord_ne_zero i w) j (hnonzero w hw)

instance hasGroupoid (n : ℕ) : HasGroupoid (Space n) (contDiffGroupoid ω 𝓘(ℂ, ComplexModel n)) := by
  constructor
  intro e e' he he'
  change e ∈ Set.range chart at he
  change e' ∈ Set.range chart at he'
  rcases he with ⟨i, rfl⟩
  rcases he' with ⟨j, rfl⟩
  let t := (chart i).symm ≫ₕ chart j
  change ContDiffOn ℂ ω t (id ⁻¹' t.source ∩ Set.range id) ∧
    ContDiffOn ℂ ω t.symm (id ⁻¹' t.target ∩ Set.range id)
  exact ⟨(chart_transition i j).mono Set.inter_subset_left,
    (chart_transition j i).mono Set.inter_subset_left⟩

instance isManifold (n : ℕ) : IsManifold 𝓘(ℂ, ComplexModel n) ω (Space n) := ⟨⟩

end OMA.Mo249050Projective

namespace OMA.Mo249050Projective

abbrev pairIndex : Fin 2 × Fin 3 ≃ Fin 6 := finProdFinEquiv

noncomputable def tensor (v : Vec 1) (w : Vec 2) : Vec 5 :=
  fun k => v (pairIndex.symm k).1 * w (pairIndex.symm k).2

lemma tensor_ne_zero {v : Vec 1} {w : Vec 2} (hv : v ≠ 0) (hw : w ≠ 0) : tensor v w ≠ 0 := by
  have hvi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hwj : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨i, hi⟩ := hvi
  obtain ⟨j, hj⟩ := hwj
  intro h
  have he := congrFun h (pairIndex (i, j))
  simp only [tensor, Equiv.symm_apply_apply, Pi.zero_apply] at he
  exact mul_ne_zero hi hj he

lemma normSqSum_tensor (v : Vec 1) (w : Vec 2) :
    normSqSum (tensor v w) = normSqSum v * normSqSum w := by
  unfold normSqSum
  rw [← pairIndex.sum_comp (fun k => Complex.normSq (tensor v w k)), Fintype.sum_prod_type]
  simp only [tensor, Equiv.symm_apply_apply, Complex.normSq_mul, ← Finset.mul_sum, ← Finset.sum_mul]

lemma projection_tensor (v : Vec 1) (w : Vec 2) (i j : Fin 6) :
    projection (tensor v w) i j =
      projection v (pairIndex.symm i).1 (pairIndex.symm j).1 *
      projection w (pairIndex.symm i).2 (pairIndex.symm j).2 := by
  simp only [projection, normSqSum_tensor, Complex.ofReal_mul, tensor, map_mul, div_mul_div_comm]
  ring

lemma trace_one {n : ℕ} (A : Space n) : ∑ i, A.val i i = 1 := by
  obtain ⟨⟨v, hv⟩, he⟩ := A.property
  rw [← he]
  simp only [projection, Complex.mul_conj, ← Finset.sum_div]
  have hs := map_sum Complex.ofRealHom (fun i => Complex.normSq (v i)) Finset.univ
  change (normSqSum v : ℂ) = ∑ i, (Complex.normSq (v i) : ℂ) at hs
  rw [← hs]
  exact div_self (Complex.ofReal_ne_zero.mpr (normSqSum_pos hv).ne')

noncomputable def segre (p : Space 1 × Space 2) : Space 5 := by
  refine ⟨fun i j => p.1.val (pairIndex.symm i).1 (pairIndex.symm j).1 *
    p.2.val (pairIndex.symm i).2 (pairIndex.symm j).2, ?_⟩
  rcases p.1.property with ⟨⟨v, hv⟩, he⟩
  rcases p.2.property with ⟨⟨w, hw⟩, hf⟩
  refine ⟨⟨tensor v w, tensor_ne_zero hv hw⟩, ?_⟩
  funext i j
  change projection (tensor v w) i j = _
  change projection v = p.1.val at he
  change projection w = p.2.val at hf
  rw [projection_tensor, he, hf]

@[simp] lemma segre_entry (p : Space 1 × Space 2) (i i' : Fin 2) (j j' : Fin 3) :
    (segre p).val (pairIndex (i, j)) (pairIndex (i', j')) = p.1.val i i' * p.2.val j j' := by
  change p.1.val (pairIndex.symm (pairIndex (i, j))).1 (pairIndex.symm (pairIndex (i', j'))).1 *
    p.2.val (pairIndex.symm (pairIndex (i, j))).2 (pairIndex.symm (pairIndex (i', j'))).2 = _
  simp only [Equiv.symm_apply_apply]

lemma continuous_segre : Continuous segre := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((continuous_entry _ _).comp continuous_fst).mul ((continuous_entry _ _).comp continuous_snd)

lemma segre_injective : Function.Injective segre := by
  intro p q he
  apply Prod.ext
  · apply Subtype.ext
    funext i i'
    have hp : ∑ j : Fin 3, (segre p).val (pairIndex (i, j)) (pairIndex (i', j)) = p.1.val i i' := by
      simp only [segre_entry, ← Finset.mul_sum, trace_one, mul_one]
    have hq : ∑ j : Fin 3, (segre q).val (pairIndex (i, j)) (pairIndex (i', j)) = q.1.val i i' := by
      simp only [segre_entry, ← Finset.mul_sum, trace_one, mul_one]
    rw [← hp, ← hq, he]
  · apply Subtype.ext
    funext j j'
    have hp : ∑ i : Fin 2, (segre p).val (pairIndex (i, j)) (pairIndex (i, j')) = p.2.val j j' := by
      simp only [segre_entry, ← Finset.sum_mul, trace_one, one_mul]
    have hq : ∑ i : Fin 2, (segre q).val (pairIndex (i, j)) (pairIndex (i, j')) = q.2.val j j' := by
      simp only [segre_entry, ← Finset.sum_mul, trace_one, one_mul]
    rw [← hp, ← hq, he]

lemma segre_compact : IsCompact (Set.range segre) := by
  let := compact_space 1
  let := compact_space 2
  exact isCompact_range continuous_segre

noncomputable def segreHomeomorph : Space 1 × Space 2 ≃ₜ Set.range segre := by
  let := compact_space 1
  let := compact_space 2
  exact (continuous_segre.isClosedEmbedding segre_injective).isEmbedding.toHomeomorph

end OMA.Mo249050Projective

namespace OMA.Mo249050Projective

noncomputable def joinModel : (ComplexModel 1 × ComplexModel 2) ≃L[ℂ] ComplexModel 3 :=
  (LinearEquiv.ofFinrankEq (R := ℂ) (ComplexModel 1 × ComplexModel 2) (ComplexModel 3) (by
    simp [Module.finrank_prod, ComplexModel, finrank_euclideanSpace])).toContinuousLinearEquiv

noncomputable def segreChart (p : Fin 2 × Fin 3) :
    OpenPartialHomeomorph (Set.range segre) (ComplexModel 3) :=
  segreHomeomorph.symm.toOpenPartialHomeomorph ≫ₕ
    (((chart p.1).prod (chart p.2)) ≫ₕ joinModel.toHomeomorph.toOpenPartialHomeomorph)

lemma segreChart_inv (p : Fin 2 × Fin 3) (w : ComplexModel 3) :
    (segreChart p).symm w = segreHomeomorph
      (chartInv p.1 (joinModel.symm w).1, chartInv p.2 (joinModel.symm w).2) := rfl

lemma segreChart_apply (p : Fin 2 × Fin 3) (y : Set.range segre) :
    segreChart p y = joinModel
      (chartFn p.1 (segreHomeomorph.symm y).1, chartFn p.2 (segreHomeomorph.symm y).2) := rfl

lemma exists_segreChart (y : Set.range segre) : ∃ p, y ∈ (segreChart p).source := by
  obtain ⟨i, hi⟩ := exists_diag_ne_zero (segreHomeomorph.symm y).1
  obtain ⟨j, hj⟩ := exists_diag_ne_zero (segreHomeomorph.symm y).2
  exact ⟨(i, j), Set.mem_univ _, ⟨hi, hj⟩, Set.mem_univ _⟩

noncomputable instance segreChartedSpace : ChartedSpace (ComplexModel 3) (Set.range segre) where
  atlas := Set.range segreChart
  chartAt := fun y => segreChart (Classical.choose (exists_segreChart y))
  mem_chart_source := fun y => Classical.choose_spec (exists_segreChart y)
  chart_mem_atlas := fun _ => Set.mem_range_self _

set_option maxHeartbeats 150000 in
lemma segreChart_transition (p q : Fin 2 × Fin 3) :
    ContDiffOn ℂ ω ((segreChart p).symm ≫ₕ segreChart q)
      ((segreChart p).symm ≫ₕ segreChart q).source := by
  let s := ((segreChart p).symm ≫ₕ segreChart q).source
  have hleft : Set.MapsTo (fun w : ComplexModel 3 => (joinModel.symm w).1) s
      ((chart p.1).symm ≫ₕ chart q.1).source := by
    intro w hw
    have hc : (segreHomeomorph.symm ((segreChart p).symm w)).1 ∈ (chart q.1).source := hw.2.2.1.1
    rw [segreChart_inv, Homeomorph.symm_apply_apply] at hc
    exact ⟨Set.mem_univ _, hc⟩
  have hright : Set.MapsTo (fun w : ComplexModel 3 => (joinModel.symm w).2) s
      ((chart p.2).symm ≫ₕ chart q.2).source := by
    intro w hw
    have hc : (segreHomeomorph.symm ((segreChart p).symm w)).2 ∈ (chart q.2).source := hw.2.2.1.2
    rw [segreChart_inv, Homeomorph.symm_apply_apply] at hc
    exact ⟨Set.mem_univ _, hc⟩
  have h₁ := (chart_transition p.1 q.1).comp
    (contDiff_fst.comp joinModel.symm.contDiff).contDiffOn hleft
  have h₂ := (chart_transition p.2 q.2).comp
    (contDiff_snd.comp joinModel.symm.contDiff).contDiffOn hright
  refine (joinModel.contDiff.comp_contDiffOn (h₁.prodMk h₂)).congr ?_
  intro w _
  change segreChart q ((segreChart p).symm w) = _
  rw [segreChart_apply, segreChart_inv, Homeomorph.symm_apply_apply]
  rfl

instance segreHasGroupoid : HasGroupoid (Set.range segre) (contDiffGroupoid ω 𝓘(ℂ, ComplexModel 3)) := by
  constructor
  intro e e' he he'
  change e ∈ Set.range segreChart at he
  change e' ∈ Set.range segreChart at he'
  rcases he with ⟨p, rfl⟩
  rcases he' with ⟨q, rfl⟩
  let t := (segreChart p).symm ≫ₕ segreChart q
  change ContDiffOn ℂ ω t (id ⁻¹' t.source ∩ Set.range id) ∧
    ContDiffOn ℂ ω t.symm (id ⁻¹' t.target ∩ Set.range id)
  exact ⟨(segreChart_transition p q).mono Set.inter_subset_left,
    (segreChart_transition q p).mono Set.inter_subset_left⟩

instance segreIsManifold : IsManifold 𝓘(ℂ, ComplexModel 3) ω (Set.range segre) := ⟨⟩

end OMA.Mo249050Projective

namespace OMA.Mo249050Projective

lemma insertCoord_chartFn_component {n : ℕ} (i k : Fin (n + 1)) (A : Space n)
    (hA : A.val i i ≠ 0) :
    insertCoord i (chartFn i A) k = A.val k i / A.val i i := by
  by_cases hk : k = i
  · subst k
    rw [insertCoord_pivot, div_self hA]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [chartFn]

lemma segre_chart_formula (p : Fin 2 × Fin 3) (w : ComplexModel 3) (r : Fin 2 × Fin 3) :
    insertCoord (pairIndex p) (chartFn (pairIndex p) ((segreChart p).symm w).val) (pairIndex r) =
      insertCoord p.1 (joinModel.symm w).1 r.1 * insertCoord p.2 (joinModel.symm w).2 r.2 := by
  let x := chartInv p.1 (joinModel.symm w).1
  let y := chartInv p.2 (joinModel.symm w).2
  have hx : x.val p.1 p.1 ≠ 0 := (diag_ne_zero_iff (insertCoord_ne_zero _ _) _).mpr (by simp)
  have hy : y.val p.2 p.2 ≠ 0 := (diag_ne_zero_iff (insertCoord_ne_zero _ _) _).mpr (by simp)
  have hxy : ((segreChart p).symm w).val = segre (x, y) := by
    rw [segreChart_inv]
    rfl
  rw [hxy, insertCoord_chartFn_component _ _ _ (by rw [segre_entry]; exact mul_ne_zero hx hy),
    segre_entry, segre_entry, ← div_mul_div_comm]
  change x.val r.1 p.1 / x.val p.1 p.1 * (y.val r.2 p.2 / y.val p.2 p.2) = _
  rw [← insertCoord_chartFn_component _ _ _ hx, ← insertCoord_chartFn_component _ _ _ hy]
  dsimp only [x, y]
  rw [chartFn_chartInv, chartFn_chartInv]

lemma ambient_chart_mem (p : Fin 2 × Fin 3) (w : ComplexModel 3) :
    ((segreChart p).symm w).val ∈ (chart (pairIndex p)).source := by
  rw [segreChart_inv]
  change (segre (chartInv p.1 (joinModel.symm w).1, chartInv p.2 (joinModel.symm w).2)).val
    (pairIndex p) (pairIndex p) ≠ 0
  rw [segre_entry]
  exact mul_ne_zero ((diag_ne_zero_iff (insertCoord_ne_zero _ _) _).mpr (by simp))
    ((diag_ne_zero_iff (insertCoord_ne_zero _ _) _).mpr (by simp))

end OMA.Mo249050Projective


namespace OMA.Mo249050Projective

abbrev SegreLayout := (Fin 1 ⊕ Fin 2) ⊕ Fin 2

def segreLayoutFull (p : Fin 2 × Fin 3) : SegreLayout → Fin 6
  | .inl (.inl k) => pairIndex (p.1.succAbove k, p.2)
  | .inl (.inr k) => pairIndex (p.1, p.2.succAbove k)
  | .inr k => pairIndex (p.1.succAbove 0, p.2.succAbove k)

def segreLayout (p : Fin 2 × Fin 3) (k : SegreLayout) : Fin 5 :=
  Fin.succAboveCases (pairIndex p) 0 id (segreLayoutFull p k)

lemma segreLayout_bijective (p : Fin 2 × Fin 3) : Function.Bijective (segreLayout p) := by
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> decide

lemma segreLayout_above (p : Fin 2 × Fin 3) (k : SegreLayout) :
    (pairIndex p).succAbove (segreLayout p k) = segreLayoutFull p k := by
  have hn : segreLayoutFull p k ≠ pairIndex p := by
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hn
  unfold segreLayout
  rw [← hr]
  simp

noncomputable def segreLayoutEquiv (p : Fin 2 × Fin 3) : SegreLayout ≃ Fin 5 :=
  Equiv.ofBijective _ (segreLayout_bijective p)

end OMA.Mo249050Projective

namespace OMA.Mo249050Projective

abbrev SegreCoordinates := (ComplexModel 1 × ComplexModel 2) × ComplexModel 2

noncomputable def splitCoordinates (p : Fin 2 × Fin 3) : ComplexModel 5 ≃L[ℂ] SegreCoordinates :=
  let rearrange := (LinearEquiv.piCongrLeft ℂ (fun _ : Fin 5 => ℂ) (segreLayoutEquiv p)).symm
  let splitOuter := LinearEquiv.sumPiEquivProdPi ℂ (Fin 1 ⊕ Fin 2) (Fin 2) (fun _ => ℂ)
  let splitInner := LinearEquiv.sumPiEquivProdPi ℂ (Fin 1) (Fin 2) (fun _ => ℂ)
  let putModels := ((EuclideanSpace.equiv (Fin 1) ℂ).symm.prodCongr
    (EuclideanSpace.equiv (Fin 2) ℂ).symm).prodCongr (EuclideanSpace.equiv (Fin 2) ℂ).symm
  ((((EuclideanSpace.equiv (Fin 5) ℂ).toLinearEquiv.trans rearrange).trans splitOuter).trans
    (splitInner.prodCongr (LinearEquiv.refl ℂ (Fin 2 → ℂ)))).toContinuousLinearEquiv.trans putModels

noncomputable def crossTerm (a : ComplexModel 1 × ComplexModel 2) : ComplexModel 2 :=
  (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1) a.1) • a.2

lemma contDiff_crossTerm : ContDiff ℂ ω crossTerm :=
  ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).contDiff.comp contDiff_fst).smul contDiff_snd

lemma splitCoordinates_segre (p : Fin 2 × Fin 3) (w : ComplexModel 3) :
    splitCoordinates p (chartFn (pairIndex p) ((segreChart p).symm w).val) =
      (joinModel.symm w, crossTerm (joinModel.symm w)) := by
  let a := chartFn (pairIndex p) ((segreChart p).symm w).val
  have hformula (k : SegreLayout) : EuclideanSpace.equiv (Fin 5) ℂ a (segreLayout p k) =
      insertCoord p.1 (joinModel.symm w).1 (pairIndex.symm (segreLayoutFull p k)).1 *
        insertCoord p.2 (joinModel.symm w).2 (pairIndex.symm (segreLayoutFull p k)).2 := by
    rw [← insertCoord_other (pairIndex p) a, segreLayout_above]
    simpa only [Equiv.apply_symm_apply] using
      segre_chart_formula p w (pairIndex.symm (segreLayoutFull p k))
  apply Prod.ext
  · apply Prod.ext
    · apply (EuclideanSpace.equiv (Fin 1) ℂ).injective
      funext k
      change EuclideanSpace.equiv (Fin 5) ℂ a (segreLayout p (.inl (.inl k))) = _
      rw [hformula]
      simp only [segreLayoutFull, Equiv.symm_apply_apply, insertCoord_pivot, insertCoord_other, mul_one]
    · apply (EuclideanSpace.equiv (Fin 2) ℂ).injective
      funext k
      change EuclideanSpace.equiv (Fin 5) ℂ a (segreLayout p (.inl (.inr k))) = _
      rw [hformula]
      simp only [segreLayoutFull, Equiv.symm_apply_apply, insertCoord_pivot, insertCoord_other, one_mul]
  · apply (EuclideanSpace.equiv (Fin 2) ℂ).injective
    funext k
    change EuclideanSpace.equiv (Fin 5) ℂ a (segreLayout p (.inr k)) = _
    rw [hformula]
    simp [segreLayoutFull, crossTerm, smul_eq_mul]

noncomputable def flattenGraph : SegreCoordinates ≃ₜ SegreCoordinates where
  toFun := fun a => (a.1, a.2 - crossTerm a.1)
  invFun := fun a => (a.1, a.2 + crossTerm a.1)
  left_inv := fun a => Prod.ext rfl (sub_add_cancel a.2 (crossTerm a.1))
  right_inv := fun a => Prod.ext rfl (add_sub_cancel_right a.2 (crossTerm a.1))
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub (contDiff_crossTerm.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add (contDiff_crossTerm.continuous.comp continuous_fst))

lemma contDiff_flattenGraph : ContDiff ℂ ω flattenGraph :=
  contDiff_fst.prodMk (contDiff_snd.sub (contDiff_crossTerm.comp contDiff_fst))

lemma contDiff_flattenGraph_symm : ContDiff ℂ ω flattenGraph.symm :=
  contDiff_fst.prodMk (contDiff_snd.add (contDiff_crossTerm.comp contDiff_fst))

end OMA.Mo249050Projective

namespace OMA.Mo249050Projective

noncomputable def flattenInModel (p : Fin 2 × Fin 3) : ComplexModel 5 ≃ₜ ComplexModel 5 :=
  (splitCoordinates p).toHomeomorph.trans (flattenGraph.trans (splitCoordinates p).symm.toHomeomorph)

noncomputable def flattenedChart (p : Fin 2 × Fin 3) : OpenPartialHomeomorph (Space 5) (ComplexModel 5) :=
  chart (pairIndex p) ≫ₕ (flattenInModel p).toOpenPartialHomeomorph

lemma flatten_mem_groupoid (p : Fin 2 × Fin 3) :
    (flattenInModel p).toOpenPartialHomeomorph ∈ contDiffGroupoid ω 𝓘(ℂ, ComplexModel 5) := by
  have h₁ := (splitCoordinates p).symm.contDiff.comp (contDiff_flattenGraph.comp (splitCoordinates p).contDiff)
  have h₂ := (splitCoordinates p).symm.contDiff.comp (contDiff_flattenGraph_symm.comp (splitCoordinates p).contDiff)
  change ContDiffOn ℂ ω (flattenInModel p) (id ⁻¹' Set.univ ∩ Set.range id) ∧
    ContDiffOn ℂ ω (flattenInModel p).symm (id ⁻¹' Set.univ ∩ Set.range id)
  exact ⟨h₁.contDiffOn, h₂.contDiffOn⟩

lemma flattenedChart_mem (p : Fin 2 × Fin 3) :
    flattenedChart p ∈ IsManifold.maximalAtlas 𝓘(ℂ, ComplexModel 5) ω (Space 5) := by
  let G := contDiffGroupoid ω 𝓘(ℂ, ComplexModel 5)
  let e := (flattenInModel p).toOpenPartialHomeomorph
  have he : e ∈ G := flatten_mem_groupoid p
  intro c hc
  change c ∈ Set.range chart at hc
  obtain ⟨q, rfl⟩ := hc
  constructor
  · change (e.symm ≫ₕ (chart (pairIndex p)).symm) ≫ₕ chart q ∈ G
    rw [OpenPartialHomeomorph.trans_assoc]
    exact G.trans (G.symm he) (HasGroupoid.compatible (Set.mem_range_self _) (Set.mem_range_self _))
  · change (chart q).symm ≫ₕ (chart (pairIndex p) ≫ₕ e) ∈ G
    rw [← OpenPartialHomeomorph.trans_assoc]
    exact G.trans (HasGroupoid.compatible (Set.mem_range_self _) (Set.mem_range_self _)) he

lemma segre_immersion : Manifold.IsImmersion 𝓘(ℂ, ComplexModel 3) 𝓘(ℂ, ComplexModel 5) ω
    (Subtype.val : Set.range segre → Space 5) := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := ComplexModel 2)
  intro y
  obtain ⟨p, hp⟩ := exists_segreChart y
  let e : (ComplexModel 3 × ComplexModel 2) ≃L[ℂ] ComplexModel 5 :=
    (joinModel.symm.prodCongr (ContinuousLinearEquiv.refl ℂ (ComplexModel 2))).trans
      (splitCoordinates p).symm
  have hsource : (segreChart p).source ⊆ Subtype.val ⁻¹' (flattenedChart p).source := by
    intro z hz
    have he := (segreChart p).left_inv hz
    change z.val ∈ (chart (pairIndex p)).source ∧ chartFn (pairIndex p) z.val ∈ (Set.univ : Set (ComplexModel 5))
    rw [← he]
    exact ⟨ambient_chart_mem p (segreChart p z), Set.mem_univ _⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts e (segreChart p) (flattenedChart p)
    hp (hsource hp) ?_ (flattenedChart_mem p) hsource ?_
  · exact (contDiffGroupoid ω 𝓘(ℂ, ComplexModel 3)).subset_maximalAtlas (Set.mem_range_self p)
  · intro w _
    change (splitCoordinates p).symm (flattenGraph (splitCoordinates p
      (chartFn (pairIndex p) ((segreChart p).symm w).val))) = e (w, 0)
    rw [splitCoordinates_segre]
    change (splitCoordinates p).symm (joinModel.symm w,
      crossTerm (joinModel.symm w) - crossTerm (joinModel.symm w)) = _
    rw [sub_self]
    rfl

end OMA.Mo249050Projective

open scoped ContDiff

namespace S77

noncomputable def pivotChange₂ (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![(z 0)⁻¹, z 1 * (z 0)⁻¹]

lemma pivotChange₁_det (z : ℂ) (hz : z ≠ 0) :
    LinearMap.det (fderiv ℂ (fun w : ℂ => w⁻¹) z).toLinearMap = -(z ^ 2)⁻¹ := by
  rw [LinearMap.det_ring]
  rw [(hasFDerivAt_inv hz).fderiv]
  simp

lemma pivotChange₂_det (z : Fin 2 → ℂ) (hz : z 0 ≠ 0) :
    LinearMap.det (fderiv ℂ pivotChange₂ z).toLinearMap = -(z 0 ^ 3)⁻¹ := by
  let L₀ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let L₁ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  let A : (Fin 2 → ℂ) →L[ℂ] ℂ := (-(z 0 ^ 2)⁻¹) • L₀
  let B : (Fin 2 → ℂ) →L[ℂ] ℂ := z 1 • A + (z 0)⁻¹ • L₁
  have ha : HasFDerivAt (fun w : Fin 2 → ℂ => (w 0)⁻¹) A z := by
    exact (hasDerivAt_inv hz).comp_hasFDerivAt z L₀.hasFDerivAt
  have hb : HasFDerivAt (fun w : Fin 2 → ℂ => w 1 * (w 0)⁻¹) B z := by
    exact L₁.hasFDerivAt.mul ha
  have h : HasFDerivAt pivotChange₂ (ContinuousLinearMap.pi ![A, B]) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ha
    · exact hb
  rw [h.fderiv, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [A, B, L₀, L₁, smul_eq_mul]
  field_simp [hz]

end S77

namespace OMA.Mo249050Projective

lemma changePivotOne (w : ComplexModel 1)
    (hw : EuclideanSpace.equiv (Fin 1) ℂ w 0 ≠ 0) :
    EuclideanSpace.equiv (Fin 1) ℂ (chartFn (1 : Fin 2) (chartInv (0 : Fin 2) w)) 0 =
      (EuclideanSpace.equiv (Fin 1) ℂ w 0)⁻¹ := by
  have he : insertCoord (0 : Fin 2) w (1 : Fin 2) = EuclideanSpace.equiv (Fin 1) ℂ w 0 := by
    exact insertCoord_other (0 : Fin 2) w (0 : Fin 1)
  have hn : insertCoord (0 : Fin 2) w (1 : Fin 2) ≠ 0 := he ▸ hw
  rw [chartInv, chartFn_mk (insertCoord_ne_zero _ _) _ hn, ContinuousLinearEquiv.apply_symm_apply]
  rw [show (1 : Fin 2).succAbove (0 : Fin 1) = (0 : Fin 2) by decide,
    insertCoord_pivot, he, one_div]

lemma changePivotTwo (w : ComplexModel 2)
    (hw : EuclideanSpace.equiv (Fin 2) ℂ w 0 ≠ 0) :
    EuclideanSpace.equiv (Fin 2) ℂ (chartFn (1 : Fin 3) (chartInv (0 : Fin 3) w)) =
      S77.pivotChange₂ (EuclideanSpace.equiv (Fin 2) ℂ w) := by
  have he : insertCoord (0 : Fin 3) w (1 : Fin 3) = EuclideanSpace.equiv (Fin 2) ℂ w 0 := by
    exact insertCoord_other (0 : Fin 3) w (0 : Fin 2)
  have hn : insertCoord (0 : Fin 3) w (1 : Fin 3) ≠ 0 := he ▸ hw
  rw [chartInv, chartFn_mk (insertCoord_ne_zero _ _) _ hn, ContinuousLinearEquiv.apply_symm_apply]
  funext i
  fin_cases i
  · change insertCoord (0 : Fin 3) w ((1 : Fin 3).succAbove (0 : Fin 2)) /
        insertCoord (0 : Fin 3) w 1 = S77.pivotChange₂ (EuclideanSpace.equiv (Fin 2) ℂ w) 0
    rw [show (1 : Fin 3).succAbove (0 : Fin 2) = (0 : Fin 3) by decide,
      insertCoord_pivot, he, one_div]
    rfl
  · change insertCoord (0 : Fin 3) w ((1 : Fin 3).succAbove (1 : Fin 2)) /
        insertCoord (0 : Fin 3) w 1 = S77.pivotChange₂ (EuclideanSpace.equiv (Fin 2) ℂ w) 1
    have hh : insertCoord (0 : Fin 3) w (2 : Fin 3) =
        EuclideanSpace.equiv (Fin 2) ℂ w 1 := insertCoord_other (0 : Fin 3) w (1 : Fin 2)
    rw [show (1 : Fin 3).succAbove (1 : Fin 2) = (2 : Fin 3) by decide, hh, he, div_eq_mul_inv]
    rfl

end OMA.Mo249050Projective


noncomputable section
open OMA.S_mo_249050 Bundle Set
open scoped Manifold ContDiff

namespace S100.BundleFrames

theorem analytic_det {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F →L[ℂ] F} {x : E} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun y => LinearMap.det (f y).toLinearMap) x := by
  let b := Module.finBasis ℂ F
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  let M : F →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((Finsupp.lapply (σ i)).comp b.repr.toLinearMap)
  let v : (F →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F (b i)
  exact (M.analyticAt _).comp ((v.analyticAt _).comp h)

theorem det_trans {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a b : F ≃L[ℂ] F) :
    LinearMap.det (a.trans b).toLinearEquiv.toLinearMap =
      LinearMap.det a.toLinearEquiv.toLinearMap * LinearMap.det b.toLinearEquiv.toLinearMap := by
  change LinearMap.det (b.toLinearEquiv.toLinearMap.comp a.toLinearEquiv.toLinearMap) = _
  rw [LinearMap.det_comp,mul_comm]

theorem det_coordChange_analytic {B : Type*} [TopologicalSpace B] {n m : ℕ}
    [ChartedSpace (ComplexModel n) B] (V : HolomorphicVectorBundle B (H := ComplexModel n) (ComplexModel m))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : E → B) (x : E)
    (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ComplexModel n) ω p x)
    (i j : B) :
    letI := V.addCommMonoid
    letI := V.module
    letI := V.fiberTopology
    letI := V.totalSpaceTopology
    letI := V.fiberBundle
    letI := V.vectorBundle
    letI := V.contMDiffVectorBundle
    let e := trivializationAt (ComplexModel m) V.fiber i
    let f := trivializationAt (ComplexModel m) V.fiber j
    p x ∈ e.baseSet → p x ∈ f.baseSet →
    AnalyticAt ℂ (fun z => LinearMap.det
      ((e.coordChangeL ℂ f (p z) : ComplexModel m →L[ℂ] ComplexModel m).toLinearMap)) x := by
  letI := V.addCommMonoid
  letI := V.module
  letI := V.fiberTopology
  letI := V.totalSpaceTopology
  letI := V.fiberBundle
  letI := V.vectorBundle
  letI := V.contMDiffVectorBundle
  dsimp only
  intro hi hj
  apply analytic_det
  exact (contMDiffAt_iff_contDiffAt.mp (h.coordChangeL hi hj)).analyticAt

theorem det_coordChange_cocycle {B : Type*} [TopologicalSpace B] {n m : ℕ}
    [ChartedSpace (ComplexModel n) B] (V : HolomorphicVectorBundle B (H := ComplexModel n) (ComplexModel m))
    (i j k x : B) :
    letI := V.addCommMonoid
    letI := V.module
    letI := V.fiberTopology
    letI := V.totalSpaceTopology
    letI := V.fiberBundle
    letI := V.vectorBundle
    let E := trivializationAt (ComplexModel m) V.fiber
    x ∈ (E i).baseSet → x ∈ (E j).baseSet → x ∈ (E k).baseSet →
    let D a b := LinearMap.det ((E a).coordChangeL ℂ (E b) x).toLinearEquiv.toLinearMap
    D i j * D j k = D i k := by
  letI := V.addCommMonoid
  letI := V.module
  letI := V.fiberTopology
  letI := V.totalSpaceTopology
  letI := V.fiberBundle
  letI := V.vectorBundle
  dsimp only
  intro hi hj hk
  let E := trivializationAt (ComplexModel m) V.fiber
  change _ = LinearMap.det ((E i).coordChangeL ℂ (E k) x).toLinearEquiv.toLinearMap
  let a := (E i).continuousLinearEquivAt ℂ x hi
  let b := (E j).continuousLinearEquivAt ℂ x hj
  let c := (E k).continuousLinearEquivAt ℂ x hk
  have H : ((E i).coordChangeL ℂ (E j) x).trans ((E j).coordChangeL ℂ (E k) x) =
      (E i).coordChangeL ℂ (E k) x := by
    rw [← Bundle.Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hi,hj⟩,
      ← Bundle.Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hj,hk⟩,
      ← Bundle.Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hi,hk⟩]
    apply DFunLike.coe_injective
    funext u
    change c (b.symm (b (a.symm u))) = c (a.symm u)
    rw [b.symm_apply_apply]
  rw [← H,det_trans]

end S100.BundleFrames

noncomputable section
open OMA.S_mo_249050 Bundle Set
open scoped Manifold ContDiff

namespace S100.BundleFrames

variable {B : Type*} [TopologicalSpace B] {n m : ℕ} [ChartedSpace (ComplexModel n) B]
abbrev H (n : ℕ) := ComplexModel n
variable {E E' : B → Type}
  [(x : B) → TopologicalSpace (E x)] [(x : B) → TopologicalSpace (E' x)]
  [TopologicalSpace (TotalSpace (H m) E)] [TopologicalSpace (TotalSpace (H m) E')]
  [(x : B) → AddCommMonoid (E x)] [(x : B) → AddCommMonoid (E' x)]
  [(x : B) → Module ℂ (E x)] [(x : B) → Module ℂ (E' x)]
  [FiberBundle (H m) E] [FiberBundle (H m) E']
  [VectorBundle ℂ (H m) E] [VectorBundle ℂ (H m) E']
variable (ξ : Trivialization (H m) (π (H m) E)) [MemTrivializationAtlas ξ]
  (ζ : Trivialization (H m) (π (H m) E')) [MemTrivializationAtlas ζ]

def gauge (e : ∀ x, E x ≃L[ℂ] E' x) (x : B) : H m →L[ℂ] H m :=
  (ζ.continuousLinearMapAt ℂ x).comp ((e x : E x →L[ℂ] E' x).comp (ξ.symmL ℂ x))

private theorem gauge_apply (e : ∀ x, E x ≃L[ℂ] E' x) {x : B}
    (hi : x ∈ ξ.baseSet) (hj : x ∈ ζ.baseSet) (v : H m) :
    gauge ξ ζ e x v = (ζ ⟨x,e x (ξ.symm x v)⟩).2 := by
  simp only [gauge,ContinuousLinearMap.comp_apply, Trivialization.symmL_apply ξ hi,
    Trivialization.continuousLinearMapAt_apply_of_mem ℂ ζ hj]
  rfl

theorem gauge_nonzero (e : ∀ x, E x ≃L[ℂ] E' x) {x : B}
    (hi : x ∈ ξ.baseSet) (hj : x ∈ ζ.baseSet) :
    LinearMap.det (gauge ξ ζ e x).toLinearMap ≠ 0 := by
  let G := ((ξ.continuousLinearEquivAt ℂ x hi).symm.trans (e x)).trans
    (ζ.continuousLinearEquivAt ℂ x hj)
  have he : gauge ξ ζ e x = (G : H m →L[ℂ] H m) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [gauge_apply ξ ζ e hi hj]
    rfl
  rw [he]
  exact G.toLinearEquiv.isUnit_det'.ne_zero

theorem gauge_transition
    (ξ' : Trivialization (H m) (π (H m) E)) [MemTrivializationAtlas ξ']
    (ζ' : Trivialization (H m) (π (H m) E')) [MemTrivializationAtlas ζ']
    (e : ∀ x, E x ≃L[ℂ] E' x) {x : B}
    (hi : x ∈ ξ.baseSet) (hi' : x ∈ ξ'.baseSet)
    (hj : x ∈ ζ.baseSet) (hj' : x ∈ ζ'.baseSet) :
    LinearMap.det (gauge ξ ζ e x).toLinearMap *
        LinearMap.det (ζ.coordChangeL ℂ ζ' x).toLinearEquiv.toLinearMap =
      LinearMap.det (ξ.coordChangeL ℂ ξ' x).toLinearEquiv.toLinearMap *
        LinearMap.det (gauge ξ' ζ' e x).toLinearMap := by
  let a := ξ.continuousLinearEquivAt ℂ x hi
  let a' := ξ'.continuousLinearEquivAt ℂ x hi'
  let b := ζ.continuousLinearEquivAt ℂ x hj
  let b' := ζ'.continuousLinearEquivAt ℂ x hj'
  have eqG : gauge ξ ζ e x = (((a.symm.trans (e x)).trans b) : H m →L[ℂ] H m) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [gauge_apply ξ ζ e hi hj]
    rfl
  have eqG' : gauge ξ' ζ' e x = (((a'.symm.trans (e x)).trans b') : H m →L[ℂ] H m) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [gauge_apply ξ' ζ' e hi' hj']
    rfl
  have cb : b.symm.trans b' = ζ.coordChangeL ℂ ζ' x :=
    Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hj,hj'⟩
  have ca : a.symm.trans a' = ξ.coordChangeL ℂ ξ' x :=
    Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hi,hi'⟩
  rw [eqG,eqG',←cb,←ca]
  have C : ((a.symm.trans (e x)).trans b).trans (b.symm.trans b') =
      (a.symm.trans a').trans ((a'.symm.trans (e x)).trans b') := by
    apply DFunLike.coe_injective
    funext v
    change b' (b.symm (b (e x (a.symm v)))) = b' (e x (a'.symm (a' (a.symm v))))
    rw [b.symm_apply_apply,a'.symm_apply_apply]
  have D := congrArg (fun M : H m ≃L[ℂ] H m => LinearMap.det M.toLinearEquiv.toLinearMap) C
  rw [det_trans,det_trans] at D
  exact D

variable [ContMDiffVectorBundle ω (H m) E 𝓘(ℂ,H n)] [ContMDiffVectorBundle ω (H m) E' 𝓘(ℂ,H n)]

set_option maxHeartbeats 1300000 in
theorem gauge_analytic {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (e : ∀ x, E x ≃L[ℂ] E' x)
    (smooth : ContMDiff (𝓘(ℂ,H n).prod 𝓘(ℂ,H m)) (𝓘(ℂ,H n).prod 𝓘(ℂ,H m)) ω
      (fun p : TotalSpace (H m) E => (⟨p.proj,e p.proj p.2⟩ : TotalSpace (H m) E')))
    {p : A → B} {z : A} (hp : ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,H n) ω p z)
    (hi : p z ∈ ξ.baseSet) (hj : p z ∈ ζ.baseSet) :
    AnalyticAt ℂ (fun a => LinearMap.det (gauge ξ ζ e (p a)).toLinearMap) z := by
  let b := Module.finBasis ℂ (H m)
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  let M : H m →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((Finsupp.lapply (σ i)).comp b.repr.toLinearMap)
  apply (M.analyticAt _).comp
  let use : A → B × H m := fun a => (p a,b i)
  let T : TotalSpace (H m) E → TotalSpace (H m) E' := fun v => ⟨v.proj,e v.proj v.2⟩
  let sec : A → TotalSpace (H m) E := fun a => ξ.toOpenPartialHomeomorph.symm (use a)
  have useS : ContMDiffAt 𝓘(ℂ,A) (𝓘(ℂ,H n).prod 𝓘(ℂ,H m)) ω use z :=
    hp.prodMk contMDiffAt_const
  have sm : ContMDiffOn (𝓘(ℂ,H n).prod 𝓘(ℂ,H m)) (𝓘(ℂ,H n).prod 𝓘(ℂ,H m)) ω ξ.toOpenPartialHomeomorph.symm ξ.target :=
    ξ.contMDiffOn_symm
  have invS := sm.contMDiffAt
    (ξ.open_target.mem_nhds (show use z ∈ ξ.target from ξ.mem_target.mpr hi))
  have secS : ContMDiffAt 𝓘(ℂ,A) (𝓘(ℂ,H n).prod 𝓘(ℂ,H m)) ω sec z := invS.comp z useS
  have TsecS : ContMDiffAt 𝓘(ℂ,A) (𝓘(ℂ,H n).prod 𝓘(ℂ,H m)) ω (T ∘ sec) z :=
    smooth.contMDiffAt.comp z secS
  have Ebase (a : A) (ha : p a ∈ ξ.baseSet) :
      sec a = ⟨p a,ξ.symm (p a) (b i)⟩ := (ξ.mk_symm ha _).symm
  have hx : (T ∘ sec) z ∈ ζ.source := by
    change T (sec z) ∈ ζ.source
    rw [Ebase z hi]
    apply ζ.mem_source.mpr
    exact hj
  have A := ((ζ.contMDiffAt_iff hx).mp TsecS).2
  have B : AnalyticAt ℂ (fun a => (ζ ((T ∘ sec) a)).2) z :=
    (contMDiffAt_iff_contDiffAt.mp A).analyticAt
  have near :
      (fun a => gauge ξ ζ e (p a) (b i)) =ᶠ[𝓝 z] fun a => (ζ ((T ∘ sec) a)).2 := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds (ξ.open_baseSet.mem_nhds hi),
      hp.continuousAt.preimage_mem_nhds (ζ.open_baseSet.mem_nhds hj)] with a ha hb
    dsimp only [Function.comp_apply]
    rw [Ebase a ha]
    exact gauge_apply ξ ζ e ha hb (b i)
  exact B.congr near.symm

end S100.BundleFrames

noncomputable section
open OMA.S_mo_249050 OMA.Mo249050Projective Set
open scoped Manifold ContDiff Topology

namespace S100.QuadricAtlas

abbrev Q := (ℂ × ℂ) × ℂ
abbrev P := Fin 2 × Fin 2

def rowOther (r : Fin 2) : Fin 2 := r + 1
def colIncl (c : Fin 2) : Fin 3 := c.castLE (by decide)
def pivot (p : P) : Fin 6 := pairIndex (p.1,colIncl p.2)
def diagonalOther (p : P) : Fin 6 := pairIndex (rowOther p.1,colIncl (rowOther p.2))
def rowVec (i : Fin 2) (x : ℂ) : Vec 1 := fun k => if k = i then 1 else x
def colVec (j : Fin 2) (y : ℂ) : Vec 2 :=
  fun k => if k = colIncl j then 1 else if k.val < 2 then y else 0

def quadVec (p : P) (q : Q) : Vec 5 :=
  tensor (rowVec p.1 q.1.1) (colVec p.2 q.1.2) + Pi.single (diagonalOther p) q.2

private theorem flip_col_ne (i : Fin 2) : colIncl (rowOther i) ≠ colIncl i := by
  fin_cases i <;> decide

private theorem flip_row_ne (i : Fin 2) : rowOther i ≠ i := by
  fin_cases i <;> decide

theorem quad_pivot (p : P) (q : Q) : quadVec p q (pivot p) = 1 := by
  have hn : pivot p ≠ diagonalOther p :=
    fun h => (flip_row_ne p.1) (congrArg Prod.fst (pairIndex.injective h)).symm
  change pairIndex (p.1,colIncl p.2) ≠ diagonalOther p at hn
  simp [quadVec,rowVec,colVec,tensor,pivot,Pi.single_apply,hn,Ne.symm hn]

private theorem quad_ne_zero (p : P) (q : Q) : quadVec p q ≠ 0 := by
  intro h
  have := congrFun h (pivot p)
  rw [quad_pivot] at this
  exact one_ne_zero this

def ambient (p : P) (q : Q) : Space 5 := mk (quadVec p q) (quad_ne_zero p q)

def rowFlip (p : P) : P := (rowOther p.1,p.2)
def colFlip (p : P) : P := (p.1,rowOther p.2)
def rowChange (q : Q) : Q := ((q.1.1⁻¹,(q.1.1*q.1.2+q.2)/q.1.1), -q.2/q.1.1^2)
def colChange (q : Q) : Q := (((q.1.1*q.1.2+q.2)/q.1.2,q.1.2⁻¹), -q.2/q.1.2^2)

private theorem row_vector (p : P) (q : Q) (hx : q.1.1 ≠ 0) :
    quadVec p q = q.1.1 • quadVec (rowFlip p) (rowChange q) := by
  obtain ⟨i,j⟩ := p
  funext k
  obtain ⟨⟨a,b⟩,rfl⟩ := pairIndex.surjective k
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [quadVec,tensor,rowFlip,rowChange,rowOther,colIncl,pivot,diagonalOther,rowVec,colVec,Pi.single_apply] <;>
    field_simp [hx] <;> ring

private theorem col_vector (p : P) (q : Q) (hy : q.1.2 ≠ 0) :
    quadVec p q = q.1.2 • quadVec (colFlip p) (colChange q) := by
  obtain ⟨i,j⟩ := p
  funext k
  obtain ⟨⟨a,b⟩,rfl⟩ := pairIndex.surjective k
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [quadVec,tensor,colFlip,colChange,rowOther,colIncl,pivot,diagonalOther,rowVec,colVec,Pi.single_apply] <;>
    field_simp [hy] <;> ring

theorem same_row_point (p : P) (q : Q) (hx : q.1.1 ≠ 0) :
    ambient p q = ambient (rowFlip p) (rowChange q) := by
  apply Subtype.ext
  change projection (quadVec p q) = projection (quadVec (rowFlip p) (rowChange q))
  rw [row_vector p q hx,projection_smul (quad_ne_zero _ _) hx]

theorem same_col_point (p : P) (q : Q) (hy : q.1.2 ≠ 0) :
    ambient p q = ambient (colFlip p) (colChange q) := by
  apply Subtype.ext
  change projection (quadVec p q) = projection (quadVec (colFlip p) (colChange q))
  rw [col_vector p q hy,projection_smul (quad_ne_zero _ _) hy]

theorem central_is_segre (p : P) (z : ℂ × ℂ) : ambient p (z,0) ∈ Set.range segre := by
  have hr : rowVec p.1 z.1 ≠ 0 := by
    intro H
    exact (one_ne_zero : (1:ℂ) ≠ 0) (by simpa [rowVec] using congrFun H p.1)
  have hc : colVec p.2 z.2 ≠ 0 := by
    intro H
    exact (one_ne_zero : (1:ℂ) ≠ 0) (by simpa [colVec] using congrFun H (colIncl p.2))
  refine ⟨(mk _ hr,mk _ hc),?_⟩
  apply Subtype.ext
  funext i j
  obtain ⟨⟨a,b⟩,rfl⟩ := pairIndex.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := pairIndex.surjective j
  rw [segre_entry]
  change (projection (rowVec p.1 z.1) a c) * (projection (colVec p.2 z.2) b d) =
    projection (quadVec p (z,0)) _ _
  rw [quadVec,Pi.single_zero,add_zero,projection_tensor]
  simp

private theorem quad_component_analytic (p : P) (i : Fin 6) :
    ContDiff ℂ ω (fun q : Q => quadVec p q i) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := pairIndex.surjective i
  have hr : ContDiff ℂ ω (fun q : Q => rowVec p.1 q.1.1 a) := by
    by_cases h : a = p.1 <;> simp only [rowVec,h,if_pos,if_neg,not_false_eq_true] <;> fun_prop
  have hc : ContDiff ℂ ω (fun q : Q => colVec p.2 q.1.2 b) := by
    by_cases h : b = colIncl p.2 <;> by_cases k : b.val < 2 <;>
      simp only [colVec,h,k,if_pos,if_neg,not_false_eq_true] <;> fun_prop
  have hd : ContDiff ℂ ω (fun q : Q => Pi.single (M := fun _ : Fin 6 => ℂ) (diagonalOther p) q.2 (pairIndex (a,b))) := by
    by_cases h : pairIndex (a,b) = diagonalOther p
    · rw [h]; simp only [Pi.single_eq_same]; fun_prop
    · simp [Pi.single_apply,h,Ne.symm h]; fun_prop
  simpa only [quadVec,Pi.add_apply,tensor,Equiv.symm_apply_apply] using (hr.mul hc).add hd

def ambientCoord (p : P) (q : Q) : ComplexModel 5 :=
  (EuclideanSpace.equiv (Fin 5) ℂ).symm (fun j => quadVec p q ((pivot p).succAbove j))

theorem ambientCoord_analytic (p : P) : ContDiff ℂ ω (ambientCoord p) := by
  apply (EuclideanSpace.equiv (Fin 5) ℂ).symm.contDiff.comp
  exact contDiff_pi.mpr fun j => quad_component_analytic p ((pivot p).succAbove j)

theorem ambient_eq_chart (p : P) (q : Q) :
    ambient p q = (chart (pivot p)).symm (ambientCoord p q) := by
  have sn : quadVec p q (pivot p) ≠ 0 := by rw [quad_pivot]; exact one_ne_zero
  have m : ambient p q ∈ (chart (pivot p)).source :=
    (diag_ne_zero_iff (quad_ne_zero p q) (pivot p)).mpr sn
  have hc : chart (pivot p) (ambient p q) = ambientCoord p q := by
    change chartFn (pivot p) (ambient p q) = ambientCoord p q
    rw [ambient, chartFn_mk (quad_ne_zero p q) (pivot p) sn, quad_pivot]
    simp [ambientCoord]
  rw [← hc]
  exact ((chart (pivot p)).left_inv m).symm

theorem ambient_analytic (p : P) (q : Q) :
    ContMDiffAt 𝓘(ℂ,Q) 𝓘(ℂ,ComplexModel 5) ω (ambient p) q := by
  have hi : chart (pivot p) ∈ IsManifold.maximalAtlas 𝓘(ℂ,ComplexModel 5) ω (Space 5) :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self (pivot p))
  rw [funext (ambient_eq_chart p)]
  exact (contMDiffAt_symm_of_mem_maximalAtlas hi (Set.mem_univ _)).comp q
    (contMDiffAt_iff_contDiffAt.mpr (ambientCoord_analytic p).contDiffAt)

theorem swap_paths (q : Q) (hx : q.1.1 ≠ 0) (hy : q.1.2 ≠ 0)
    (ht : q.1.1*q.1.2+q.2 ≠ 0) :
    colChange (rowChange q) = rowChange (colChange q) := by
  apply Prod.ext
  · apply Prod.ext <;> dsimp only [rowChange,colChange] <;> field_simp [hx,hy,ht] <;> ring
  · dsimp only [rowChange,colChange]
    field_simp [hx,hy,ht] <;> ring

theorem row_change_central (x y : ℂ) (hx : x ≠ 0) :
    rowChange ((x,y),0) = ((x⁻¹,y),0) := by
  simp [rowChange,mul_div_cancel_left₀ _ hx]

theorem col_change_central (x y : ℂ) (hy : y ≠ 0) :
    colChange ((x,y),0) = ((x,y⁻¹),0) := by
  simp [colChange,mul_div_cancel_right₀ _ hy]

theorem row_change_deriv (z : ℂ × ℂ) :
    HasDerivAt (fun t => (rowChange (z,t)).2) (-(z.1⁻¹)^2) 0 := by
  simpa [rowChange,div_eq_mul_inv,inv_pow] using ((hasDerivAt_id (0:ℂ)).neg.div_const (z.1^2))

theorem col_change_deriv (z : ℂ × ℂ) :
    HasDerivAt (fun t => (colChange (z,t)).2) (-(z.2⁻¹)^2) 0 := by
  simpa [colChange,div_eq_mul_inv,inv_pow] using ((hasDerivAt_id (0:ℂ)).neg.div_const (z.2^2))

end S100.QuadricAtlas

noncomputable section
open OMA.S_mo_249050 OMA.Mo249050Projective S100.QuadricAtlas Set Filter
open scoped Manifold ContDiff Topology

namespace S100.TangentDegrees

abbrev Coord := ℂ × (Fin 2 → ℂ)

def eta : Coord ≃L[ℂ] ComplexModel 3 :=
  ((LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin 1) ℂ).symm).prodCongr
      (EuclideanSpace.equiv (Fin 2) ℂ).symm |>.trans joinModel

def rowMap (a : Coord) : Coord := (a.1⁻¹,a.2)
def colMap (a : Coord) : Coord := (a.1,S77.pivotChange₂ a.2)

private theorem row_deriv (a : Coord) (hx : a.1 ≠ 0) :
    HasFDerivAt rowMap
      ((fderiv ℂ (fun w : ℂ => w⁻¹) a.1).prodMap (ContinuousLinearMap.id ℂ (Fin 2 → ℂ))) a := by
  rw [(hasFDerivAt_inv hx).fderiv]
  exact HasFDerivAt.prodMap a (hasFDerivAt_inv hx) (hasFDerivAt_id (𝕜 := ℂ) a.2)

private theorem col_diff (a : Fin 2 → ℂ) (hy : a 0 ≠ 0) :
    DifferentiableAt ℂ S77.pivotChange₂ a := by
  have h0 := (differentiableAt_apply (𝕜 := ℂ) 0 a).inv hy
  have h1 := (differentiableAt_apply (𝕜 := ℂ) 1 a).mul h0
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact h0
  · exact h1

private theorem col_deriv (a : Coord) (hy : a.2 0 ≠ 0) :
    HasFDerivAt colMap
      ((ContinuousLinearMap.id ℂ ℂ).prodMap (fderiv ℂ S77.pivotChange₂ a.2)) a :=
  HasFDerivAt.prodMap a (hasFDerivAt_id (𝕜 := ℂ) a.1) (col_diff a.2 hy).hasFDerivAt

private theorem row_det (a : Coord) (hx : a.1 ≠ 0) :
    LinearMap.det (fderiv ℂ rowMap a).toLinearMap = -(a.1^2)⁻¹ := by
  rw [(row_deriv a hx).fderiv, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap,
    ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
  exact S77.pivotChange₁_det a.1 hx

private theorem col_det (a : Coord) (hy : a.2 0 ≠ 0) :
    LinearMap.det (fderiv ℂ colMap a).toLinearMap = -(a.2 0^3)⁻¹ := by
  rw [(col_deriv a hy).fderiv, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap,
    ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul]
  exact S77.pivotChange₂_det a.2 hy

private theorem transported_det {f : Coord → Coord} {a : Coord} (h : DifferentiableAt ℂ f a) :
    LinearMap.det (fderiv ℂ (fun w => eta (f (eta.symm w))) (eta a)).toLinearMap =
      LinearMap.det (fderiv ℂ f a).toLinearMap := by
  have hf : HasFDerivAt f (fderiv ℂ f a) (eta.symm (eta a)) := by
    rw [eta.symm_apply_apply]
    exact h.hasFDerivAt
  have H := hf.comp (eta a) eta.symm.toContinuousLinearMap.hasFDerivAt
  have hg : HasFDerivAt eta eta.toContinuousLinearMap ((f ∘ eta.symm) (eta a)) :=
    eta.toContinuousLinearMap.hasFDerivAt
  have F : HasFDerivAt (fun w => eta (f (eta.symm w)))
      (eta.toContinuousLinearMap.comp ((fderiv ℂ f a).comp eta.symm.toContinuousLinearMap)) (eta a) :=
    hg.comp (eta a) H
  rw [F.fderiv]
  exact LinearMap.det_conj _ eta.toLinearEquiv

theorem row_degree (a : Coord) (hx : a.1 ≠ 0) :
    (LinearMap.det (fderiv ℂ (fun w => eta (rowMap (eta.symm w))) (eta a)).toLinearMap)⁻¹ =
      -(a.1^2) := by
  rw [transported_det (row_deriv a hx).differentiableAt,row_det a hx]
  simp

theorem col_degree (a : Coord) (hy : a.2 0 ≠ 0) :
    (LinearMap.det (fderiv ℂ (fun w => eta (colMap (eta.symm w))) (eta a)).toLinearMap)⁻¹ =
      -(a.2 0^3) := by
  rw [transported_det (col_deriv a hy).differentiableAt,col_det a hy]
  simp

variable {M : Type*} [TopologicalSpace M] {n : ℕ} [ChartedSpace (ComplexModel n) M]
  [IsManifold 𝓘(ℂ,ComplexModel n) 1 M]

theorem tangent_change (u v x : M) (hu : x ∈ (chartAt (ComplexModel n) u).source)
    (hv : x ∈ (chartAt (ComplexModel n) v).source) :
    let I := 𝓘(ℂ,ComplexModel n)
    let e := FiberBundle.trivializationAt (ComplexModel n) (TangentSpace I)
    (e u).coordChangeL ℂ (e v) x =
      fderiv ℂ (chartAt (ComplexModel n) v ∘ (chartAt (ComplexModel n) u).symm)
        (chartAt (ComplexModel n) u x) := by
  dsimp only
  apply ContinuousLinearMap.ext
  intro w
  calc
    _ = (tangentBundleCore 𝓘(ℂ,ComplexModel n) M).coordChange
          (achart (ComplexModel n) u) (achart (ComplexModel n) v) x w :=
        (tangentBundleCore 𝓘(ℂ,ComplexModel n) M).localTriv_coordChange_eq
          (achart _ u) (achart _ v) ⟨hu,hv⟩ w
    _ = _ := by
      rw [tangentBundleCore_coordChange_achart]
      simp [extChartAt,fderivWithin_univ]

end S100.TangentDegrees

noncomputable section
open OMA.S_mo_249050 OMA.Mo249050Projective S100.QuadricAtlas Set
open scoped Manifold ContDiff Topology

namespace S100.TangentDegrees

def asSegreIndex (p : P) : Fin 2 × Fin 3 := (p.1,colIncl p.2)
def central (p : P) (z : ℂ × ℂ) : Set.range segre :=
  ⟨ambient p (z,0), central_is_segre p z⟩

private theorem top_row_zero (i : Fin 2) (z : ℂ) : rowVec i z i = 1 := by simp [rowVec]
private theorem top_col_zero (j : Fin 2) (z : ℂ) : colVec j z (colIncl j) = 1 := by simp [colVec]
private theorem row_ne_zero (i : Fin 2) (z : ℂ) : rowVec i z ≠ 0 :=
  fun H => one_ne_zero ((top_row_zero i z).symm.trans (congrFun H i))
private theorem col_ne_zero (j : Fin 2) (z : ℂ) : colVec j z ≠ 0 :=
  fun H => one_ne_zero ((top_col_zero j z).symm.trans (congrFun H (colIncl j)))

private theorem central_eq (p : P) (z : ℂ × ℂ) :
    central p z = segreHomeomorph
      (mk (rowVec p.1 z.1) (row_ne_zero p.1 z.1), mk (colVec p.2 z.2) (col_ne_zero p.2 z.2)) := by
  apply Subtype.ext
  apply Subtype.ext
  funext i j
  change projection (quadVec p (z,0)) i j = (segre _).val i j
  rw [quadVec,Pi.single_zero,add_zero,projection_tensor]
  obtain ⟨⟨a,b⟩,rfl⟩ := pairIndex.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := pairIndex.surjective j
  rw [segre_entry]
  simp only [Equiv.symm_apply_apply]
  rfl

private theorem central_source (p : P) (z : ℂ × ℂ) :
    central p z ∈ (segreChart (asSegreIndex p)).source := by
  rw [central_eq]
  let x := (mk (rowVec p.1 z.1) (row_ne_zero p.1 z.1),
    mk (colVec p.2 z.2) (col_ne_zero p.2 z.2))
  refine ⟨mem_univ _,⟨?_,?_⟩,mem_univ _⟩
  · change (segreHomeomorph.symm (segreHomeomorph x)).1.val p.1 p.1 ≠ 0
    rw [Homeomorph.symm_apply_apply]
    exact (diag_ne_zero_iff (row_ne_zero p.1 z.1) p.1).mpr (by simp [rowVec])
  · change (segreHomeomorph.symm (segreHomeomorph x)).2.val (colIncl p.2) (colIncl p.2) ≠ 0
    rw [Homeomorph.symm_apply_apply]
    exact (diag_ne_zero_iff (col_ne_zero p.2 z.2) (colIncl p.2)).mpr (by simp [colVec])

def center (p : P) : Set.range segre := central p (0,0)

private theorem center_unique (p : P) (q : Fin 2 × Fin 3) (hq : center p ∈ (segreChart q).source) :
    q = asSegreIndex p := by
  have E := central_eq p (0,0)
  rw [center,E] at hq
  have hr : (segreHomeomorph.symm
    (segreHomeomorph (mk (rowVec p.1 0) (row_ne_zero p.1 0),
      mk (colVec p.2 0) (col_ne_zero p.2 0)))).1.val q.1 q.1 ≠ 0 := hq.2.1.1
  have hc : (segreHomeomorph.symm
    (segreHomeomorph (mk (rowVec p.1 0) (row_ne_zero p.1 0),
      mk (colVec p.2 0) (col_ne_zero p.2 0)))).2.val q.2 q.2 ≠ 0 := hq.2.1.2
  rw [Homeomorph.symm_apply_apply] at hr hc
  have a := (diag_ne_zero_iff (row_ne_zero p.1 0) q.1).mp hr
  have b := (diag_ne_zero_iff (col_ne_zero p.2 0) q.2).mp hc
  exact Prod.ext (by simpa [rowVec,asSegreIndex] using a) (by simpa [colVec,asSegreIndex] using b)

theorem center_chartAt (p : P) :
    chartAt (ComplexModel 3) (center p) = segreChart (asSegreIndex p) := by
  change segreChart (Classical.choose (exists_segreChart (center p))) = _
  rw [center_unique _ _ (Classical.choose_spec (exists_segreChart (center p)))]

private theorem rowVec_coord (i : Fin 2) (x : ℂ) :
    (EuclideanSpace.equiv (Fin 1) ℂ)
      (chartFn i (mk (rowVec i x) (row_ne_zero i x))) = fun _ => x := by
  rw [chartFn_mk (row_ne_zero i x) i (top_row_zero i x ▸ one_ne_zero),
    ContinuousLinearEquiv.apply_symm_apply]
  funext c
  simp [rowVec,Fin.succAbove_ne]

private theorem colVec_coord (i : Fin 2) (x : ℂ) :
    (EuclideanSpace.equiv (Fin 2) ℂ)
      (chartFn (colIncl i) (mk (colVec i x) (col_ne_zero i x))) = ![x,0] := by
  rw [chartFn_mk (col_ne_zero i x) (colIncl i) (top_col_zero i x ▸ one_ne_zero),
    ContinuousLinearEquiv.apply_symm_apply]
  funext c
  fin_cases i <;> fin_cases c <;> simp [colIncl,colVec,Fin.succAbove]

theorem central_coordinate (p : P) (z : ℂ × ℂ) :
    segreChart (asSegreIndex p) (central p z) = eta (z.1,![z.2,0]) := by
  rw [central_eq,segreChart_apply,Homeomorph.symm_apply_apply]
  apply joinModel.symm.injective
  simp only [eta,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.prodCongr_apply]
  apply Prod.ext
  · apply (EuclideanSpace.equiv (Fin 1) ℂ).injective
    dsimp only [asSegreIndex, Prod.fst_prod]
    rw [rowVec_coord,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · apply (EuclideanSpace.equiv (Fin 2) ℂ).injective
    dsimp only [asSegreIndex, Prod.snd_prod]
    rw [colVec_coord,ContinuousLinearEquiv.apply_symm_apply]

end S100.TangentDegrees

noncomputable section
open OMA.S_mo_249050 OMA.Mo249050Projective S100.QuadricAtlas Set Filter
open scoped Manifold ContDiff Topology

namespace S100.TangentDegrees

private theorem eta_coords (a : Coord) :
    EuclideanSpace.equiv (Fin 1) ℂ ((joinModel.symm (eta a)).1) 0 = a.1 ∧
    EuclideanSpace.equiv (Fin 2) ℂ ((joinModel.symm (eta a)).2) = a.2 := by
  simp [eta,LinearEquiv.funUnique] <;> rfl

private theorem row_transition_on (p : P) (hp : p.1 = 0) (a : Coord) (ha : a.1 ≠ 0) :
    segreChart (asSegreIndex (rowFlip p)) ((segreChart (asSegreIndex p)).symm (eta a)) =
      eta (rowMap a) := by
  obtain ⟨i,j⟩ := p
  change i = 0 at hp
  subst i
  rw [segreChart_apply,segreChart_inv,Homeomorph.symm_apply_apply]
  apply joinModel.symm.injective
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  apply Prod.ext
  · have H := changePivotOne (joinModel.symm (eta a)).1 (by rwa [(eta_coords a).1])
    change _ = (joinModel.symm (eta (rowMap a))).1
    apply (EuclideanSpace.equiv (Fin 1) ℂ).injective
    funext k
    have e : k = 0 := Subsingleton.elim _ _
    subst k
    change EuclideanSpace.equiv (Fin 1) ℂ
      (chartFn 1 (chartInv 0 (joinModel.symm (eta a)).1)) 0 =
        EuclideanSpace.equiv (Fin 1) ℂ (joinModel.symm (eta (rowMap a))).1 0
    rw [(eta_coords (rowMap a)).1]
    rwa [(eta_coords a).1] at H
  · simp [asSegreIndex,rowFlip,chartFn_chartInv,eta,rowMap]

private theorem col_transition_on (p : P) (hp : p.2 = 0) (a : Coord) (ha : a.2 0 ≠ 0) :
    segreChart (asSegreIndex (colFlip p)) ((segreChart (asSegreIndex p)).symm (eta a)) =
      eta (colMap a) := by
  obtain ⟨i,j⟩ := p
  change j = 0 at hp
  subst j
  rw [segreChart_apply,segreChart_inv,Homeomorph.symm_apply_apply]
  apply joinModel.symm.injective
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  apply Prod.ext
  · simp [asSegreIndex,colFlip,chartFn_chartInv,eta,colMap]
  · have H := changePivotTwo (joinModel.symm (eta a)).2 (by rwa [(eta_coords a).2])
    apply (EuclideanSpace.equiv (Fin 2) ℂ).injective
    change EuclideanSpace.equiv (Fin 2) ℂ
      (chartFn 1 (chartInv 0 (joinModel.symm (eta a)).2)) =
        EuclideanSpace.equiv (Fin 2) ℂ (joinModel.symm (eta (colMap a))).2
    rw [(eta_coords (colMap a)).2]
    rwa [(eta_coords a).2] at H

theorem row_transition_germ (p : P) (hp : p.1 = 0) (a : Coord) (ha : a.1 ≠ 0) :
    (fun w => segreChart (asSegreIndex (rowFlip p)) ((segreChart (asSegreIndex p)).symm w))
      =ᶠ[𝓝 (eta a)] fun w => eta (rowMap (eta.symm w)) := by
  have H : IsOpen {w : ComplexModel 3 | (eta.symm w).1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.comp eta.symm.continuous)
  filter_upwards [H.mem_nhds (show (eta.symm (eta a)).1 ≠ 0 by simpa using ha)] with w hw
  have E := row_transition_on p hp (eta.symm w) (show (eta.symm w).1 ≠ 0 from hw)
  simpa using E

theorem col_transition_germ (p : P) (hp : p.2 = 0) (a : Coord) (ha : a.2 0 ≠ 0) :
    (fun w => segreChart (asSegreIndex (colFlip p)) ((segreChart (asSegreIndex p)).symm w))
      =ᶠ[𝓝 (eta a)] fun w => eta (colMap (eta.symm w)) := by
  have H : IsOpen {w : ComplexModel 3 | (eta.symm w).2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp (continuous_snd.comp eta.symm.continuous))
  filter_upwards [H.mem_nhds (show (eta.symm (eta a)).2 0 ≠ 0 by simpa using ha)] with w hw
  have E := col_transition_on p hp (eta.symm w) (show (eta.symm w).2 0 ≠ 0 from hw)
  simpa using E

end S100.TangentDegrees

-- Lifted projective atlas from the Lane B d75eef23756b472ab9257203b634c3d2 near-miss.
open scoped Manifold ContDiff

universe u

namespace OMA.Mo249050Projective

noncomputable def transferChart {A B H : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace H] (e : A ≃ₜ B) (c : OpenPartialHomeomorph B H) :
    OpenPartialHomeomorph A H := e.toOpenPartialHomeomorph ≫ₕ c

noncomputable def transferAtlas {A B H : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace H] [ChartedSpace H B] (e : A ≃ₜ B) : ChartedSpace H A where
  atlas := transferChart e '' atlas H B
  chartAt a := transferChart e (chartAt H (e a))
  mem_chart_source a := ⟨Set.mem_univ _, mem_chart_source H (e a)⟩
  chart_mem_atlas a := ⟨chartAt H (e a), chart_mem_atlas H (e a), rfl⟩

lemma transferTransition {A B H : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace H] (e : A ≃ₜ B) (c d : OpenPartialHomeomorph B H) :
    (transferChart e c).symm ≫ₕ transferChart e d ≈ c.symm ≫ₕ d := by
  constructor
  · ext x
    simp [transferChart]
  · intro x _
    change d (e (e.symm (c.symm x))) = d (c.symm x)
    rw [e.apply_symm_apply]

lemma transferGroupoid {A B H : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace H] [ChartedSpace H B] (e : A ≃ₜ B)
    (G : StructureGroupoid H) [HasGroupoid B G] :
    @HasGroupoid H _ A _ (transferAtlas e) G := by
  refine @HasGroupoid.mk H _ A _ (transferAtlas e) G ?_
  intro c d hc hd
  change c ∈ transferChart e '' atlas H B at hc
  change d ∈ transferChart e '' atlas H B at hd
  obtain ⟨c, hc, rfl⟩ := hc
  obtain ⟨d, hd, rfl⟩ := hd
  exact G.mem_of_eqOnSource (HasGroupoid.compatible hc hd) (transferTransition e c d)

abbrev LiftedSpace (n : ℕ) := ULift.{u} (Space n)

instance liftedSecondCountable (n : ℕ) : SecondCountableTopology (LiftedSpace.{u} n) :=
  (Homeomorph.ulift : LiftedSpace.{u} n ≃ₜ Space n).isEmbedding.secondCountableTopology

abbrev liftedSegre : Set (LiftedSpace.{u} 5) := ULift.down ⁻¹' Set.range segre

noncomputable def lowerSegre : (↑(liftedSegre.{u})) ≃ₜ (↑(Set.range segre)) :=
  Homeomorph.ulift.subtype (fun _ => Iff.rfl)

noncomputable instance liftedAtlas (n : ℕ) : ChartedSpace (ComplexModel n) (LiftedSpace.{u} n) :=
  transferAtlas Homeomorph.ulift

instance liftedHasGroupoid (n : ℕ) :
    HasGroupoid (LiftedSpace.{u} n) (contDiffGroupoid ω 𝓘(ℂ, ComplexModel n)) :=
  transferGroupoid Homeomorph.ulift (contDiffGroupoid ω 𝓘(ℂ, ComplexModel n))

instance liftedManifold (n : ℕ) : IsManifold 𝓘(ℂ, ComplexModel n) ω (LiftedSpace.{u} n) :=
  ⟨⟩

noncomputable instance liftedSegreAtlas : ChartedSpace (ComplexModel 3) (↑(liftedSegre.{u})) :=
  transferAtlas lowerSegre

instance liftedSegreHasGroupoid :
    HasGroupoid (↑(liftedSegre.{u})) (contDiffGroupoid ω 𝓘(ℂ, ComplexModel 3)) :=
  transferGroupoid lowerSegre (contDiffGroupoid ω 𝓘(ℂ, ComplexModel 3))

instance liftedSegreManifold : IsManifold 𝓘(ℂ, ComplexModel 3) ω (↑(liftedSegre.{u})) :=
  ⟨⟩

lemma liftedSegre_compact : IsCompact (liftedSegre.{u}) :=
  Homeomorph.ulift.isCompact_preimage.mpr segre_compact

lemma transfer_mem_atlas {A B H : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace H] [ChartedSpace H B] (e : A ≃ₜ B) (G : StructureGroupoid H)
    (c : OpenPartialHomeomorph B H) (hc : c ∈ G.maximalAtlas B) :
    letI : ChartedSpace H A := transferAtlas e
    transferChart e c ∈ G.maximalAtlas A := by
  intro d hd
  change d ∈ transferChart e '' atlas H B at hd
  obtain ⟨d, hd, rfl⟩ := hd
  exact ⟨G.mem_of_eqOnSource (hc d hd).1 (transferTransition e c d),
    G.mem_of_eqOnSource (hc d hd).2 (transferTransition e d c)⟩

end OMA.Mo249050Projective

namespace OMA.Mo249050Projective

lemma liftedSegre_immersion : Manifold.IsImmersion 𝓘(ℂ, ComplexModel 3) 𝓘(ℂ, ComplexModel 5) ω
    (Subtype.val : (↑(liftedSegre.{u})) → LiftedSpace.{u} 5) := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := ComplexModel 2)
  intro y
  obtain ⟨p, hp⟩ := exists_segreChart (lowerSegre y)
  let e : (ComplexModel 3 × ComplexModel 2) ≃L[ℂ] ComplexModel 5 :=
    (joinModel.symm.prodCongr (ContinuousLinearEquiv.refl ℂ (ComplexModel 2))).trans
      (splitCoordinates p).symm
  let c := transferChart lowerSegre (segreChart p)
  let d := transferChart Homeomorph.ulift (flattenedChart p)
  have hc : y ∈ c.source := ⟨Set.mem_univ _, hp⟩
  have hsource : c.source ⊆ Subtype.val ⁻¹' d.source := by
    intro z hz
    have hz' : lowerSegre z ∈ (segreChart p).source := hz.2
    have he := (segreChart p).left_inv hz'
    refine ⟨Set.mem_univ _, ?_⟩
    change (lowerSegre z).val ∈ (flattenedChart p).source
    rw [← he]
    exact ⟨ambient_chart_mem p (segreChart p (lowerSegre z)), Set.mem_univ _⟩
  have hcmax : segreChart p ∈ IsManifold.maximalAtlas 𝓘(ℂ, ComplexModel 3) ω (Set.range segre) :=
    (contDiffGroupoid ω 𝓘(ℂ, ComplexModel 3)).subset_maximalAtlas (Set.mem_range_self p)
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts e c d
    hc (hsource hc) (transfer_mem_atlas lowerSegre _ _ hcmax)
    (transfer_mem_atlas Homeomorph.ulift _ _ (flattenedChart_mem p)) hsource ?_
  intro w _
  change (splitCoordinates p).symm (flattenGraph (splitCoordinates p
    (chartFn (pairIndex p) ((segreChart p).symm w).val))) = e (w, 0)
  rw [splitCoordinates_segre]
  change (splitCoordinates p).symm (joinModel.symm w,
    crossTerm (joinModel.symm w) - crossTerm (joinModel.symm w)) = _
  rw [sub_self]
  rfl

end OMA.Mo249050Projective

noncomputable section
open OMA.S_mo_249050 OMA.Mo249050Projective S100.QuadricAtlas S100.TangentDegrees Set Filter
open scoped Manifold ContDiff Topology

namespace S100.BundleExtract

theorem subtype_target {M N EN EM H K : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℂ EN] [NormedAddCommGroup EM] [NormedSpace ℂ EM] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    (J : ModelWithCorners ℂ EN K) (I : ModelWithCorners ℂ EM H)
    (U : TopologicalSpace.Opens M) (f : N → U) (x : N) :
    ContMDiffAt J I ω (Subtype.val ∘ f) x ↔ ContMDiffAt J I ω f x := by
  unfold ContMDiffAt ContMDiffWithinAt
  exact ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..

def liftAmbient (p : P) (q : Q) : LiftedSpace.{u} 5 := ULift.up (ambient p q)
theorem liftAmbient_analytic (p : P) (q : Q) :
    ContMDiffAt 𝓘(ℂ,Q) 𝓘(ℂ,ComplexModel 5) ω (liftAmbient.{u} p) q := by
  let c := transferChart (Homeomorph.ulift : LiftedSpace.{u} 5 ≃ₜ Space 5) (chart (pivot p))
  have cm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ,ComplexModel 5) ω (LiftedSpace.{u} 5) :=
    transfer_mem_atlas Homeomorph.ulift _ _ (IsManifold.subset_maximalAtlas (Set.mem_range_self _))
  have ctarget : ambientCoord p q ∈ c.target := by
    change ambientCoord p q ∈ (chart (pivot p)).target ∩ _
    exact ⟨mem_univ _,mem_univ _⟩
  have eq (w : Q) : liftAmbient p w = c.symm (ambientCoord p w) :=
    congrArg ULift.up (ambient_eq_chart p w)
  rw [funext eq]
  exact (contMDiffAt_symm_of_mem_maximalAtlas cm ctarget).comp q
    (contMDiffAt_iff_contDiffAt.mpr (ambientCoord_analytic p).contDiffAt)

def liftCentral (p : P) (z : ℂ × ℂ) : liftedSegre.{u} :=
  ⟨liftAmbient p (z,0), central_is_segre p z⟩
def liftCenter (p : P) : liftedSegre.{u} := liftCentral p (0,0)

private theorem lower_lift (p : P) (z : ℂ × ℂ) : lowerSegre (liftCentral p z) = central p z := rfl

theorem lift_center_chartAt (p : P) :
    chartAt (ComplexModel 3) (liftCenter.{u} p) =
      transferChart lowerSegre (segreChart (asSegreIndex p)) := by
  change transferChart lowerSegre (chartAt (ComplexModel 3) (lowerSegre (liftCenter p))) = _
  rw [show lowerSegre (liftCenter p) = center p from rfl,center_chartAt]

theorem lift_central_coordinate (p : P) (z : ℂ × ℂ) :
    chartAt (ComplexModel 3) (liftCenter.{u} p) (liftCentral p z) = eta (z.1,![z.2,0]) := by
  rw [lift_center_chartAt]
  exact central_coordinate p z

theorem lift_central_analytic (p : P) (z : ℂ × ℂ) :
    ContMDiffAt 𝓘(ℂ,(ℂ × ℂ)) 𝓘(ℂ,ComplexModel 3) ω (liftCentral.{u} p) z := by
  let c := transferChart lowerSegre (segreChart (asSegreIndex p))
  have cm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ,ComplexModel 3) ω (↑liftedSegre.{u}) :=
    transfer_mem_atlas lowerSegre _ _ (IsManifold.subset_maximalAtlas (Set.mem_range_self _))
  have eq (w : ℂ × ℂ) : liftCentral p w = c.symm (eta (w.1,![w.2,0])) := by
    have H := lift_central_coordinate p w
    rw [lift_center_chartAt] at H
    rw [←H]
    exact (c.left_inv (show liftCentral p w ∈ c.source from ⟨mem_univ _,central_source p w⟩)).symm
  have cw : eta (z.1,![z.2,0]) ∈ c.target := by
    rw [←lift_central_coordinate]
    rw [lift_center_chartAt]
    exact c.map_source ⟨mem_univ _,central_source p z⟩
  have hc : ContDiff ℂ ω (fun w : ℂ × ℂ => eta (w.1,![w.2,0])) := by
    apply eta.contDiff.comp
    apply contDiff_fst.prodMk
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_snd
    · exact contDiff_const
  rw [funext eq]
  exact (contMDiffAt_symm_of_mem_maximalAtlas cm cw).comp z
    (contMDiffAt_iff_contDiffAt.mpr hc.contDiffAt)

end S100.BundleExtract

noncomputable section
open OMA.S_mo_249050 OMA.Mo249050Projective S100.QuadricAtlas S100.TangentDegrees Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace S100.BundleExtract

abbrev Y := ↑(liftedSegre.{u})
abbrev F := ComplexModel 3
abbrev IY := 𝓘(ℂ,F)

local instance tangentC1 : IsManifold (IY) 1 Y := IsManifold.of_le (n := ω) le_top

def tangentFrame (p : P) : Trivialization F (π F (TangentSpace IY : Y → Type)) :=
  FiberBundle.trivializationAt F _ (liftCenter p)

instance (p : P) : MemTrivializationAtlas (tangentFrame p) := by
  unfold tangentFrame
  infer_instance

theorem tangentFrame_baseSet (p : P) : (tangentFrame.{u} p).baseSet =
    (chartAt F (liftCenter p)).source := rfl

theorem tangentFrame_mem (p : P) (z : ℂ × ℂ) :
    liftCentral p z ∈ (tangentFrame.{u} p).baseSet := by
  rw [tangentFrame_baseSet, lift_center_chartAt]
  exact ⟨mem_univ _,central_source p z⟩

theorem liftCentral_row (p : P) (z : ℂ × ℂ) (hx : z.1 ≠ 0) :
    liftCentral.{u} p z = liftCentral (rowFlip p) (z.1⁻¹,z.2) := by
  apply Subtype.ext
  change ULift.up (ambient p (z,0)) = ULift.up (ambient (rowFlip p) ((z.1⁻¹,z.2),0))
  congr 1
  rw [same_row_point p (z,0) hx, row_change_central z.1 z.2 hx]

theorem liftCentral_col (p : P) (z : ℂ × ℂ) (hy : z.2 ≠ 0) :
    liftCentral.{u} p z = liftCentral (colFlip p) (z.1,z.2⁻¹) := by
  apply Subtype.ext
  change ULift.up (ambient p (z,0)) = ULift.up (ambient (colFlip p) ((z.1,z.2⁻¹),0))
  congr 1
  rw [same_col_point p (z,0) hy, col_change_central z.1 z.2 hy]

def tangentDet (p q : P) (x : Y) : ℂ :=
  LinearMap.det ((tangentFrame p).coordChangeL ℂ (tangentFrame q) x).toLinearEquiv.toLinearMap

private theorem tangentDet_formula (p q : P) (z : ℂ × ℂ)
    (hq : liftCentral p z ∈ (tangentFrame.{u} q).baseSet) :
    tangentDet.{u} p q (liftCentral p z) =
      LinearMap.det (fderiv ℂ (fun w => segreChart (asSegreIndex q)
        ((segreChart (asSegreIndex p)).symm w)) (eta (z.1,![z.2,0]))).toLinearMap := by
  unfold tangentDet tangentFrame
  change LinearMap.det (((FiberBundle.trivializationAt F (TangentSpace IY : Y → Type) (liftCenter p)).coordChangeL
    ℂ (FiberBundle.trivializationAt F (TangentSpace IY : Y → Type) (liftCenter q)) (liftCentral p z) :
       F →L[ℂ] F).toLinearMap) = _
  rw [tangent_change _ _ _ (tangentFrame_mem p z) hq,lift_central_coordinate,
    lift_center_chartAt q,lift_center_chartAt p]
  congr 2

theorem tangentDet_row (p : P) (hp : p.1 = 0) (z : ℂ × ℂ) (hx : z.1 ≠ 0) :
    (tangentDet.{u} p (rowFlip p) (liftCentral p z))⁻¹ = -(z.1^2) := by
  have hq : liftCentral p z ∈ (tangentFrame.{u} (rowFlip p)).baseSet :=
    (liftCentral_row p z hx).symm ▸ tangentFrame_mem (rowFlip p) (z.1⁻¹,z.2)
  rw [tangentDet_formula p _ z hq, Filter.EventuallyEq.fderiv_eq (row_transition_germ p hp (z.1,![z.2,0]) hx)]
  exact row_degree (z.1,![z.2,0]) hx

theorem tangentDet_col (p : P) (hp : p.2 = 0) (z : ℂ × ℂ) (hy : z.2 ≠ 0) :
    (tangentDet.{u} p (colFlip p) (liftCentral p z))⁻¹ = -(z.2^3) := by
  have hq : liftCentral p z ∈ (tangentFrame.{u} (colFlip p)).baseSet :=
    (liftCentral_col p z hy).symm ▸ tangentFrame_mem (colFlip p) (z.1,z.2⁻¹)
  rw [tangentDet_formula p _ z hq, Filter.EventuallyEq.fderiv_eq (col_transition_germ p hp (z.1,![z.2,0]) hy)]
  exact col_degree (z.1,![z.2,0]) hy

theorem tangentDet_same (p : P) (z : ℂ × ℂ) : tangentDet.{u} p p (liftCentral p z) = 1 := by
  unfold tangentDet
  have h := tangentFrame_mem p z
  rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨h,h⟩]
  simp only [ContinuousLinearEquiv.symm_trans_self]
  exact LinearMap.det_id

end S100.BundleExtract

namespace S100.BundleFrames

-- A change of local determinant frames preserves the transition product.
theorem gauged_mul (a b c d e f g : ℂ) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : d*e=f) :
    (d*a/b) * (e*b/c/g) = (f*a/c/g) := by
  by_cases hg : g = 0
  · simp [hg]
  · field_simp [hb,hc,hg]
    linear_combination a * h

theorem gauged_frames (D₁ D₂ D₃ D₄ A B C D s : ℂ)
    (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : D₁*D₂=D₃*D₄) :
    (D₁*A/B) * (D₂*B/D/s) = (D₃*A/C/s) * (D₄*C/D) := by
  by_cases hs : s = 0
  · simp [hs]
  field_simp [hB,hC,hD,hs]
  linear_combination A * h

theorem gauged_square (D₁ D₂ D₃ D₄ A B C D u v r s : ℂ)
    (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (h : D₁*D₂=D₃*D₄) :
    (u*v) * ((D₁*A/B/u) * (D₂*B/D/v)) =
      (r*s) * ((D₃*A/C/r) * (D₄*C/D/s)) := by
  field_simp [hB,hC,hD,hu,hv,hr,hs]
  linear_combination A * h

end S100.BundleFrames

noncomputable section
open OMA.Mo249050Projective S100.QuadricAtlas S100.BundleFrames Complex Set Filter Metric
open scoped Topology Manifold ContDiff

namespace S100.CauchyGreen

universe vg

/-- Scalar transition functions of the determinant of an actual extension,
together with the changes to the chosen tangent-determinant frames. -/
structure GluingData where
  Index : Type vg
  U : Index → Set (Space 5)
  openU : ∀ i, IsOpen (U i)
  covered : ∀ p : P, ∀ z : Z, ambient p (z,0) ∈ ⋃ i, U i
  D : Index → Index → Space 5 → ℂ
  analyticD : ∀ p i j q, ambient p q ∈ U i → ambient p q ∈ U j →
    AnalyticAt ℂ (fun w => D i j (ambient p w)) q
  multD : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    D i j x * D j k x = D i k x
  g : P → Index → Z → ℂ
  analyticG : ∀ p i z, ambient p (z,0) ∈ U i → AnalyticAt ℂ (g p i) z
  nonzeroG : ∀ p i z, ambient p (z,0) ∈ U i → g p i z ≠ 0
  sameFrame : ∀ p i j z, ambient p (z,0) ∈ U i → ambient p (z,0) ∈ U j →
    D i j (ambient p (z,0)) * g p i z / g p j z = 1
  rowFrame : ∀ p : P, p.1 = 0 → ∀ i j z, z.1 ≠ 0 → ambient p (z,0) ∈ U i →
    ambient (rowFlip p) (flipRow z,0) ∈ U j →
    D i j (ambient p (z,0)) * g p i z / g (rowFlip p) j (flipRow z) = -(z.1^2)
  colFrame : ∀ p : P, p.2 = 0 → ∀ i j z, z.2 ≠ 0 → ambient p (z,0) ∈ U i →
    ambient (colFlip p) (flipCol z,0) ∈ U j →
    D i j (ambient p (z,0)) * g p i z / g (colFlip p) j (flipCol z) = -(z.2^3)

def GluingData.dom (G : GluingData.{vg}) (p : P) (i : G.Index) : Set Z :=
  (fun z => ambient p (z,0)) ⁻¹' G.U i

private theorem continuously_ambient (p : P) : Continuous (ambient p) :=
  continuous_iff_continuousAt.mpr fun w => (ambient_analytic p w).continuousAt

private theorem GluingData.near (G : GluingData.{vg}) (p : P) (i : G.Index) {z : Z}
    (hi : z ∈ G.dom p i) :
    ∀ᶠ t in 𝓝 (0:ℂ), ambient p (z,t) ∈ G.U i := by
  have H : Continuous (fun t : ℂ => ambient p (z,t)) :=
    (continuously_ambient p).comp (continuous_const.prodMk continuous_id)
  exact (H.continuousAt.preimage_mem_nhds ((G.openU i).mem_nhds hi))

private theorem GluingData.nearG (G : GluingData.{vg}) (p : P) (i : G.Index) {z : Z}
    (hi : z ∈ G.dom p i) :
    ∀ᶠ y in 𝓝 z, G.g p i y ≠ 0 :=
  (G.analyticG p i z hi).continuousAt.preimage_mem_nhds
    (isOpen_ne.mem_nhds (G.nonzeroG p i z hi))

def GluingData.corner (G : GluingData.{vg}) (p : P) : CornerRatios.{vg} where
  Index := G.Index
  U := G.dom p
  openU i := (G.openU i).preimage
    ((continuously_ambient p).comp (continuous_id.prodMk continuous_const))
  covered z _ := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (G.covered p z)
    exact mem_iUnion.mpr ⟨i,hi⟩
  r i j q := G.D i j (ambient p q) * G.g p i q.1 / G.g p j q.1
  analytic i j z hi hj := by
    exact ((G.analyticD p i j (z,0) hi hj).mul
      ((G.analyticG p i z hi).comp ((ContinuousLinearMap.fst ℂ Z ℂ).analyticAt (z,0)))).div
      ((G.analyticG p j z hj).comp ((ContinuousLinearMap.fst ℂ Z ℂ).analyticAt (z,0)))
      (G.nonzeroG p j z hj)
  one := G.sameFrame p
  cocycle i j k z hi hj hk := by
    filter_upwards [G.near p i hi,G.near p j hj,G.near p k hk] with t ti tj tk
    have H := G.multD i j k _ ti tj tk
    have J := G.nonzeroG p j z hj
    have K := G.nonzeroG p k z hk
    field_simp [J,K]
    linear_combination G.g p i z * H

private def transformed (G : GluingData.{vg}) (p q : P) (ψ : Q → Q) (m : Q → ℂ)
    (i j : G.Index) (a : Q) : ℂ :=
  G.D i j (ambient p a) * G.g p i a.1 / G.g q j (ψ a).1 / m a

set_option maxHeartbeats 1300000 in
def GluingData.edge (G : GluingData.{vg}) (p q : P) (W : Set Z) (φ : Z → Z) (scale : Z → ℂ)
    (ψ : Q → Q) (m : Q → ℂ)
    (ψ₀ : ∀ z ∈ W, ψ (z,0) = (φ z,0))
    (ψS : ∀ z ∈ W, AnalyticAt ℂ ψ (z,0))
    (normal : ∀ z ∈ W, HasDerivAt (fun t => (ψ (z,t)).2) (scale z) 0)
    (mS : ∀ z ∈ W, AnalyticAt ℂ m (z,0))
    (mN : ∀ z ∈ W, m (z,0) ≠ 0)
    (point : ∀ z ∈ W, (fun t => ambient p (z,t)) =ᶠ[𝓝 (0:ℂ)] fun t => ambient q (ψ (z,t)))
    (base : ∀ i j z, z ∈ W → z ∈ G.dom p i → φ z ∈ G.dom q j →
      G.D i j (ambient p (z,0)) * G.g p i z / G.g q j (φ z) = m (z,0)) :
    EdgeRatios (G.corner p) (G.corner q) W φ scale where
  curve z t := ψ (z,t)
  atZero := ψ₀
  dBase z hz :=
    (((ContinuousLinearMap.fst ℂ Z ℂ).analyticAt (ψ (z,0))).comp (ψS z hz) |>.comp
      (show AnalyticAt ℂ (fun t : ℂ => (z,t)) 0 from
        analyticAt_const.prod analyticAt_id)).differentiableAt
  dNormal := normal
  r := transformed G p q ψ m
  analytic i j z hz hi hj := by
    have E := (point z hz).eq_of_nhds
    have H : ambient p (z,0) = ambient q (φ z,0) := E.trans (congrArg (ambient q) (ψ₀ z hz))
    have hjp : ambient p (z,0) ∈ G.U j := H.symm ▸ hj
    have da := G.analyticD p i j (z,0) hi hjp
    have aa := (G.analyticG p i z hi).comp ((ContinuousLinearMap.fst ℂ Z ℂ).analyticAt (z,0))
    have bd : AnalyticAt ℂ (G.g q j) ((ψ (z,0)).1) := by
      rw [ψ₀ z hz]
      exact G.analyticG q j (φ z) hj
    have ψb : AnalyticAt ℂ (fun a => (ψ a).1) (z,0) :=
      ((ContinuousLinearMap.fst ℂ Z ℂ).analyticAt (ψ (z,0))).comp (ψS z hz)
    have bb : AnalyticAt ℂ (fun a => G.g q j (ψ a).1) (z,0) :=
      AnalyticAt.comp (f := fun a => (ψ a).1) (x := (z,0)) bd ψb
    have nn : G.g q j (ψ (z,0)).1 ≠ 0 := by
      rw [ψ₀ z hz]
      exact G.nonzeroG q j (φ z) hj
    exact ((da.mul aa).div bb nn).div (mS z hz) (mN z hz)
  one i j z hz hi hj := by
    unfold transformed
    rw [ψ₀ z hz,base i j z hz hi hj,div_self (mN z hz)]
  frames i i' j j' z hz hi hi' hj hj' := by
    have ψc : ContinuousAt (fun t : ℂ => ψ (z,t)) 0 :=
      (ψS z hz).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
    have ψbc : Tendsto (fun t : ℂ => (ψ (z,t)).1) (𝓝 0) (𝓝 (φ z)) := by
      have H := continuous_fst.continuousAt.comp ψc
      simpa [Function.comp_def, ψ₀ z hz] using H.tendsto
    have ψac : Tendsto (fun t : ℂ => ambient q (ψ (z,t))) (𝓝 0) (𝓝 (ambient q (φ z,0))) := by
      have H := (continuously_ambient q).continuousAt.comp ψc
      simpa [Function.comp_def, ψ₀ z hz] using H.tendsto
    filter_upwards [point z hz,G.near p i hi,G.near p i' hi',
      ψac.eventually ((G.openU j).mem_nhds hj), ψac.eventually ((G.openU j').mem_nhds hj'),
      ψbc.eventually (G.nearG q j hj), ψbc.eventually (G.nearG q j' hj')] with t ep ti ti' tj tj' gj gj'
    rw [← ep] at tj tj'
    have h₁ := G.multD i i' j' _ ti ti' tj'
    have h₂ := G.multD i j j' _ ti tj tj'
    dsimp only [GluingData.corner,transformed]
    rw [← ep]
    exact gauged_frames _ _ _ _ _ _ _ _ _ (G.nonzeroG p i' z hi') gj gj' (h₁.trans h₂.symm)

end S100.CauchyGreen

noncomputable section
open OMA.Mo249050Projective S100.QuadricAtlas S100.BundleFrames Complex Set Filter Metric
open scoped Topology Manifold ContDiff

namespace S100.CauchyGreen
open S79.Quadric

universe vg

private def rowMonomial (v : Q) : ℂ := -(v.1.1^2)
private def colMonomial (v : Q) : ℂ := -(v.1.2^3)

private theorem quad_x (v : Q) : AnalyticAt ℂ (fun w : Q => w.1.1) v :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ Z ℂ)).analyticAt v

private theorem quad_y (v : Q) : AnalyticAt ℂ (fun w : Q => w.1.2) v :=
  ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ Z ℂ)).analyticAt v

private theorem quad_t (v : Q) : AnalyticAt ℂ (fun w : Q => w.2) v :=
  (ContinuousLinearMap.snd ℂ Z ℂ).analyticAt v

private theorem row_analytic (v : Q) (hx : v.1.1 ≠ 0) : AnalyticAt ℂ rowChange v :=
  (((quad_x v).inv hx).prod ((((quad_x v).mul (quad_y v)).add (quad_t v)).div (quad_x v) hx)).prod
    ((quad_t v).neg.div ((quad_x v).pow 2) (pow_ne_zero _ hx))

private theorem col_analytic (v : Q) (hy : v.1.2 ≠ 0) : AnalyticAt ℂ colChange v :=
  (((((quad_x v).mul (quad_y v)).add (quad_t v)).div (quad_y v) hy).prod ((quad_y v).inv hy)).prod
    ((quad_t v).neg.div ((quad_y v).pow 2) (pow_ne_zero _ hy))

def GluingData.row (D : GluingData.{vg}) (p : P) (first : p.1 = 0) :
    EdgeRatios (D.corner p) (D.corner (rowFlip p)) rowOverlap flipRow rowScale :=
  D.edge p (rowFlip p) rowOverlap flipRow rowScale rowChange rowMonomial
    (fun z hz => row_change_central z.1 z.2 hz.1) (fun z hz => row_analytic (z,0) hz.1)
    (fun z hz => row_change_deriv z)
    (fun z _ => ((quad_x (z,0)).pow 2).neg)
    (fun _ hz => neg_ne_zero.mpr (pow_ne_zero _ hz.1))
    (fun z hz => Filter.Eventually.of_forall (fun t => same_row_point p (z,t) hz.1))
    (fun i j z hz hi hj => D.rowFrame p first i j z hz.1 hi hj)

def GluingData.col (D : GluingData.{vg}) (p : P) (first : p.2 = 0) :
    EdgeRatios (D.corner p) (D.corner (colFlip p)) colOverlap flipCol colScale :=
  D.edge p (colFlip p) colOverlap flipCol colScale colChange colMonomial
    (fun z hz => col_change_central z.1 z.2 hz.1) (fun z hz => col_analytic (z,0) hz.1)
    (fun z hz => col_change_deriv z)
    (fun z _ => ((quad_y (z,0)).pow 3).neg)
    (fun _ hz => neg_ne_zero.mpr (pow_ne_zero _ hz.1))
    (fun z hz => Filter.Eventually.of_forall (fun t => same_col_point p (z,t) hz.1))
    (fun i j z hz hi hj => D.colFrame p first i j z hz.1 hi hj)

set_option maxHeartbeats 1300000 in
def GluingData.toRawSquare (D : GluingData.{vg}) : RawSquare.{vg} where
  c00 := D.corner (0,0)
  c10 := D.corner (1,0)
  c01 := D.corner (0,1)
  c11 := D.corner (1,1)
  row0 := D.row (0,0) rfl
  row1 := D.row (0,1) rfl
  col0 := D.col (0,0) rfl
  col1 := D.col (1,0) rfl
  square t s i j k l hi hj hk hl := by
    let p : Z := (z t,z s)
    have hx : p.1 ≠ 0 := z_ne t
    have hy : p.2 ≠ 0 := z_ne s
    have hc : Continuous (fun w : ℂ => p.1*p.2+w) := continuous_const.add continuous_id
    have nz : ∀ᶠ w in 𝓝 (0:ℂ), p.1*p.2+w ≠ 0 :=
      hc.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa using mul_ne_zero hx hy))
    have R : rowChange (p,0) = (flipRow p,0) := row_change_central _ _ hx
    have C : colChange (p,0) = (flipCol p,0) := col_change_central _ _ hy
    have T : colChange (rowChange (p,0)) = (flipCol (flipRow p),0) := by
      rw [R]
      exact col_change_central _ _ hy
    have Rc : ContinuousAt (fun w : ℂ => rowChange (p,w)) 0 :=
      (row_analytic (p,0) hx).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
    have Cc : ContinuousAt (fun w : ℂ => colChange (p,w)) 0 :=
      (col_analytic (p,0) hy).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
    have Tc : ContinuousAt (fun w : ℂ => colChange (rowChange (p,w))) 0 :=
      (col_analytic (rowChange (p,0)) (by rw [R]; exact hy)).continuousAt.comp (f := fun w => rowChange (p,w)) Rc
    have G (p' : P) (i' : D.Index) (f : ℂ → Q) (hf : ContinuousAt f 0)
        (hn : ambient p' (f 0) ∈ D.U i') :
        ∀ᶠ w in 𝓝 (0:ℂ), ambient p' (f w) ∈ D.U i' :=
      ((continuously_ambient p').continuousAt.comp hf).preimage_mem_nhds ((D.openU i').mem_nhds hn)
    have N (p' : P) (i' : D.Index) (f : ℂ → Q) (hf : ContinuousAt f 0) (z' : Z)
        (e : f 0 = (z',0)) (hn : ambient p' (z',0) ∈ D.U i') :
        ∀ᶠ w in 𝓝 (0:ℂ), D.g p' i' (f w).1 ≠ 0 := by
      have hh := continuous_fst.continuousAt.comp hf
      have H : Tendsto (fun w : ℂ => (f w).1) (𝓝 0) (𝓝 z') := by simpa [Function.comp_def,e] using hh.tendsto
      exact H.eventually (D.nearG p' i' hn)
    filter_upwards [nz,D.near (0,0) i hi,
      G (1,0) j _ Rc (by rw [R]; exact hj),G (0,1) k _ Cc (by rw [C]; exact hk),
      G (1,1) l _ Tc (by rw [T]; exact hl),
      N (1,0) j _ Rc _ R hj,N (0,1) k _ Cc _ C hk,N (1,1) l _ Tc _ T hl]
      with w hn wi wj wk wl gj gk gl
    have P₁ : ambient (0,0) (p,w) = ambient (1,0) (rowChange (p,w)) :=
      same_row_point (0,0) (p,w) hx
    have P₂ : ambient (0,0) (p,w) = ambient (0,1) (colChange (p,w)) :=
      same_col_point (0,0) (p,w) hy
    have P₃ : ambient (1,0) (rowChange (p,w)) = ambient (1,1) (colChange (rowChange (p,w))) :=
      same_col_point (1,0) (rowChange (p,w)) (div_ne_zero hn hx)
    have e := swap_paths (p,w) hx hy hn
    rw [←P₁] at wj
    rw [←P₂] at wk
    rw [←P₃,←P₁] at wl
    have A := D.multD i j l _ wi wj wl
    have B := D.multD i k l _ wi wk wl
    change (p.1^2 * ((p.1*p.2+w)/p.1)^3) *
      (transformed D (0,0) (1,0) rowChange rowMonomial i j (p,w) *
       transformed D (1,0) (1,1) colChange colMonomial j l (rowChange (p,w))) =
      (p.2^3 * ((p.1*p.2+w)/p.2)^2) *
      (transformed D (0,0) (0,1) colChange colMonomial i k (p,w) *
       transformed D (0,1) (1,1) rowChange rowMonomial k l (colChange (p,w)))
    unfold transformed rowMonomial colMonomial
    rw [←P₁,←P₂,←e]
    have n₁ : -(p.1^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hx)
    have n₂ : -(((p.1*p.2+w)/p.1)^3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (div_ne_zero hn hx))
    have n₃ : -(p.2^3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hy)
    have n₄ : -(((p.1*p.2+w)/p.2)^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (div_ne_zero hn hy))
    have H := gauged_square (D.D i j (ambient (0,0) (p,w))) (D.D j l (ambient (0,0) (p,w)))
      (D.D i k (ambient (0,0) (p,w))) (D.D k l (ambient (0,0) (p,w))) (D.g (0,0) i p)
      _ _ _ _ _ _ _ gj gk gl n₁ n₂ n₃ n₄ (A.trans B.symm)
    simpa [rowChange,colChange,neg_mul_neg] using H

end S100.CauchyGreen

noncomputable section
open OMA.S_mo_249050 OMA.Mo249050Projective S100.QuadricAtlas S100.TangentDegrees
open S100.BundleFrames S100.BundleExtract Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace S100.CauchyGreen

private theorem pullback_change {B M : Type*} [TopologicalSpace B] [TopologicalSpace M]
    {E : B → Type} [(b : B) → TopologicalSpace (E b)]
    [(b : B) → AddCommMonoid (E b)] [(b : B) → Module ℂ (E b)]
    [TopologicalSpace (TotalSpace (ComplexModel 3) E)]
    [FiberBundle (ComplexModel 3) E] [VectorBundle ℂ (ComplexModel 3) E]
    (f : C(M,B)) (a b : Trivialization (ComplexModel 3) (π (ComplexModel 3) E))
    [MemTrivializationAtlas a] [MemTrivializationAtlas b] {x : M}
    (ha : f x ∈ a.baseSet) (hb : f x ∈ b.baseSet) :
    (a.pullback f).coordChangeL ℂ (b.pullback f) x = a.coordChangeL ℂ b (f x) := by
  apply DFunLike.coe_injective
  funext v
  rw [a.coordChangeL_apply b ⟨ha,hb⟩, (a.pullback f).coordChangeL_apply' _]
  · rfl
  · exact ⟨ha,hb⟩

private theorem normalized_gauge {a b d t : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (ht : t ≠ 0) (e : a*d = t*b) : d⁻¹ * a⁻¹ / b⁻¹ = t⁻¹ := by
  field_simp
  linear_combination -e

set_option maxHeartbeats 1300000 in
theorem extension_data
    (U : TopologicalSpace.Opens (LiftedSpace.{u} 5))
    (hYU : liftedSegre.{u} ⊆ (U : Set (LiftedSpace.{u} 5)))
    (V : HolomorphicVectorBundle U (H := ComplexModel 5) (ComplexModel 3))
    (hT : RestrictsToTangentBundle liftedSegre.{u} U hYU V) : Nonempty GluingData.{u} := by
  classical
  letI : IsManifold 𝓘(ℂ,ComplexModel 3) 1 (↑liftedSegre.{u}) := IsManifold.of_le (n := ω) le_top
  letI := V.addCommMonoid
  letI := V.module
  letI := V.fiberTopology
  letI := V.totalSpaceTopology
  letI := V.fiberBundle
  letI := V.vectorBundle
  letI := V.contMDiffVectorBundle
  let iota : C(↑liftedSegre.{u}, U) :=
    ⟨fun y => ⟨y.val, hYU y.property⟩, continuous_subtype_val.subtype_mk (fun y => hYU y.property)⟩
  have iota_analytic : ContMDiff 𝓘(ℂ,ComplexModel 3) 𝓘(ℂ,ComplexModel 5) ω iota := by
    intro y
    apply (subtype_target _ _ U iota y).mp
    exact liftedSegre_immersion.contMDiff y
  let f : ContMDiffMap 𝓘(ℂ,ComplexModel 3) 𝓘(ℂ,ComplexModel 5) (↑liftedSegre.{u}) U ω :=
    ⟨iota, iota_analytic⟩
  letI : ContMDiffVectorBundle ω (ComplexModel 3) ((iota : ↑liftedSegre.{u} → U) *ᵖ V.fiber)
      𝓘(ℂ,ComplexModel 3) := by
    change ContMDiffVectorBundle ω (ComplexModel 3) (f *ᵖ V.fiber) 𝓘(ℂ,ComplexModel 3)
    infer_instance
  obtain ⟨e,he,_⟩ := hT
  let A (i : U) := FiberBundle.trivializationAt (ComplexModel 3) V.fiber i
  let B (i : U) := (A i).pullback iota
  letI (i : U) : MemTrivializationAtlas (A i) := by dsimp [A]; infer_instance
  letI (i : U) : MemTrivializationAtlas (B i) := ⟨⟨A i,inferInstance,rfl⟩⟩
  let W (i : U) : Set (Space 5) := {x | ∃ h : ULift.up x ∈ U, (⟨ULift.up x,h⟩ : U) ∈ (A i).baseSet}
  have Wopen (i : U) : IsOpen (W i) := by
    have E : W i = (fun x : Space 5 => (ULift.up x : LiftedSpace.{u} 5)) ⁻¹' (Subtype.val '' (A i).baseSet) := by
      ext x
      constructor
      · rintro ⟨h,hx⟩
        exact ⟨⟨ULift.up x,h⟩,hx,rfl⟩
      · rintro ⟨y,hy,eq⟩
        change y.val = ULift.up x at eq
        have h : (ULift.up x : LiftedSpace.{u} 5) ∈ U := by rw [← eq]; exact y.property
        exact ⟨h,(Subtype.ext eq : y = ⟨ULift.up x,h⟩) ▸ hy⟩
    rw [E]
    exact (U.isOpen.isOpenMap_subtype_val _ (A i).open_baseSet).preimage Homeomorph.ulift.symm.continuous
  let T (i j : U) (x : U) : ℂ :=
    LinearMap.det ((A i).coordChangeL ℂ (A j) x).toLinearEquiv.toLinearMap
  let D (i j : U) (x : Space 5) : ℂ :=
    if h : ULift.up x ∈ U then (T i j ⟨ULift.up x,h⟩)⁻¹ else 1
  let g (p : P) (i : U) (z : ℂ × ℂ) : ℂ :=
    (LinearMap.det (gauge (tangentFrame p) (B i) e (liftCentral p z)).toLinearMap)⁻¹
  have Wpoint (p : P) (i : U) (z : ℂ × ℂ) (h : ambient p (z,0) ∈ W i) :
      liftCentral p z ∈ (B i).baseSet := h.choose_spec
  have pointD (p : P) (i j : U) (z : ℂ × ℂ) :
      D i j (ambient p (z,0)) = (T i j (iota (liftCentral p z)))⁻¹ := by
    exact dif_pos (hYU (liftCentral p z).property)
  have comp (p q : P) (i j : U) (z w : ℂ × ℂ)
      (eq : liftCentral.{u} p z = liftCentral q w)
      (hi : ambient p (z,0) ∈ W i) (hj : ambient q (w,0) ∈ W j) :
      D i j (ambient p (z,0)) * g p i z / g q j w = (tangentDet p q (liftCentral p z))⁻¹ := by
    let y := liftCentral.{u} p z
    have a := tangentFrame_mem p z
    have b : y ∈ (tangentFrame.{u} q).baseSet := by
      change liftCentral p z ∈ _
      rw [eq]
      exact tangentFrame_mem q w
    have ai := Wpoint p i z hi
    have bj : y ∈ (B j).baseSet := by
      change liftCentral p z ∈ _
      rw [eq]
      exact Wpoint q j w hj
    have E := gauge_transition (tangentFrame p) (B i) (tangentFrame q) (B j) e a b ai bj
    rw [show (B i).coordChangeL ℂ (B j) y = (A i).coordChangeL ℂ (A j) (iota y) from
      pullback_change iota (A i) (A j) ai bj] at E
    rw [pointD]
    dsimp only [g]
    rw [← eq]
    exact normalized_gauge (gauge_nonzero _ _ e a ai) (gauge_nonzero _ _ e b bj)
      (((A i).coordChangeL ℂ (A j) (iota y)).toLinearEquiv.isUnit_det'.ne_zero)
      (((tangentFrame p).coordChangeL ℂ (tangentFrame q) y).toLinearEquiv.isUnit_det'.ne_zero) E
  refine ⟨⟨U,W,Wopen,?_,D,?_,?_,g,?_,?_,?_,?_,?_⟩⟩
  · intro p z
    let i := iota (liftCentral p z)
    exact Set.mem_iUnion.mpr ⟨i,hYU (liftCentral p z).property,mem_baseSet_trivializationAt _ _ _⟩
  · intro p i j q hi hj
    let w (a : Q) : U := if h : liftAmbient p a ∈ U then ⟨liftAmbient p a,h⟩ else i
    have near : ∀ᶠ a in 𝓝 q, liftAmbient p a ∈ U :=
      (liftAmbient_analytic p q).continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hi.choose)
    have wA : ContMDiffAt 𝓘(ℂ,Q) 𝓘(ℂ,ComplexModel 5) ω w q := by
      apply (subtype_target _ _ U w q).mp
      apply (liftAmbient_analytic p q).congr_of_eventuallyEq
      filter_upwards [near] with a ha
      change Subtype.val (if h : liftAmbient p a ∈ U then _ else _) = _
      rw [dif_pos ha]
    have ia : w q ∈ (A i).baseSet := by
      have hm : liftAmbient p q ∈ U := hi.choose
      dsimp only [w]
      rw [dif_pos hm]
      exact hi.choose_spec
    have ja : w q ∈ (A j).baseSet := by
      have hm : liftAmbient p q ∈ U := hj.choose
      dsimp only [w]
      rw [dif_pos hm]
      exact hj.choose_spec
    have H := det_coordChange_analytic V w q wA i j ia ja
    change AnalyticAt ℂ (fun a => T i j (w a)) q at H
    apply (H.inv (((A i).coordChangeL ℂ (A j) (w q)).toLinearEquiv.isUnit_det'.ne_zero)).congr
    filter_upwards [near] with a ha
    change (T i j (w a))⁻¹ = D i j (ambient p a)
    dsimp only [D,w]
    rw [dif_pos ha,dif_pos (show ULift.up (ambient p a) ∈ U from ha)]
    rfl
  · intro i j k x hi hj hk
    let y : U := ⟨ULift.up x,hi.choose⟩
    have H := det_coordChange_cocycle V i j k y hi.choose_spec hj.choose_spec hk.choose_spec
    change T i j y * T j k y = T i k y at H
    simp only [D,dif_pos hi.choose]
    change (T i j y)⁻¹ * (T j k y)⁻¹ = (T i k y)⁻¹
    rw [←mul_inv,H]
  · intro p i z hi
    exact (gauge_analytic (tangentFrame p) (B i) e he (lift_central_analytic p z)
      (tangentFrame_mem p z) (Wpoint p i z hi)).inv
      (gauge_nonzero _ _ e (tangentFrame_mem p z) (Wpoint p i z hi))
  · intro p i z hi
    exact inv_ne_zero (gauge_nonzero _ _ e (tangentFrame_mem p z) (Wpoint p i z hi))
  · intro p i j z hi hj
    rw [comp p p i j z z rfl hi hj,tangentDet_same,inv_one]
  · intro p hp i j z hx hi hj
    rw [comp p (rowFlip p) i j z (flipRow z) (liftCentral_row p z hx) hi hj,tangentDet_row p hp z hx]
  · intro p hp i j z hy hi hj
    rw [comp p (colFlip p) i j z (flipCol z) (liftCentral_col p z hy) hi hj,tangentDet_col p hp z hy]

end S100.CauchyGreen

open OMA.S_mo_249050 OMA.Mo249050Projective
open scoped Manifold ContDiff

namespace S100.SegreObstruction

/-- It suffices to extract the normalized determinant jets of a hypothetical
extension on the four charts of the quadric section of the Segre embedding. -/
theorem exact_reduction
    (jets : ∀ (U : TopologicalSpace.Opens (LiftedSpace.{u} 5))
      (hYU : liftedSegre.{u} ⊆ (U : Set (LiftedSpace.{u} 5)))
      (V : HolomorphicVectorBundle U (H := ComplexModel 5) (ComplexModel 3)),
      RestrictsToTangentBundle liftedSegre.{u} U hYU V →
        Nonempty S100.CauchyGreen.RawSquare.{u}) :
    ¬ (type_of% @OMA.S_mo_249050.main.{u}) := by
  intro target
  obtain ⟨U,hYU,V,hT⟩ := target (LiftedSpace.{u} 5) 5 liftedSegre.{u} 3
    liftedSegre_compact liftedSegre_immersion
  obtain ⟨F⟩ := jets U hYU V hT
  exact S100.CauchyGreen.no_raw_square F

end S100.SegreObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249050.main)  := by
  apply S100.SegreObstruction.exact_reduction
  intro U hYU V h
  obtain ⟨D⟩ := S100.CauchyGreen.extension_data U hYU V h
  exact ⟨D.toRawSquare⟩
