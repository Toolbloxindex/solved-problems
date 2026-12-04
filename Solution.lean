module

public import OriginalClaim

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace OMA.S_mo_420813

lemma quant_integrable {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsFiniteMeasure P] {f : S → ℝ} (hf : Measurable f) {c : ℝ}
    (hc : ∀ x, |f x| ≤ c) : Integrable f P :=
  (MemLp.of_bound (p := 1) hf.aestronglyMeasurable c
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hc x)).integrable le_rfl

lemma quant_gaussian_trig (v : ℝ≥0) (r : ℝ) :
    (∫ x, Real.cos (r * x) ∂gaussianReal 0 v) = Real.exp (-(v : ℝ) * r ^ 2 / 2) ∧
    (∫ x, Real.sin (r * x) ∂gaussianReal 0 v) = 0 := by
  let f (x : ℝ) : ℂ := Complex.exp (↑(r * x) * Complex.I)
  have hc : (∫ x, f x ∂gaussianReal 0 v) =
      Complex.exp ((-(v : ℝ) * r ^ 2 / 2 : ℝ) : ℂ) := by
    calc
      _ = charFun (gaussianReal 0 v) r := by
        simp [charFun_apply, f, mul_comm]
      _ = _ := by
        rw [charFun_gaussianReal]
        push_cast
        congr 1
        ring
  have hm : Measurable f := by unfold f; fun_prop
  have hl : Integrable f (gaussianReal 0 v) := by
    refine (MemLp.of_bound (p := 1) hm.aestronglyMeasurable 1 ?_).integrable le_rfl
    filter_upwards with x
    simp [f, Complex.norm_exp, Complex.mul_re]
  have hr := Complex.reCLM.integral_comp_comm hl
  have hi := Complex.imCLM.integral_comp_comm hl
  have hre : Complex.reCLM (Complex.exp ((-(v : ℝ) * r ^ 2 / 2 : ℝ) : ℂ)) =
      Real.exp (-(v : ℝ) * r ^ 2 / 2) := Complex.exp_ofReal_re _
  have him : Complex.imCLM (Complex.exp ((-(v : ℝ) * r ^ 2 / 2 : ℝ) : ℂ)) =
      0 := Complex.exp_ofReal_im _
  rw [hc, hre] at hr
  rw [hc, him] at hi
  constructor
  · simpa [f, Complex.exp_re, Complex.mul_re, Complex.mul_im] using hr
  · simpa [f, Complex.exp_im, Complex.mul_re, Complex.mul_im] using hi

lemma quant_sine_error (x h e : ℝ) (he : 0 ≤ e) (hh : |h| ≤ e) :
    |Real.sin (x + h) - Real.sin x - h * Real.cos x| ≤ e ^ 2 := by
  let f : ℝ → ℝ := fun y => Real.sin (x + y) - Real.sin x - y * Real.cos x
  have hd (y : ℝ) : HasDerivAt f (Real.cos (x + y) - Real.cos x) y := by
    have h₁ : HasDerivAt (fun z : ℝ => x + z) 1 y := (hasDerivAt_id y).const_add x
    have h₂ : HasDerivAt (fun z : ℝ => Real.sin (x + z)) (Real.cos (x + y)) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (x + y)).comp y h₁
    have h₃ : HasDerivAt (fun z : ℝ => z * Real.cos x) (Real.cos x) y := by
      simpa using (hasDerivAt_id y).mul_const (Real.cos x)
    simpa only [sub_zero] using (h₂.fun_sub (hasDerivAt_const y (Real.sin x))).fun_sub h₃
  have bound : ∀ y ∈ Icc (-e) e, ‖deriv f y‖ ≤ e := by
    intro y hy
    rw [(hd y).deriv, Real.norm_eq_abs]
    have h := Real.abs_cos_sub_cos_le (x + y) x
    rw [add_sub_cancel_left] at h
    exact h.trans (abs_le.mpr hy)
  have h0 : (0 : ℝ) ∈ Icc (-e) e := ⟨neg_nonpos.mpr he, he⟩
  have h' := (convex_Icc (-e) e).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (hd y).differentiableAt) bound h0 (abs_le.mp hh)
  have hh' : e * |h| ≤ e ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hh he
  exact (by simpa [f, Real.norm_eq_abs] using h' : _ ≤ e * |h|).trans hh'

noncomputable def quant_a : ℝ := Real.exp (-1 / 2)
noncomputable def quant_b : ℝ := (1 - Real.exp (-1)) ^ 2 / 4

lemma quant_b_pos : 0 < quant_b := by
  have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
  rw [Real.exp_zero] at h
  exact div_pos (pow_pos (sub_pos.mpr h) _) (by norm_num)

noncomputable def quant_X (e x : ℝ) : ℝ := x + e * ((Real.cos x - quant_a) / 2)

lemma quant_shift_bound {e : ℝ} (he : 0 ≤ e) (x : ℝ) :
    |e * ((Real.cos x - quant_a) / 2)| ≤ e := by
  have ha : |quant_a| ≤ 1 := by
    rw [quant_a, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  have h : |(Real.cos x - quant_a) / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub (Real.cos x) quant_a, Real.abs_cos_le_one x]
  rw [abs_mul, abs_of_nonneg he]
  simpa using mul_le_mul_of_nonneg_left h he

lemma quant_witness {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → ℝ} (hN : HasLaw N (gaussianReal 0 1) P)
    (hm : Measurable N) {e : ℝ≥0} :
    (∫ w, quant_X e (N w) ∂P) = 0 ∧ MemLp (fun w => quant_X e (N w)) 2 P ∧
      HasBoundedNormalCoupling (Measure.map (fun w => quant_X e (N w)) P) e ∧
      (e : ℝ) * quant_b - (e : ℝ) ^ 2 ≤ ∫ w, Real.sin (quant_X e (N w)) ∂P := by
  let d : S → ℝ := fun w => (e : ℝ) * ((Real.cos (N w) - quant_a) / 2)
  have hd : Measurable d := by unfold d; fun_prop
  have hx : Measurable (fun w => quant_X e (N w)) := hm.add hd
  have hdn : ∀ w, |d w| ≤ e := fun w => quant_shift_bound e.coe_nonneg (N w)
  have hdL : MemLp d 2 P := MemLp.of_bound hd.aestronglyMeasurable e
    (Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hdn w)
  have hNL : MemLp N 2 P := by
    have hh : MemLp id 2 (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [← hN.map_eq] at hh
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable).mp hh
  have hcos : (∫ w, Real.cos (N w) ∂P) = quant_a := by
    rw [show (fun w => Real.cos (N w)) = Real.cos ∘ N from rfl,
      hN.integral_comp Real.continuous_cos.measurable.aestronglyMeasurable]
    simpa [quant_a] using (quant_gaussian_trig 1 1).1
  have hsin : (∫ w, Real.sin (N w) ∂P) = 0 := by
    rw [show (fun w => Real.sin (N w)) = Real.sin ∘ N from rfl,
      hN.integral_comp Real.continuous_sin.measurable.aestronglyMeasurable]
    simpa using (quant_gaussian_trig 1 1).2
  have hcosL : Integrable (fun w => Real.cos (N w)) P :=
    quant_integrable (Real.continuous_cos.measurable.comp hm) (fun w => Real.abs_cos_le_one (N w))
  have hsinL : Integrable (fun w => Real.sin (N w)) P :=
    quant_integrable (Real.continuous_sin.measurable.comp hm) (fun w => Real.abs_sin_le_one (N w))
  have hc2 : (∫ w, Real.cos (2 * N w) ∂P) = Real.exp (-2) := by
    rw [show (fun w => Real.cos (2 * N w)) = (fun x => Real.cos (2*x)) ∘ N from rfl,
      hN.integral_comp (show Measurable (fun x : ℝ => Real.cos (2*x)) by fun_prop).aestronglyMeasurable]
    convert (quant_gaussian_trig 1 2).1 using 1 <;> norm_num
  have hc2L : Integrable (fun w => Real.cos (2 * N w)) P :=
    quant_integrable (by fun_prop) (fun w => Real.abs_cos_le_one _)
  have hcos2 : (∫ w, Real.cos (N w) ^ 2 ∂P) = (1 + Real.exp (-2)) / 2 := by
    have hh (w : S) : Real.cos (N w) ^ 2 = (1 + Real.cos (2 * N w)) / 2 := by
      rw [Real.cos_two_mul]
      ring
    simp_rw [hh, integral_div, integral_add (integrable_const (1 : ℝ)) hc2L, hc2]
    simp
  have hdn0 : (∫ w, d w ∂P) = 0 := by
    simp [d, integral_const_mul, integral_div, integral_sub hcosL (integrable_const quant_a), hcos]
  refine ⟨?_, hNL.add hdL, ?_, ?_⟩
  · change (∫ w, N w + d w ∂P) = 0
    rw [integral_add (hNL.integrable (by norm_num)) (hdL.integrable (by norm_num)), hdn0,
      hN.integral_eq, integral_id_gaussianReal, add_zero]
  · let F : S → ℝ × ℝ := fun w => (quant_X e (N w), N w)
    have hF : Measurable F := hx.prodMk hm
    refine ⟨Measure.map F P, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
    · refine ⟨measurable_fst.aemeasurable, ?_⟩
      rw [Measure.map_map measurable_fst hF]
      rfl
    · refine ⟨measurable_snd.aemeasurable, ?_⟩
      rw [Measure.map_map measurable_snd hF]
      exact hN.map_eq
    · rw [ae_map_iff hF.aemeasurable]
      · filter_upwards with w
        change |N w + d w - N w| ≤ (e : ℝ)
        rw [add_sub_cancel_left]
        exact hdn w
      · exact measurableSet_le ((measurable_fst.sub measurable_snd).abs) measurable_const
  · have hprodL : Integrable (fun w => d w * Real.cos (N w)) P := by
      apply quant_integrable (hd.mul (Real.continuous_cos.measurable.comp hm)) (c := (e : ℝ))
      intro w
      change |d w * Real.cos (N w)| ≤ (e : ℝ)
      rw [abs_mul]
      exact (mul_le_mul (hdn w) (Real.abs_cos_le_one _) (abs_nonneg _) e.coe_nonneg).trans_eq (mul_one _)
    have hprod : (∫ w, d w * Real.cos (N w) ∂P) = (e : ℝ) * quant_b := by
      have hcosSqL : Integrable (fun w => Real.cos (N w) ^ 2) P := by
        apply quant_integrable (c := 1) (by fun_prop)
        intro w
        rw [abs_pow]
        nlinarith [Real.abs_cos_le_one (N w), abs_nonneg (Real.cos (N w))]
      have hh (w : S) : d w * Real.cos (N w) =
          ((e : ℝ) / 2) * (Real.cos (N w) ^ 2 - quant_a * Real.cos (N w)) := by dsimp [d]; ring
      have ha2 : quant_a ^ 2 = Real.exp (-1) := by
        rw [quant_a, pow_two, ← Real.exp_add]
        norm_num
      have hx2 : Real.exp (-1) ^ 2 = Real.exp (-2) := by
        rw [pow_two, ← Real.exp_add]
        norm_num
      have hq : (1 + Real.exp (-2)) / 2 - quant_a * quant_a =
          (1 - Real.exp (-1)) ^ 2 / 2 := by
        rw [← hx2, ← pow_two, ha2]
        ring
      simp_rw [hh, integral_const_mul, integral_sub hcosSqL (hcosL.const_mul quant_a),
        integral_const_mul, hcos2, hcos, hq, quant_b]
      ring
    have hleft := (hsinL.add hprodL).sub (integrable_const ((e : ℝ) ^ 2))
    have hright : Integrable (fun w => Real.sin (quant_X e (N w))) P :=
      quant_integrable (Real.continuous_sin.measurable.comp hx) (fun w => Real.abs_sin_le_one _)
    have hineq := integral_mono hleft hright (fun w => by
      have hw := (abs_le.mp (quant_sine_error (N w) (d w) e e.coe_nonneg (hdn w))).1
      change Real.sin (N w) + d w * Real.cos (N w) - (e : ℝ) ^ 2 ≤ Real.sin (N w + d w)
      linarith)
    change (∫ w, Real.sin (N w) + d w * Real.cos (N w) - (e : ℝ) ^ 2 ∂P) ≤ _ at hineq
    have hint : (∫ w, Real.sin (N w) + d w * Real.cos (N w) - (e : ℝ) ^ 2 ∂P) =
        (∫ w, Real.sin (N w) + d w * Real.cos (N w) ∂P) - ∫ _ : S, (e : ℝ) ^ 2 ∂P :=
      integral_sub (hsinL.add hprodL) (integrable_const ((e : ℝ) ^ 2))
    rw [hint, integral_add hsinL hprodL, hsin, zero_add, hprod] at hineq
    simpa using hineq

noncomputable def quant_payoff {S : Type*} (B : ℝ≥0 → S → ℝ) (m : ℝ)
    (t : ℝ≥0) (w : S) : ℝ :=
  Real.exp (((t : ℝ) - m) / 2) * Real.sin (B t w)

lemma quant_payoff_step {S : Type*} [MeasurableSpace S] {Q : Measure S}
    [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace S›}
    {B : ℝ≥0 → S → ℝ} (hB : IsBrownianForFiltration Q ℱ B)
    {s t : ℝ≥0} (hst : s ≤ t) (m : ℝ) {A : Set S} (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, quant_payoff B m t w ∂Q) = ∫ w in A, quant_payoff B m s w ∂Q := by
  classical
  let D : S → ℝ := fun w => B t w - B s w
  let F : S → ℝ := A.indicator (fun w => Real.sin (B s w))
  let G : S → ℝ := A.indicator (fun w => Real.cos (B s w))
  have hDm : Measurable D := ((hB.2.1 t).mono (ℱ.le t) le_rfl).sub ((hB.2.1 s).mono (ℱ.le s) le_rfl)
  have hFm : @Measurable S ℝ (ℱ s) _ F :=
    (Real.continuous_sin.measurable.comp (hB.2.1 s)).indicator hA
  have hGm : @Measurable S ℝ (ℱ s) _ G :=
    (Real.continuous_cos.measurable.comp (hB.2.1 s)).indicator hA
  have hind {f : S → ℝ} (hf : @Measurable S ℝ (ℱ s) _ f) : f ⟂ᵢ[Q] D := by
    have hh := measurable_iff_comap_le.mp hf
    have hi := (hB.2.2 s t hst).symm
    exact indep_of_indep_of_le_left hi hh
  have hA' := ℱ.le s A hA
  have hF := hFm.mono (ℱ.le s) le_rfl
  have hG := hGm.mono (ℱ.le s) le_rfl
  have hd : nndist (t : ℝ) (s : ℝ) = t - s := by
    apply NNReal.eq
    change dist (t : ℝ) (s : ℝ) = ((t - s : ℝ≥0) : ℝ)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)), NNReal.coe_sub hst]
  have hD : HasLaw D (gaussianReal 0 (t - s)) Q := by
    rw [← hd]
    exact hB.1.toIsPreBrownianReal.hasLaw_sub t s
  have hc : (∫ w, Real.cos (D w) ∂Q) = Real.exp (-((t : ℝ) - s) / 2) := by
    rw [show (fun w => Real.cos (D w)) = Real.cos ∘ D from rfl,
      hD.integral_comp Real.continuous_cos.measurable.aestronglyMeasurable]
    simpa [NNReal.coe_sub hst] using (quant_gaussian_trig (t - s) 1).1
  have hs : (∫ w, Real.sin (D w) ∂Q) = 0 := by
    rw [show (fun w => Real.sin (D w)) = Real.sin ∘ D from rfl,
      hD.integral_comp Real.continuous_sin.measurable.aestronglyMeasurable]
    simpa using (quant_gaussian_trig (t - s) 1).2
  have hcD := Real.continuous_cos.measurable.comp hDm
  have hsD := Real.continuous_sin.measurable.comp hDm
  have hfi : F ⟂ᵢ[Q] (Real.cos ∘ D) := (hind hFm).comp measurable_id Real.continuous_cos.measurable
  have hgi : G ⟂ᵢ[Q] (Real.sin ∘ D) := (hind hGm).comp measurable_id Real.continuous_sin.measurable
  have hfc := hfi.integral_mul_eq_mul_integral hF.aestronglyMeasurable hcD.aestronglyMeasurable
  have hgs := hgi.integral_mul_eq_mul_integral hG.aestronglyMeasurable hsD.aestronglyMeasurable
  have hFc : Integrable (fun w => F w * Real.cos (D w)) Q := by
    apply quant_integrable (hF.mul hcD) (c := 1)
    intro w
    have hh : |F w| ≤ 1 := by
      by_cases hw : w ∈ A
      · simpa [F, hw] using Real.abs_sin_le_one (B s w)
      · simp [F, hw]
    change |F w * Real.cos (D w)| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ hh (abs_nonneg _) (Real.abs_cos_le_one _)
  have hGs : Integrable (fun w => G w * Real.sin (D w)) Q := by
    apply quant_integrable (hG.mul hsD) (c := 1)
    intro w
    have hh : |G w| ≤ 1 := by
      by_cases hw : w ∈ A
      · simpa [G, hw] using Real.abs_cos_le_one (B s w)
      · simp [G, hw]
    change |G w * Real.sin (D w)| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ hh (abs_nonneg _) (Real.abs_sin_le_one _)
  have hsum : A.indicator (fun w => Real.sin (B t w)) =
      fun w => F w * Real.cos (D w) + G w * Real.sin (D w) := by
    funext w
    by_cases hw : w ∈ A
    · simp only [F, G, indicator_of_mem hw]
      rw [← Real.sin_add]
      congr 1
      dsimp [D]
      ring
    · simp [F, G, hw]
  have hkernel : (∫ w in A, Real.sin (B t w) ∂Q) =
      (∫ w in A, Real.sin (B s w) ∂Q) * Real.exp (-((t : ℝ) - s) / 2) := by
    rw [← integral_indicator hA', hsum, integral_add hFc hGs]
    change (∫ w, (F * (Real.cos ∘ D)) w ∂Q) + (∫ w, (G * (Real.sin ∘ D)) w ∂Q) = _
    rw [hfc, hgs]
    change (∫ w, F w ∂Q) * (∫ w, Real.cos (D w) ∂Q) +
      (∫ w, G w ∂Q) * (∫ w, Real.sin (D w) ∂Q) = _
    rw [hc, hs, mul_zero, add_zero]
    rw [show F = A.indicator (fun w => Real.sin (B s w)) from rfl, integral_indicator hA']
  simp only [quant_payoff, integral_const_mul, hkernel]
  have hex : Real.exp (((t : ℝ) - m) / 2) * Real.exp (-((t : ℝ) - s) / 2) =
      Real.exp (((s : ℝ) - m) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (∫ w in A, Real.sin (B s w) ∂Q) *
        (Real.exp (((t : ℝ) - m) / 2) * Real.exp (-((t : ℝ) - s) / 2)) := by ring
    _ = _ := by rw [hex, mul_comm]

lemma quant_payoff_grid {S : Type*} [MeasurableSpace S] {Q : Measure S}
    [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace S›}
    {B : ℝ≥0 → S → ℝ} {τ : S → ℝ≥0} (hB : IsBrownianForFiltration Q ℱ B)
    (hτ : IsStoppingTime ℱ (fun w => (τ w : WithTop ℝ≥0)))
    {d : ℝ≥0} (hd : 0 < d) (m : ℝ) (k : ℕ) :
    let F : S → ℝ := fun w => quant_payoff B m
      ((min k ⌈(τ w : ℝ) / (d : ℝ)⌉₊ : ℕ) * d) w
    Measurable F ∧ (∫ w, F w ∂Q) = 0 := by
  classical
  let g (j : ℕ) : ℝ≥0 := j * d
  let N (w : S) : ℕ := ⌈(τ w : ℝ) / (d : ℝ)⌉₊
  let F (j : ℕ) (w : S) : ℝ := quant_payoff B m (g (min j (N w))) w
  change Measurable (F k) ∧ (∫ w, F k w ∂Q) = 0
  have hgm : Monotone g := fun i j h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) d.coe_nonneg
  have hM (t : ℝ≥0) : Measurable (quant_payoff B m t) :=
    measurable_const.mul (Real.continuous_sin.measurable.comp ((hB.2.1 t).mono (ℱ.le t) le_rfl))
  have hMb (t : ℝ≥0) (w : S) :
      |quant_payoff B m t w| ≤ Real.exp (((t : ℝ) - m) / 2) := by
    rw [quant_payoff, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (B t w)) (Real.exp_nonneg _)
  induction k with
  | zero =>
    have heq : F 0 = quant_payoff B m 0 := by ext w; simp [F, g]
    rw [heq]
    refine ⟨hM 0, ?_⟩
    have hzero := hB.1.toIsPreBrownianReal.eval_zero_ae_eq_zero
    rw [← integral_zero S ℝ (μ := Q)]
    apply integral_congr_ae
    filter_upwards [hzero] with w hw
    simp [quant_payoff, hw]
  | succ k ih =>
    let A : Set S := {w | g k < τ w}
    have hAst : MeasurableSet[ℱ (g k)] A := by
      convert (hτ (g k)).compl using 1
      ext w
      change g k < τ w ↔ ¬ (τ w : WithTop ℝ≥0) ≤ (g k : WithTop ℝ≥0)
      rw [WithTop.coe_le_coe, not_le]
    have hA := ℱ.le (g k) A hAst
    have hN (w : S) : w ∈ A ↔ k < N w := by
      change g k < τ w ↔ k < ⌈(τ w : ℝ) / (d : ℝ)⌉₊
      rw [Nat.lt_ceil, lt_div_iff₀ (show 0 < (d : ℝ) from hd)]
      norm_cast
    have heq₁ : F (k + 1) = A.piecewise (quant_payoff B m (g (k + 1))) (F k) := by
      funext w
      by_cases hw : w ∈ A
      · rw [piecewise_eq_of_mem A _ _ hw]
        simp [F, min_eq_left (Nat.succ_le_of_lt ((hN w).mp hw))]
      · rw [piecewise_eq_of_notMem A _ _ hw]
        have hh := Nat.le_of_not_gt (fun h => hw ((hN w).mpr h))
        simp [F, min_eq_right hh, min_eq_right (hh.trans (Nat.le_succ k))]
    have heq₀ : A.piecewise (quant_payoff B m (g k)) (F k) = F k := by
      funext w
      by_cases hw : w ∈ A
      · rw [piecewise_eq_of_mem A _ _ hw]
        simp [F, min_eq_left (Nat.le_of_lt ((hN w).mp hw))]
      · rw [piecewise_eq_of_notMem A _ _ hw]
    have hm₀ : Integrable (F k) Q := by
      apply quant_integrable ih.1 (c := Real.exp (((g k : ℝ) - m) / 2))
      intro w
      refine (hMb _ _).trans (Real.exp_le_exp.mpr ?_)
      have hh := hgm (min_le_left k (N w))
      exact div_le_div_of_nonneg_right (sub_le_sub_right (NNReal.coe_le_coe.mpr hh) _) (by norm_num)
    have hm (t : ℝ≥0) : Integrable (quant_payoff B m t) Q := quant_integrable (hM t) (hMb t)
    constructor
    · rw [heq₁]
      exact (hM _).piecewise hA ih.1
    · calc
        _ = (∫ w in A, quant_payoff B m (g (k + 1)) w ∂Q) +
            ∫ w in Aᶜ, F k w ∂Q := by
          rw [heq₁, integral_piecewise hA (hm _).integrableOn hm₀.integrableOn]
        _ = (∫ w in A, quant_payoff B m (g k) w ∂Q) +
            ∫ w in Aᶜ, F k w ∂Q := by rw [quant_payoff_step hB (hgm (Nat.le_succ k)) m hAst]
        _ = ∫ w, F k w ∂Q := by
          rw [← integral_piecewise hA (hm _).integrableOn hm₀.integrableOn, heq₀]
        _ = 0 := ih.2

lemma quant_payoff_truncated {S : Type*} [MeasurableSpace S] {Q : Measure S}
    [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace S›}
    {B : ℝ≥0 → S → ℝ} {τ : S → ℝ≥0} (hB : IsBrownianForFiltration Q ℱ B)
    (hτ : IsStoppingTime ℱ (fun w => (τ w : WithTop ℝ≥0)))
    {T : ℝ≥0} (hT : 0 < T) (m : ℝ) :
    Integrable (fun w => quant_payoff B m (min (τ w) T) w) Q ∧
      (∫ w, quant_payoff B m (min (τ w) T) w ∂Q) = 0 := by
  let d (n : ℕ) : ℝ≥0 := T / (n + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  let g (n k : ℕ) : ℝ≥0 := k * d n
  let θ (n : ℕ) (w : S) : ℝ≥0 := g n (min (n + 1) ⌈(τ w : ℝ) / (d n : ℝ)⌉₊)
  have hg (n : ℕ) : g n (n + 1) = T := by
    have h : (0 : ℝ≥0) < n + 1 := by positivity
    simp only [g, d, Nat.cast_add, Nat.cast_one]
    rw [mul_div_left_comm, div_self h.ne', mul_one]
  have hθ (n : ℕ) (w : S) :
      θ n w = min T (g n ⌈(τ w : ℝ) / (d n : ℝ)⌉₊) := by
    rw [← hg n]
    have hmono : Monotone (g n) := fun i j h =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (d n).coe_nonneg
    exact hmono.map_min
  have hdlim : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0) := by
    simpa [d, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (T : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim (w : S) : Tendsto (fun n => θ n w) atTop (𝓝 (min (τ w) T)) := by
    let a (n : ℕ) : ℝ≥0 := g n ⌈(τ w : ℝ) / (d n : ℝ)⌉₊
    have ha₁ (n : ℕ) : (τ w : ℝ) ≤ (a n : ℝ) := by
      change (τ w : ℝ) ≤ (⌈(τ w : ℝ) / (d n : ℝ)⌉₊ : ℝ) * (d n : ℝ)
      exact (div_le_iff₀ (show 0 < (d n : ℝ) from hd n)).mp (Nat.le_ceil _)
    have ha₂ (n : ℕ) : (a n : ℝ) ≤ (τ w : ℝ) + (d n : ℝ) := by
      change (⌈(τ w : ℝ) / (d n : ℝ)⌉₊ : ℝ) * (d n : ℝ) ≤ _
      have hn : 0 < (d n : ℝ) := hd n
      have hh := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
        (div_nonneg (τ w).coe_nonneg hn.le)).le hn.le
      rwa [add_mul, div_mul_cancel₀ _ hn.ne', one_mul] at hh
    have htop : Tendsto (fun n => (τ w : ℝ) + (d n : ℝ)) atTop (𝓝 (τ w : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (τ w : ℝ))).add hdlim
    have ha : Tendsto a atTop (𝓝 (τ w)) := by
      apply NNReal.tendsto_coe.mp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop ha₁ ha₂
    simpa only [hθ, min_comm T, a] using ha.min (tendsto_const_nhds (x := T))
  let F (n : ℕ) (w : S) : ℝ := quant_payoff B m (θ n w) w
  let f (w : S) : ℝ := quant_payoff B m (min (τ w) T) w
  let c : ℝ := Real.exp (((T : ℝ) - m) / 2)
  have hgrid (n : ℕ) : Measurable (F n) ∧ (∫ w, F n w ∂Q) = 0 :=
    quant_payoff_grid hB hτ (hd n) m (n + 1)
  have hba (n : ℕ) : ∀ᵐ w ∂Q, ‖F n w‖ ≤ c := by
    filter_upwards with w
    have hb : (θ n w : ℝ) ≤ (T : ℝ) := by
      rw [hθ]
      exact NNReal.coe_le_coe.mpr (min_le_left ..)
    change ‖quant_payoff B m (θ n w) w‖ ≤ c
    rw [quant_payoff, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_nonneg _)).trans ?_
    rw [mul_one]
    exact Real.exp_le_exp.mpr (by linarith)
  have hFf : ∀ᵐ w ∂Q, Tendsto (fun n => F n w) atTop (𝓝 (f w)) := by
    filter_upwards [hB.1.cont] with w hw
    have hh : Continuous (fun t => quant_payoff B m t w) := by
      unfold quant_payoff
      exact (Real.continuous_exp.comp ((continuous_subtype_val.sub continuous_const).div_const 2)).mul
        (Real.continuous_sin.comp hw)
    exact (hh.tendsto _).comp (hlim w)
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) Q := (hgrid n).1.aestronglyMeasurable
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => c) hmeas
    (integrable_const c) hba hFf
  have hzero : (fun n => ∫ w, F n w ∂Q) = fun _ => 0 := funext fun n => (hgrid n).2
  rw [hzero] at hconv
  refine ⟨?_, tendsto_nhds_unique hconv tendsto_const_nhds⟩
  have hf := aestronglyMeasurable_of_tendsto_ae atTop hmeas hFf
  refine (MemLp.of_bound (p := 1) hf c ?_).integrable le_rfl
  filter_upwards with w
  have hb : ((min (τ w) T : ℝ≥0) : ℝ) ≤ (T : ℝ) :=
    NNReal.coe_le_coe.mpr (min_le_right ..)
  change ‖quant_payoff B m (min (τ w) T) w‖ ≤ c
  rw [quant_payoff, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_nonneg _)).trans ?_
  rw [mul_one]
  exact Real.exp_le_exp.mpr (by linarith)

lemma quant_exp_bound (x : ℝ) (hx : x ≤ 1) :
    |Real.exp x - 1| ≤ Real.exp 1 * |x| := by
  have h := (convex_Iic (1 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (Real.hasDerivAt_exp y).differentiableAt)
    (fun y hy => by
      rw [(Real.hasDerivAt_exp y).deriv, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hy)
    (show (0 : ℝ) ∈ Iic 1 by norm_num) (show x ∈ Iic 1 from hx)
  simpa [Real.norm_eq_abs] using h

lemma quant_stopped_sine {S : Type*} [MeasurableSpace S] {Q : Measure S}
    [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace S›}
    {B : ℝ≥0 → S → ℝ} {τ : S → ℝ≥0} (hB : IsBrownianForFiltration Q ℱ B)
    (hτ : IsStoppingTime ℱ (fun w => (τ w : WithTop ℝ≥0)))
    (hM : AEMeasurable (fun w => B (τ w) w) Q)
    (hL : MemLp (fun w => (τ w : ℝ)) 2 Q) :
    |∫ w, Real.sin (B (τ w) w) ∂Q| ≤
      (2 + Real.exp 1) * (∫ w, |(τ w : ℝ) - ∫ x, (τ x : ℝ) ∂Q| ∂Q) := by
  let m : ℝ := ∫ w, (τ w : ℝ) ∂Q
  have hm : 0 ≤ m := integral_nonneg (fun w => (τ w).coe_nonneg)
  let T : ℝ≥0 := ⟨m + 1, by linarith⟩
  have hT : 0 < T := by change 0 < m + 1; linarith
  let σ (w : S) : ℝ≥0 := min (τ w) T
  have htr := quant_payoff_truncated hB hτ hT m
  let F (w : S) := Real.sin (B (τ w) w)
  let G (w : S) := quant_payoff B m (σ w) w
  have hF : Integrable F Q := by
    have hFm := Real.continuous_sin.measurable.comp_aemeasurable hM
    exact (MemLp.of_bound (p := 1) hFm.aestronglyMeasurable 1
      (Eventually.of_forall fun w => by
        simpa [F, Real.norm_eq_abs] using Real.abs_sin_le_one (B (τ w) w))).integrable le_rfl
  have hD : Integrable (fun w => |(τ w : ℝ) - m|) Q :=
    ((hL.integrable (by norm_num)).sub (integrable_const m)).abs
  have hpoint (w : S) : |F w - G w| ≤ (2 + Real.exp 1) * |(τ w : ℝ) - m| := by
    have hσ : (σ w : ℝ) ≤ m + 1 := NNReal.coe_le_coe.mpr (min_le_right ..)
    have hτ' : |(σ w : ℝ) - m| ≤ |(τ w : ℝ) - m| := by
      by_cases hw : τ w ≤ T
      · simp [σ, min_eq_left hw]
      · have ht : m + 1 < (τ w : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_not_ge hw)
        change |((min (τ w) T : ℝ≥0) : ℝ) - m| ≤ _
        rw [min_eq_right (lt_of_not_ge hw).le, abs_of_nonneg (by linarith :
          0 ≤ (τ w : ℝ) - m)]
        change |m + 1 - m| ≤ _
        rw [abs_of_nonneg (by linarith : 0 ≤ m + 1 - m)]
        linarith
    have hcut : |F w - Real.sin (B (σ w) w)| ≤ 2 * |(τ w : ℝ) - m| := by
      by_cases hw : τ w ≤ T
      · simp [F, σ, min_eq_left hw]
      · have ht : m + 1 < (τ w : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_not_ge hw)
        have hs := abs_sub (F w) (Real.sin (B (σ w) w))
        have hf := Real.abs_sin_le_one (B (τ w) w)
        have hg := Real.abs_sin_le_one (B (σ w) w)
        change |F w| ≤ 1 at hf
        rw [abs_of_nonneg (by linarith : 0 ≤ (τ w : ℝ) - m)]
        linarith
    have hx : ((σ w : ℝ) - m) / 2 ≤ 1 := by linarith
    have hexp := quant_exp_bound _ hx
    have hdist : |((σ w : ℝ) - m) / 2| ≤ |(τ w : ℝ) - m| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg ((σ w : ℝ) - m)]
    have hfactor :
        |Real.sin (B (σ w) w) - G w| ≤ Real.exp 1 * |(τ w : ℝ) - m| := by
      have hEQ : Real.sin (B (σ w) w) - G w =
          -(Real.exp (((σ w : ℝ) - m) / 2) - 1) * Real.sin (B (σ w) w) := by
        dsimp [G, quant_payoff]
        ring
      rw [hEQ, abs_mul, abs_neg]
      calc
        _ ≤ |Real.exp (((σ w : ℝ) - m) / 2) - 1| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ ≤ Real.exp 1 * |(τ w : ℝ) - m| := by
          rw [mul_one]
          exact hexp.trans (mul_le_mul_of_nonneg_left hdist (Real.exp_nonneg _))
    calc
      _ ≤ |F w - Real.sin (B (σ w) w)| + |Real.sin (B (σ w) w) - G w| := abs_sub_le .. 
      _ ≤ _ := by rw [add_mul]; exact add_le_add hcut hfactor
  have h0 : (∫ w, G w ∂Q) = 0 := htr.2
  change |∫ w, F w ∂Q| ≤ _
  rw [← sub_zero (∫ w, F w ∂Q), ← h0, ← integral_sub hF htr.1]
  calc
    _ ≤ ∫ w, |F w - G w| ∂Q := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := Q) (f := fun w => F w - G w))
    _ ≤ _ := by
      rw [← integral_const_mul]
      exact integral_mono (hF.sub htr.1).abs (hD.const_mul _) hpoint

end OMA.S_mo_420813

open OMA.S_mo_420813

theorem OMA.disproof : ¬ (@OMA.S_mo_420813.claim) := by
  rintro ⟨C, hC, H⟩
  let K : ℝ := 2 + Real.exp 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hden : 0 < 2 * (1 + K * (1 + C)) := by positivity
  let e : ℝ≥0 := ⟨quant_b / (2 * (1 + K * (1 + C))), (div_pos quant_b_pos hden).le⟩
  have he : 0 < (e : ℝ) := div_pos quant_b_pos hden
  have hsmall : (e : ℝ) * (1 + K * (1 + C)) = quant_b / 2 := by
    change quant_b / (2 * (1 + K * (1 + C))) * (1 + K * (1 + C)) = quant_b / 2
    have hh : 0 < 1 + K * (1 + C) := by positivity
    field_simp
  let P := Measure.map (ULift.up : ℝ → ULift ℝ) (gaussianReal 0 1)
  have hup : Measurable (ULift.up : ℝ → ULift ℝ) :=
    MeasurableEquiv.ulift.symm.measurable
  have hm : Measurable (ULift.down : ULift ℝ → ℝ) := MeasurableEquiv.ulift.measurable
  have hN : HasLaw ULift.down (gaussianReal 0 1) P := by
    refine ⟨hm.aemeasurable, ?_⟩
    dsimp only [P]
    rw [Measure.map_map hm hup]
    exact Measure.map_id
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hup.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure P := hP
  obtain ⟨hx0, hxL, hxC, hxS⟩ := quant_witness hN hm (e := e)
  obtain ⟨S, m, Q, ℱ, B, τ, hQ, hB, hτ, hLaw, hτL, hV⟩ :=
    H _ _ P _ e hP hx0 hxL hxC
  letI : MeasurableSpace S := m
  letI : IsProbabilityMeasure Q := hQ
  let μ : ℝ := ∫ w, (τ w : ℝ) ∂Q
  have hD : Integrable (fun w => (τ w : ℝ) - μ) Q :=
    (hτL.integrable (by norm_num)).sub (integrable_const μ)
  have hSq : Integrable (fun w => ((τ w : ℝ) - μ) ^ 2) Q :=
    (hτL.sub (memLp_const μ)).integrable_sq
  have hbound :
      (∫ w, |(τ w : ℝ) - μ| ∂Q) ≤ (1 + C) * (e : ℝ) ^ 2 := by
    have hδ : 0 < (e : ℝ) ^ 2 := by positivity
    have hdL := (hSq.div_const ((e : ℝ) ^ 2)).add (integrable_const ((e : ℝ) ^ 2))
    have h := integral_mono hD.abs hdL (fun w => by
      let z := (τ w : ℝ) - μ
      have hz : |z| - (e : ℝ) ^ 2 ≤ z ^ 2 / (e : ℝ) ^ 2 :=
        (le_div_iff₀ hδ).mpr (by nlinarith [sq_abs z, sq_nonneg (|z| - (e : ℝ) ^ 2)])
      change |z| ≤ z ^ 2 / (e : ℝ) ^ 2 + (e : ℝ) ^ 2
      linarith)
    have h' : (∫ w, |(τ w : ℝ) - μ| ∂Q) ≤
        variance (fun w => (τ w : ℝ)) Q / (e : ℝ) ^ 2 + (e : ℝ) ^ 2 := by
      simpa [integral_add (hSq.div_const ((e : ℝ) ^ 2)) (integrable_const ((e : ℝ) ^ 2)),
        integral_div, variance_eq_integral hτL.aemeasurable, μ] using h
    calc
      _ ≤ _ := h'
      _ ≤ C * (e : ℝ) ^ 4 / (e : ℝ) ^ 2 + (e : ℝ) ^ 2 :=
        add_le_add_left ((div_le_div_iff_of_pos_right hδ).mpr hV) _
      _ = _ := by field_simp [he.ne']; ring
  have hX : AEMeasurable (fun w => quant_X e (ULift.down w)) P := by
    have : Measurable (quant_X e) := by unfold quant_X; fun_prop
    exact (this.comp hm).aemeasurable
  have hS : (∫ w, Real.sin (B (τ w) w) ∂Q) =
      ∫ w, Real.sin (quant_X e (ULift.down w)) ∂P := by
    have hIn : HasLaw (fun w => quant_X e (ULift.down w)) _ P := ⟨hX, rfl⟩
    exact (hLaw.integral_comp Real.continuous_sin.measurable.aestronglyMeasurable).trans
      (hIn.integral_comp Real.continuous_sin.measurable.aestronglyMeasurable).symm
  have h := quant_stopped_sine hB hτ hLaw.aemeasurable hτL
  rw [hS] at h
  have hle := (hxS.trans (le_abs_self _)).trans (h.trans
    (mul_le_mul_of_nonneg_left hbound hK.le))
  change (e : ℝ) * quant_b - (e : ℝ) ^ 2 ≤ K * ((1 + C) * (e : ℝ) ^ 2) at hle
  have h' : (e : ℝ) * quant_b ≤ (e : ℝ) * ((e : ℝ) * (1 + K * (1 + C))) := by
    linarith only [hle, (show K * ((1 + C) * (e : ℝ) ^ 2) + (e : ℝ) ^ 2 =
        (e : ℝ) * ((e : ℝ) * (1 + K * (1 + C))) by ring)]
  rw [hsmall] at h'
  linarith [le_of_mul_le_mul_left h' he, quant_b_pos]
