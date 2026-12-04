module

public import OriginalClaim

@[expose] public section

-- sprint: S65

namespace S65Mo278166
open Set MeasureTheory Filter
open scoped ContDiff Topology Interval

abbrev Strip := ℝ × ℝ

noncomputable def dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Strip → E) (p : Strip) : E := fderiv ℝ f p (1, 0)
noncomputable def dy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Strip → E) (p : Strip) : E := fderiv ℝ f p (0, 1)

theorem rectangle_increasing {P Q : Strip → ℝ} (hP : ContDiff ℝ 1 P)
    (hQ : ContDiff ℝ 1 Q) {L : ℝ} (hL : 0 < L)
    (hperiod : ∀ r, Q (r,L) = Q (r,0)) (hpos : ∀ p, 0 < dx P p + dy Q p) :
    StrictMono (fun r : ℝ => ∫ t in 0..L, P (r,t)) := by
  intro a b hab
  let R : Set Strip := Icc (a, 0) (b, L)
  let U : Set Strip := Ioo a b ×ˢ Ioo 0 L
  let D : Strip → ℝ := fun p => dx P p + dy Q p
  have hsub : U ⊆ R := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨⟨hx.1.le, hy.1.le⟩, ⟨hx.2.le, hy.2.le⟩⟩
  have hD : Continuous D :=
    (hP.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const |>.add
      ((hQ.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const)
  have hInt : IntegrableOn D R := hD.continuousOn.integrableOn_compact isCompact_Icc
  have hG := integral_divergence_prod_Icc_of_hasFDerivAt_of_le P Q (fderiv ℝ P) (fderiv ℝ Q)
    (a, 0) (b, L) ⟨hab.le, hL.le⟩ hP.continuous.continuousOn hQ.continuous.continuousOn
    (fun p _ => (hP.differentiable_one p).hasFDerivAt)
    (fun p _ => (hQ.differentiable_one p).hasFDerivAt) hInt
  dsimp only at hG
  have hcancel : (∫ x in a..b, Q (x,L)) = ∫ x in a..b, Q (x,0) :=
    intervalIntegral.integral_congr (fun x _ => hperiod x)
  rw [hcancel, sub_self, zero_add] at hG
  apply sub_pos.mp
  rw [← hG]
  apply (integral_pos_iff_support_of_nonneg (fun p => (hpos p).le) hInt).mpr
  have hUopen : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUvol : 0 < (volume.restrict R) U := by
    rw [Measure.restrict_apply hUopen.measurableSet, inter_eq_left.mpr hsub]
    exact hUopen.measure_pos volume ⟨((a+b)/2,L/2), ⟨by constructor <;> linarith,
      by constructor <;> linarith⟩⟩
  exact hUvol.trans_le (measure_mono (fun p _ => (hpos p).ne'))

theorem no_increasing_zero_ends {A : ℝ → ℝ} (hmono : StrictMono A)
    (hbot : Tendsto A atBot (𝓝 0)) (htop : Tendsto A atTop (𝓝 0)) : False := by
  have heq (r : ℝ) : A r = 0 := le_antisymm
    (ge_of_tendsto htop ((eventually_ge_atTop r).mono fun s hs => hmono.monotone hs))
    (le_of_tendsto hbot ((eventually_le_atBot r).mono fun s hs => hmono.monotone hs))
  have h := hmono (zero_lt_one : (0 : ℝ) < 1)
  rw [heq 0, heq 1] at h
  exact (lt_irrefl 0) h

noncomputable def det (x y : ℂ) : ℝ := (star x * y).im

theorem det_norm_le (x y : ℂ) : ‖det x y‖ ≤ ‖x‖ * ‖y‖ := by
  simpa only [det, Real.norm_eq_abs, norm_mul, norm_star] using Complex.abs_im_le_norm (star x * y)

theorem det_rotation {u : ℂ} (hu : ‖u‖ = 1) (x y : ℂ) :
    det (u*x) (u*y) = det x y := by
  have h : star u * u = 1 := by
    change (starRingEnd ℂ) u * u = 1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
    norm_num
  unfold det
  rw [star_mul]
  congr 1
  calc
    star x * star u * (u * y) = (star u * u) * (star x * y) := by ring
    _ = _ := by rw [h, one_mul]

theorem slice_y {f : Strip → ℂ} {r t : ℝ} (hf : DifferentiableAt ℝ f (r,t)) :
    HasDerivAt (fun s => f (r,s)) (dy f (r,t)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))

theorem radial_displacement {F : Strip → ℂ} (hF : Differentiable ℝ F)
    {r t L w : ℝ} (hw : 0 ≤ w) (hL : 0 ≤ L) (ht : t ∈ Icc 0 L)
    (hs : ∀ s, ‖dy F (r,s)‖ = w) :
    ‖F (r,t) - F (r,0)‖ ≤ w * L := by
  have hb := (convex_Icc 0 L).norm_image_sub_le_of_norm_deriv_le
    (f := fun s => F (r,s))
    (fun s _ => (slice_y (hF (r,s))).differentiableAt)
    (fun s _ => by rw [(slice_y (hF (r,s))).deriv, hs])
    (left_mem_Icc.mpr hL) ht
  simp only [sub_zero, Real.norm_of_nonneg ht.1] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left ht.2 hw)


theorem det_formula (x y : ℂ) : det x y = x.re*y.im-x.im*y.re := by
  simp [det, Complex.mul_im, sub_eq_add_neg, add_comm, mul_comm]

theorem det_add_left (x y z : ℂ) : det (x+y) z = det x z + det y z := by
  simp only [det_formula, Complex.add_re, Complex.add_im]
  ring

theorem det_sub_left (x y z : ℂ) : det (x-y) z = det x z - det y z := by
  simp only [det_formula, Complex.sub_re, Complex.sub_im]
  ring

theorem det_swap (x y : ℂ) : det y x = -det x y := by
  simp only [det_formula]
  ring

theorem det_composition {n : WithTop ℕ∞} {F G : Strip → ℂ}
    (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (fun p => det (F p) (G p)) := by
  simp only [det_formula]
  exact ((Complex.reCLM.contDiff.comp hF).mul (Complex.imCLM.contDiff.comp hG)).sub
    ((Complex.imCLM.contDiff.comp hF).mul (Complex.reCLM.contDiff.comp hG))

theorem det_derivative {F G : Strip → ℂ} {p v : Strip}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    fderiv ℝ (fun q => det (F q) (G q)) p v =
      det (fderiv ℝ F p v) (G p) + det (F p) (fderiv ℝ G p v) := by
  simp only [det_formula]
  have hFr := Complex.reCLM.hasFDerivAt.comp p hF.hasFDerivAt
  have hFi := Complex.imCLM.hasFDerivAt.comp p hF.hasFDerivAt
  have hGr := Complex.reCLM.hasFDerivAt.comp p hG.hasFDerivAt
  have hGi := Complex.imCLM.hasFDerivAt.comp p hG.hasFDerivAt
  have hD := (hFr.mul hGi).sub (hFi.mul hGr)
  change HasFDerivAt (fun q => (F q).re * (G q).im - (F q).im * (G q).re) _ p at hD
  rw [hD.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

theorem mixed {F : Strip → ℂ} (hF : ContDiff ℝ 2 F) (p : Strip) :
    dx (dy F) p = dy (dx F) p := by
  have hd := (hF.fderiv_right (m := 1) (by decide)).differentiable_one p
  have hs := (hF.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  unfold dx dy
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv,
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hs (1, 0) (0, 1)

theorem signed_area_increasing {F : Strip → ℂ} (hF : ContDiff ℝ 2 F)
    {L : ℝ} (hL : 0 < L) {u : ℂ} (hu : ‖u‖ = 1)
    (hper : ∀ r t, F (r,t+L) = u * F (r,t))
    (hpos : ∀ p, 0 < det (dx F p) (dy F p)) :
    StrictMono (fun r : ℝ => ∫ t in 0..L, det (F (r,t)) (dy F (r,t))) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by decide)
  have hx : ContDiff ℝ 1 (dx F) := hD.clm_apply contDiff_const
  have hy : ContDiff ℝ 1 (dy F) := hD.clm_apply contDiff_const
  let P : Strip → ℝ := fun p => det (F p) (dy F p)
  let Q : Strip → ℝ := fun p => -det (F p) (dx F p)
  refine rectangle_increasing (P := P) (Q := Q)
    (det_composition (hF.of_le (by decide)) hy) (det_composition (hF.of_le (by decide)) hx).neg hL ?_ ?_
  · intro r
    have hdx : dx F (r,L) = u * dx F (r,0) := by
      have hslice (s t : ℝ) : HasDerivAt (fun x => F (x,t)) (dx F (s,t)) s :=
        (hF.differentiable (by decide) (s,t)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
      have heq : (fun x => F (x,L)) = fun x => u * F (x,0) := by
        funext x
        simpa using hper x 0
      have h := (hslice r 0).const_mul u
      rw [← heq] at h
      exact (hslice r L).unique h
    have hp : F (r,L) = u * F (r,0) := by simpa using hper r 0
    simp [Q, hp, hdx, det_rotation hu]
  · intro p
    have hdp := det_derivative (v := (1,0)) (hF.differentiable (by decide) p)
      (hy.differentiable_one p)
    have hdq := det_derivative (v := (0,1)) (hF.differentiable (by decide) p)
      (hx.differentiable_one p)
    change fderiv ℝ (fun q => det (F q) (dy F q)) p (1,0) +
      fderiv ℝ (-(fun q => det (F q) (dx F q))) p (0,1) > 0
    rw [fderiv_neg, neg_apply, hdp, hdq]
    change 0 < (det (dx F p) (dy F p) + det (F p) (dx (dy F) p)) -
      (det (dy F p) (dx F p) + det (F p) (dy (dx F) p))
    rw [mixed hF p, det_swap (dx F p) (dy F p)]
    linarith [hpos p]

noncomputable def detCLM (c : ℂ) : ℂ →L[ℝ] ℝ :=
  c.re • Complex.imCLM - c.im • Complex.reCLM

@[simp] theorem detCLM_apply (c x : ℂ) : detCLM c x = det c x := by
  simp [detCLM, det_formula]

theorem signed_area_small {F : Strip → ℂ} (hF : ContDiff ℝ 2 F)
    {L : ℝ} (hL : 0 < L) {u : ℂ} {w : ℝ → ℝ} (hw : ∀ r, 0 ≤ w r)
    (hs : ∀ r t, ‖dy F (r,t)‖ = w r)
    (hper : ∀ r t, F (r,t+L) = u * F (r,t)) :
    ∃ C : ℝ, ∀ r, ‖∫ t in 0..L, det (F (r,t)) (dy F (r,t))‖ ≤ C * w r ^ 2 := by
  let K := L + L / ‖u - 1‖
  refine ⟨K * L, fun r => ?_⟩
  let c := if u = 1 then F (r,0) else 0
  have hd : ∀ t ∈ Icc 0 L, ‖F (r,t) - c‖ ≤ K * w r := by
    intro t ht
    have hb := radial_displacement (hF.differentiable (by decide)) (hw r) hL.le ht (hs r)
    by_cases h : u = 1
    · simpa [c, K, h, mul_comm] using hb
    · have hp : F (r,L) = u * F (r,0) := by simpa using hper r 0
      have hchord := radial_displacement (hF.differentiable (by decide)) (hw r) hL.le
        (right_mem_Icc.mpr hL.le) (hs r)
      rw [hp, ← sub_one_mul, norm_mul] at hchord
      have hnu : 0 < ‖u - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      have hbase : ‖F (r,0)‖ ≤ w r * L / ‖u - 1‖ :=
        (le_div_iff₀ hnu).mpr (by simpa only [mul_comm] using hchord)
      simp only [c, if_neg h, sub_zero]
      calc
        ‖F (r,t)‖ ≤ ‖F (r,t)-F (r,0)‖ + ‖F (r,0)‖ := by
          simpa using norm_add_le (F (r,t) - F (r,0)) (F (r,0))
        _ ≤ w r * L + w r * L / ‖u - 1‖ := add_le_add hb hbase
        _ = K * w r := by unfold K; ring
  have heq :
      (∫ t in 0..L, det (F (r,t)) (dy F (r,t))) =
        ∫ t in 0..L, det (F (r,t) - c) (dy F (r,t)) := by
    by_cases h : u = 1
    · have hcont : Continuous fun t => dy F (r,t) :=
        ((hF.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous.comp
          (continuous_const.prodMk continuous_id)
      have hIntY : IntervalIntegrable (fun t => dy F (r,t)) volume 0 L :=
        hcont.intervalIntegrable _ _
      have hIntF : IntervalIntegrable (fun t => det (F (r,t)) (dy F (r,t))) volume 0 L :=
        ((det_composition (hF.of_le (by decide))
          ((hF.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const)).continuous.comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hFTC : (∫ t in 0..L, dy F (r,t)) = F (r,L) - F (r,0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => slice_y (hF.differentiable (by decide) (r,t))) hIntY
      have hp : F (r,L) = F (r,0) := by simpa [h] using hper r 0
      have hzero : (∫ t in 0..L, det c (dy F (r,t))) = 0 := by
        have hI := (detCLM c).intervalIntegral_comp_comm hIntY
        rw [hFTC, hp, sub_self, map_zero] at hI
        simpa only [detCLM_apply] using hI
      have hCc : Continuous (fun t => detCLM c (dy F (r,t))) :=
        (detCLM c).continuous.comp hcont
      have hIntC : IntervalIntegrable (fun t => det c (dy F (r,t))) volume 0 L := by
        simpa only [detCLM_apply] using hCc.intervalIntegrable (μ := volume) 0 L
      simp only [det_sub_left]
      rw [intervalIntegral.integral_sub hIntF hIntC, hzero, sub_zero]
    · simp [c, h]
  rw [heq]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => det (F (r,t) - c) (dy F (r,t))) (a := 0) (b := L)
    (C := K * w r * w r) (fun t ht => by
      have ht' : t ∈ Icc 0 L := Ioc_subset_Icc_self (by simpa [uIoc_of_le hL.le] using ht)
      exact (det_norm_le _ _).trans (by rw [hs]; exact mul_le_mul_of_nonneg_right (hd t ht') (hw r)))
  rw [sub_zero, abs_of_nonneg hL.le] at hb
  calc
    _ ≤ K * w r * w r * L := hb
    _ = _ := by ring

theorem no_short_ends {F : Strip → ℂ} (hF : ContDiff ℝ 2 F)
    {L : ℝ} (hL : 0 < L) {u v : ℂ} (hu : ‖u‖ = 1) {w : ℝ → ℝ} (hw : ∀ r, 0 ≤ w r)
    (hbot : Tendsto w atBot (𝓝 0)) (htop : Tendsto w atTop (𝓝 0))
    (hs : ∀ r t, ‖dy F (r,t)‖ = w r)
    (hper : ∀ r t, F (r,t+L) = u * F (r,t) + v)
    (hpos : ∀ p, 0 < det (dx F p) (dy F p)) : False := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = u*c + v := by
    by_cases h : u = 1
    · have hbound (r : ℝ) : ‖v‖ ≤ w r * L := by
        have h' := radial_displacement (hF.differentiable (by decide)) (hw r) hL.le
          (right_mem_Icc.mpr hL.le) (hs r)
        have he : F (r,L) = F (r,0) + v := by simpa [h] using hper r 0
        simpa [he] using h'
      have hl : Tendsto (fun r => w r * L) atTop (𝓝 0) := by
        simpa using htop.mul_const L
      have hz : v = 0 := norm_eq_zero.mp (le_antisymm (ge_of_tendsto' hl hbound) (norm_nonneg _))
      exact ⟨0, by simp [hz]⟩
    · refine ⟨v / (1 - u), ?_⟩
      field_simp [sub_ne_zero.mpr (Ne.symm h)]
      ring
  let G : Strip → ℂ := fun p => F p - c
  have hG : ContDiff ℝ 2 G := hF.sub contDiff_const
  have hdx : dx G = dx F := funext fun p => congrArg (fun l : Strip →L[ℝ] ℂ => l (1,0))
    (fderiv_sub_const (f := F) (x := p) c)
  have hdy : dy G = dy F := funext fun p => congrArg (fun l : Strip →L[ℝ] ℂ => l (0,1))
    (fderiv_sub_const (f := F) (x := p) c)
  have hrot (r t : ℝ) : G (r,t+L) = u * G (r,t) := by
    dsimp [G]
    rw [hper]
    linear_combination -hc
  have hm := signed_area_increasing hG hL hu hrot (by simpa only [hdx, hdy] using hpos)
  obtain ⟨C, hbound⟩ := signed_area_small hG hL hw (by simpa only [hdy] using hs) hrot
  apply no_increasing_zero_ends hm
  · apply squeeze_zero_norm hbound
    simpa using (hbot.pow 2).const_mul C
  · apply squeeze_zero_norm hbound
    simpa using (htop.pow 2).const_mul C

end S65Mo278166
namespace S65Develop
open Set Filter Complex
open scoped ContDiff Topology

abbrev Strip := ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def dx (f : Strip → E) (p : Strip) : E := fderiv ℝ f p (1,0)
noncomputable def dy (f : Strip → E) (p : Strip) : E := fderiv ℝ f p (0,1)

noncomputable def fstForm : E →L[ℝ] (Strip →L[ℝ] E) :=
  ContinuousLinearMap.smulRightL ℝ Strip E (ContinuousLinearMap.fst ℝ ℝ ℝ)

noncomputable def sndForm : E →L[ℝ] (Strip →L[ℝ] E) :=
  ContinuousLinearMap.smulRightL ℝ Strip E (ContinuousLinearMap.snd ℝ ℝ ℝ)

noncomputable def form (x y : E) : Strip →L[ℝ] E := fstForm x + sndForm y

theorem form_apply (x y : E) (v : Strip) : form x y v = v.1 • x + v.2 • y := rfl

theorem form_ext {f g : Strip →L[ℝ] E}
    (hx : f (1,0) = g (1,0)) (hy : f (0,1) = g (0,1)) : f = g := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v.1 • ((1,0) : Strip) + v.2 • ((0,1) : Strip) = v := by
    ext <;> simp
  rw [← hv]
  simp only [map_add, map_smul, hx, hy]

theorem diff_form {A B : Strip → E} {p : Strip}
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) (x y : Strip) :
    fderiv ℝ (fun q => form (A q) (B q)) p x y =
      y.1 • (fderiv ℝ A p x) + y.2 • (fderiv ℝ B p x) := by
  have h := (fstForm.hasFDerivAt.comp p hA.hasFDerivAt).add
    (sndForm.hasFDerivAt.comp p hB.hasFDerivAt)
  change HasFDerivAt (fun q => form (A q) (B q)) _ p at h
  rw [h.fderiv]
  rfl

theorem primitive [CompleteSpace E] {A B : Strip → E}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hcl : ∀ p, dx B p = dy A p) :
    ∃ F : Strip → E, ContDiff ℝ ∞ F ∧ dx F = A ∧ dy F = B := by
  let η : Strip → Strip →L[ℝ] E := fun p => form (A p) (B p)
  have he : ContDiff ℝ ∞ η :=
    (fstForm.contDiff.comp hA).add (sndForm.contDiff.comp hB)
  have hex : ∃ F, ∀ p ∈ (univ : Set Strip), HasFDerivAt F (η p) p := by
    refine convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric
      isOpen_univ ((he.differentiable (by decide)).differentiableOn) ?_

    intro p _ x y
    have hdA := hA.differentiable (by decide) p
    have hdB := hB.differentiable (by decide) p
    change fderiv ℝ (fun q => form (A q) (B q)) p x y =
      fderiv ℝ (fun q => form (A q) (B q)) p y x
    rw [diff_form hdA hdB, diff_form hdA hdB]
    have hEval (f : Strip → E) (v : Strip) :
        fderiv ℝ f p v = v.1 • dx f p + v.2 • dy f p := by
      have hv : v.1 • ((1,0) : Strip) + v.2 • ((0,1) : Strip) = v := by
        ext <;> simp
      conv_lhs => rw [← hv]
      simp only [map_add, map_smul, dx, dy]
    rw [hEval A x, hEval A y, hEval B x, hEval B y, hcl p]
    module
  obtain ⟨F, hF⟩ := hex
  have hF' : fderiv ℝ F = η := funext fun p => (hF p trivial).fderiv
  refine ⟨F, contDiff_infty_iff_fderiv.mpr ⟨fun p => (hF p trivial).differentiableAt, by rw [hF']; exact he⟩, ?_, ?_⟩
  · funext p
    simp [dx, hF', η, form_apply]
  · funext p
    simp [dy, hF', η, form_apply]

theorem mixed_at {f : Strip → E} {p : Strip} (h : ContDiffAt ℝ ∞ f p) :
    dx (dy f) p = dy (dx f) p := by
  have hd := (h.fderiv_right (m := (1 : WithTop ℕ∞)) (by decide)).differentiableAt (by decide)
  have hs := h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide)
  unfold dx dy
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv,
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hs (1,0) (0,1)

noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
theorem phase_ne_zero (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _
theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp only [phase, ofReal_add, add_mul, exp_add]

theorem phase_smooth : ContDiff ℝ ∞ phase :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

theorem diff_realCast {f : Strip → ℝ} {p v : Strip}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun q => (f q : ℂ)) p v = (fderiv ℝ f p v : ℂ) :=
  congrArg (fun l : Strip →L[ℝ] ℂ => l v)
    (Complex.ofRealCLM.hasFDerivAt.comp p hf.hasFDerivAt).fderiv

theorem diff_phase {f : Strip → ℝ} {p v : Strip}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun q => phase (f q)) p v =
      (I * (fderiv ℝ f p v : ℂ)) * phase (f p) := by
  have hC := Complex.ofRealCLM.hasFDerivAt.comp p hf.hasFDerivAt
  have hM := (hC.mul_const I).cexp
  change HasFDerivAt (fun q => phase (f q)) _ p at hM
  rw [hM.fderiv]
  simp [mul_comm, mul_left_comm, phase]

theorem diff_mul {f g : Strip → ℂ} {p v : Strip}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun q => f q * g q) p v =
      fderiv ℝ f p v * g p + f p * fderiv ℝ g p v := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change HasFDerivAt (fun q => f q * g q) _ p at h
  rw [h.fderiv]
  simp [mul_comm, add_comm]

noncomputable def Bfun (w : ℝ → ℝ) (p : Strip) : ℝ := w p.1

theorem dy_Bfun (w : ℝ → ℝ) (hw : Differentiable ℝ w) (p : Strip) : dy (Bfun w) p = 0 := by
  have h := (hw p.1).hasDerivAt.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt (Bfun w) _ p at h
  simp [dy, h.fderiv]

theorem dx_Bfun (w : ℝ → ℝ) (hw : Differentiable ℝ w) (p : Strip) :
    dx (Bfun w) p = deriv w p.1 := by
  have h := (hw p.1).hasDerivAt.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt (Bfun w) _ p at h
  simp [dx, h.fderiv]

noncomputable def beta (A : Strip → ℂ) (w : ℝ → ℝ) (p : Strip) : ℝ :=
  ((dy A p).re - deriv w p.1) / (A p).im

noncomputable def alpha (A : Strip → ℂ) (w : ℝ → ℝ) (p : Strip) : ℝ :=
  ((dy A p).im + (A p).re * beta A w p) / w p.1

theorem connection_at {A : Strip → ℂ} {w : ℝ → ℝ} {F : Strip → ℂ} {θ : Strip → ℝ}
    {p : Strip} (hA : ContDiff ℝ ∞ A) (hw : ContDiff ℝ ∞ w)
    (hnz : (A p).im ≠ 0) (hwnz : w p.1 ≠ 0)
    (hF : ContDiffAt ℝ ∞ F p) (hθ : ContDiffAt ℝ ∞ θ p)
    (hx : dx F =ᶠ[𝓝 p] fun q => A q * phase (θ q))
    (hy : dy F =ᶠ[𝓝 p] fun q => (w q.1 : ℂ) * phase (θ q)) :
    dx θ p = alpha A w p ∧ dy θ p = beta A w p := by
  have hBs : ContDiff ℝ ∞ (Bfun w) := hw.comp contDiff_fst
  have hdB := hBs.differentiable (by decide) p
  have hdθ := hθ.differentiableAt (by decide)
  have hdφ : DifferentiableAt ℝ (fun q => phase (θ q)) p :=
    (phase_smooth.contDiffAt.comp p hθ).differentiableAt (by decide)
  have hm := mixed_at hF
  change fderiv ℝ (dy F) p (1,0) = fderiv ℝ (dx F) p (0,1) at hm
  have hdB' : DifferentiableAt ℝ (fun q : Strip => (w q.1 : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p hdB
  have hdB'' : DifferentiableAt ℝ (fun q : Strip => w q.1) p := hdB
  rw [hy.fderiv_eq, hx.fderiv_eq,
    diff_mul hdB' hdφ,
    diff_mul (hA.differentiable (by decide) p) hdφ,
    diff_realCast hdB'',
    diff_phase hdθ, diff_phase hdθ] at hm
  change (((dx (Bfun w) p : ℝ) : ℂ) * phase (θ p) +
    (w p.1 : ℂ) * (I * ((dx θ p : ℝ) : ℂ) * phase (θ p))) =
    dy A p * phase (θ p) + A p * (I * ((dy θ p : ℝ) : ℂ) * phase (θ p)) at hm
  repeat rw [← mul_assoc] at hm
  rw [← add_mul, ← add_mul] at hm
  have hm' := mul_right_cancel₀ (phase_ne_zero (θ p)) hm
  rw [dx_Bfun w (hw.differentiable (by decide)) p] at hm'
  have hre := congrArg Complex.re hm'
  have him := congrArg Complex.im hm'
  simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im] at hre him
  have hyθ : dy θ p = beta A w p := by
    unfold beta
    apply (eq_div_iff hnz).mpr
    linear_combination hre
  refine ⟨?_, hyθ⟩
  unfold alpha
  apply (eq_div_iff hwnz).mpr
  rw [← hyθ]
  linear_combination him


def shift (L : ℝ) (p : Strip) : Strip := (p.1, p.2+L)

theorem shift_deriv (L : ℝ) (p : Strip) :
    HasFDerivAt (shift L) (ContinuousLinearMap.id ℝ Strip) p := by
  have h : shift L = (fun q : Strip => q + (0,L)) := by
    funext q
    exact Prod.ext (add_zero _).symm rfl
  rw [h]
  exact (hasFDerivAt_id p).add_const ((0,L) : Strip)

theorem diff_shift {f : Strip → E} {L : ℝ} {p v : Strip}
    (h : DifferentiableAt ℝ f (shift L p)) :
    fderiv ℝ (fun q => f (shift L q)) p v = fderiv ℝ f (shift L p) v := by
  have hh := h.hasFDerivAt.comp p (shift_deriv L p)
  change HasFDerivAt (fun q => f (shift L q)) _ p at hh
  rw [hh.fderiv]
  rfl

theorem periodic_dy {f : Strip → E} {L : ℝ} (hd : Differentiable ℝ f)
    (hper : ∀ p, f (shift L p) = f p) (p : Strip) :
    dy f (shift L p) = dy f p := by
  change fderiv ℝ f (shift L p) (0,1) = fderiv ℝ f p (0,1)
  rw [← diff_shift (hd (shift L p)), show (fun q => f (shift L q)) = f from funext hper]

theorem fixed_increment {f : Strip → E} {L : ℝ} {m : E →L[ℝ] E}
    (hd : Differentiable ℝ f)
    (hx : ∀ p, dx f (shift L p) = m (dx f p))
    (hy : ∀ p, dy f (shift L p) = m (dy f p)) :
    ∃ c : E, ∀ p, f (shift L p) = m (f p) + c := by
  let g : Strip → E := fun p => f (shift L p) - m (f p)
  have hg (p : Strip) : HasFDerivAt g (0 : Strip →L[ℝ] E) p := by
    have hg' := ((hd (shift L p)).hasFDerivAt.comp p (shift_deriv L p)).sub
      (m.hasFDerivAt.comp p (hd p).hasFDerivAt)
    change HasFDerivAt g _ p at hg'
    have heq : (fderiv ℝ f (shift L p)).comp (ContinuousLinearMap.id ℝ Strip) -
        m.comp (fderiv ℝ f p) = 0 := by
      apply form_ext
      · simpa only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          zero_apply, dx] using sub_eq_zero.mpr (hx p)
      · simpa only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          zero_apply, dy] using sub_eq_zero.mpr (hy p)
    rw [← heq]
    exact hg' 
  refine ⟨g 0, fun p => ?_⟩
  have h := is_const_of_fderiv_eq_zero (fun q => (hg q).differentiableAt)
    (fun q => (hg q).fderiv) p 0
  exact sub_eq_iff_eq_add'.mp h

theorem developing {A : Strip → ℂ} {w : ℝ → ℝ} {L : ℝ}
    (hA : ContDiff ℝ ∞ A) (hw : ContDiff ℝ ∞ w)
    (hAn : ∀ p, (A p).im ≠ 0) (hwn : ∀ r, w r ≠ 0)
    (hper : ∀ p, A (shift L p) = A p)
    (hloc : ∀ p : Strip, ∃ (F : Strip → ℂ) (θ : Strip → ℝ),
      ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q ∧ ContDiffAt ℝ ∞ θ q ∧
        dx F q = A q * phase (θ q) ∧ dy F q = (w q.1 : ℂ) * phase (θ q)) :
    ∃ (F : Strip → ℂ) (θ : Strip → ℝ) (u v : ℂ),
      ContDiff ℝ ∞ F ∧ ‖u‖ = 1 ∧
      (∀ p, dx F p = A p * phase (θ p)) ∧ (∀ p, dy F p = (w p.1 : ℂ) * phase (θ p)) ∧
      ∀ p, F (shift L p) = u * F p + v := by
  have hDA : ContDiff ℝ ∞ (dy A) := (contDiff_infty_iff_fderiv.mp hA).2.clm_apply contDiff_const
  have hWB : ContDiff ℝ ∞ (Bfun w) := hw.comp contDiff_fst
  have hWD : ContDiff ℝ ∞ (fun p : Strip => deriv w p.1) :=
    (contDiff_infty_iff_deriv.mp hw).2.comp contDiff_fst
  have hβ : ContDiff ℝ ∞ (beta A w) :=
    ((Complex.reCLM.contDiff.comp hDA).sub hWD).div (Complex.imCLM.contDiff.comp hA) hAn
  have hα : ContDiff ℝ ∞ (alpha A w) :=
    ((Complex.imCLM.contDiff.comp hDA).add ((Complex.reCLM.contDiff.comp hA).mul hβ)).div
      hWB (fun p => hwn p.1)
  have hclosed (p : Strip) : dx (beta A w) p = dy (alpha A w) p := by
    obtain ⟨F, θ, hFθ⟩ := hloc p
    have hθ := hFθ.self_of_nhds.2.1
    have heq : ∀ᶠ q in 𝓝 p, dx θ q = alpha A w q ∧ dy θ q = beta A w q := by
      filter_upwards [eventually_eventually_nhds.mpr hFθ] with q hq
      obtain ⟨hf, ht, _, _⟩ := hq.self_of_nhds
      exact connection_at hA hw (hAn q) (hwn q.1) hf ht
        (hq.mono fun _ h => h.2.2.1) (hq.mono fun _ h => h.2.2.2)
    have hx : dx θ =ᶠ[𝓝 p] alpha A w := heq.mono fun _ h => h.1
    have hy : dy θ =ᶠ[𝓝 p] beta A w := heq.mono fun _ h => h.2
    have hm := mixed_at hθ
    change fderiv ℝ (dy θ) p (1,0) = fderiv ℝ (dx θ) p (0,1) at hm
    rw [hy.fderiv_eq, hx.fderiv_eq] at hm
    exact hm
  obtain ⟨θ, hθ, hθx, hθy⟩ := primitive hα hβ hclosed
  let ψ : Strip → ℂ := fun p => phase (θ p)
  let a : Strip → ℂ := fun p => A p * ψ p
  let b : Strip → ℂ := fun p => (w p.1 : ℂ) * ψ p
  have hψ : ContDiff ℝ ∞ ψ := phase_smooth.comp hθ
  have hAc : ContDiff ℝ ∞ a := hA.mul hψ
  have hWc : ContDiff ℝ ∞ (fun p : Strip => (w p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hWB
  have hBc : ContDiff ℝ ∞ b := hWc.mul hψ
  have hclosed' (p : Strip) : dx b p = dy a p := by
    have hdθ := hθ.differentiable (by decide) p
    have hdψ : DifferentiableAt ℝ (fun q => phase (θ q)) p :=
      hψ.differentiable (by decide) p
    have hdw : DifferentiableAt ℝ (fun q : Strip => w q.1) p :=
      hWB.differentiable (by decide) p
    change fderiv ℝ (fun q => (w q.1 : ℂ) * phase (θ q)) p (1,0) =
      fderiv ℝ (fun q => A q * phase (θ q)) p (0,1)
    rw [diff_mul (hWc.differentiable (by decide) p) hdψ,
      diff_mul (hA.differentiable (by decide) p) hdψ, diff_realCast hdw,
      diff_phase hdθ, diff_phase hdθ]
    change (((dx (Bfun w) p : ℝ) : ℂ) * phase (θ p) +
      (w p.1 : ℂ) * (I * ((dx θ p : ℝ) : ℂ) * phase (θ p))) =
      dy A p * phase (θ p) + A p * (I * ((dy θ p : ℝ) : ℂ) * phase (θ p))
    repeat rw [← mul_assoc]
    rw [← add_mul, ← add_mul, hθx, hθy, dx_Bfun w (hw.differentiable (by decide)) p]
    congr 1
    have hre := (div_mul_cancel₀ ((dy A p).re - deriv w p.1) (hAn p))
    have him := (div_mul_cancel₀ ((dy A p).im + (A p).re * beta A w p) (hwn p.1))
    change beta A w p * (A p).im = _ at hre
    change alpha A w p * w p.1 = _ at him
    apply Complex.ext <;>
      simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    · linear_combination hre
    · linear_combination him
  obtain ⟨F, hF, hx, hy⟩ := primitive hAc hBc hclosed'
  have hβp (p : Strip) : beta A w (shift L p) = beta A w p := by
    unfold beta
    rw [periodic_dy (hA.differentiable (by decide)) hper, hper]
    rfl
  have hαp (p : Strip) : alpha A w (shift L p) = alpha A w p := by
    unfold alpha
    rw [periodic_dy (hA.differentiable (by decide)) hper, hper, hβp]
    rfl
  obtain ⟨δ, hδ⟩ := fixed_increment (L := L) (m := ContinuousLinearMap.id ℝ ℝ)
    (hθ.differentiable (by decide))
    (by simpa only [hθx, ContinuousLinearMap.id_apply] using hαp)
    (by simpa only [hθy, ContinuousLinearMap.id_apply] using hβp)
  let u := phase δ
  have hψp (p : Strip) : ψ (shift L p) = u * ψ p := by
    simp only [ψ, u, hδ, ContinuousLinearMap.id_apply, phase_add]
    ring
  obtain ⟨v, hv⟩ := fixed_increment (L := L) (m := ContinuousLinearMap.mul ℝ ℂ u)
    (hF.differentiable (by decide)) (by
      intro p
      simp only [hx, a, hper, hψp, ContinuousLinearMap.mul_apply']
      ring) (by
      intro p
      simp only [hy, b, hψp, ContinuousLinearMap.mul_apply']
      change (w p.1 : ℂ) * (u * ψ p) = u * ((w p.1 : ℂ) * ψ p)
      ring)
  refine ⟨F, θ, u, v, hF, norm_phase δ, ?_, ?_, ?_⟩
  · intro p
    rw [hx]
  · intro p
    rw [hy]
  · simpa only [ContinuousLinearMap.mul_apply'] using hv

end S65Develop
-- Polar field construction adapted from the earlier factory attempt on this target.
namespace S65Polar

open OMA.S_mo_278166 S65Develop
open Set Filter Complex
open scoped ContDiff Topology InnerProductSpace

noncomputable def toPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

def domain : Set Plane := {p | toPlane.symm p ≠ 0}

theorem domain_open : IsOpen domain :=
  isOpen_ne_fun toPlane.symm.continuous continuous_const

noncomputable def speed (q : ℝ) : ℝ := q + q⁻¹

noncomputable def field (p : Plane) : Plane :=
  let z := toPlane.symm p
  toPlane (speed (normSq z) • (I * z))

theorem field_smooth : ContDiffOn ℝ ∞ field domain := by
  intro p hp
  have hz : toPlane.symm p ≠ 0 := hp
  have hq : normSq (toPlane.symm p) ≠ 0 := (normSq_pos.mpr hz).ne'
  apply ContDiffAt.contDiffWithinAt
  have hSM : ContDiffAt ℝ ∞ (fun p => toPlane.symm p) p :=
    toPlane.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt
  have hNormSq : ContDiffAt ℝ ∞ (fun p => normSq (toPlane.symm p)) p := by
    change ContDiffAt ℝ ∞ (fun p =>
      (toPlane.symm p).re * (toPlane.symm p).re +
      (toPlane.symm p).im * (toPlane.symm p).im) p
    have hr := reCLM.contDiff.contDiffAt.comp p hSM
    have hi := imCLM.contDiff.contDiffAt.comp p hSM
    exact (hr.mul hr).add (hi.mul hi)
  have hc := hNormSq.add (hNormSq.inv hq)
  have hv : ContDiffAt ℝ ∞ (fun p => I * toPlane.symm p) p :=
    contDiffAt_const.mul hSM
  exact toPlane.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p
    (hc.smul hv)

theorem field_ne_zero {p : Plane} (hp : p ∈ domain) : field p ≠ 0 := by
  have hz : toPlane.symm p ≠ 0 := hp
  have hq := normSq_pos.mpr hz
  have hs : 0 < speed (normSq (toPlane.symm p)) := add_pos hq (inv_pos.mpr hq)
  intro h
  have h' : (speed (normSq (toPlane.symm p)) • (I * toPlane.symm p) : ℂ) = 0 := by
    apply toPlane.injective
    simpa [field] using h
  exact smul_ne_zero hs.ne' (mul_ne_zero I_ne_zero hz) h'

noncomputable def Z (p : Strip) : ℂ := (Real.exp p.1 : ℂ) * phase p.2
noncomputable def P (p : Strip) : Plane := toPlane (Z p)
noncomputable def width (r : ℝ) : ℝ := (speed (Real.exp r ^ 2))⁻¹
noncomputable def period : ℝ := 2 * Real.pi

theorem Z_ne_zero (p : Strip) : Z p ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne') (phase_ne_zero _)

theorem P_mem (p : Strip) : P p ∈ domain := by
  change toPlane.symm (toPlane (Z p)) ≠ 0
  rw [toPlane.symm_apply_apply]
  exact Z_ne_zero p

theorem Z_normSq (p : Strip) : normSq (Z p) = Real.exp p.1 ^ 2 := by
  rw [normSq_eq_norm_sq, Z, norm_mul, norm_phase, mul_one, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem width_pos (r : ℝ) : 0 < width r := by
  unfold width speed
  positivity

theorem width_smooth : ContDiff ℝ ∞ width := by
  have h : ContDiff ℝ ∞ (fun r => Real.exp r ^ 2) := Real.contDiff_exp.pow 2
  exact (h.add (h.inv (fun _ => by positivity))).inv (fun r => by
    change Real.exp r ^ 2 + (Real.exp r ^ 2)⁻¹ ≠ 0
    positivity)

theorem width_atBot : Tendsto width atBot (𝓝 0) := by
  apply squeeze_zero (fun r => (width_pos r).le) ?_ (by simpa using Real.tendsto_exp_atBot.pow 2)
  intro r
  have hq : 0 < Real.exp r ^ 2 := by positivity
  unfold width speed
  simpa only [inv_inv] using (inv_le_inv₀ (add_pos hq (inv_pos.mpr hq)) (inv_pos.mpr hq)).mpr
    (le_add_of_nonneg_left hq.le)

theorem width_atTop : Tendsto width atTop (𝓝 0) := by
  have hl : Tendsto (fun r : ℝ => (Real.exp r ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop).pow 2
  apply squeeze_zero (fun r => (width_pos r).le) ?_ hl
  intro r
  have hq : 0 < Real.exp r ^ 2 := by positivity
  unfold width speed
  exact (inv_le_inv₀ (add_pos hq (inv_pos.mpr hq)) hq).mpr (le_add_of_nonneg_right (by positivity))

theorem P_periodic (p : Strip) : P (shift period p) = P p := by
  have hp : phase period = 1 := by
    simp [phase, period, exp_mul_I]
  simp [P, Z, shift, phase_add, hp]

theorem Z_smooth : ContDiff ℝ ∞ Z :=
  (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_fst)).mul
    (phase_smooth.comp contDiff_snd)

theorem P_smooth : ContDiff ℝ ∞ P :=
  toPlane.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp Z_smooth

theorem P_dx (p : Strip) : dx P p = P p := by
  have hExp := (Real.hasDerivAt_exp p.1).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt (fun q : Strip => Real.exp q.1) _ p at hExp
  have hExpC : DifferentiableAt ℝ (fun q : Strip => (Real.exp q.1 : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p hExp.differentiableAt
  have hPhase : DifferentiableAt ℝ (fun q : Strip => phase q.2) p :=
    (phase_smooth.differentiable (by decide)).differentiableAt.comp p differentiableAt_snd
  have hP := (toPlane.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p
    (Z_smooth.differentiable (by decide) p).hasFDerivAt).fderiv
  change fderiv ℝ P p = _ at hP
  unfold dx
  rw [hP]
  change toPlane (fderiv ℝ Z p (1,0)) = _
  congr 1
  unfold Z
  rw [diff_mul hExpC hPhase,
    diff_realCast hExp.differentiableAt, diff_phase differentiableAt_snd, hExp.fderiv, fderiv_snd]
  simp

theorem P_dy (p : Strip) : dy P p = width p.1 • field (P p) := by
  have hExp := (Real.hasDerivAt_exp p.1).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt (fun q : Strip => Real.exp q.1) _ p at hExp
  have hExpC : DifferentiableAt ℝ (fun q : Strip => (Real.exp q.1 : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p hExp.differentiableAt
  have hPhase : DifferentiableAt ℝ (fun q : Strip => phase q.2) p :=
    (phase_smooth.differentiable (by decide)).differentiableAt.comp p differentiableAt_snd
  have hP := (toPlane.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p
    (Z_smooth.differentiable (by decide) p).hasFDerivAt).fderiv
  change fderiv ℝ P p = _ at hP
  unfold dy
  rw [hP]
  change toPlane (fderiv ℝ Z p (0,1)) = _
  have hD : fderiv ℝ Z p (0,1) = I * Z p := by
    unfold Z
    rw [diff_mul hExpC hPhase,
      diff_realCast hExp.differentiableAt, diff_phase differentiableAt_snd, hExp.fderiv, fderiv_snd]
    simp
    ring
  rw [hD]
  unfold field
  rw [show toPlane.symm (P p) = Z p from toPlane.symm_apply_apply _]
  change toPlane (I * Z p) = width p.1 • toPlane (speed (normSq (Z p)) • (I * Z p))
  rw [Z_normSq]
  simp only [← map_smul, smul_smul, width]
  rw [inv_mul_cancel₀ (by unfold speed; positivity), one_smul]

theorem orthPolar (p : Strip) : inner ℝ (P p) (field (P p)) = 0 := by
  unfold field
  rw [show toPlane.symm (P p) = Z p from toPlane.symm_apply_apply _]
  rw [map_smul, real_inner_smul_right]
  change speed (normSq (Z p)) * inner ℝ (toPlane (Z p)) (toPlane (I * Z p)) = 0
  rw [toPlane.inner_map_map]
  change speed (normSq (Z p)) * ((I * Z p) * (starRingEnd ℂ) (Z p)).re = 0
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem radial_independent (p : Strip) (a : ℝ) : P p - a • field (P p) ≠ 0 := by
  intro h
  have hs : P p = a • field (P p) := sub_eq_zero.mp h
  have h0 : inner ℝ (P p) (P p) = 0 := by
    calc
      _ = inner ℝ (P p) (a • field (P p)) := congrArg (inner ℝ (P p)) hs
      _ = 0 := by simp [real_inner_smul_right, orthPolar]
  have hP : P p = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp h0
  exact Z_ne_zero p (toPlane.injective (by simpa [P] using hP))

end S65Polar
namespace S65Charts

open OMA.S_mo_278166 S65Develop S65Polar
open Complex Filter Set
open scoped ContDiff Topology InnerProductSpace

noncomputable def radialA (g : MetricField) (p : Strip) : ℝ :=
  g (P p) (field (P p)) (P p)

noncomputable def delta (g : MetricField) (p : Strip) : ℝ :=
  g (P p) (P p) (P p) - radialA g p ^ 2

noncomputable def frameA (g : MetricField) (p : Strip) : ℂ :=
  (radialA g p : ℂ) - (Real.sqrt (delta g p) : ℂ) * I

@[simp] theorem frameA_re (g : MetricField) (p : Strip) : (frameA g p).re = radialA g p := by
  simp [frameA, Complex.mul_re]

@[simp] theorem frameA_im (g : MetricField) (p : Strip) :
    (frameA g p).im = -Real.sqrt (delta g p) := by
  simp [frameA, Complex.mul_im]

theorem delta_pos {g : MetricField} (hg : IsRiemannianMetricOn domain g)
    (hx : ∀ p ∈ domain, g p (field p) (field p) = 1) (p : Strip) :
    0 < delta g p := by
  let a := radialA g p
  have hp := P_mem p
  have ht := (hg.2 (P p) hp).2 (P p - a • field (P p)) (radial_independent p a)
  have he := (hg.2 (P p) hp).1 (P p) (field (P p))
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, he, hx _ hp] at ht
  change 0 < delta g p
  unfold delta
  change 0 < g (P p) (P p) (P p) - a ^ 2
  change 0 < g (P p) (P p) (P p) - a * a - a * (a - a * 1) at ht
  nlinarith only [ht]

theorem frame_smooth {g : MetricField} (hg : IsRiemannianMetricOn domain g)
    (hx : ∀ p ∈ domain, g p (field p) (field p) = 1) :
    ContDiff ℝ ∞ (frameA g) := by
  have hgP : ContDiff ℝ ∞ (fun p => g (P p)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have h := (hg.1 (P p) (P_mem p)).contDiffAt (domain_open.mem_nhds (P_mem p))
    exact h.comp p P_smooth.contDiffAt
  have hxP : ContDiff ℝ ∞ (fun p => field (P p)) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      ((field_smooth (P p) (P_mem p)).contDiffAt (domain_open.mem_nhds (P_mem p))).comp p
        P_smooth.contDiffAt
  have ha : ContDiff ℝ ∞ (radialA g) := (hgP.clm_apply hxP).clm_apply P_smooth
  have hd : ContDiff ℝ ∞ (delta g) := ((hgP.clm_apply P_smooth).clm_apply P_smooth).sub (ha.pow 2)
  exact (ofRealCLM.contDiff.comp ha).sub
    ((ofRealCLM.contDiff.comp (hd.sqrt (fun p => (delta_pos hg hx p).ne'))).mul contDiff_const)

theorem unit_star_mul {u : ℂ} (hu : ‖u‖ = 1) : star u * u = 1 := by
  change (starRingEnd ℂ) u * u = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
  norm_num

theorem phase_arg_of_unit {u : ℂ} (hu : ‖u‖ = 1) : phase u.arg = u := by
  simpa [hu, phase] using Complex.norm_mul_exp_arg_mul_I u

theorem local_phase {φ : Strip → ℂ} {p : Strip}
    (hφ : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ φ q ∧ ‖φ q‖ = 1) :
    ∃ θ : Strip → ℝ, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ θ q ∧ phase (θ q) = φ q := by
  let ψ : Strip → ℂ := fun q => star (φ p) * φ q
  let θ : Strip → ℝ := fun q => (φ p).arg + (ψ q).arg
  have hψp : ψ p = 1 := unit_star_mul hφ.self_of_nhds.2
  have hψs (q : Strip) (hq : ContDiffAt ℝ ∞ φ q) : ContDiffAt ℝ ∞ ψ q :=
    contDiffAt_const.mul hq
  have hRe : ∀ᶠ q in 𝓝 p, 0 < (ψ q).re := by
    have hc : ContinuousAt (fun q => (ψ q).re) p :=
      (reCLM.continuous.continuousAt.comp (hψs p hφ.self_of_nhds.1).continuousAt)
    have h : (0 : ℝ) < (ψ p).re := by simp [hψp]
    exact hc (Ioi_mem_nhds h)
  refine ⟨θ, ?_⟩
  filter_upwards [hφ, hRe] with q hq hqr
  have hlog := (Complex.contDiffAt_log (n := ∞) (show ψ q ∈ slitPlane from Or.inl hqr)).restrict_scalars ℝ
  have hArg : ContDiffAt ℝ ∞ (fun z => (ψ z).arg) q := by
    have h := imCLM.contDiff.contDiffAt.comp q (hlog.comp q (hψs q hq.1))
    change ContDiffAt ℝ ∞ (fun z => (Complex.log (ψ z)).im) q at h
    simpa only [log_im] using h
  refine ⟨contDiffAt_const.add hArg, ?_⟩
  have hn : ‖ψ q‖ = 1 := by simp [ψ, hq.2, hφ.self_of_nhds.2]
  simp only [θ, phase_add, phase_arg_of_unit hφ.self_of_nhds.2, phase_arg_of_unit hn, ψ]
  rw [← mul_assoc, mul_comm (φ p), unit_star_mul hφ.self_of_nhds.2, one_mul]

theorem chart_coframe {g : MetricField} (hg : IsRiemannianMetricOn domain g)
    (hf : IsFlatOn domain g) (hx : ∀ p ∈ domain, g p (field p) (field p) = 1)
    (p : Strip) :
    ∃ (F : Strip → ℂ) (θ : Strip → ℝ),
      ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q ∧ ContDiffAt ℝ ∞ θ q ∧
        dx F q = frameA g q * phase (θ q) ∧ dy F q = (width q.1 : ℂ) * phase (θ q) := by
  obtain ⟨e, heP, heSub, heS, _, heG⟩ := hf (P p) (P_mem p)
  let H : Strip → ℂ := fun q => toPlane.symm (e (P q))
  let d : Strip → Plane →L[ℝ] ℂ := fun q =>
    toPlane.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ e (P q))
  let φ : Strip → ℂ := fun q => d q (field (P q))
  let B : Strip → ℂ := fun q => d q (P q) * star (φ q)
  have hS : ∀ᶠ q in 𝓝 p, P q ∈ e.source :=
    P_smooth.continuous.continuousAt (e.open_source.mem_nhds heP)
  have hProps (q : Strip) (hq : P q ∈ e.source) :
      ContDiffAt ℝ ∞ H q ∧ ContDiffAt ℝ ∞ φ q ∧ ContDiffAt ℝ ∞ B q ∧
        dx H q = B q * φ q ∧ dy H q = (width q.1 : ℂ) * φ q ∧
        ‖φ q‖ = 1 ∧ (B q).re = radialA g q ∧ (B q).im ^ 2 = delta g q := by
    have he := (heS (P q) hq).contDiffAt (e.open_source.mem_nhds hq)
    have hP := P_smooth.contDiffAt (x := q)
    have hd := (he.fderiv_right (m := ∞) (by simp)).comp q hP
    have hds : ContDiffAt ℝ ∞ d q := contDiffAt_const.clm_comp hd
    have hXs : ContDiffAt ℝ ∞ (fun r => field (P r)) q :=
      ((field_smooth (P q) (P_mem q)).contDiffAt (domain_open.mem_nhds (P_mem q))).comp q hP
    have hsφ : ContDiffAt ℝ ∞ φ q := hds.clm_apply hXs
    have hsB : ContDiffAt ℝ ∞ B q := (hds.clm_apply hP).mul
      (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp q hsφ)
    have hsH : ContDiffAt ℝ ∞ H q :=
      (toPlane.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
        (P q) he).comp q hP
    have hDer := (toPlane.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
      (P q) (he.differentiableAt (by decide)).hasFDerivAt).comp q
        (hP.differentiableAt (by decide)).hasFDerivAt
    change HasFDerivAt H _ q at hDer
    have hD (v : Strip) : fderiv ℝ H q v = d q (fderiv ℝ P q v) := by rw [hDer.fderiv]; rfl
    have hinner (v w : Plane) :
        g (P q) v w = (d q w * star (d q v)).re := by
      rw [heG (P q) hq, inner_map_complex toPlane.symm]
      rfl
    have hnorm (v : Plane) : g (P q) v v = ‖d q v‖ ^ 2 := by
      rw [heG (P q) hq, real_inner_self_eq_norm_sq]
      simp [d]
    have hnφ : ‖φ q‖ = 1 := by
      have hh := (hnorm (field (P q))).symm.trans (hx (P q) (P_mem q))
      change ‖φ q‖ ^ 2 = 1 at hh
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hh)
    have hBRe : (B q).re = radialA g q := (hinner (field (P q)) (P q)).symm
    have hBsq : (B q).im ^ 2 = delta g q := by
      have hh := hnorm (P q)
      have hBnorm : ‖B q‖ = ‖d q (P q)‖ := by simp [B, hnφ]
      have hxx : (B q).re ^ 2 + (B q).im ^ 2 = ‖B q‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      rw [hBRe, hBnorm, ← hh] at hxx
      unfold delta
      linarith
    refine ⟨hsH, hsφ, hsB, ?_, ?_, hnφ, hBRe, hBsq⟩
    · change fderiv ℝ H q (1,0) = _
      rw [hD, show fderiv ℝ P q (1,0) = P q from P_dx q]
      change d q (P q) = d q (P q) * star (φ q) * φ q
      rw [mul_assoc, unit_star_mul hnφ, mul_one]
    · change fderiv ℝ H q (0,1) = _
      rw [hD, show fderiv ℝ P q (0,1) = _ from P_dy q, map_smul]
      rfl
  have hBne : (B p).im ≠ 0 := by
    have hh := (hProps p heP).2.2.2.2.2.2.2
    exact fun h => (delta_pos hg hx p).ne' (by simpa [h] using hh.symm)
  obtain ⟨T, hm, hr, hn, hTB⟩ :
      ∃ T : ℂ →L[ℝ] ℂ, (∀ a b, T (a * b) = T a * T b) ∧
        (∀ r : ℝ, T (r : ℂ) = r) ∧ (∀ a, ‖T a‖ = ‖a‖) ∧
        ∀ᶠ q in 𝓝 p, T (B q) = frameA g q := by
    have hBc : ContinuousAt (fun q => (B q).im) p :=
      imCLM.continuous.continuousAt.comp (hProps p heP).2.2.1.continuousAt
    rcases lt_or_gt_of_ne hBne with hneg | hpos
    · refine ⟨ContinuousLinearMap.id ℝ ℂ, by simp, by simp, by simp, ?_⟩
      filter_upwards [hS, hBc (Iio_mem_nhds hneg)] with q hq hqi
      change (B q).im < 0 at hqi
      obtain ⟨_, _, _, _, _, _, hbr, hbi⟩ := hProps q hq
      apply Complex.ext
      · simpa only [ContinuousLinearMap.id_apply, frameA_re] using hbr
      · simp only [ContinuousLinearMap.id_apply, frameA_im, ← hbi, Real.sqrt_sq_eq_abs,
          abs_of_neg hqi, neg_neg]
    · refine ⟨Complex.conjCLE.toContinuousLinearMap, ?_, ?_, ?_, ?_⟩
      · intro a b; exact map_mul (starRingEnd ℂ) a b
      · intro r; exact conj_ofReal r
      · intro a; exact norm_conj a
      filter_upwards [hS, hBc (Ioi_mem_nhds hpos)] with q hq hqi
      change 0 < (B q).im at hqi
      obtain ⟨_, _, _, _, _, _, hbr, hbi⟩ := hProps q hq
      apply Complex.ext
      · change (B q).re = (frameA g q).re
        simpa only [frameA_re] using hbr
      · change -(B q).im = (frameA g q).im
        simp only [frameA_im, ← hbi, Real.sqrt_sq_eq_abs, abs_of_pos hqi]
  let F : Strip → ℂ := fun q => T (H q)
  let ξ : Strip → ℂ := fun q => T (φ q)
  obtain ⟨θ, hθ⟩ := local_phase (φ := ξ) (hS.mono fun q hq => by
    obtain ⟨_, hsφ, _, _, _, hnφ, _, _⟩ := hProps q hq
    exact ⟨T.contDiff.contDiffAt.comp q hsφ, (hn _).trans hnφ⟩)
  refine ⟨F, θ, ?_⟩
  filter_upwards [hS, hTB, hθ] with q hq hT ⟨hθs, hθe⟩
  obtain ⟨hsH, _, _, hHx, hHy, _, _, _⟩ := hProps q hq
  have hh := T.hasFDerivAt.comp q (hsH.differentiableAt (by decide)).hasFDerivAt
  change HasFDerivAt F _ q at hh
  have hFd (v : Strip) : fderiv ℝ F q v = T (fderiv ℝ H q v) := by rw [hh.fderiv]; rfl
  refine ⟨T.contDiff.contDiffAt.comp q hsH, hθs, ?_, ?_⟩
  · change fderiv ℝ F q (1,0) = _
    rw [hFd, show fderiv ℝ H q (1,0) = _ from hHx, hm, hT, hθe]
  · change fderiv ℝ F q (0,1) = _
    rw [hFd, show fderiv ℝ H q (0,1) = _ from hHy, hm, hr, hθe]

end S65Charts

open scoped ContDiff

open S65Develop S65Polar S65Charts in
theorem OMA.disproof : ¬ (@OMA.S_mo_278166.claim) := by
  intro h
  obtain ⟨Y, _, _, g, hg, hf, hx⟩ := h domain domain_open field
    ⟨field_smooth, fun p hp => field_ne_zero hp⟩
  have hx' p hp := (hx p hp).1
  have him (p : Strip) : (frameA g p).im < 0 := by
    rw [frameA_im]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr (delta_pos hg hx' p))
  obtain ⟨F, θ, u, v, hF, hu, hFx, hFy, hFp⟩ :=
    developing (L := period) (frame_smooth hg hx') width_smooth (fun p => (him p).ne)
      (fun r => (width_pos r).ne') (fun p => by simp [frameA, delta, radialA, P_periodic])
      (chart_coframe hg hf hx')
  refine S65Mo278166.no_short_ends (F := F) (L := period) (u := u) (v := v) (w := width)
    (hF.of_le (by decide)) (by unfold period; positivity) hu (fun r => (width_pos r).le)
    width_atBot width_atTop ?_ (fun r t => hFp (r,t)) ?_
  · intro r t
    change ‖dy F (r,t)‖ = _
    rw [hFy, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (width_pos r).le]
  · intro p
    change 0 < S65Mo278166.det (dx F p) (dy F p)
    rw [hFx, hFy]
    rw [mul_comm (frameA g p), mul_comm (width p.1 : ℂ), S65Mo278166.det_rotation (norm_phase (θ p))]
    rw [S65Mo278166.det_formula, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_sub, ← neg_mul]
    exact mul_pos (neg_pos.mpr (him p)) (width_pos p.1)
