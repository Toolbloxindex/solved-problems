import OMAStatements.S_arxiv_2502_01466

open MeasureTheory Set Function
open scoped ENNReal
open OMA.S_arxiv_2502_01466

namespace ClampedPlane

def ellipse (a b : ℝ) : Set Plane :=
  {p | (a * p.1)^2 + (b * p.2)^2 < 1}

lemma ellipse_abs {a b : ℝ} {p : Plane} (hp : p ∈ ellipse a b) :
    |a * p.1| < 1 ∧ |b * p.2| < 1 := by
  change (a * p.1)^2 + (b * p.2)^2 < 1 at hp
  constructor
  · simpa using sq_lt_sq.mp (show (a * p.1)^2 < (1 : ℝ)^2 by
      nlinarith only [hp, sq_nonneg (b * p.2)])
  · simpa using sq_lt_sq.mp (show (b * p.2)^2 < (1 : ℝ)^2 by
      nlinarith only [hp, sq_nonneg (a * p.1)])

lemma ellipse_region {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AnalyticRegion (ellipse a b) := by
  let A := a • ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := b • ContinuousLinearMap.snd ℝ ℝ ℝ
  let g : Plane → ℝ := fun p => (A p)^2 + (B p)^2 - 1
  have he : ellipse a b = {p | g p < 0} := by
    ext p
    simp [ellipse, g, A, B, smul_eq_mul, sub_neg]
  have hc : Continuous g := ((A.continuous.pow 2).add (B.continuous.pow 2)).sub continuous_const
  have hopen : IsOpen (ellipse a b) := by
    rw [he]
    exact isOpen_lt hc continuous_const
  have hzero : (0 : Plane) ∈ ellipse a b := by norm_num [ellipse]
  refine ⟨hopen, ?_, ?_, ?_⟩
  · apply (Metric.isBounded_closedBall (x := (0 : Plane))
      (r := max a⁻¹ b⁻¹)).subset
    intro p hp
    obtain ⟨hx, hy⟩ := ellipse_abs hp
    rw [abs_mul, abs_of_pos ha] at hx
    rw [abs_mul, abs_of_pos hb] at hy
    have hx' : |p.1| ≤ a⁻¹ := by
      rw [← one_div, le_div_iff₀ ha]
      linarith
    have hy' : |p.2| ≤ b⁻¹ := by
      rw [← one_div, le_div_iff₀ hb]
      linarith
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hx'.trans (le_max_left _ _)) (hy'.trans (le_max_right _ _))
  · have hconv : Convex ℝ (ellipse a b) := by
      intro p hp q hq s t hs ht hst
      change (a * p.1)^2 + (b * p.2)^2 < 1 at hp
      change (a * q.1)^2 + (b * q.2)^2 < 1 at hq
      have hsum : s * ((a * p.1)^2 + (b * p.2)^2) +
          t * ((a * q.1)^2 + (b * q.2)^2) < 1 := by
        have h₁ := mul_nonneg hs (sub_nonneg.mpr hp.le)
        have h₂ := mul_nonneg ht (sub_nonneg.mpr hq.le)
        rcases lt_or_eq_of_le hs with hs' | hs'
        · have := mul_pos hs' (sub_pos.mpr hp)
          nlinarith only [this, h₂, hst]
        · have ht' : 0 < t := by linarith
          have := mul_pos ht' (sub_pos.mpr hq)
          nlinarith only [this, h₁, hst]
      change (a * (s * p.1 + t * q.1))^2 + (b * (s * p.2 + t * q.2))^2 < 1
      have hj (x y : ℝ) : (s*x+t*y)^2 ≤ s*x^2+t*y^2 := by
        have hid : s*x^2+t*y^2 - (s*x+t*y)^2 = s*t*(x-y)^2 := by
          calc
            _ = s*x^2*(s+t)+t*y^2*(s+t) - (s*x+t*y)^2 := by rw [hst]; ring
            _ = _ := by ring
        linarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x-y))]
      linarith only [hsum, hj (a*p.1) (a*q.1), hj (b*p.2) (b*q.2)]
    exact hconv.isConnected ⟨0, hzero⟩
  · intro p hp
    rw [frontier, hopen.interior_eq] at hp
    have hcl : closure (ellipse a b) ⊆ {p | g p ≤ 0} :=
      closure_minimal (fun x hx => show g x ≤ 0 from le_of_lt (by rwa [he] at hx))
        (isClosed_le hc continuous_const)
    have hgp : g p = 0 := le_antisymm (hcl hp.1) (le_of_not_gt fun h => hp.2 (by rw [he]; exact h))
    refine ⟨univ, isOpen_univ, mem_univ _, g, ?_, ?_, by rw [he]⟩
    · exact (((A.analyticOnNhd univ).pow 2).add ((B.analyticOnNhd univ).pow 2)).sub analyticOnNhd_const
    · have hder := (((A.hasFDerivAt (x := p)).pow 2).add
          ((B.hasFDerivAt (x := p)).pow 2)).sub_const 1
      change HasFDerivAt g _ p at hder
      intro hz
      have h := congrArg (fun L : Plane →L[ℝ] ℝ => L p) (hder.fderiv.symm.trans hz)
      simp [pow_one, smul_eq_mul] at h
      dsimp [g] at hgp
      nlinarith only [h, hgp]

lemma small_ellipse_area (b : ℝ) (hb : 0 < b) :
    volume (ellipse 1 1) < volume (ellipse (b/16) b⁻¹) := by
  let outer : Set Plane := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let inner : Set Plane := Icc (0 : ℝ) (8/b) ×ˢ Icc (-(b/2)) (b/2)
  have ho : ellipse 1 1 ⊆ outer := by
    intro p hp
    obtain ⟨hx, hy⟩ := ellipse_abs hp
    simp only [one_mul, abs_lt] at hx hy
    exact ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
  have hi : inner ⊆ ellipse (b/16) b⁻¹ := by
    rintro ⟨x, y⟩ ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
    have hxb : x * b ≤ 8 := (le_div_iff₀ hb).mp hx₁
    have hxb₀ : 0 ≤ b / 16 * x := by positivity
    have hxb₁ : b / 16 * x ≤ 1/2 := by nlinarith only [hxb]
    have hyb : |y| ≤ b/2 := abs_le.mpr ⟨hy₀, hy₁⟩
    have hyb' : |b⁻¹ * y| ≤ 1/2 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hb.le), ← div_eq_inv_mul, div_le_iff₀ hb]
      linarith
    have h₁ : (b/16*x)^2 ≤ (1/2 : ℝ)^2 := sq_le_sq.mpr (by
      simpa [abs_of_nonneg hxb₀] using hxb₁)
    have h₂ : (b⁻¹*y)^2 ≤ (1/2 : ℝ)^2 := sq_le_sq.mpr (by simpa using hyb')
    change (b/16*x)^2 + (b⁻¹*y)^2 < 1
    nlinarith only [hxb₁, hyb', h₁, h₂]
  have ho' : volume outer = 4 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = _
    dsimp only [outer]
    rw [Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hi' : volume inner = 8 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = _
    dsimp only [inner]
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero, sub_neg_eq_add,
      ← ENNReal.ofReal_mul (by positivity)]
    have he : 8 / b * (b / 2 + b / 2) = 8 := by field_simp; ring
    rw [he]
    norm_num
  exact (measure_mono ho).trans_lt (by rw [ho']; exact lt_of_lt_of_le (by rw [hi']; norm_num) (measure_mono hi))

end ClampedPlane
namespace ClampedPlane

noncomputable def direction (f : Plane → ℝ) (v : Plane) (p : Plane) : ℝ :=
  fderiv ℝ f p v

lemma square_support {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (h : HasCompactSupport f) : HasCompactSupport (fun p => f p ^ 2) :=
  h.comp_left (g := fun r => r ^ 2) (by norm_num)

lemma mass_integrable {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun p => f p ^ 2) :=
  (hf.continuous.pow 2).integrable_of_hasCompactSupport (square_support hc)

lemma dir_cont {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (v : Plane) :
    Continuous (direction f v) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma dir_integrable {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : Plane) : Integrable (fun p => direction f v p ^ 2) := by
  have hd : HasCompactSupport (direction f v) := by
    change HasCompactSupport ((fun L : Plane →L[ℝ] ℝ => L v) ∘ fderiv ℝ f)
    exact (hc.fderiv ℝ).comp_left (by simp)
  exact ((dir_cont hf v).pow 2).integrable_of_hasCompactSupport (square_support hd)

lemma slice_bound {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (x y : ℝ) (hi : Integrable (fun t : ℝ => f (x,t)^2 + direction f (0,1) (x,t)^2)) :
    f (x,y)^2 ≤ ∫ t : ℝ, f (x,t)^2 + direction f (0,1) (x,t)^2 := by
  obtain ⟨l, hl⟩ := (hc.isCompact.image continuous_snd).bddBelow
  let z := min y (l-1)
  have hzy : z ≤ y := min_le_left _ _
  have hzl : z < l := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hz : f (x,z) = 0 := by
    by_contra hn
    exact (not_le_of_gt hzl) (hl ⟨(x,z), subset_closure hn, rfl⟩)
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => f (x,u)^2)
      (2 * f (x,t) * direction f (0,1) (x,t)) t := by
    have he : HasDerivAt (fun u : ℝ => (x,u)) (0,1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hh := ((hf.differentiable (by norm_num) (x,t)).hasFDerivAt.comp_hasDerivAt t he).pow 2
    change HasDerivAt ((fun u : ℝ => f (x,u)) ^ 2)
      (2 * f (x,t) * direction f (0,1) (x,t)) t
    simpa [direction, Function.comp_def] using hh
  have hey : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
  have hint : IntervalIntegrable (fun t : ℝ => 2*f (x,t)*direction f (0,1) (x,t))
      volume z y :=
    ((continuous_const.mul (hf.continuous.comp hey)).mul ((dir_cont hf (0,1)).comp hey)
      ).intervalIntegrable _ _
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := z) (b := y)
    (fun t _ => hd t) hint
  rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
    intervalIntegral.integral_of_le hzy] at hft
  rw [← hft]
  apply le_trans (integral_mono hint.1 hi.integrableOn ?_)
  · exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun t => by positivity) hi
  · intro t
    nlinarith only [sq_nonneg (f (x,t) - direction f (0,1) (x,t))]

lemma strip_bound {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (b : ℝ) (hb : 0 < b) :
    (∫ p in (univ : Set ℝ) ×ˢ Icc (-b) b, f p^2) ≤
      (2*b) * ((∫ p, f p^2) + ∫ p, direction f (0,1) p ^ 2) := by
  let s := Icc (-b) b
  let m := (volume : Measure ℝ)
  let F : Plane → ℝ := fun p => f p ^ 2
  let V : Plane → ℝ := fun p => direction f (0,1) p ^ 2
  have hF : Integrable F (m.prod m) := mass_integrable hf hc
  have hV : Integrable V (m.prod m) := dir_integrable hf hc (0,1)
  have hG : Integrable (fun p => F p + V p) (m.prod m) := hF.add hV
  have hμ : (volume : Measure Plane).restrict (univ ×ˢ s) = m.prod (m.restrict s) := by
    change (m.prod m).restrict (univ ×ˢ s) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hFs : Integrable F (m.prod (m.restrict s)) := by
    rw [← hμ]
    exact hF.integrableOn
  change (∫ p in (univ : Set ℝ) ×ˢ s, F p) ≤
    (2*b) * ((∫ p, F p ∂m.prod m) + ∫ p, V p ∂m.prod m)
  rw [hμ, integral_prod _ hFs, ← integral_add hF hV, integral_prod _ hG]
  rw [← integral_const_mul]
  apply integral_mono_ae hFs.integral_prod_left (hG.integral_prod_left.const_mul _)
  filter_upwards [hFs.prod_right_ae, hG.prod_right_ae] with x hxi hx
  have hxbound (y : ℝ) : F (x,y) ≤ ∫ t : ℝ, F (x,t) + V (x,t) :=
    slice_bound hf hc x y hx
  have : IsFiniteMeasure (m.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  refine (integral_mono hxi (integrable_const _) hxbound).trans_eq ?_
  rw [setIntegral_const, measureReal_def]
  simp [s, m, Real.volume_Icc, hb.le,
    sub_neg_eq_add, two_mul, smul_eq_mul]

end ClampedPlane
namespace ClampedPlane

lemma subcritical_of_strip {D : Set Plane} {k b : ℝ}
    (hb : 0 < b) (hD : D ⊆ (univ : Set ℝ) ×ˢ Icc (-b) b)
    (h₁ : 4*k^2*b ≤ 1) (h₂ : 4*k^2*b ≤ k^2) :
    IsSubcritical D k := by
  intro f hf hc
  let M : ℝ := ∫ p, f p^2
  let X : ℝ := ∫ p, direction f (1,0) p ^ 2
  let Y : ℝ := ∫ p, direction f (0,1) p ^ 2
  let I : ℝ := ∫ p in D, f p^2
  have hM : 0 ≤ M := integral_nonneg fun p => sq_nonneg (f p)
  have hX : 0 ≤ X := integral_nonneg fun p => sq_nonneg (direction f (1,0) p)
  have hY : 0 ≤ Y := integral_nonneg fun p => sq_nonneg (direction f (0,1) p)
  have hI : I ≤ 2*b*(M+Y) := by
    refine le_trans (integral_mono_measure (Measure.restrict_mono hD le_rfl) ?_ ?_)
      (strip_bound hf hc b hb)
    · exact Filter.Eventually.of_forall fun p => sq_nonneg (f p)
    · exact (mass_integrable hf hc).integrableOn
  have hgrad : (∫ p, energyDensity f p) = X + Y :=
    integral_add (dir_integrable hf hc (1,0)) (dir_integrable hf hc (0,1))
  change 0 ≤ (∫ p, energyDensity f p) + k^2*(M-2*I)
  rw [hgrad]
  calc
    0 ≤ X + (1 - 4*k^2*b)*Y + (k^2 - 4*k^2*b)*M :=
      add_nonneg (add_nonneg hX (mul_nonneg (sub_nonneg.mpr h₁) hY))
        (mul_nonneg (sub_nonneg.mpr h₂) hM)
    _ ≤ X + Y + k^2*(M-2*I) := by
      nlinarith only [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hI)]

lemma disk_supercritical : ∃ k > 0, ¬ IsSubcritical (ellipse 1 1) k := by
  let w : ContDiffBump (0 : Plane) :=
    { rIn := 1/4
      rOut := 1/2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let f : Plane → ℝ := w
  have hf : ContDiff ℝ 1 f := w.contDiff
  have hc : HasCompactSupport f := w.hasCompactSupport
  have hsupport : support f ⊆ ellipse 1 1 := by
    rw [show support f = Metric.ball 0 w.rOut from w.support_eq]
    intro p hp
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      max_lt_iff] at hp
    have h₁ : p.1^2 < (1/2 : ℝ)^2 := sq_lt_sq.mpr (by simpa [w] using hp.1)
    have h₂ : p.2^2 < (1/2 : ℝ)^2 := sq_lt_sq.mpr (by simpa [w] using hp.2)
    change (1 * p.1)^2 + (1 * p.2)^2 < 1
    nlinarith only [h₁, h₂]
  let M : ℝ := ∫ p, f p^2
  let E : ℝ := ∫ p, energyDensity f p
  have hM : 0 < M := by
    have hw : f 0 = 1 := w.one_of_mem_closedBall (by
      simp [Metric.mem_closedBall, w])
    exact (hf.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (square_support hc) (fun p => sq_nonneg (f p)) (x := 0) (by simp [hw])
  have hE : 0 ≤ E := integral_nonneg fun p => by unfold energyDensity; positivity
  have hmass : (∫ p in ellipse 1 1, f p^2) = M := by
    have hmeas := (ellipse_region (a := 1) (b := 1) (by norm_num) (by norm_num)).1.measurableSet
    rw [← integral_indicator hmeas]
    apply integral_congr_ae
    filter_upwards [] with p
    by_cases hp : p ∈ ellipse 1 1
    · simp [hp, M]
    · have hfp : f p = 0 := by
        by_contra hn
        exact hp (hsupport hn)
      simp [hp, hfp, M]
  let k := E/M + 1
  have hkone : 1 ≤ k := by dsimp [k]; linarith [div_nonneg hE hM.le]
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one hkone
  have hkM : k*M = E+M := by
    dsimp [k]
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hM), one_mul]
  have hkbig : E < k^2*M := by
    have hK : 0 ≤ k^2-k := by
      nlinarith only [mul_nonneg hk.le (sub_nonneg.mpr hkone)]
    nlinarith only [mul_nonneg hK hM.le, hkM, hM]
  refine ⟨k, hk, fun h => ?_⟩
  have hq := h f hf hc
  change 0 ≤ E + k^2*(M - 2*(∫ p in ellipse 1 1, f p^2)) at hq
  rw [hmass] at hq
  nlinarith only [hq, hkbig]

end ClampedPlane

open ClampedPlane

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_01466.main) := by
  intro H
  obtain ⟨k, hk, hbad⟩ := disk_supercritical
  let b := 1 / (4 * (k^2 + 1))
  have hb : 0 < b := by dsimp [b]; positivity
  have hden : 0 < 4 * (k^2 + 1) := by positivity
  have h₁ : 4*k^2*b ≤ 1 := by
    dsimp only [b]
    rw [mul_one_div, div_le_iff₀ hden]
    linarith
  have h₂ : 4*k^2*b ≤ k^2 := by
    dsimp only [b]
    rw [mul_one_div, div_le_iff₀ hden]
    nlinarith only [sq_nonneg (k^2)]
  have hD : ellipse (b/16) b⁻¹ ⊆ (univ : Set ℝ) ×ˢ Icc (-b) b := by
    intro p hp
    have hy := (ellipse_abs hp).2
    rw [abs_mul, abs_of_pos (inv_pos.mpr hb), ← div_eq_inv_mul, div_lt_iff₀ hb, one_mul] at hy
    exact ⟨mem_univ _, abs_le.mp hy.le⟩
  exact hbad (H _ _ (ellipse_region (by norm_num) (by norm_num))
    (ellipse_region (by positivity) (inv_pos.mpr hb)) (small_ellipse_area b hb) k hk
    (subcritical_of_strip hb hD h₁ h₂))
