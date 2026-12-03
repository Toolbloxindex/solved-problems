import OMAStatements.S_mo_218158

open MeasureTheory Set Filter
open OMA.S_mo_218158

noncomputable def rpWeight (s d x : ℝ) : ℝ := max (x - d) 0 ^ s

noncomputable def rpKernel (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(k : ℝ) * x) / (1 - Real.exp (-3 * x))

noncomputable def rpMass (s d : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), rpWeight s d x * g x

noncomputable def rpSeries (s d : ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, Real.exp (-d * (3 * n + k : ℕ)) / ((3 * n + k : ℕ) : ℝ) ^ (s + 1)

lemma rpWeight_pos {s d x : ℝ} (hx : d < x) : 0 < rpWeight s d x := by
  unfold rpWeight
  exact Real.rpow_pos_of_pos ((sub_pos.mpr hx).trans_le (le_max_left _ _)) _

lemma rpWeight_zero {s d x : ℝ} (hs : 0 < s) (hx : x ≤ d) : rpWeight s d x = 0 := by
  rw [rpWeight, max_eq_right (sub_nonpos.mpr hx), Real.zero_rpow hs.ne']

lemma rpIntegral_pos {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hi : IntegrableOn f (Ioi 0)) (hn : ∀ x > 0, 0 ≤ f x)
    (hp : ∀ x ∈ Ioo a b, 0 < f x) : 0 < ∫ x in Ioi (0 : ℝ), f x := by
  have hn' : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact hn x hx
  apply (integral_pos_iff_support_of_nonneg_ae hn' hi).2
  have hsub : Ioo a b ⊆ Function.support f := fun x hx => (hp x hx).ne'
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr
    (show Ioo a b ⊆ Ioi 0 from fun x hx => ha.trans_lt hx.1), Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

lemma rpMass_pos {s d : ℝ} {g : ℝ → ℝ} (hd : 0 ≤ d)
    (hg : ∀ x > 0, 0 < g x)
    (hi : IntegrableOn (fun x => rpWeight s d x * g x) (Ioi 0)) :
    0 < rpMass s d g := by
  apply rpIntegral_pos hd (show d < d + 1 by linarith) hi
  · intro x hx
    exact mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (hg x hx).le
  · intro x hx
    exact mul_pos (rpWeight_pos hx.1) (hg x (hd.trans_lt hx.1))

lemma rpSeries_summable {s d : ℝ} {k : ℕ} (hs : 0 < s) (hd : 0 ≤ d)
    (hk : 0 < k) : Summable (fun n : ℕ =>
      Real.exp (-d * (3 * n + k : ℕ)) / ((3 * n + k : ℕ) : ℝ) ^ (s + 1)) := by
  have h : Summable (fun n : ℕ => (((3 * n + k : ℕ) : ℝ) ^ (s + 1))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s + 1)).comp_injective
      (show Function.Injective (fun n : ℕ => 3 * n + k) by intro a b hab; change 3 * a + k = 3 * b + k at hab; omega)
  apply Summable.of_norm_bounded h
  intro n
  have hn : (0 : ℝ) ≤ ((3 * n + k : ℕ) : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))

lemma rpSeries_pos {s d : ℝ} {k : ℕ} (hs : 0 < s) (hd : 0 ≤ d) (hk : 0 < k) :
    0 < rpSeries s d k := by
  unfold rpSeries
  exact (rpSeries_summable hs hd hk).tsum_pos (fun _ => by positivity) 0
    (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < 3 * 0 + k by simpa using hk)) _))

lemma rpCube_re : cubeRootOfUnity.re = -(1 / 2 : ℝ) := by
  unfold cubeRootOfUnity
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

lemma rpCube_im : cubeRootOfUnity.im = Real.sqrt 3 / 2 := by
  unfold cubeRootOfUnity
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, zero_mul, mul_one, add_zero, zero_add]
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

lemma rpCube_pow : cubeRootOfUnity ^ 3 = 1 := by
  unfold cubeRootOfUnity
  rw [← Complex.exp_nat_mul]
  rw [show (↑(3 : ℕ) : ℂ) * (↑(2 * Real.pi / 3) * Complex.I) =
      2 * ↑Real.pi * Complex.I by
        norm_num [Complex.ofReal_div, Complex.ofReal_mul]
        ring,
    Complex.exp_two_pi_mul_I]

lemma rpCube_square : cubeRootOfUnity ^ 2 = -1 - cubeRootOfUnity := by
  have hn : cubeRootOfUnity ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    rw [rpCube_re, Complex.one_re] at hh
    norm_num at hh
  have h : (cubeRootOfUnity - 1) * (cubeRootOfUnity ^ 2 + cubeRootOfUnity + 1) = 0 := by
    linear_combination rpCube_pow
  rcases mul_eq_zero.mp h with hh | hh
  · exact (hn (sub_eq_zero.mp hh)).elim
  · linear_combination hh

noncomputable def rpTilt (c s d x : ℝ) : ℝ :=
  max (1 - d / x) 0 ^ s * x ^ (s - c)

lemma rpWeight_tilt {c s d x : ℝ} (hx : 0 < x) :
    rpWeight s d x = rpTilt c s d x * rpWeight c 0 x := by
  have hh : max (x - d) 0 = max (1 - d / x) 0 * x := by
    rw [max_mul_of_nonneg _ _ hx.le, zero_mul]
    congr 1
    field_simp
  rw [rpWeight, rpWeight, sub_zero, max_eq_left hx.le, hh,
    Real.mul_rpow (le_max_right _ _) hx.le, rpTilt, mul_assoc,
    ← Real.rpow_add hx]
  congr 2
  ring

lemma rpTilt_mono {c s d : ℝ} (hs : 0 < s) (hcs : c < s) (hd : 0 ≤ d) :
    MonotoneOn (rpTilt c s d) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hdiv : d / y ≤ d / x := by
    apply (div_le_div_iff₀ hy hx).2
    exact mul_le_mul_of_nonneg_left hxy hd
  unfold rpTilt
  exact mul_le_mul
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max (by linarith) le_rfl) hs.le)
    (Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr hcs.le))
    (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (le_max_right _ _) _)

lemma rpTilt_cross {c s d v : ℝ} (hc : 0 < c) (hcs : c < s) (hd : 0 < d)
    (hv : 0 < v) : ∃ a ∈ Ici d, rpTilt c s d a = v := by
  have hs : 0 < s := hc.trans hcs
  have hp := sub_pos.mpr hcs
  have hc' : ContinuousOn (rpTilt c s d) (Ici d) := by
    unfold rpTilt
    have hh : ContinuousOn (fun x : ℝ => 1 - d / x) (Ici d) :=
      continuousOn_const.sub
        (continuousOn_const.div continuousOn_id (fun x hx => (hd.trans_le hx).ne'))
    apply ContinuousOn.mul
    · apply (hh.rpow_const (fun _ _ => Or.inr hs.le)).congr
      intro x hx
      have hh' : 0 ≤ 1 - d / x := sub_nonneg.mpr
        ((div_le_iff₀ (hd.trans_le hx)).2 (by simpa using hx))
      change max (1 - d / x) 0 ^ s = (1 - d / x) ^ s
      rw [max_eq_left hh']
    · exact continuousOn_id.rpow_const (fun _ _ => Or.inr hp.le)
  let m : ℝ := (1 / 2 : ℝ) ^ s
  have hm : 0 < m := Real.rpow_pos_of_pos (by norm_num) _
  let b : ℝ := max (2 * d) ((v / m) ^ (1 / (s - c)))
  have hb : d ≤ b := by linarith [le_max_left (2 * d) ((v / m) ^ (1 / (s - c)))]
  have hb' : 0 < b := hd.trans_le hb
  have hb₁ : (1 / 2 : ℝ) ≤ max (1 - d / b) 0 := by
    have hh : d / b ≤ 1 / 2 :=
      (div_le_iff₀ hb').2 (by linarith [le_max_left (2 * d) ((v / m) ^ (1 / (s - c)))])
    exact (by linarith : (1 / 2 : ℝ) ≤ 1 - d / b).trans (le_max_left _ _)
  have hb₂ : v / m ≤ b ^ (s - c) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hv.le hm.le) _)
      (le_max_right (2 * d) ((v / m) ^ (1 / (s - c)))) hp.le
    rw [← Real.rpow_mul (div_nonneg hv.le hm.le),
      one_div_mul_cancel hp.ne', Real.rpow_one] at h
    exact h
  have hval : v ≤ rpTilt c s d b := by
    have h := mul_le_mul (Real.rpow_le_rpow (by norm_num) hb₁ hs.le) hb₂
      (div_nonneg hv.le hm.le) (Real.rpow_nonneg (le_max_right _ _) _)
    change m * (v / m) ≤ rpTilt c s d b at h
    rwa [mul_div_cancel₀ _ hm.ne'] at h
  have hzero : rpTilt c s d d = 0 := by
    simp [rpTilt, hd.ne', Real.zero_rpow hs.ne']
  have hv' : v ∈ Icc (rpTilt c s d d) (rpTilt c s d b) := ⟨by rw [hzero]; exact hv.le, hval⟩
  obtain ⟨a, ha, hea⟩ := intermediate_value_Icc hb (hc'.mono fun _ hx => hx.1) hv'
  exact ⟨a, ha.1, hea⟩

-- Center the two weighted integrals at the point where their normalized densities cross.
lemma rpMoment_lt {c s d : ℝ} {g f : ℝ → ℝ} (hc : 0 < c) (hcs : c < s)
    (hd : 0 < d) (hg : ∀ x > 0, 0 < g x) (hf : StrictMonoOn f (Ioi 0))
    (hi₀ : IntegrableOn (fun x => rpWeight c 0 x * g x) (Ioi 0))
    (hi₁ : IntegrableOn (fun x => rpWeight s d x * g x) (Ioi 0))
    (hj₀ : IntegrableOn (fun x => rpWeight c 0 x * (g x * f x)) (Ioi 0))
    (hj₁ : IntegrableOn (fun x => rpWeight s d x * (g x * f x)) (Ioi 0)) :
    rpMass c 0 (fun x => g x * f x) / rpMass c 0 g <
      rpMass s d (fun x => g x * f x) / rpMass s d g := by
  have hm₀ := rpMass_pos (s := c) (d := 0) le_rfl hg hi₀
  have hm₁ := rpMass_pos hd.le hg hi₁
  let v := rpMass s d g / rpMass c 0 g
  have hv : 0 < v := div_pos hm₁ hm₀
  obtain ⟨a, ha, hav⟩ := rpTilt_cross hc hcs hd hv
  have ha' : 0 < a := hd.trans_le ha
  have hmono := rpTilt_mono (hc.trans hcs) hcs hd.le
  let F : ℝ → ℝ := fun x => (rpWeight s d x * g x - v * (rpWeight c 0 x * g x)) *
    (f x - f a)
  have hF : F = fun x =>
      (rpWeight s d x * (g x * f x) - v * (rpWeight c 0 x * (g x * f x))) -
      f a * (rpWeight s d x * g x - v * (rpWeight c 0 x * g x)) := by
    ext x
    dsimp [F]
    ring
  have hiF : IntegrableOn F (Ioi 0) := by
    rw [hF]
    exact (hj₁.sub (hj₀.const_mul v)).sub ((hi₁.sub (hi₀.const_mul v)).const_mul (f a))
  have hnon : ∀ x > 0, 0 ≤ F x := by
    intro x hx
    dsimp [F]
    rw [rpWeight_tilt (c := c) hx]
    have he : rpTilt c s d x * rpWeight c 0 x * g x - v * (rpWeight c 0 x * g x) =
        (rpTilt c s d x - v) * (rpWeight c 0 x * g x) := by ring
    rw [he]
    have hp : 0 ≤ rpWeight c 0 x * g x := (mul_pos (rpWeight_pos hx) (hg x hx)).le
    rcases le_total x a with h | h
    · have h₁ := hmono hx ha' h
      rw [hav] at h₁
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) hp)
        (sub_nonpos.mpr (hf.monotoneOn hx ha' h))
    · have h₁ := hmono ha' hx h
      rw [hav] at h₁
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) hp)
        (sub_nonneg.mpr (hf.monotoneOn ha' hx h))
  have hpos := rpIntegral_pos (a := 0) (b := d) le_rfl hd hiF hnon (by
    intro x hx
    dsimp [F]
    rw [rpWeight_zero (hc.trans hcs) hx.2.le, zero_mul, zero_sub]
    exact mul_pos_of_neg_of_neg
      (neg_neg_of_pos (mul_pos hv (mul_pos (rpWeight_pos hx.1) (hg x hx.1))))
      (sub_neg.mpr (hf hx.1 ha' (hx.2.trans_le ha))))
  have hI := integral_sub (hj₁.sub (hj₀.const_mul v)) ((hi₁.sub (hi₀.const_mul v)).const_mul (f a))
  simp only [Pi.sub_apply] at hI
  rw [hF, hI, integral_sub hj₁ (hj₀.const_mul v), integral_const_mul, integral_const_mul,
    integral_sub hi₁ (hi₀.const_mul v), integral_const_mul] at hpos
  change 0 < (rpMass s d _ - v * rpMass c 0 _) -
    f a * (rpMass s d g - v * rpMass c 0 g) at hpos
  have hv' : v * rpMass c 0 g = rpMass s d g := div_mul_cancel₀ _ hm₀.ne'
  rw [hv', sub_self, mul_zero, sub_zero] at hpos
  apply (div_lt_div_iff₀ hm₀ hm₁).2
  have h := mul_pos hpos hm₀
  rw [sub_mul, mul_right_comm v _ _, hv'] at h
  linarith
lemma rpGamma_scale {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-a * x) * x ^ s) =
      Real.Gamma (s + 1) / a ^ (s + 1) := by
  have hh := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x) * x ^ s) 0 ha
  simp only [mul_zero, smul_eq_mul, ← neg_mul] at hh
  have h : (∫ x in Ioi (0 : ℝ), Real.exp (-a * x) * (a * x) ^ s) =
      a ^ s * ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) * x ^ s := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [Real.mul_rpow ha.le (show 0 ≤ x from hx.le)]
    ring
  rw [h, ← show Real.Gamma (s + 1) =
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ s) by
      rw [Real.Gamma_eq_integral (by linarith : 0 < s + 1), add_sub_cancel_right]] at hh
  rw [Real.rpow_add ha, Real.rpow_one, mul_comm (a ^ s) a, ← div_div]
  apply (eq_div_iff (Real.rpow_pos_of_pos ha _).ne').2
  rw [mul_comm, hh, div_eq_inv_mul]

lemma rpTerm_integral {s d a : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), rpWeight s d x * Real.exp (-a * x)) =
      Real.Gamma (s + 1) * (Real.exp (-d * a) / a ^ (s + 1)) := by
  let G : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun y => Real.exp (-a * y) * y ^ s)
  have he : (Ioi (0 : ℝ)).indicator (fun x => rpWeight s d x * Real.exp (-a * x)) =
      fun x => Real.exp (-d * a) * G (x + -d) := by
    ext x
    dsimp only [G]
    by_cases h : d < x
    · have h₀ : x ∈ Ioi (0 : ℝ) := hd.trans_lt h
      have h₁ : x + -d ∈ Ioi (0 : ℝ) := by change 0 < x + -d; linarith
      rw [Set.indicator_of_mem h₀, Set.indicator_of_mem h₁, rpWeight,
        max_eq_left (sub_nonneg.mpr h.le), ← mul_assoc, ← Real.exp_add,
        show -d * a + -a * (x + -d) = -a * x by ring, ← sub_eq_add_neg, mul_comm]
    · have h₁ : x + -d ∉ Ioi (0 : ℝ) := by
        change ¬ 0 < x + -d
        linarith [le_of_not_gt h]
      rw [Set.indicator_of_notMem h₁, mul_zero]
      by_cases h₀ : x ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem h₀, rpWeight_zero hs (le_of_not_gt h), zero_mul]
      · rw [Set.indicator_of_notMem h₀]
  rw [← integral_indicator measurableSet_Ioi, he, integral_const_mul,
    integral_add_right_eq_self, show (∫ x : ℝ, G x) =
      (∫ x in Ioi (0 : ℝ), Real.exp (-a * x) * x ^ s) from integral_indicator measurableSet_Ioi,
    rpGamma_scale hs ha]
  ring

-- Summing the Laplace integrals over a residue class produces the geometric denominator.
lemma rpKernel_integral {s d : ℝ} {k : ℕ} (hs : 0 < s) (hd : 0 ≤ d) (hk : 0 < k) :
    rpMass s d (rpKernel k) = Real.Gamma (s + 1) * rpSeries s d k := by
  let F : ℕ → ℝ → ℝ := fun n x => rpWeight s d x * Real.exp (-((3 * n + k : ℕ) : ℝ) * x)
  have hF (n : ℕ) : (∫ x in Ioi (0 : ℝ), F n x) = Real.Gamma (s + 1) *
      (Real.exp (-d * (3 * n + k : ℕ)) / ((3 * n + k : ℕ) : ℝ) ^ (s + 1)) := by
    exact rpTerm_integral hs hd (by exact_mod_cast (show 0 < 3 * n + k by omega))
  have hg := Real.Gamma_pos_of_pos (by linarith : 0 < s + 1)
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    by_contra hn
    have hh := hF n
    rw [integral_undef hn] at hh
    exact (mul_pos hg (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos
      (by exact_mod_cast (show 0 < 3 * n + k by omega)) _))).ne' hh.symm
  have hn (n : ℕ) : (∫ x in Ioi (0 : ℝ), ‖F n x‖) = ∫ x in Ioi (0 : ℝ), F n x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact Real.norm_of_nonneg (by dsimp [F, rpWeight]; positivity)
  have hsum : Summable (fun n => ∫ x in Ioi (0 : ℝ), ‖F n x‖) := by
    simp_rw [hn, hF]
    exact (rpSeries_summable hs hd hk).mul_left _
  have hpoint (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      (∑' n, F n x) = rpWeight s d x * rpKernel k x := by
    have hq₀ := (Real.exp_pos (-3 * x)).le
    have hq₁ : Real.exp (-3 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith [show 0 < x from hx])
    have hh (n : ℕ) : F n x =
        (rpWeight s d x * Real.exp (-(k : ℝ) * x)) * Real.exp (-3 * x) ^ n := by
      dsimp [F]
      rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      congr 2
      ring
    simp_rw [hh]
    rw [(summable_geometric_of_lt_one hq₀ hq₁).tsum_mul_left,
      tsum_geometric_of_lt_one hq₀ hq₁, rpKernel, div_eq_mul_inv, mul_assoc]
  unfold rpMass rpSeries
  rw [← setIntegral_congr_fun measurableSet_Ioi hpoint, ←
    integral_tsum_of_summable_integral_norm hi hsum]
  simp_rw [hF]
  exact (rpSeries_summable hs hd hk).tsum_mul_left _

lemma rpKernel_int {s d : ℝ} {k : ℕ} (hs : 0 < s) (hd : 0 ≤ d) (hk : 0 < k) :
    IntegrableOn (fun x => rpWeight s d x * rpKernel k x) (Ioi 0) := by
  by_contra h
  have hh := rpKernel_integral hs hd hk
  unfold rpMass at hh
  rw [integral_undef h] at hh
  exact (mul_pos (Real.Gamma_pos_of_pos (by linarith : 0 < s + 1))
    (rpSeries_pos hs hd hk)).ne' hh.symm

lemma rpKernel_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < rpKernel k x :=
  div_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

lemma rpKernel_step (k : ℕ) (x : ℝ) :
    rpKernel k x = Real.exp x * rpKernel (k + 1) x := by
  unfold rpKernel
  rw [← mul_div_assoc, ← Real.exp_add]
  push_cast
  congr 2
  ring

noncomputable def rpU (x : ℝ) : ℝ := rpKernel 1 x - rpKernel 2 x
noncomputable def rpB (x : ℝ) : ℝ := rpKernel 2 x - rpKernel 3 x
noncomputable def rpV (x : ℝ) : ℝ := rpU x + 2 * rpB x

lemma rpU_eq (x : ℝ) : rpU x = rpKernel 3 x * (Real.exp x * (Real.exp x - 1)) := by
  unfold rpU
  rw [rpKernel_step 1 x, rpKernel_step 2 x]
  ring

lemma rpB_eq (x : ℝ) : rpB x = rpKernel 3 x * (Real.exp x - 1) := by
  unfold rpB
  rw [rpKernel_step 2 x]
  ring

lemma rpV_eq (x : ℝ) : rpV x = rpKernel 3 x * ((Real.exp x + 2) * (Real.exp x - 1)) := by
  rw [rpV, rpU_eq, rpB_eq]
  ring

lemma rpBU_eq (x : ℝ) : -rpB x = rpU x * -Real.exp (-x) := by
  have he : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [rpB_eq, rpU_eq]
  linear_combination (rpKernel 3 x * (Real.exp x - 1)) * he

lemma rpU_pos {x : ℝ} (hx : 0 < x) : 0 < rpU x := by
  rw [rpU_eq]
  exact mul_pos (rpKernel_pos _ hx) (mul_pos (Real.exp_pos _)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)))

lemma rpB_pos {x : ℝ} (hx : 0 < x) : 0 < rpB x := by
  rw [rpB_eq]
  exact mul_pos (rpKernel_pos _ hx) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))

lemma rpMass_UBV {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    IntegrableOn (fun x => rpWeight s d x * rpU x) (Ioi 0) ∧
    IntegrableOn (fun x => rpWeight s d x * rpB x) (Ioi 0) ∧
    IntegrableOn (fun x => rpWeight s d x * rpV x) (Ioi 0) := by
  have h₁ := rpKernel_int hs hd (k := 1) (by decide)
  have h₂ := rpKernel_int hs hd (k := 2) (by decide)
  have h₃ := rpKernel_int hs hd (k := 3) (by decide)
  have hu : IntegrableOn (fun x => rpWeight s d x * rpU x) (Ioi 0) := by
    apply (h₁.sub h₂).congr
    filter_upwards with x
    change rpWeight s d x * rpKernel 1 x - rpWeight s d x * rpKernel 2 x =
      rpWeight s d x * rpU x
    rw [rpU, mul_sub]
  have hb : IntegrableOn (fun x => rpWeight s d x * rpB x) (Ioi 0) := by
    apply (h₂.sub h₃).congr
    filter_upwards with x
    change rpWeight s d x * rpKernel 2 x - rpWeight s d x * rpKernel 3 x =
      rpWeight s d x * rpB x
    rw [rpB, mul_sub]
  refine ⟨hu, hb, ?_⟩
  have he (x : ℝ) : rpWeight s d x * rpV x =
    rpWeight s d x * rpU x + 2 * (rpWeight s d x * rpB x) := by unfold rpV; ring
  apply (hu.add (hb.const_mul 2)).congr
  filter_upwards with x
  exact (he x).symm

lemma rpMass_U_series {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    rpMass s d rpU = Real.Gamma (s + 1) * (rpSeries s d 1 - rpSeries s d 2) := by
  unfold rpMass rpU
  simp_rw [mul_sub]
  rw [integral_sub (rpKernel_int hs hd (by decide : 0 < 1))
    (rpKernel_int hs hd (by decide : 0 < 2))]
  change rpMass s d (rpKernel 1) - rpMass s d (rpKernel 2) = _
  rw [rpKernel_integral hs hd (by decide : 0 < 1),
    rpKernel_integral hs hd (by decide : 0 < 2)]

lemma rpMass_B_series {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    rpMass s d rpB = Real.Gamma (s + 1) * (rpSeries s d 2 - rpSeries s d 3) := by
  unfold rpMass rpB
  simp_rw [mul_sub]
  rw [integral_sub (rpKernel_int hs hd (by decide : 0 < 2))
    (rpKernel_int hs hd (by decide : 0 < 3))]
  change rpMass s d (rpKernel 2) - rpMass s d (rpKernel 3) = _
  rw [rpKernel_integral hs hd (by decide : 0 < 2),
    rpKernel_integral hs hd (by decide : 0 < 3)]

lemma rpMass_V_eq {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    rpMass s d rpV = rpMass s d rpU + 2 * rpMass s d rpB := by
  have ⟨hu, hb, _⟩ := rpMass_UBV hs hd
  have he (x : ℝ) : rpWeight s d x * rpV x =
    rpWeight s d x * rpU x + 2 * (rpWeight s d x * rpB x) := by unfold rpV; ring
  unfold rpMass
  simp_rw [he]
  rw [integral_add hu (hb.const_mul 2), integral_const_mul]

lemma rpExp_strict {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (fun x : ℝ => (Real.exp x + a) * (Real.exp x - 1)) (Ioi 0) := by
  intro x hx y hy hxy
  have hex := Real.exp_lt_exp.mpr hxy
  have hx' : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hy' : 1 < Real.exp y := hx'.trans hex
  exact mul_lt_mul (by linarith) (by linarith) (by linarith) (by linarith)

lemma rpMass_compare {c s d : ℝ} (hc : 0 < c) (hcs : c < s) (hd : 0 < d) :
    rpMass c 0 rpU / rpMass c 0 (rpKernel 3) < rpMass s d rpU / rpMass s d (rpKernel 3) ∧
    rpMass c 0 rpV / rpMass c 0 (rpKernel 3) < rpMass s d rpV / rpMass s d (rpKernel 3) ∧
    rpMass s d rpB / rpMass s d rpU < rpMass c 0 rpB / rpMass c 0 rpU := by
  have hs := hc.trans hcs
  have ⟨hu₀, hb₀, hv₀⟩ := rpMass_UBV hc le_rfl
  have ⟨hu₁, hb₁, hv₁⟩ := rpMass_UBV hs hd.le
  have hk₀ := rpKernel_int hc le_rfl (k := 3) (by decide)
  have hk₁ := rpKernel_int hs hd.le (k := 3) (by decide)
  have hn : StrictMonoOn (fun x : ℝ => -Real.exp (-x)) (Ioi 0) := by
    intro x hx y hy hxy
    exact neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hxy))
  refine ⟨?_, ?_, ?_⟩
  · have hm := rpMoment_lt hc hcs hd (fun _ hx => rpKernel_pos 3 hx)
      (by simpa only [add_zero] using rpExp_strict (a := 0) le_rfl)
      hk₀ hk₁ (by simpa only [← rpU_eq] using hu₀) (by simpa only [← rpU_eq] using hu₁)
    simpa only [← rpU_eq] using hm
  · have hm := rpMoment_lt hc hcs hd (fun _ hx => rpKernel_pos 3 hx)
      (rpExp_strict (a := 2) (by norm_num)) hk₀ hk₁
      (by simpa only [← rpV_eq] using hv₀) (by simpa only [← rpV_eq] using hv₁)
    simpa only [← rpV_eq] using hm
  · have hm := rpMoment_lt hc hcs hd (fun _ hx => rpU_pos hx) hn hu₀ hu₁
      (by
        apply hb₀.neg.congr
        filter_upwards with x
        change -(rpWeight c 0 x * rpB x) = rpWeight c 0 x * (rpU x * -Real.exp (-x))
        rw [← rpBU_eq, mul_neg])
      (by
        apply hb₁.neg.congr
        filter_upwards with x
        change -(rpWeight s d x * rpB x) = rpWeight s d x * (rpU x * -Real.exp (-x))
        rw [← rpBU_eq, mul_neg])
    simp_rw [← rpBU_eq] at hm
    simpa only [rpMass, mul_neg, integral_neg, neg_div, neg_lt_neg_iff] using hm

noncomputable def rpPoint (s d : ℝ) : ℂ :=
  (↑(rpMass s d rpU / rpMass s d (rpKernel 3)) : ℂ) * cubeRootOfUnity -
    (↑(rpMass s d rpB / rpMass s d (rpKernel 3)) : ℂ)

lemma rpPoint_re {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    (rpPoint s d).re = -(rpMass s d rpV / rpMass s d (rpKernel 3)) / 2 := by
  simp only [rpPoint, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, rpCube_re, rpMass_V_eq hs hd]
  rw [add_div, mul_div_assoc]
  ring

lemma rpPoint_im (s d : ℝ) :
    (rpPoint s d).im = (rpMass s d rpU / rpMass s d (rpKernel 3)) * (Real.sqrt 3 / 2) := by
  simp [rpPoint, Complex.mul_im, rpCube_im]

lemma rpPoint_re_neg {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) : (rpPoint s d).re < 0 := by
  have ⟨hu, hb, hv⟩ := rpMass_UBV hs hd
  have hU := rpMass_pos hd (fun _ hx => rpU_pos hx) hu
  have hB := rpMass_pos hd (fun _ hx => rpB_pos hx) hb
  have hK := rpMass_pos hd (fun _ hx => rpKernel_pos 3 hx) (rpKernel_int hs hd (by decide))
  rw [rpPoint_re hs hd, rpMass_V_eq hs hd, neg_div]
  exact neg_neg_of_pos (by positivity)

lemma rpPoint_im_pos {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) : 0 < (rpPoint s d).im := by
  have hu := (rpMass_UBV hs hd).1
  have hU := rpMass_pos hd (fun _ hx => rpU_pos hx) hu
  have hK := rpMass_pos hd (fun _ hx => rpKernel_pos 3 hx) (rpKernel_int hs hd (by decide))
  rw [rpPoint_im]
  positivity

lemma rpArg_order {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hcross : 0 ≤ w.im * z.re - w.re * z.im) : z.arg ≤ w.arg := by
  have hz' : z ≠ 0 := by intro h; simp [h] at hz
  have hw' : w ≠ 0 := by intro h; simp [h] at hw
  have ha := Complex.arg_nonneg_iff.mpr hz.le
  have hb := Complex.arg_nonneg_iff.mpr hw.le
  have hb' := Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')
  have ha' := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  by_contra! h
  have hsin := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith : z.arg - w.arg < Real.pi)
  rw [Real.sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hz', Complex.cos_arg hw'] at hsin
  have hnz := norm_pos_iff.mpr hz'
  have hnw := norm_pos_iff.mpr hw'
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div] at hsin
  have hs := (div_pos_iff_of_pos_right (mul_pos hnz hnw)).mp hsin
  nlinarith

noncomputable def rpRay (d : ℝ) : ℂ := (↑(Real.exp (-d)) : ℂ) * cubeRootOfUnity

lemma rpRay_split {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    polylog (s + 1) (rpRay d) =
      (↑(rpSeries s d 1) : ℂ) * cubeRootOfUnity +
      (↑(rpSeries s d 2) : ℂ) * cubeRootOfUnity ^ 2 + ↑(rpSeries s d 3) := by
  let a : ℕ → ℂ := fun n => rpRay d ^ (n + 1) / ↑(((n + 1 : ℕ) : ℝ) ^ (s + 1))
  let e : Fin 3 × ℕ ≃ ℕ := (Equiv.prodComm _ _).trans (Nat.divModEquiv 3).symm
  have hw : ‖cubeRootOfUnity‖ = 1 := by
    unfold cubeRootOfUnity
    rw [Complex.norm_exp, Complex.mul_re]
    simp
  have hr : ‖rpRay d‖ ≤ 1 := by
    rw [rpRay, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  have ha : Summable a := by
    apply Summable.of_norm_bounded
      ((summable_nat_add_iff (G := ℝ) 1).2
        (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s + 1)))
    intro n
    dsimp [a]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hr)
  have hinner (i : Fin 3) : (∑' n : ℕ, a (e (i, n))) =
        cubeRootOfUnity ^ ((i : ℕ) + 1) * ↑(rpSeries s d ((i : ℕ) + 1)) := by
    let k : ℕ := (i : ℕ) + 1
    let v : ℕ → ℝ := fun n =>
      Real.exp (-d * (3 * n + k : ℕ)) / ((3 * n + k : ℕ) : ℝ) ^ (s + 1)
    have hv : Summable v := rpSeries_summable hs hd (by dsimp [k]; omega)
    have hv' : Summable (fun n => (↑(v n) : ℂ)) := by
      apply Summable.of_norm_bounded hv
      intro n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by dsimp [v]; positivity)]
    have he (n : ℕ) : a (e (i, n)) = cubeRootOfUnity ^ k * (↑(v n) : ℂ) := by
      have hn : n * 3 + (i : ℕ) + 1 = 3 * n + k := by dsimp [k]; omega
      simp only [a, e, Equiv.trans_apply, Equiv.prodComm_apply, Nat.divModEquiv_symm_apply, Prod.swap,
        hn, rpRay, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, v]
      have hpow : cubeRootOfUnity ^ (3 * n + k) = cubeRootOfUnity ^ k := by
        rw [pow_add, pow_mul, rpCube_pow, one_pow, one_mul]
      rw [hpow, mul_comm (((3 * n + k : ℕ) : ℝ)) (-d), Complex.ofReal_div]
      ring
    simp_rw [he]
    rw [hv'.tsum_mul_left, ← Complex.ofReal_tsum]
    rfl
  change (∑' n, a n) = _
  rw [← e.tsum_eq a]
  change (∑' p, (a ∘ e) p) = _
  rw [(ha.comp_injective e.injective).tsum_prod, tsum_fintype, Fin.sum_univ_three]
  simp only [Function.comp_apply, hinner, Fin.val_zero, Fin.val_one]
  change cubeRootOfUnity ^ 1 * ↑(rpSeries s d 1) +
    cubeRootOfUnity ^ 2 * ↑(rpSeries s d 2) +
    cubeRootOfUnity ^ 3 * ↑(rpSeries s d 3) = _
  rw [pow_one, rpCube_pow, one_mul]
  ring

lemma rpRay_three {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    polylog (s + 1) (rpRay d ^ 3) =
       (↑((3 : ℝ) ^ (s + 1) * rpSeries s d 3) : ℂ) := by
  unfold rpRay polylog rpSeries
  rw [mul_pow, rpCube_pow, mul_one, ← Complex.ofReal_pow,
    ← (rpSeries_summable hs hd (by decide : 0 < 3)).tsum_mul_left, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  have hn : 3 * n + 3 = 3 * (n + 1) := by omega
  rw [← Complex.ofReal_pow, ← Complex.ofReal_div]
  congr 1
  simp only [hn, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity),
    ← pow_mul, ← Real.exp_nat_mul]
  have he : (↑(3 * (n + 1) : ℕ) : ℝ) * -d = -d * (3 * ↑(n + 1 : ℕ)) := by
    push_cast
    ring
  rw [he]
  have h3 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (s + 1)).ne'
  field_simp
  rfl

lemma rpRay_factor {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    polylog (s + 1) (rpRay d) = (↑(rpSeries s d 3) : ℂ) * rpPoint s d := by
  rw [rpRay_split hs hd, rpPoint, rpMass_U_series hs hd, rpMass_B_series hs hd,
    rpKernel_integral hs hd (by decide : 0 < 3), rpCube_square]
  have hg := (Real.Gamma_pos_of_pos (by linarith : 0 < s + 1)).ne'
  rw [mul_div_mul_left _ _ hg, mul_div_mul_left _ _ hg]
  have h3 := (rpSeries_pos hs hd (by decide : 0 < 3)).ne'
  push_cast
  field_simp [show (↑(rpSeries s d 3) : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr h3]
  ring

lemma rpScaled_re {C a : ℝ} (hC : 0 < C) (z : ℂ) :
    (((↑C : ℂ) * z) ^ (↑a : ℂ)).re = C ^ a * (z ^ (↑a : ℂ)).re := by
  rw [Complex.cpow_ofReal_re, Complex.cpow_ofReal_re, Complex.arg_real_mul _ hC,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC,
    Real.mul_rpow hC.le (norm_nonneg _), mul_assoc]

lemma rpRoot_eval {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    rootPolylog 1 (rpRay d) s =
      rpSeries s d 3 ^ (1 / (s + 1)) * ((rpPoint s d) ^ (↑(1 / (s + 1)) : ℂ)).re ∧
    rootPolylog 3 (rpRay d) s = rpSeries s d 3 ^ (1 / (s + 1)) := by
  have h3 := rpSeries_pos hs hd (by decide : 0 < 3)
  constructor
  · unfold rootPolylog
    rw [pow_one, rpRay_factor hs hd]
    norm_num only [Nat.cast_one, div_one, one_mul]
    exact rpScaled_re h3 _
  · unfold rootPolylog
    rw [rpRay_three hs hd]
    change 1 / (3 : ℝ) *
      (((↑((3 : ℝ) ^ (s + 1) * rpSeries s d 3) : ℂ)) ^ (↑(1 / (s + 1)) : ℂ)).re = _
    rw [← Complex.ofReal_cpow (by positivity), Complex.ofReal_re,
      Real.mul_rpow (by positivity) h3.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      mul_one_div_cancel (by linarith : s + 1 ≠ 0), Real.rpow_one]
    ring
lemma rpPoint_arg {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    (rpPoint s d).arg =
      (cubeRootOfUnity - (↑(rpMass s d rpB / rpMass s d rpU) : ℂ)).arg := by
  have hu := rpMass_pos hd (fun _ hx => rpU_pos hx) (rpMass_UBV hs hd).1
  have hk := rpMass_pos hd (fun _ hx => rpKernel_pos 3 hx) (rpKernel_int hs hd (by decide))
  rw [← Complex.arg_real_mul
    (cubeRootOfUnity - (↑(rpMass s d rpB / rpMass s d rpU) : ℂ)) (div_pos hu hk)]
  congr 1
  have he : rpMass s d rpU / rpMass s d (rpKernel 3) * (rpMass s d rpB / rpMass s d rpU) =
      rpMass s d rpB / rpMass s d (rpKernel 3) := by
    field_simp
  rw [mul_sub, ← Complex.ofReal_mul, he, rpPoint]

lemma rpPoint_compare {c s d : ℝ} (hc : 0 < c) (hcs : c < s) (hd : 0 < d) :
    ‖rpPoint c 0‖ < ‖rpPoint s d‖ ∧ (rpPoint s d).arg ≤ (rpPoint c 0).arg := by
  have hs := hc.trans hcs
  have ⟨hu, hv, hq⟩ := rpMass_compare hc hcs hd
  have hK : 0 < Real.sqrt 3 / 2 := by positivity
  have him₀ := rpPoint_im_pos hc le_rfl
  have him₁ := rpPoint_im_pos hs hd.le
  have hre₀ := rpPoint_re_neg hc le_rfl
  have hre₁ := rpPoint_re_neg hs hd.le
  constructor
  · have him : (rpPoint c 0).im < (rpPoint s d).im := by
      rw [rpPoint_im, rpPoint_im]
      exact mul_lt_mul_of_pos_right hu hK
    have hre : (rpPoint s d).re < (rpPoint c 0).re := by
      rw [rpPoint_re hs hd.le, rpPoint_re hc le_rfl]
      linarith
    have hsq : ‖rpPoint c 0‖ ^ 2 < ‖rpPoint s d‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have h₁ := mul_pos (sub_pos.mpr him) (add_pos him₁ him₀)
      have h₂ := mul_pos (sub_pos.mpr hre) (neg_pos.mpr (add_neg hre₁ hre₀))
      nlinarith
    nlinarith [norm_nonneg (rpPoint c 0), norm_nonneg (rpPoint s d)]
  · rw [rpPoint_arg hs hd.le, rpPoint_arg hc le_rfl]
    apply rpArg_order
    · simp [rpCube_im, hK]
    · simp [rpCube_im, hK]
    · simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re,
        Complex.ofReal_re, rpCube_re, rpCube_im]
      nlinarith [mul_pos (sub_pos.mpr hq) hK]

lemma rpCos_concave : ConcaveOn ℝ (Icc 0 (Real.pi / 2)) Real.cos := by
  have he : deriv Real.cos = -Real.sin := funext fun _ => Real.deriv_cos
  apply concaveOn_of_deriv2_nonpos (convex_Icc 0 _) Real.continuous_cos.continuousOn
    Real.differentiable_cos.differentiableOn
  · rw [he]
    exact Real.differentiable_sin.neg.differentiableOn
  · intro x hx
    have hx' := interior_subset hx
    change deriv (deriv Real.cos) x ≤ 0
    rw [he, deriv.neg', Real.deriv_sin]
    exact neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hx'.1], hx'.2⟩)

-- Cosine concavity controls the real part as the root exponent decreases.
lemma rpPower_compare {z w : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hz : 0 < z.im) (hw : 0 < w.im) (hn : ‖w‖ < ‖z‖) (harg : z.arg ≤ w.arg)
    (hroot : (w ^ (↑b : ℂ)).re = 1) : 1 < (z ^ (↑a : ℂ)).re := by
  have hb' := ha.trans_le hab
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h; simp [h] at hw)
  have hz' := hw'.trans hn
  have haw := Complex.arg_nonneg_iff.mpr hw.le
  have haz := Complex.arg_nonneg_iff.mpr hz.le
  have hwa : 0 ≤ w.arg * b := mul_nonneg haw hb'.le
  have hwπ : w.arg * b ≤ Real.pi :=
    (mul_le_of_le_one_right haw hb).trans (Complex.arg_le_pi w)
  rw [Complex.cpow_ofReal_re] at hroot ⊢
  have hcos : 0 < Real.cos (w.arg * b) := by
    apply pos_of_mul_pos_right (show 0 < ‖w‖ ^ b * Real.cos (w.arg * b) by rw [hroot]; norm_num)
    exact Real.rpow_nonneg hw'.le _
  have hθ : w.arg * b ∈ Icc 0 (Real.pi / 2) := by
    refine ⟨hwa, le_of_not_gt fun h => ?_⟩
    exact hcos.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith [Real.pi_pos]))
  let t := a / b
  have ht : 0 < t := div_pos ha hb'
  have ht₁ : t ≤ 1 := (div_le_one hb').2 hab
  have ht₂ : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hzero : (0 : ℝ) ∈ Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hconc := rpCos_concave.2 hθ hzero ht.le ht₂ (by ring : t + (1 - t) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.cos_zero, mul_one] at hconc
  have hgeom := Real.geom_mean_le_arith_mean2_weighted ht.le ht₂ hcos.le zero_le_one
    (by ring : t + (1 - t) = 1)
  simp only [Real.one_rpow, mul_one] at hgeom
  have ht' : b * t = a := by dsimp [t]; field_simp
  have hwα : t * (w.arg * b) = w.arg * a := by
    rw [show t * (w.arg * b) = w.arg * (b * t) by ring, ht']
  rw [hwα] at hconc
  have hargs : z.arg * a ≤ w.arg * a := mul_le_mul_of_nonneg_right harg ha.le
  have hwa' : w.arg * a ≤ Real.pi := (mul_le_mul_of_nonneg_left hab haw).trans hwπ
  have hmono := Real.strictAntiOn_cos.antitoneOn
    (show z.arg * a ∈ Icc 0 Real.pi from ⟨mul_nonneg haz ha.le, hargs.trans hwa'⟩)
    (show w.arg * a ∈ Icc 0 Real.pi from ⟨mul_nonneg haw ha.le, hwa'⟩) hargs
  have hcos' := hgeom.trans (hconc.trans hmono)
  have hpow := congrArg (fun x : ℝ => x ^ t) hroot
  change (‖w‖ ^ b * Real.cos (w.arg * b)) ^ t = (1 : ℝ) ^ t at hpow
  rw [Real.mul_rpow (Real.rpow_nonneg hw'.le b) hcos.le,
    ← Real.rpow_mul hw'.le, ht', Real.one_rpow] at hpow
  calc
    1 = ‖w‖ ^ a * Real.cos (w.arg * b) ^ t := hpow.symm
    _ ≤ ‖w‖ ^ a * Real.cos (z.arg * a) :=
      mul_le_mul_of_nonneg_left hcos' (Real.rpow_nonneg hw'.le _)
    _ < ‖z‖ ^ a * Real.cos (z.arg * a) :=
      mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hw'.le hn ha)
        ((Real.rpow_pos_of_pos hcos _).trans_le hcos')

theorem OMA.solution : type_of% @OMA.S_mo_218158.main := by
  intro c hc s hs r hr
  have hc' := hc.1
  have hs' := hc'.trans hs
  have hr' : 0 < r := hr.1
  have hd : 0 < -Real.log r := by
    exact neg_pos.mpr (Real.log_neg hr' hr.2)
  have hunit : rpRay 0 = cubeRootOfUnity := by simp [rpRay]
  have hcube : cubeRootOfUnity ^ 3 = (1 : ℂ) ^ 3 := by simp [rpCube_pow]
  have h3unit : rootPolylog 3 cubeRootOfUnity c = rootPolylog 3 1 c := by
    unfold rootPolylog
    rw [hcube]
  have ⟨hc₁, hc₃⟩ := rpRoot_eval hc' (d := 0) le_rfl
  have hc₃pos : 0 < rpSeries c 0 3 ^ (1 / (c + 1)) :=
    Real.rpow_pos_of_pos (rpSeries_pos hc' le_rfl (by decide)) _
  rw [hunit] at hc₁ hc₃
  have h0 := hc.2.1
  rw [← h3unit, hc₁, hc₃] at h0
  have hone : ((rpPoint c 0) ^ (↑(1 / (c + 1)) : ℂ)).re = 1 := by
    apply mul_left_cancel₀ hc₃pos.ne'
    simpa only [mul_one] using h0
  have ⟨hn, ha⟩ := rpPoint_compare hc' hs hd
  have hcmp := rpPower_compare (z := rpPoint s (-Real.log r)) (w := rpPoint c 0)
    (a := 1 / (s + 1)) (b := 1 / (c + 1))
    (by positivity) (one_div_le_one_div_of_le (by positivity) (by linarith))
    ((div_le_iff₀ (by positivity : 0 < c + 1)).2 (by linarith))
    (rpPoint_im_pos hs' hd.le) (rpPoint_im_pos hc' le_rfl) hn ha hone
  have hray : rpRay (-Real.log r) = (r : ℂ) * cubeRootOfUnity := by
    simp [rpRay, Real.exp_log hr']
  rw [← hray, (rpRoot_eval hs' hd.le).1, (rpRoot_eval hs' hd.le).2]
  simpa only [mul_one] using
    (mul_lt_mul_of_pos_left hcmp (Real.rpow_pos_of_pos (rpSeries_pos hs' hd.le (by decide)) _))
