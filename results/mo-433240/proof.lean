-- sprint: S123
-- model: gpt-6.2-sol
import OMAStatements.S_mo_433240

-- Chart and smooth bootstrap development builds on the prior S113 worker proof.
-- The scalar secant lemma comes from the same attempt.


open Set Filter
open scoped ContDiff Topology

lemma pseudoIso_secant_upper {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hmid : ∀ x ∈ Ioo a b, ∀ δ > 0, ∃ t ∈ Ioo 0 δ,
      2 * f x < f (x + t) + f (x - t)) :
    ∀ x ∈ Icc a b, f x ≤ f a + (x - a) / (b - a) * (f b - f a) := by
  let l := fun x : ℝ => f a + (x - a) / (b - a) * (f b - f a)
  let g := fun x : ℝ => f x - l x
  have hl : Continuous l := by dsimp [l]; fun_prop
  have hg : ContinuousOn g (Icc a b) := hc.sub hl.continuousOn
  have ha : g a = 0 := by simp [g, l]
  have hb : g b = 0 := by
    dsimp [g, l]
    rw [div_self (sub_ne_zero.mpr hab.ne')]
    ring
  intro x hx
  change f x ≤ l x
  by_contra! hbad
  have hpos : 0 < g x := sub_pos.mpr hbad
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hg
  have hgy : 0 < g y := hpos.trans_le (hmax hx)
  have hya : a < y := lt_of_le_of_ne hy.1 (by rintro rfl; rw [ha] at hgy; exact lt_irrefl _ hgy)
  have hyb : y < b := lt_of_le_of_ne hy.2 (by rintro rfl; rw [hb] at hgy; exact lt_irrefl _ hgy)
  obtain ⟨t, ht, h⟩ := hmid y ⟨hya, hyb⟩ (min (y - a) (b - y))
    (lt_min (sub_pos.mpr hya) (sub_pos.mpr hyb))
  have ht₁ := ht.2.trans_le (min_le_left (y - a) (b - y))
  have ht₂ := ht.2.trans_le (min_le_right (y - a) (b - y))
  have ht₀ := ht.1
  have hp := hmax (show y + t ∈ Icc a b from ⟨by linarith, by linarith⟩)
  have hm := hmax (show y - t ∈ Icc a b from ⟨by linarith, by linarith⟩)
  have hlmid : l (y + t) + l (y - t) = 2 * l y := by dsimp [l]; ring
  change f (y + t) - l (y + t) ≤ f y - l y at hp
  change f (y - t) - l (y - t) ≤ f y - l y at hm
  linarith

open scoped RealInnerProductSpace

private lemma secant_taylor_lower {φ : ℝ → ℝ} {a b k φ' : ℝ} (hab : a < b)
    (hc : ContinuousOn φ (Icc a b)) (hd : HasDerivAt φ φ' a)
    (hmid : ∀ x ∈ Ioo a b, ∀ δ > 0, ∃ t ∈ Ioo 0 δ,
      -k * t ^ 2 < φ (x + t) + φ (x - t) - 2 * φ x) :
    φ' * (b - a) ≤ φ b - φ a + k / 2 * (b - a) ^ 2 := by
  let ψ := fun x => φ x + k / 2 * (x - a) ^ 2
  have hψc : ContinuousOn ψ (Icc a b) := hc.add (by fun_prop)
  have hp : HasDerivAt (fun x : ℝ => k / 2 * (x - a) ^ 2) 0 a := by
    simpa using (((hasDerivAt_id a).sub_const a).pow 2).const_mul (k / 2)
  have hdψ : HasDerivAt ψ φ' a := by simpa [ψ] using hd.fun_add hp
  have hsec := pseudoIso_secant_upper hab hψc (fun x hx δ hδ => by
    obtain ⟨t, ht, h⟩ := hmid x hx δ hδ
    exact ⟨t, ht, by dsimp [ψ]; linarith only [h, show
      k / 2 * (x + t - a) ^ 2 + k / 2 * (x - t - a) ^ 2 -
        2 * (k / 2 * (x - a) ^ 2) = k * t ^ 2 by ring]⟩)
  have hba := sub_pos.mpr hab
  have ht : Ioc (0 : ℝ) (b - a) ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hba
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (ψ (a + t) - ψ a) ≤ (ψ b - ψ a) / (b - a) := by
    filter_upwards [ht] with t ht
    have H := hsec (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq : a + t - a = t := by ring
    rw [heq] at H
    rw [smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ ht.1]
    rw [div_mul_eq_mul_div, mul_comm (ψ b - ψ a) t, ← div_mul_eq_mul_div]
    linarith
  have hh := (le_div_iff₀ hba).mp (le_of_tendsto hdψ.tendsto_slope_zero_right he)
  simp only [ψ, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hh
  linarith

private lemma secant_taylor_abs {φ : ℝ → ℝ} {k d : ℝ}
    (hc : ContinuousOn φ (Icc 0 1)) (hd : HasDerivAt φ d 0)
    (hmid : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ δ > 0, ∃ t ∈ Ioo 0 δ,
      |φ (x + t) + φ (x - t) - 2 * φ x| < k * t ^ 2) :
    |φ 1 - φ 0 - d| ≤ k / 2 := by
  have h₁ := secant_taylor_lower zero_lt_one hc hd (k := k) (fun x hx δ hδ => by
    obtain ⟨t, ht, h⟩ := hmid x hx δ hδ
    exact ⟨t, ht, by linarith [(abs_lt.mp h).1]⟩)
  have h₂ := secant_taylor_lower zero_lt_one hc.neg hd.neg (k := k) (fun x hx δ hδ => by
    obtain ⟨t, ht, h⟩ := hmid x hx δ hδ
    exact ⟨t, ht, by simp only [Pi.neg_apply]; linarith [(abs_lt.mp h).2]⟩)
  norm_num at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

section Upgrade

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_deriv_sub_of_taylor {f : E → F} {A : E → E →L[ℝ] F} {c : E} {r k : ℝ}
    (hr : 0 < r) (hk : 0 ≤ k)
    (h : ∀ x ∈ Metric.ball c r, ∀ y ∈ Metric.ball c r,
      ‖f y - f x - A x (y - x)‖ ≤ k * ‖y - x‖ ^ 2)
    {y : E} (hy : y ∈ Metric.ball c (r / 2)) :
    ‖A y - A c‖ ≤ 6 * k * ‖y - c‖ := by
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have hyr : y ∈ Metric.ball c r := Metric.ball_subset_ball (by linarith) hy
  by_cases hyc : y = c
  · simp [hyc]
  let d := ‖y - c‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hyc)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let z := y + d • v
  have hzy : z - y = d • v := by dsimp [z]; abel
  have hz : z ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hzc : z - c = (z - y) + (y - c) := by abel
    rw [hzc]
    refine (norm_add_le _ _).trans_lt ?_
    rw [hzy, norm_smul, Real.norm_eq_abs, abs_of_pos hd, hv, mul_one]
    have hh : d < r / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
    change d + d < r
    linarith
  have hzy' : ‖z - y‖ = d := by
    rw [hzy, norm_smul, Real.norm_eq_abs, abs_of_pos hd, hv, mul_one]
  have hzc : ‖z - c‖ ≤ 2 * d := by
    calc
      ‖z - c‖ = ‖(z - y) + (y - c)‖ := by congr 1; abel
      _ ≤ ‖z - y‖ + ‖y - c‖ := norm_add_le _ _
      _ = 2 * d := by rw [hzy']; change d + d = 2 * d; ring
  let R (w q : E) := f q - f w - A w (q - w)
  have hm : d • (A y - A c) v = R c z - (R c y + R y z) := by
    change d • (A y v - A c v) = _
    have he : z - c = (z - y) + (y - c) := by abel
    dsimp [R]
    rw [he, map_add, hzy, map_smul, map_smul, smul_sub]
    abel
  have hl := norm_sub_le (R c z) (R c y + R y z)
  have hua : ‖R c z‖ ≤ k * (2 * d) ^ 2 :=
    (h c hc z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzc 2) hk)
  have hub : ‖R c y‖ ≤ k * d ^ 2 := h c hc y hyr
  have huc : ‖R y z‖ ≤ k * d ^ 2 := by simpa only [R, hzy'] using h y hyr z hz
  rw [← hm, norm_smul, Real.norm_eq_abs, abs_of_pos hd] at hl
  have hnorm := norm_add_le (R c y) (R y z)
  have hh : d * ‖(A y - A c) v‖ ≤ d * (6 * k * d) := by nlinarith only [hl, hua, hub, huc, hnorm]
  exact (mul_le_mul_iff_right₀ hd).mp hh

end Upgrade


section Upgrade

open Asymptotics

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private noncomputable def centralDifference (f : E → Y) (x v : E) (t : ℝ) : Y :=
  (t ^ 2)⁻¹ • (f (x + t • v) + f (x - t • v) - (2 : ℝ) • f x)

private lemma norm_taylor_of_central {f : E → Y} {A : E → E →L[ℝ] Y}
    {J : E → E →L[ℝ] E →L[ℝ] Y} {s : Set E} (hs : Convex ℝ s) {ε : ℝ}
    (hε : 0 < ε) (hA : ∀ x ∈ s, HasFDerivAt f (A x) x)
    (hJ : ∀ x ∈ s, ‖J x‖ < ε)
    (hc : ∀ x ∈ s, ∀ v, Tendsto (centralDifference f x v) (𝓝[>] 0) (𝓝 (J x v v)))
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - A x (y - x)‖ ≤ (ε / 2) * ‖y - x‖ ^ 2 := by
  let v := y - x
  let R := f y - f x - A x v
  change ‖R‖ ≤ (ε / 2) * ‖v‖ ^ 2
  by_cases hR : R = 0
  · simp [hR, mul_nonneg (by positivity : 0 ≤ ε / 2) (sq_nonneg ‖v‖)]
  have hv : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro h
    have heq : y = x := sub_eq_zero.mp h
    apply hR
    simp [R, v, heq]
  let e := ‖R‖⁻¹ • R
  have he : ‖e‖ = 1 := by
    rw [show e = ‖R‖⁻¹ • R from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖R‖⁻¹), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hR)]
  have heR : inner ℝ e R = ‖R‖ := by
    change inner ℝ (‖R‖⁻¹ • R) R = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  let L : Y →L[ℝ] ℝ := innerSL ℝ e
  let ℓ := fun t : ℝ => x + t • v
  let φ := L ∘ f ∘ ℓ
  have hline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ℓ t ∈ s := by
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hsum : 1 - t + t = 1 := by ring
    have heq : ℓ t = (1 - t) • x + t • y := by dsimp [ℓ, v]; module
    rw [heq]
    exact hs hx hy ht' ht.1 hsum
  have hℓ : Continuous ℓ := by dsimp [ℓ]; fun_prop
  have hφ : ContinuousOn φ (Icc 0 1) :=
    let hcf : ContinuousOn f s := fun z hz => (hA z hz).continuousAt.continuousWithinAt
    L.continuous.comp_continuousOn (hcf.comp hℓ.continuousOn hline)
  have hdℓ : HasDerivAt ℓ v 0 := by
    simpa [ℓ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hdf : HasDerivAt (f ∘ ℓ) (A x v) 0 :=
    (hA x hx).comp_hasDerivAt_of_eq 0 hdℓ (by simp [ℓ])
  have hdφ : HasDerivAt φ (L (A x v)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hdf
  have hsφ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (δ : ℝ) (hδ : 0 < δ) :
      ∃ t ∈ Ioo 0 δ,
        |φ (u + t) + φ (u - t) - 2 * φ u| < (ε * ‖v‖ ^ 2) * t ^ 2 := by
    have hzu : ℓ u ∈ s := hline u ⟨hu.1.le, hu.2.le⟩
    have hb : ‖J (ℓ u) v v‖ < ε * ‖v‖ ^ 2 := by
      calc
        ‖J (ℓ u) v v‖ ≤ ‖J (ℓ u) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖J (ℓ u)‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) hv.le
        _ < ε * ‖v‖ ^ 2 := by nlinarith only [mul_lt_mul_of_pos_right (hJ _ hzu) (sq_pos_of_pos hv)]
    have hh := (continuous_norm.tendsto _).comp (hc _ hzu v)
    have hlim : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖centralDifference f (ℓ u) v t‖ < ε * ‖v‖ ^ 2 := hh.eventually (Iio_mem_nhds hb)
    obtain ⟨t, hlt, ht⟩ := (hlim.and (Ioo_mem_nhdsGT hδ)).exists
    refine ⟨t, ht, ?_⟩
    have ha : ℓ (u + t) = ℓ u + t • v := by dsimp [ℓ]; rw [add_smul]; abel
    have hb' : ℓ (u - t) = ℓ u - t • v := by dsimp [ℓ]; rw [sub_smul]; abel
    have heq : L (centralDifference f (ℓ u) v t) =
        (t ^ 2)⁻¹ * (φ (u + t) + φ (u - t) - 2 * φ u) := by
      simp [centralDifference, φ, Function.comp_apply, ha, hb']
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht.1
    have hbound : |L (centralDifference f (ℓ u) v t)| < ε * ‖v‖ ^ 2 := by
      exact (by simpa only [L, innerSL_apply_apply, he, one_mul] using
        abs_real_inner_le_norm e (centralDifference f (ℓ u) v t) :
        |L (centralDifference f (ℓ u) v t)| ≤ ‖centralDifference f (ℓ u) v t‖).trans_lt hlt
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr ht2), ← div_eq_inv_mul, div_lt_iff₀ ht2] at hbound
    exact hbound
  have b := secant_taylor_abs hφ hdφ hsφ
  have h0 : ℓ 0 = x := by simp [ℓ]
  have h1 : ℓ 1 = y := by dsimp [ℓ, v]; simp
  have hR' : φ 1 - φ 0 - L (A x v) = ‖R‖ := by
    simpa only [φ, Function.comp_apply, h0, h1, R, L, innerSL_apply_apply, inner_sub_right] using heR
  rw [hR', abs_of_nonneg (norm_nonneg _)] at b
  convert b using 1 <;> ring

private lemma centralDifference_quadratic (B : E →L[ℝ] E →L[ℝ] Y) (c x v : E) {t : ℝ}
    (ht : t ≠ 0) :
    centralDifference (fun z => (2 : ℝ)⁻¹ • B (z-c) (z-c)) x v t = B v v := by
  have h₁ : x + t • v - c = (x-c) + t • v := by abel
  have h₂ : x - t • v - c = (x-c) - t • v := by abel
  let Q : E → Y := fun z => (2 : ℝ)⁻¹ • B (z-c) (z-c)
  have he : Q (x + t • v) + Q (x - t • v) - (2 : ℝ) • Q x = (t ^ 2) • B v v := by
    simp only [Q, h₁, h₂, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply]
    module
  change (t ^ 2)⁻¹ • (Q (x + t • v) + Q (x - t • v) - (2 : ℝ) • Q x) = _
  rw [he, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht), one_smul]

private theorem contDiffOn_two_of_central {f : E → Y} {J : E → E →L[ℝ] E →L[ℝ] Y}
    {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s) (hJ : ContinuousOn J s)
    (hJs : ∀ x ∈ s, ∀ u v, J x u v = J x v u)
    (hc : ∀ x ∈ s, ∀ v, Tendsto (centralDifference f x v) (𝓝[>] 0) (𝓝 (J x v v))) :
    ContDiffOn ℝ 2 f s := by
  letI : NormedAddCommGroup (E →L[ℝ] Y) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] Y) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] Y) :=
    ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := E →L[ℝ] Y) (σ₁₂ := RingHom.id ℝ)
  have hdf : ∀ x ∈ s, HasFDerivAt f (fderiv ℝ f x) x := fun x hx =>
    ((hf.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hDJ : ∀ c ∈ s, HasFDerivAt (fderiv ℝ f) (J c) c := by
    intro c hcs
    let B := J c
    let p : E → Y := fun z => (2 : ℝ)⁻¹ • B (z-c) (z-c)
    let g := f - p
    let A : E → E →L[ℝ] Y := fun z => fderiv ℝ f z - B (z-c)
    have hdp (z : E) : HasFDerivAt p (B (z-c)) z := by
      have hd : HasFDerivAt (fun z : E => z - c) (ContinuousLinearMap.id ℝ E) z :=
        (hasFDerivAt_id z).sub_const c
      have hb := (B.hasFDerivAt.comp z hd).clm_apply hd
      have heq : (2 : ℝ)⁻¹ • ((B (z-c)).comp (ContinuousLinearMap.id ℝ E) +
          (B.comp (ContinuousLinearMap.id ℝ E)).flip (z-c)) = B (z-c) := by
        apply ContinuousLinearMap.ext
        intro v
        change (2 : ℝ)⁻¹ • (B (z-c) v + B v (z-c)) = B (z-c) v
        rw [show B v (z-c) = B (z-c) v from hJs c hcs v (z-c), ← two_smul ℝ, smul_smul]
        norm_num
      dsimp [p]
      rw [← heq]
      exact hb.const_smul (2 : ℝ)⁻¹
    have hAg (z : E) (hz : z ∈ s) : HasFDerivAt g (A z) z := (hdf z hz).sub (hdp z)
    have hJg (z : E) (hz : z ∈ s) (v : E) :
        Tendsto (centralDifference g z v) (𝓝[>] 0) (𝓝 ((J z - B) v v)) := by
      have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≠ 0 :=
        mem_of_superset self_mem_nhdsWithin fun _ (ht : _ ∈ Ioi (0 : ℝ)) => ht.ne'
      have hp : Tendsto (centralDifference p z v) (𝓝[>] 0) (𝓝 (B v v)) :=
        tendsto_const_nhds.congr' (ht.mono fun t ht => (centralDifference_quadratic B c z v ht).symm)
      simpa only [ContinuousLinearMap.sub_apply] using ((hc z hz v).sub hp).congr (fun t => by
        simp only [g, Pi.sub_apply, centralDifference]; module)
    have hA0 : A c = fderiv ℝ f c := by simp [A]
    apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    have hJc : ContinuousAt (fun z => J z - B) c :=
      ((hJ c hcs).continuousAt (hs.mem_nhds hcs)).sub continuousAt_const
    have hs' : ∀ᶠ z in 𝓝 c, z ∈ s := hs.mem_nhds hcs
    have hbε : ‖J c - B‖ < ε / 3 := by
      rw [show J c = B from rfl, sub_self]
      have hz : ‖(0 : E →L[ℝ] E →L[ℝ] Y)‖ = 0 := ContinuousLinearMap.opNorm_zero
      rw [hz]
      positivity
    have hcont : ContinuousAt (fun z => ‖J z - B‖) c := hJc.norm
    have hsmall : ∀ᶠ z in 𝓝 c, ‖J z - B‖ < ε / 3 := hcont.eventually (Iio_mem_nhds hbε)
    have hh : ∀ᶠ z in 𝓝 c, z ∈ s ∧ ‖J z - B‖ < ε / 3 := hs'.and hsmall
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hh
    filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < r / 2 by positivity)] with t ht
    have hct : c + t ∈ Metric.ball c (r / 2) := by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using ht
    have hh' (x : E) (hx : x ∈ Metric.ball c r) (y : E) (hy : y ∈ Metric.ball c r) :=
      norm_taylor_of_central (convex_ball c r) (by positivity : 0 < ε / 3)
        (fun z hz => hAg z (hball hz).1) (fun z hz => (hball hz).2)
        (fun z hz => hJg z (hball hz).1) hx hy
    have hh'' := norm_deriv_sub_of_taylor hr (by positivity : 0 ≤ ε / 3 / 2) hh' hct
    have heq : A (c + t) - A c = fderiv ℝ f (c + t) - fderiv ℝ f c - J c t := by
      rw [hA0]
      dsimp [A, B]
      rw [add_sub_cancel_left]
      abel
    simpa only [heq, add_sub_cancel_left, show (6 : ℝ) * (ε / 3 / 2) = ε by ring] using hh''
  have hD : ContDiffOn ℝ 1 (fderiv ℝ f) s := by
    change ContDiffOn ℝ (0 + 1) (fderiv ℝ f) s
    refine (contDiffOn_succ_iff_fderivWithin hs.uniqueDiffOn).mpr ⟨?_, by simp, ?_⟩
    · exact fun z hz => (hDJ z hz).differentiableAt.differentiableWithinAt
    · exact contDiffOn_zero.mpr (hJ.congr fun z hz =>
        (hDJ z hz).hasFDerivWithinAt.fderivWithin (hs.uniqueDiffOn z hz))
  change ContDiffOn ℝ (1 + 1) f s
  exact (contDiffOn_succ_iff_fderivWithin hs.uniqueDiffOn).mpr
    ⟨hf.differentiableOn one_ne_zero, by simp,
      hD.congr fun z hz => fderivWithin_of_mem_nhds (hs.mem_nhds hz)⟩

end Upgrade


open Set Filter Asymptotics
open scoped ContDiff Topology RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def mixed (K : E →L[ℝ] E) (F : E → E) (x : E) : E :=
  (2 : ℝ)⁻¹ • (x + F x + K (F x - x))

private lemma mixed_zero {K : E →L[ℝ] E} {F : E → E} (h : F 0 = 0) :
    mixed K F 0 = 0 := by simp [mixed, h]

private lemma mixed_deriv_id {K : E →L[ℝ] E} {F : E → E}
    (h : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0) :
    HasFDerivAt (mixed K F) (ContinuousLinearMap.id ℝ E) 0 := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) (0 : E)
  have hh := (hi.fun_add h).fun_add (K.hasFDerivAt.comp 0 (h.fun_sub hi))
  have he : (2 : ℝ)⁻¹ • ((ContinuousLinearMap.id ℝ E + ContinuousLinearMap.id ℝ E) +
      K.comp (ContinuousLinearMap.id ℝ E - ContinuousLinearMap.id ℝ E)) =
      ContinuousLinearMap.id ℝ E := by
    rw [sub_self, ContinuousLinearMap.comp_zero, add_zero, ← two_smul ℝ, smul_smul]
    norm_num
  rw [← he]
  exact hh.const_smul _

private lemma mixed_central (K : E →L[ℝ] E) (F : E → E) (a : E) :
    mixed K F a + mixed K F (-a) = (2 : ℝ)⁻¹ • (F a + F (-a) + K (F a + F (-a))) := by
  simp only [mixed, map_sub, map_add, map_neg]
  module

private lemma pairing_chord {P Q : E → E} {a w : E} {e : ℝ}
    (ha : |‖P a‖^2 - ‖Q a‖^2| ≤ e) (hw : |‖P w‖^2 - ‖Q w‖^2| ≤ e)
    (haw : |‖P a - P w‖^2 - ‖Q a - Q w‖^2| ≤ e) :
    |inner ℝ (P a) (P w) - inner ℝ (Q a) (Q w)| ≤ 3 * e / 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real] at haw
  rw [abs_le] at ha hw haw ⊢
  constructor <;> linarith

private lemma mixed_anchor_bound (K : E ≃L[ℝ] E) (F : E → E) (a w : E)
    (e : ℝ) (h0 : F 0 = 0)
    (hchord : ∀ x ∈ ({0, a, -a, w} : Set E), ∀ y ∈ ({0, a, -a, w} : Set E),
      |‖mixed K F x - mixed K F y‖^2 - ‖mixed (-(K : E →L[ℝ] E)) F x -
        mixed (-(K : E →L[ℝ] E)) F y‖^2| ≤ e) :
    |inner ℝ (mixed K F a + mixed K F (-a)) (mixed K F w) -
      inner ℝ (mixed (-(K : E →L[ℝ] E)) F a + mixed (-(K : E →L[ℝ] E)) F (-a))
        (mixed (-(K : E →L[ℝ] E)) F w)| ≤ 3 * e := by
  let P := mixed (K : E →L[ℝ] E) F
  let Q := mixed (-(K : E →L[ℝ] E)) F
  have hp0 : P 0 = 0 := mixed_zero h0
  have hq0 : Q 0 = 0 := mixed_zero h0
  have zmem : (0 : E) ∈ ({0, a, -a, w} : Set E) := by simp
  have amem : a ∈ ({0, a, -a, w} : Set E) := by simp
  have namem : -a ∈ ({0, a, -a, w} : Set E) := by simp
  have wmem : w ∈ ({0, a, -a, w} : Set E) := by simp
  have hn x (hx : x ∈ ({0, a, -a, w} : Set E)) : |‖P x‖^2 - ‖Q x‖^2| ≤ e := by
    have H := hchord x hx 0 zmem
    change |‖P x - P 0‖^2 - ‖Q x - Q 0‖^2| ≤ e at H
    simpa only [hp0, hq0, sub_zero] using H
  have H := pairing_chord (hn a amem) (hn w wmem) (hchord a amem w wmem)
  have H' := pairing_chord (hn (-a) namem) (hn w wmem) (hchord (-a) namem w wmem)
  change |inner ℝ (P a + P (-a)) (P w) - inner ℝ (Q a + Q (-a)) (Q w)| ≤ _
  rw [inner_add_left, inner_add_left]
  rw [abs_le] at H H' ⊢
  constructor <;> linarith

private theorem mixed_central_limit {F : E → E} (K : E ≃L[ℝ] E)
    (hf0 : F 0 = 0) (hf : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0)
    (hchord : ∀ ε > 0, ∃ d > 0, ∀ r ∈ Ioo (0 : ℝ) d,
      ∀ a ∈ Metric.closedBall (0 : E) r, ∀ b ∈ Metric.closedBall (0 : E) r,
        |‖mixed K F a - mixed K F b‖^2 - ‖mixed (-(K : E →L[ℝ] E)) F a -
          mixed (-(K : E →L[ℝ] E)) F b‖^2| ≤ ε * r ^ 3)
    (v : E) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (F (t • v) + F (-(t • v)))) (𝓝[>] 0) (𝓝 0) := by
  let P := mixed (K : E →L[ℝ] E) F
  let Q := mixed (-(K : E →L[ℝ] E)) F
  let C := 1 + ‖(K : E →L[ℝ] E)‖
  let D := 1 + ‖(K.symm : E →L[ℝ] E)‖
  let V := 1 + ‖v‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  let δ := (4 * C * D)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : 2 * C * δ * D = 1 / 2 := by dsimp [δ]; field_simp; ring
  have hP := (hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (mixed_deriv_id (K := (K : E →L[ℝ] E)) hf)).bound hδ
  have hQ := (hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (mixed_deriv_id (K := -(K : E →L[ℝ] E)) hf)).bound hδ
  have hnear : ∀ᶠ z : E in 𝓝 0,
      ‖P z - z‖ ≤ δ * ‖z‖ ∧ ‖Q z - z‖ ≤ δ * ‖z‖ := by
    simpa only [zero_add, mixed_zero hf0, zero_sub, sub_zero, ContinuousLinearMap.id_apply] using hP.and hQ
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp hnear
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (12 * D * V ^ 2)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨d, hd, hc⟩ := hchord η hη
  have hs' : 0 < min s d / V := by positivity
  filter_upwards [Ioo_mem_nhdsGT hs'] with t ht
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (t ^ 2)⁻¹)]
  let r := t * V
  have hr : 0 < r := mul_pos ht.1 hV
  have hrsd : r < min s d := (lt_div_iff₀ hV).mp ht.2
  let a := t • v
  let X := F a + F (-a)
  let U := P a + P (-a)
  let W := Q a + Q (-a)
  change (t ^ 2)⁻¹ * ‖X‖ < ε
  by_cases hX : X = 0
  · simp [hX, hε]
  have hKX : 0 < ‖K X‖ := norm_pos_iff.mpr (fun h => hX (K.injective (h.trans K.map_zero.symm)))
  have hXK : ‖X‖ ≤ D * ‖K X‖ := by
    calc
      ‖X‖ = ‖K.symm (K X)‖ := by rw [K.symm_apply_apply]
      _ ≤ ‖(K.symm : E →L[ℝ] E)‖ * ‖K X‖ := ContinuousLinearMap.le_opNorm (K.symm : E →L[ℝ] E) (K X)
      _ ≤ D * ‖K X‖ := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hKX.le
  have hUform : U = (2 : ℝ)⁻¹ • (X + K X) := mixed_central _ _ _
  have hWform : W = (2 : ℝ)⁻¹ • (X - K X) := by
    have he := mixed_central (-(K : E →L[ℝ] E)) F a
    change W = (2 : ℝ)⁻¹ • (X + (-(K : E →L[ℝ] E)) X) at he
    rw [ContinuousLinearMap.neg_apply] at he
    change W = (2 : ℝ)⁻¹ • (X - (K : E →L[ℝ] E) X)
    simpa only [sub_eq_add_neg] using he
  have hUW : U - W = K X := by rw [hUform, hWform]; module
  have hUV : ‖U‖ ≤ C * ‖X‖ := by
    rw [hUform, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    calc
      _ ≤ (2 : ℝ)⁻¹ * (‖X‖ + ‖K X‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ C * ‖X‖ := by
        have he : ‖K X‖ ≤ ‖(K : E →L[ℝ] E)‖ * ‖X‖ := ContinuousLinearMap.le_opNorm (K : E →L[ℝ] E) X
        dsimp [C]
        nlinarith only [he, norm_nonneg X, norm_nonneg (K X)]
  have hWV : ‖W‖ ≤ C * ‖X‖ := by
    rw [hWform, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    calc
      _ ≤ (2 : ℝ)⁻¹ * (‖X‖ + ‖K X‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ ≤ C * ‖X‖ := by
        have he : ‖K X‖ ≤ ‖(K : E →L[ℝ] E)‖ * ‖X‖ := ContinuousLinearMap.le_opNorm (K : E →L[ℝ] E) X
        dsimp [C]
        nlinarith only [he, norm_nonneg X, norm_nonneg (K X)]
  let w := (r / ‖K X‖) • K X
  have hwn : ‖w‖ = r := by
    rw [show w = (r / ‖K X‖) • K X from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hKX), div_mul_cancel₀ _ hKX.ne']
  have hiw : inner ℝ (K X) w = r * ‖K X‖ := by
    rw [show w = (r / ‖K X‖) • K X from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hwm : w ∈ Metric.ball (0 : E) s := by
    rw [Metric.mem_ball, dist_zero_right, hwn]
    exact hrsd.trans_le (min_le_left _ _)
  have hgeom x (hx : x ∈ ({(0 : E), a, -a, w} : Set E)) : x ∈ Metric.closedBall (0 : E) r := by
    have ha : ‖a‖ ≤ r := by
      dsimp [a, r, V]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      exact mul_le_mul_of_nonneg_left (by linarith) ht.1.le
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Metric.mem_closedBall_self hr.le
    · simpa only [Metric.mem_closedBall, dist_zero_right] using ha
    · simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using ha
    · simpa only [Metric.mem_closedBall, dist_zero_right, hwn] using le_rfl (a := r)
  have hpw := (hball hwm).1
  have hqw := (hball hwm).2
  have hbase := mixed_anchor_bound K F a w (η * r^3) hf0 (fun x hx y hy =>
    hc r ⟨hr, hrsd.trans_le (min_le_right _ _)⟩ x (hgeom x hx) y (hgeom y hy))
  change |inner ℝ U (P w) - inner ℝ W (Q w)| ≤ 3 * (η * r^3) at hbase
  have herror : inner ℝ U (P w) - inner ℝ W (Q w) =
      r * ‖K X‖ + inner ℝ U (P w - w) - inner ℝ W (Q w - w) := by
    have he := hiw
    rw [← hUW, inner_sub_left, hUW] at he
    rw [inner_sub_right, inner_sub_right]
    linarith
  have eP := (abs_real_inner_le_norm U (P w - w)).trans
    (mul_le_mul hUV (by simpa only [hwn] using hpw) (norm_nonneg _) (by positivity))
  have eQ := (abs_real_inner_le_norm W (Q w - w)).trans
    (mul_le_mul hWV (by simpa only [hwn] using hqw) (norm_nonneg _) (by positivity))
  rw [herror, abs_le] at hbase
  rw [abs_le] at eP eQ
  have hbound : r * ‖K X‖ ≤ 3 * η * r ^ 3 + 2 * (C * ‖X‖ * (δ * r)) := by
    linarith only [hbase.2, eP.1, eQ.2]
  have habs : 2 * (C * ‖X‖ * (δ * r)) ≤ r * ‖K X‖ / 2 := by
    calc
      _ ≤ 2 * C * δ * r * (D * ‖K X‖) := by
        have hh := mul_le_mul_of_nonneg_left hXK (show 0 ≤ 2 * C * δ * r by positivity)
        nlinarith only [hh]
      _ = r * ‖K X‖ / 2 := by linear_combination r * ‖K X‖ * hδ'
  have hKbound : ‖K X‖ ≤ 6 * η * r^2 := by
    apply (mul_le_mul_iff_right₀ hr).mp
    nlinarith only [hbound, habs]
  have hXbound : ‖X‖ ≤ D * (6 * η * r^2) := hXK.trans
    (mul_le_mul_of_nonneg_left hKbound hD.le)
  have htal : D * (6 * η * r^2) = ε / 2 * t ^ 2 := by dsimp [η, r]; field_simp; ring
  rw [htal] at hXbound
  rw [← div_eq_inv_mul, div_lt_iff₀ (sq_pos_of_pos ht.1)]
  exact hXbound.trans_lt (by nlinarith only [mul_pos (by linarith : 0 < ε / 2) (sq_pos_of_pos ht.1)])

end


open Set Filter Asymptotics
open scoped ContDiff Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma close_to_id_bound {P : E → E} (hP0 : P 0 = 0)
    (hP : HasFDerivAt P (ContinuousLinearMap.id ℝ E) 0) :
    ∀ᶠ x in 𝓝 0, ‖P x‖ ≤ 2 * ‖x‖ := by
  have h := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hP).bound zero_lt_one
  filter_upwards [h] with x hx
  simp only [zero_add, hP0, sub_zero, ContinuousLinearMap.id_apply, one_mul] at hx
  calc
    ‖P x‖ = ‖(P x - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖P x - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ 2 * ‖x‖ := by linarith

private lemma forward_chord {P Q : E → E} (hP0 : P 0 = 0)
    (hP : HasFDerivAt P (ContinuousLinearMap.id ℝ E) 0)
    (hPc : ContDiffAt ℝ 1 P 0) (hQc : ContDiffAt ℝ 1 Q 0)
    {η : ℝ} (hη : 0 ≤ η)
    (hmetric : ∀ᶠ x in 𝓝 0, ∀ u,
      ‖fderiv ℝ Q x u‖^2 - ‖fderiv ℝ P x u‖^2 ≤ η * ‖x‖ * ‖u‖^2) :
    ∃ d > 0, ∀ r ∈ Ioo (0 : ℝ) d, ∀ a ∈ Metric.closedBall (0 : E) r,
      ∀ b ∈ Metric.closedBall (0 : E) r,
      ‖Q b - Q a‖ ≤ (1 + 16 * η * r) * ‖P b - P a‖ := by
  let I := ContinuousLinearEquiv.refl ℝ E
  have hdP : HasFDerivAt P (I : E →L[ℝ] E) 0 := hP
  let p := hPc.toOpenPartialHomeomorph P hdP one_ne_zero
  let S := (p.symm : E → E)
  have hs : (0 : E) ∈ p.source := hPc.mem_toOpenPartialHomeomorph_source hdP one_ne_zero
  have ht : (0 : E) ∈ p.target := hP0 ▸ hPc.image_mem_toOpenPartialHomeomorph_target hdP one_ne_zero
  have hS0 : S 0 = 0 := by
    change p.symm 0 = 0
    simpa only [show p 0 = 0 from hP0] using p.left_inv hs
  have hS : HasFDerivAt S (ContinuousLinearMap.id ℝ E) 0 := by
    apply p.hasFDerivAt_symm (f' := I) ht
    rw [show p.symm 0 = 0 from hS0]
    exact hdP
  have hSc : ContDiffAt ℝ 1 S 0 :=
    hP0 ▸ hPc.to_localInverse hdP one_ne_zero
  have hPdiff := (hPc.eventually (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mono
    (fun z hz => hz.differentiableAt one_ne_zero)
  have hQdiff := (hQc.eventually (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mono
    (fun z hz => hz.differentiableAt one_ne_zero)
  have hSdiff := (hSc.eventually (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mono
    (fun z hz => hz.differentiableAt one_ne_zero)
  have hSb : ∀ᶠ z in 𝓝 (0 : E), ‖fderiv ℝ S z‖ ≤ 2 := by
    have hb : ‖fderiv ℝ S 0‖ < 2 := by
      rw [hS.fderiv]
      exact lt_of_le_of_lt (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)) (by norm_num)
    exact ((hSc.continuousAt_fderiv one_ne_zero).norm.eventually (Iio_mem_nhds hb)).mono
      (fun z hz => le_of_lt hz)
  have hSloc : Tendsto S (𝓝 0) (𝓝 0) := by
    have h : Tendsto S (𝓝 0) (𝓝 (S 0)) := hS.continuousAt
    simpa only [hS0] using h
  have hleft : ∀ᶠ z in 𝓝 0, S (P z) = z := p.eventually_left_inverse hs
  have hright : ∀ᶠ z in 𝓝 0, P (S z) = z := p.eventually_right_inverse ht
  have hR : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℝ (Q ∘ S) z ∧
      ‖fderiv ℝ (Q ∘ S) z‖ ≤ 1 + 8 * η * ‖z‖ := by
    filter_upwards [p.open_target.mem_nhds ht, hSdiff, hSb, close_to_id_bound hS0 hS,
      hSloc.eventually (hPdiff.and (hQdiff.and hmetric))] with z hzt hSz hSbz hSn hz
    have hPz := hz.1.hasFDerivAt
    have hQz := hz.2.1.hasFDerivAt
    have hQchain := hQz.comp z hSz.hasFDerivAt
    have hPchain := hPz.comp z hSz.hasFDerivAt
    have hzz : P ∘ S =ᶠ[𝓝 z] fun x => x := p.eventually_right_inverse hzt
    have hPeq : (fun x => x) =ᶠ[𝓝 z] P ∘ S := hzz.symm
    have hI := (hPchain.congr_of_eventuallyEq hPeq).unique (hasFDerivAt_id z)
    refine ⟨hQchain.differentiableAt, ?_⟩
    rw [hQchain.fderiv]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu => ?_
    let v := fderiv ℝ S z u
    have hv : ‖v‖ ≤ 2 := by
      exact (ContinuousLinearMap.le_opNorm _ u).trans (by simpa only [hu, mul_one] using hSbz)
    have hp : fderiv ℝ P (S z) v = u := DFunLike.congr_fun hI u
    have hmet := hz.2.2 v
    rw [hp, hu, one_pow] at hmet
    have hh₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSn hη) (sq_nonneg ‖v‖)
    have hh₂ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg v) (by norm_num)).2 hv)
      (show 0 ≤ η * (2 * ‖z‖) by positivity)
    change ‖fderiv ℝ Q (S z) v‖ ≤ 1 + 8 * η * ‖z‖
    have hh₃ : 0 ≤ η * ‖z‖ := mul_nonneg hη (norm_nonneg _)
    exact le_of_sq_le_sq (by nlinarith only [hmet, hh₁, hh₂, hh₃, sq_nonneg (8 * η * ‖z‖)]) (by positivity)
  obtain ⟨dP, hdP, hbP⟩ := Metric.mem_nhds_iff.mp ((close_to_id_bound hP0 hP).and hleft)
  obtain ⟨dR, hdR, hbR⟩ := Metric.mem_nhds_iff.mp hR
  refine ⟨min dP (dR/2), by positivity, ?_⟩
  intro r hr a ha b hb
  have hRr : 2 * r < dR := by linarith [hr.2.trans_le (min_le_right dP (dR / 2))]
  have hPr : r < dP := hr.2.trans_le (min_le_left _ _)
  have hb₁ : ∀ x ∈ Metric.closedBall (0 : E) r, ‖P x‖ ≤ 2 * r ∧ S (P x) = x := by
    intro x hx
    have hx' := Metric.closedBall_subset_ball hPr hx
    have h₁ := hbP hx'
    exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall] using hx) (by norm_num)), h₁.2⟩
  have hb₂ : ∀ z ∈ Metric.closedBall (0 : E) (2 * r), DifferentiableAt ℝ (Q ∘ S) z ∧
      ‖fderiv ℝ (Q ∘ S) z‖ ≤ 1 + 16 * η * r := by
    intro z hz
    have hz' := hbR (Metric.closedBall_subset_ball hRr hz)
    have hzt : ‖z‖ ≤ 2 * r := by simpa [Metric.mem_closedBall] using hz
    have hh := mul_le_mul_of_nonneg_left hzt (show 0 ≤ 8 * η by positivity)
    exact ⟨hz'.1, hz'.2.trans (by nlinarith only [hh])⟩
  have hap : P a ∈ Metric.closedBall (0 : E) (2 * r) := by simpa [Metric.mem_closedBall] using (hb₁ a ha).1
  have hbp : P b ∈ Metric.closedBall (0 : E) (2 * r) := by simpa [Metric.mem_closedBall] using (hb₁ b hb).1
  have h := (convex_closedBall (0 : E) (2 * r)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hb₂ z hz).1) (fun z hz => (hb₂ z hz).2) hap hbp
  simpa only [Function.comp_apply, (hb₁ a ha).2, (hb₁ b hb).2] using h

private theorem mixed_chord_estimate {P Q : E → E} (hP0 : P 0 = 0) (hQ0 : Q 0 = 0)
    (hP : HasFDerivAt P (ContinuousLinearMap.id ℝ E) 0)
    (hQ : HasFDerivAt Q (ContinuousLinearMap.id ℝ E) 0)
    (hPc : ContDiffAt ℝ 1 P 0) (hQc : ContDiffAt ℝ 1 Q 0)
    (hmetric : ∀ η > 0, ∀ᶠ x in 𝓝 0, ∀ u,
      |‖fderiv ℝ P x u‖^2 - ‖fderiv ℝ Q x u‖^2| ≤ η * ‖x‖ * ‖u‖^2) :
    ∀ ε > 0, ∃ d > 0, ∀ r ∈ Ioo (0 : ℝ) d,
      ∀ a ∈ Metric.closedBall (0 : E) r, ∀ b ∈ Metric.closedBall (0 : E) r,
      |‖P a - P b‖^2 - ‖Q a - Q b‖^2| ≤ ε * r ^ 3 := by
  intro ε hε
  let η := ε / 512
  have hη : 0 < η := by dsimp [η]; positivity
  have h₁' : ∀ᶠ x in 𝓝 0, ∀ u, ‖fderiv ℝ Q x u‖^2 - ‖fderiv ℝ P x u‖^2 ≤ η * ‖x‖ * ‖u‖^2 :=
    (hmetric η hη).mono fun x hx u => by linarith only [(abs_le.mp (hx u)).1]
  obtain ⟨d₁, hd₁, hv₁⟩ := forward_chord hP0 hP hPc hQc hη.le h₁'
  obtain ⟨d₂, hd₂, hv₂⟩ := forward_chord hQ0 hQ hQc hPc hη.le
    ((hmetric η hη).mono fun x hx u => le_trans (le_abs_self _) (hx u))
  obtain ⟨d₃, hd₃, hv₃⟩ := Metric.mem_nhds_iff.mp ((close_to_id_bound hP0 hP).and (close_to_id_bound hQ0 hQ))
  let d := min d₁ (min d₂ d₃)
  refine ⟨d, by dsimp [d]; positivity, ?_⟩
  intro r hr a ha b hb
  have hra : 0 < r := hr.1
  have r₁ : r < d₁ := hr.2.trans_le (min_le_left _ _)
  have r₂ : r < d₂ := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have r₃ : r < d₃ := hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let A := ‖P a - P b‖
  let B := ‖Q a - Q b‖
  change |A^2 - B^2| ≤ ε * r^3
  have hav : ‖a‖ ≤ r := by simpa [Metric.mem_closedBall] using ha
  have hbv : ‖b‖ ≤ r := by simpa [Metric.mem_closedBall] using hb
  have ha₃ := hv₃ (Metric.closedBall_subset_ball r₃ ha)
  have hb₃ := hv₃ (Metric.closedBall_subset_ball r₃ hb)
  have hA : A ≤ 4 * r := (norm_sub_le _ _).trans (by linarith [ha₃.1, hb₃.1])
  have hB : B ≤ 4 * r := (norm_sub_le _ _).trans (by linarith [ha₃.2, hb₃.2])
  have hAB : A ≤ (1 + 16 * η * r) * B := hv₂ r ⟨hra, r₂⟩ b hb a ha
  have hBA : B ≤ (1 + 16 * η * r) * A := hv₁ r ⟨hra, r₁⟩ b hb a ha
  have hcoef : 0 ≤ 16 * η * r := by positivity
  have hab : |A - B| ≤ 64 * η * r^2 := by
    rw [abs_le]
    constructor
    · have hh := mul_le_mul_of_nonneg_left hA hcoef
      nlinarith only [hBA, hh]
    · have hh := mul_le_mul_of_nonneg_left hB hcoef
      nlinarith only [hAB, hh]
  have hsum : A + B ≤ 8 * r := by linarith
  have hsum0 : 0 ≤ A + B := by dsimp [A, B]; positivity
  calc
    |A^2 - B^2| = |(A - B) * (A + B)| := by congr 1; ring
    _ = |A - B| * (A + B) := by rw [abs_mul, abs_of_nonneg hsum0]
    _ ≤ (64 * η * r^2) * (8 * r) :=
      mul_le_mul hab hsum hsum0 (by positivity)
    _ = ε * r^3 := by dsimp [η]; ring

end


open Set Filter Asymptotics
open scoped ContDiff Topology RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev Bilin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

private lemma bilin_bound (B : Bilin E) (u v : E) : |B u v| ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  simpa only [Real.norm_eq_abs] using B.le_opNorm₂ u v

private lemma trilinear_bound (H : E →L[ℝ] Bilin E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x u v : E, |H x u v| ≤ C * ‖x‖ * ‖u‖ * ‖v‖ := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Bilin E) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Bilin E) := ContinuousLinearMap.toNormedSpace
  refine ⟨‖H‖, ContinuousLinearMap.opNorm_nonneg H, ?_⟩
  intro x u v
  have hh := ContinuousLinearMap.le_opNorm H x
  refine (bilin_bound (H x) u v).trans ?_
  gcongr

private lemma quadratic_deriv (J : E →L[ℝ] E →L[ℝ] E) (hJ : ∀ u v, J u v = J v u) (x : E) :
    HasFDerivAt (fun z => (2 : ℝ)⁻¹ • J z z) (J x) x := by
  have h := (J.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  have he : (2 : ℝ)⁻¹ • ((J x).comp (ContinuousLinearMap.id ℝ E) + J.flip x) = J x := by
    apply ContinuousLinearMap.ext
    intro v
    change (2 : ℝ)⁻¹ • (J x v + J v x) = J x v
    rw [hJ v x, ← two_smul ℝ, smul_smul]
    norm_num
  rw [← he]
  exact h.const_smul (2 : ℝ)⁻¹

set_option maxHeartbeats 600000 in
private theorem metric_remainder {F : E → E} {G H : E → Bilin E}
    {B : Bilin E} {G' H' : E →L[ℝ] Bilin E} {J : E →L[ℝ] E →L[ℝ] E}
    (hF : ContDiffAt ℝ 1 F 0) (hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0)
    (hG0 : G 0 = B) (hH0 : H 0 = B)
    (hG : HasFDerivAt G G' 0) (hH : HasFDerivAt H H' 0)
    (hB : ∀ u v, B u v = B v u) (hJ : ∀ u v, J u v = J v u)
    (hlinear : ∀ x u, 2 * B (J x u) u = G' x u u - H' x u u)
    (hmetric : ∀ᶠ x in 𝓝 0, ∀ u, H x (fderiv ℝ F x u) (fderiv ℝ F x u) = G x u u) :
    ∀ ε > 0, ∀ᶠ x in 𝓝 0, ∀ u,
      |B (fderiv ℝ (fun z => F z - (2 : ℝ)⁻¹ • J z z) x u)
          (fderiv ℝ (fun z => F z - (2 : ℝ)⁻¹ • J z z) x u) - B u u|
        ≤ ε * ‖x‖ * ‖u‖^2 := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Bilin E) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Bilin E) := ContinuousLinearMap.toNormedSpace
  intro ε hε
  obtain ⟨C₀, hC₀, hHbound⟩ := trilinear_bound H'
  let C := 1 + C₀ + ‖B‖ * ‖J‖ + ‖B‖ * ‖J‖^2
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := ε / (5 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let A := fderiv ℝ F
  have hA0 : A 0 = ContinuousLinearMap.id ℝ E := hDF.fderiv
  have hDA : ContinuousAt (fun x => A x - ContinuousLinearMap.id ℝ E) 0 :=
    (hF.continuousAt_fderiv one_ne_zero).sub continuousAt_const
  have hAn : ContinuousAt (fun x => ‖A x - ContinuousLinearMap.id ℝ E‖) 0 := hDA.norm
  have hAε : ∀ᶠ x in 𝓝 0, ‖A x - ContinuousLinearMap.id ℝ E‖ < min δ 1 :=
    hAn.eventually (Iio_mem_nhds (by
      change ‖A 0 - ContinuousLinearMap.id ℝ E‖ < min δ 1
      rw [hA0, sub_self, norm_zero]
      positivity))
  have hxε : ∀ᶠ x : E in 𝓝 0, ‖x‖ < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with x hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hFd := (hF.eventually (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mono (fun x hx =>
    hx.differentiableAt one_ne_zero)
  have hGε : ∀ᶠ x in 𝓝 0, ‖G x - B - G' x‖ ≤ δ * ‖x‖ := by
    simpa only [zero_add, hG0] using (hasFDerivAt_iff_isLittleO_nhds_zero.mp hG).bound hδ
  have hHε : ∀ᶠ x in 𝓝 0, ‖H x - B - H' x‖ ≤ δ * ‖x‖ := by
    simpa only [zero_add, hH0] using (hasFDerivAt_iff_isLittleO_nhds_zero.mp hH).bound hδ
  filter_upwards [hAε, hxε, hFd, hGε, hHε, hmetric] with x hAx hxe hfx hGx hHx hmet
  intro u
  let U := A x u
  let W := J x u
  let V := U - u
  let g := (G x - B - G' x) u u
  let h := (H x - B - H' x) U U
  let k := H' x u u - H' x U U
  let b := 2 * B W (u - U)
  let c := B W W
  have hU : ‖U‖ ≤ 2 * ‖u‖ := by
    apply (ContinuousLinearMap.le_opNorm (A x) u).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
    have he : A x = (A x - ContinuousLinearMap.id ℝ E) + ContinuousLinearMap.id ℝ E :=
      (sub_add_cancel _ _).symm
    nth_rw 1 [he]
    exact (norm_add_le _ _).trans (by
      simpa only [one_add_one_eq_two] using add_le_add (hAx.le.trans (min_le_right δ 1))
        (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)))
  have hV : ‖V‖ ≤ δ * ‖u‖ := by
    exact (ContinuousLinearMap.le_opNorm (A x - ContinuousLinearMap.id ℝ E) u).trans
      (mul_le_mul_of_nonneg_right (hAx.le.trans (min_le_left _ _)) (norm_nonneg u))
  have hW : ‖W‖ ≤ ‖J‖ * ‖x‖ * ‖u‖ := (ContinuousLinearMap.le_opNorm (J x) u).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm J x) (norm_nonneg u))
  have hg : |g| ≤ δ * ‖x‖ * ‖u‖^2 := by
    have hb := bilin_bound (G x - B - G' x) u u
    unfold g
    calc
      _ ≤ ‖G x - B - G' x‖ * ‖u‖ * ‖u‖ := hb
      _ ≤ δ * ‖x‖ * ‖u‖^2 := by rw [pow_two, ← mul_assoc]; gcongr
  have hh : |h| ≤ 4 * δ * ‖x‖ * ‖u‖^2 := by
    unfold h
    calc
      _ ≤ ‖H x - B - H' x‖ * ‖U‖ * ‖U‖ := bilin_bound _ _ _
      _ ≤ δ * ‖x‖ * (2 * ‖u‖) * (2 * ‖u‖) := by gcongr
      _ = _ := by ring
  have hk : |k| ≤ 3 * C₀ * δ * ‖x‖ * ‖u‖^2 := by
    have he : k = -(H' x V u + H' x U V) := by dsimp [k, V]; simp only [map_sub, sub_apply]; ring
    have h₁ := hHbound x V u
    have h₂ := hHbound x U V
    rw [he, abs_neg]
    calc
      _ ≤ |H' x V u| + |H' x U V| := abs_add_le _ _
      _ ≤ C₀ * ‖x‖ * ‖V‖ * ‖u‖ + C₀ * ‖x‖ * ‖U‖ * ‖V‖ := add_le_add h₁ h₂
      _ ≤ C₀ * ‖x‖ * (δ * ‖u‖) * ‖u‖ + C₀ * ‖x‖ * (2 * ‖u‖) * (δ * ‖u‖) := by gcongr
      _ = _ := by ring
  have hb : |b| ≤ 2 * ‖B‖ * ‖J‖ * δ * ‖x‖ * ‖u‖^2 := by
    have he : u - U = -V := (neg_sub U u).symm
    rw [show b = 2 * B W (u - U) from rfl, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    calc
      _ ≤ 2 * (‖B‖ * ‖W‖ * ‖u - U‖) := mul_le_mul_of_nonneg_left (bilin_bound _ _ _) (by norm_num)
      _ ≤ 2 * (‖B‖ * (‖J‖ * ‖x‖ * ‖u‖) * (δ * ‖u‖)) := by rw [he, norm_neg]; gcongr
      _ = _ := by ring
  have hc : |c| ≤ ‖B‖ * ‖J‖^2 * δ * ‖x‖ * ‖u‖^2 := by
    unfold c
    calc
      _ ≤ ‖B‖ * ‖W‖ * ‖W‖ := bilin_bound _ _ _
      _ ≤ ‖B‖ * (‖J‖ * ‖x‖ * ‖u‖) * (‖J‖ * ‖x‖ * ‖u‖) := by gcongr
      _ = (‖B‖ * ‖J‖^2 * ‖x‖ * ‖u‖^2) * ‖x‖ := by ring
      _ ≤ (‖B‖ * ‖J‖^2 * ‖x‖ * ‖u‖^2) * δ := by gcongr
      _ = _ := by ring
  have hD := ((hfx.hasFDerivAt).fun_sub (quadratic_deriv J hJ x)).fderiv
  rw [hD]
  change |B (U - W) (U - W) - B u u| ≤ _
  have he : B (U - W) (U - W) - B u u = g - h + k + b + c := by
    have hl := hlinear x u
    have hm : H x U U = G x u u := hmet u
    dsimp [g, h, k, b, c]
    simp only [map_sub, sub_apply, hB U W]
    linarith
  rw [he]
  have hs : |g - h + k + b + c| ≤ |g| + |h| + |k| + |b| + |c| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hC' : 5 + 3 * C₀ + 2 * ‖B‖ * ‖J‖ + ‖B‖ * ‖J‖^2 ≤ 5 * C := by
    dsimp [C]
    have hbJ : 0 ≤ ‖B‖ * ‖J‖ := by positivity
    have hbJ' : 0 ≤ ‖B‖ * ‖J‖^2 := by positivity
    linarith only [hC₀, hbJ, hbJ']
  have hε' : 5 * C * δ = ε := by dsimp [δ]; field_simp
  refine hs.trans ((add_le_add (add_le_add (add_le_add (add_le_add hg hh) hk) hb) hc).trans ?_)
  have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC' hδ.le) (norm_nonneg x)) (sq_nonneg ‖u‖)
  rw [hε'] at he'
  convert he' using 1 <;> ring

end


section Normalized

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma mixed_deriv {F : E → E} {x : E} {A K : E →L[ℝ] E} (h : HasFDerivAt F A x) :
    HasFDerivAt (mixed K F)
      ((2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ E + A + K.comp (A - ContinuousLinearMap.id ℝ E))) x := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  exact ((hi.fun_add h).fun_add (K.hasFDerivAt.comp x (h.fun_sub hi))).const_smul _

private lemma mixed_contDiffAt {F : E → E} {x : E} {K : E →L[ℝ] E} (h : ContDiffAt ℝ 1 F x) :
    ContDiffAt ℝ 1 (mixed K F) x := by
  have hi : ContDiffAt ℝ 1 id x := contDiff_id.contDiffAt
  exact ((hi.add h).add (K.contDiff.contDiffAt.comp x (h.sub hi))).const_smul _

private lemma mixed_metric (K : E →L[ℝ] E)
    (hK : ∀ u v, inner ℝ u (K v) = inner ℝ v (K u)) {T : E → E} {x : E} {A : E →L[ℝ] E}
    (hT : HasFDerivAt T A x) (v : E) :
    ‖fderiv ℝ (mixed K T) x v‖^2 - ‖fderiv ℝ (mixed (-K) T) x v‖^2 =
      inner ℝ (A v) (K (A v)) - inner ℝ v (K v) := by
  rw [(mixed_deriv (K := K) hT).fderiv, (mixed_deriv (K := -K) hT).fderiv]
  let a := (2 : ℝ)⁻¹ • (v + A v)
  let b := (2 : ℝ)⁻¹ • K (A v - v)
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, neg_apply, ← sub_eq_add_neg]
  rw [smul_add, smul_sub]
  change ‖a + b‖^2 - ‖a - b‖^2 = _
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [a, b, map_sub, real_inner_smul_left, real_inner_smul_right, inner_sub_right, inner_add_left,
    hK v (A v)]
  ring

set_option maxHeartbeats 600000 in
private theorem normalized_central_limit {F : E → E} {G H : E → Bilin E}
    {B : Bilin E} {G' H' : E →L[ℝ] Bilin E} {J : E →L[ℝ] E →L[ℝ] E}
    (hF0 : F 0 = 0) (hF : ContDiffAt ℝ 1 F 0) (hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0)
    (hG0 : G 0 = B) (hH0 : H 0 = B) (hG : HasFDerivAt G G' 0) (hH : HasFDerivAt H H' 0)
    (hB : ∀ u v, B u v = B v u) (e : E ≃L[ℝ] (E →L[ℝ] ℝ)) (he : (e : Bilin E) = B)
    (hJ : ∀ u v, J u v = J v u)
    (hlinear : ∀ x u, 2 * B (J x u) u = G' x u u - H' x u u)
    (hmetric : ∀ᶠ x in 𝓝 0, ∀ u, H x (fderiv ℝ F x u) (fderiv ℝ F x u) = G x u u)
    (v : E) : Tendsto (centralDifference F (0 : E) v) (𝓝[>] 0) (𝓝 (J v v)) := by
  let p : E → E := fun z => (2 : ℝ)⁻¹ • J z z
  let T : E → E := fun z => F z - p z
  have hp0 : p 0 = 0 := by simp [p]
  have hT0 : T 0 = 0 := by simp [T, hF0, hp0]
  have hTc : ContDiffAt ℝ 1 T 0 :=
    hF.sub (((J.contDiff.contDiffAt (x := (0 : E))).clm_apply contDiff_id.contDiffAt).const_smul _)
  have hT : HasFDerivAt T (ContinuousLinearMap.id ℝ E) 0 := by
    simpa only [map_zero, sub_zero] using hDF.fun_sub (quadratic_deriv J hJ (0 : E))
  let R := InnerProductSpace.toDual ℝ E
  let I : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
    { toLinearEquiv :=
        { toEquiv := R.toEquiv
          map_add' := R.map_add
          map_smul' := fun r v => by
            change R (r • v) = r • R v
            rw [R.map_smulₛₗ, starRingEnd_apply, star_trivial] }
      continuous_toFun := R.continuous
      continuous_invFun := R.symm.continuous }
  let K : E ≃L[ℝ] E := e.trans I.symm
  have hK (u v : E) : inner ℝ u (K v) = B u v := by
    rw [real_inner_comm]
    change (InnerProductSpace.toDual ℝ E (K v)) u = B u v
    have h : InnerProductSpace.toDual ℝ E (K v) = e v :=
      I.apply_symm_apply (e v)
    rw [h, hB u v]
    exact DFunLike.congr_fun (DFunLike.congr_fun he v) u
  have hKs u v := (hK u v).trans ((hB u v).trans (hK v u).symm)
  let P := mixed (K : E →L[ℝ] E) T
  let Q := mixed (-(K : E →L[ℝ] E)) T
  have hTc' := (hTc.eventually (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mono fun x hx =>
    (hx.differentiableAt one_ne_zero).hasFDerivAt
  have hder : ∀ ε > 0, ∀ᶠ x in 𝓝 0, ∀ u,
      |‖fderiv ℝ P x u‖^2 - ‖fderiv ℝ Q x u‖^2| ≤ ε * ‖x‖ * ‖u‖^2 := by
    intro ε hε
    filter_upwards [hTc', metric_remainder hF hDF hG0 hH0 hG hH hB hJ hlinear hmetric ε hε] with x hx hxe
    intro u
    change |‖fderiv ℝ (mixed (K : E →L[ℝ] E) T) x u‖^2 -
      ‖fderiv ℝ (mixed (-(K : E →L[ℝ] E)) T) x u‖^2| ≤ _
    rw [mixed_metric (K : E →L[ℝ] E) hKs hx]
    change |inner ℝ (fderiv ℝ T x u) (K (fderiv ℝ T x u)) - inner ℝ u (K u)| ≤ _
    rw [hK, hK]
    exact hxe u
  have hchord := mixed_chord_estimate (mixed_zero (K := (K : E →L[ℝ] E)) hT0)
    (mixed_zero (K := -(K : E →L[ℝ] E)) hT0) (mixed_deriv_id hT) (mixed_deriv_id hT)
    (mixed_contDiffAt hTc) (mixed_contDiffAt hTc) hder
  have hTl := mixed_central_limit K hT0 hT hchord v
  have hTl' : Tendsto (centralDifference T (0 : E) v) (𝓝[>] 0) (𝓝 0) := by
    refine hTl.congr fun t => ?_
    simp only [centralDifference, zero_add, zero_sub, hT0, smul_zero, sub_zero]
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≠ 0 :=
    mem_of_superset self_mem_nhdsWithin fun _ (ht : _ ∈ Ioi (0 : ℝ)) => ht.ne'
  have hpl : Tendsto (centralDifference p (0 : E) v) (𝓝[>] 0) (𝓝 (J v v)) :=
    tendsto_const_nhds.congr' (ht.mono fun t ht => by
      simpa only [sub_zero, p] using (centralDifference_quadratic J 0 0 v ht).symm)
  simpa only [zero_add] using (hTl'.add hpl).congr (fun t => by
    simp only [T, centralDifference]
    module)

end Normalized


-- This reduction builds on the prior S113 worker proof for the same statement.

open scoped Manifold ContDiff RealInnerProductSpace Topology Bundle
open Set Filter

namespace OMA

abbrev PseudoBilin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

def PseudoIsoEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (s t : Set E) (_ : IsOpen s) (_ : IsOpen t)
    (F : E → E) (G H : E → PseudoBilin E),
    ContDiffOn ℝ 1 F s → ContDiffOn ℝ ∞ G s → ContDiffOn ℝ ∞ H t → MapsTo F s t →
    (∀ x ∈ s, ∀ v w, G x v w = G x w v) →
    (∀ y ∈ t, ∀ v w, H y v w = H y w v) →
    (∀ x ∈ s, ∀ v, (∀ w, G x v w = 0) → v = 0) →
    (∀ y ∈ t, ∀ v, (∀ w, H y v w = 0) → v = 0) →
    (∀ x ∈ s, ∀ v w, H (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) = G x v w) →
    ContDiffOn ℝ ∞ F s

end OMA

open Bundle
open OMA.S_mo_433240

section Coordinates

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

noncomputable def pseudoIso_chartMetric (g : SmoothPseudoRiemannianMetric n M) (x : M) :
    EuclideanSpace ℝ (Fin n) → OMA.PseudoBilin (EuclideanSpace ℝ (Fin n)) := fun z =>
  let p := (extChartAt (𝓡 n) x).symm z
  (trivializationAt (OMA.PseudoBilin (EuclideanSpace ℝ (Fin n)))
      (fun p : M => TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ) x
    ⟨p, g.form p⟩).2

set_option synthInstance.maxHeartbeats 400000 in
lemma pseudoIso_chartMetric_smooth (g : SmoothPseudoRiemannianMetric n M) (x : M) :
    ContDiffOn ℝ ∞ (pseudoIso_chartMetric g x) (extChartAt (𝓡 n) x).target := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := extChartAt (𝓡 n) x
  let V := fun p : M => TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ
  let T := trivializationAt (OMA.PseudoBilin E) V x
  have hT : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, OMA.PseudoBilin E))
      ((𝓡 n).prod 𝓘(ℝ, OMA.PseudoBilin E)) ∞ T T.source :=
    Bundle.Trivialization.contMDiffOn _
  have hp : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, OMA.PseudoBilin E)) ∞
      (fun p => T ⟨p, g.form p⟩) e.source :=
    hT.comp g.form.contMDiff.contMDiffOn (fun p hp => by
      apply T.mem_source.mpr
      change p ∈ (chartAt E x).source ∩ ((chartAt E x).source ∩ univ)
      rw [← extChartAt_source (𝓡 n) x]
      simp only [inter_univ, inter_self]
      exact hp)
  have hv := hp.comp (contMDiffOn_extChartAt_symm x) (fun _ hz => e.map_target hz)
  have hproj : ContMDiff ((𝓡 n).prod 𝓘(ℝ, OMA.PseudoBilin E))
      𝓘(ℝ, OMA.PseudoBilin E) ∞ (Prod.snd : M × OMA.PseudoBilin E → _) := contMDiff_snd
  exact contMDiffOn_iff_contDiffOn.mp ((hproj.contMDiffOn (s := univ)).comp hv (fun _ _ => mem_univ _))

lemma pseudoIso_chartDerivative (f : Diffeomorph (𝓡 n) (𝓡 n) M M 1) (x y : M)
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) x).target)
    (hy : f ((extChartAt (𝓡 n) x).symm z) ∈ (extChartAt (𝓡 n) y).source) :
    let e := extChartAt (𝓡 n) x
    let e' := extChartAt (𝓡 n) y
    let p := e.symm z
    let T := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
    let T' := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y
    fderiv ℝ (e' ∘ f ∘ e.symm) z =
      (T'.continuousLinearMapAt ℝ (f p)) ∘SL ((mfderiv (𝓡 n) (𝓡 n) f p) ∘SL (T.symmL ℝ p)) := by
  dsimp only
  let e := extChartAt (𝓡 n) x
  let e' := extChartAt (𝓡 n) y
  let p := e.symm z
  have hp : p ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by
    rw [← extChartAt_source (𝓡 n) x]
    exact e.map_target hz
  have hp' : f p ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
    rw [← extChartAt_source (𝓡 n) y]
    exact hy
  have ht : IsOpen e.target := isOpen_extChartAt_target x
  have ht' : IsOpen e'.source := isOpen_extChartAt_source y
  have hds : MDifferentiableWithinAt (𝓡 n) (𝓡 n) e.symm e.target z :=
    mdifferentiableOn_extChartAt_symm (x := x) z hz
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm z := hds.mdifferentiableAt (ht.mem_nhds hz)
  have hd' : MDifferentiableAt (𝓡 n) (𝓡 n) e' (f p) :=
    (mdifferentiableOn_extChartAt (x := y) (f p) hp').mdifferentiableAt (by
      rw [← extChartAt_source (𝓡 n) y]
      exact ht'.mem_nhds hy)
  have hf : MDifferentiableAt (𝓡 n) (𝓡 n) f p := (f.mdifferentiable one_ne_zero) p
  have hchain := mfderiv_comp z hd' (hf.comp z hd)
  have hchain' := mfderiv_comp z hf hd
  have hC : mfderiv (𝓡 n) (𝓡 n) (e' ∘ f ∘ e.symm) z = fderiv ℝ (e' ∘ f ∘ e.symm) z :=
    mfderiv_eq_fderiv
  have hL := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 n) hp'
  have hR := TangentBundle.symmL_trivializationAt (I := 𝓡 n) hp
  have hr : range ((𝓡 n) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∈ 𝓝 z := by simp
  have hz' : e p = z := e.right_inv hz
  let T := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  let T' := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y
  have hR' : T.symmL ℝ p = mfderiv (𝓡 n) (𝓡 n) e.symm z := by
    exact hR.trans (by rw [show (extChartAt (𝓡 n) x) p = z from hz',
      mfderivWithin_of_mem_nhds hr])
  apply ContinuousLinearMap.ext
  intro v
  let E := EuclideanSpace ℝ (Fin n)
  let C : E →L[ℝ] E := mfderiv (𝓡 n) (𝓡 n) (e' ∘ f ∘ e.symm) z
  have h₁ : fderiv ℝ (e' ∘ f ∘ e.symm) z v = C v := DFunLike.congr_fun hC.symm v
  have h₂ : C v = (mfderiv (𝓡 n) (𝓡 n) e' (f p))
      ((mfderiv (𝓡 n) (𝓡 n) f p) ((mfderiv (𝓡 n) (𝓡 n) e.symm z) v)) := by
    change (mfderiv (𝓡 n) (𝓡 n) (e' ∘ f ∘ e.symm) z) v = _
    have h₄ := DFunLike.congr_fun hchain v
    change (mfderiv (𝓡 n) (𝓡 n) (e' ∘ f ∘ e.symm) z) v =
      (mfderiv (𝓡 n) (𝓡 n) e' (f p)) ((mfderiv (𝓡 n) (𝓡 n) (f ∘ e.symm) z) v) at h₄
    have h₅ := DFunLike.congr_fun hchain' v
    change (mfderiv (𝓡 n) (𝓡 n) (f ∘ e.symm) z) v =
      (mfderiv (𝓡 n) (𝓡 n) f p) ((mfderiv (𝓡 n) (𝓡 n) e.symm z) v) at h₅
    exact h₄.trans (congrArg (fun w : TangentSpace (𝓡 n) (f p) =>
      (mfderiv (𝓡 n) (𝓡 n) e' (f p)) w) h₅)
  have h₃ : (mfderiv (𝓡 n) (𝓡 n) e' (f p))
      ((mfderiv (𝓡 n) (𝓡 n) f p) ((mfderiv (𝓡 n) (𝓡 n) e.symm z) v)) =
      T'.continuousLinearMapAt ℝ (f p) (mfderiv (𝓡 n) (𝓡 n) f p (T.symmL ℝ p v)) := by
    exact congrArg₂ (fun L a => L (mfderiv (𝓡 n) (𝓡 n) f p a)) hL.symm
      (DFunLike.congr_fun hR'.symm v)
  exact Eq.trans h₁ (Eq.trans h₂ h₃)

set_option synthInstance.maxHeartbeats 400000 in
lemma pseudoIso_chartMetric_apply (g : SmoothPseudoRiemannianMetric n M) (x : M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) x).target)
    (u v : EuclideanSpace ℝ (Fin n)) :
    let p := (extChartAt (𝓡 n) x).symm z
    let T := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
    pseudoIso_chartMetric g x z u v = g.form p (T.symmL ℝ p u) (T.symmL ℝ p v) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := extChartAt (𝓡 n) x
  let p := e.symm z
  let V : M → Type := TangentSpace (𝓡 n)
  let T := trivializationAt E V x
  let V' := fun p : M => V p →L[ℝ] ℝ
  let T' := trivializationAt (E →L[ℝ] ℝ) V' x
  have hp : p ∈ e.source := e.map_target hz
  have hpT : p ∈ T.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡 n) x]
    exact hp
  change (ContinuousLinearMap.inCoordinates E V (E →L[ℝ] ℝ) V' x p x p (g.form p)) u v = _
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  have hpT' : p ∈ T'.baseSet := by
    change p ∈ ((trivializationAt E V x).baseSet ∩ univ)
    exact ⟨hpT, mem_univ _⟩
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ T' hpT']
  change (ContinuousLinearMap.inCoordinates E V ℝ (Bundle.Trivial M ℝ) x p x p
    (g.form p (T.symmL ℝ p u))) v = _
  have htriv : trivializationAt ℝ (Bundle.Trivial M ℝ) x = Bundle.Trivial.trivialization M ℝ := rfl
  simp only [ContinuousLinearMap.inCoordinates, htriv, Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rfl

end Coordinates

open OMA.S_mo_433240

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 500000 in
theorem OMA.pseudoIso_reduce
    (euclidean : ∀ n : ℕ, OMA.PseudoIsoEuclidean (EuclideanSpace ℝ (Fin n))) :
    type_of% @OMA.S_mo_433240.main := by
  intro n M _ _ _ _ _ _ g f hiso
  rw [contMDiff_iff]
  refine ⟨f.continuous, ?_⟩
  intro x y
  let E := EuclideanSpace ℝ (Fin n)
  let e := extChartAt (𝓡 n) x
  let e' := extChartAt (𝓡 n) y
  let s := e.target ∩ e.symm ⁻¹' f ⁻¹' e'.source
  let F : E → E := e' ∘ f ∘ e.symm
  change ContDiffOn ℝ ∞ F s
  have hF : ContDiffOn ℝ 1 F s := (contMDiff_iff.mp f.contMDiff).2 x y
  have hc : ContinuousOn (f ∘ e.symm) e.target :=
    f.continuous.comp_continuousOn (continuousOn_extChartAt_symm x)
  have ht : IsOpen e.target := isOpen_extChartAt_target x
  have ht' : IsOpen e'.source := isOpen_extChartAt_source y
  have hs : IsOpen s := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hz' := ht.mem_nhds hz.1
    have hz'' : ContinuousAt (f ∘ e.symm) z := (hc z hz.1).continuousAt hz'
    exact inter_mem hz' (hz'' (ht'.mem_nhds hz.2))
  have hFt : MapsTo F s e'.target := fun z hz => e'.map_source hz.2
  have hG := (pseudoIso_chartMetric_smooth g x).mono (inter_subset_left : s ⊆ e.target)
  have hH := pseudoIso_chartMetric_smooth g y
  apply euclidean n s e'.target hs (isOpen_extChartAt_target y) F _ _ hF hG hH hFt
  · intro z hz v w
    rw [pseudoIso_chartMetric_apply g x hz.1, pseudoIso_chartMetric_apply g x hz.1]
    exact g.symmetric _ _ _
  · intro z hz v w
    rw [pseudoIso_chartMetric_apply g y hz, pseudoIso_chartMetric_apply g y hz]
    exact g.symmetric _ _ _
  · intro z hz v hv
    let p := e.symm z
    let T := trivializationAt E (TangentSpace (𝓡 n)) x
    have hp : p ∈ T.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡 n) x]
      exact e.map_target hz.1
    have h0 : T.symmL ℝ p v = 0 := by
      apply g.nondegenerate p
      intro w
      have hw := hv (T.continuousLinearMapAt ℝ p w)
      rw [pseudoIso_chartMetric_apply g x hz.1] at hw
      rwa [T.symmL_continuousLinearMapAt (R := ℝ) hp] at hw
    simpa [h0] using (T.continuousLinearMapAt_symmL (R := ℝ) hp v).symm
  · intro z hz v hv
    let p := e'.symm z
    let T := trivializationAt E (TangentSpace (𝓡 n)) y
    have hp : p ∈ T.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡 n) y]
      exact e'.map_target hz
    have h0 : T.symmL ℝ p v = 0 := by
      apply g.nondegenerate p
      intro w
      have hw := hv (T.continuousLinearMapAt ℝ p w)
      rw [pseudoIso_chartMetric_apply g y hz] at hw
      rwa [T.symmL_continuousLinearMapAt (R := ℝ) hp] at hw
    simpa [h0] using (T.continuousLinearMapAt_symmL (R := ℝ) hp v).symm
  · intro z hz v w
    let p := e.symm z
    let T := trivializationAt E (TangentSpace (𝓡 n)) x
    let T' := trivializationAt E (TangentSpace (𝓡 n)) y
    have hp' : f p ∈ T'.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡 n) y]
      exact hz.2
    rw [pseudoIso_chartMetric_apply g y (hFt hz), pseudoIso_chartMetric_apply g x hz.1,
      pseudoIso_chartDerivative f x y hz.1 hz.2]
    change g.form (e'.symm (e' (f p)))
      (T'.symmL ℝ (e'.symm (e' (f p))) ((T'.continuousLinearMapAt ℝ (f p))
        (mfderiv (𝓡 n) (𝓡 n) f p (T.symmL ℝ p v))))
      (T'.symmL ℝ (e'.symm (e' (f p))) ((T'.continuousLinearMapAt ℝ (f p))
        (mfderiv (𝓡 n) (𝓡 n) f p (T.symmL ℝ p w)))) = _
    rw [e'.left_inv hz.2, T'.symmL_continuousLinearMapAt (R := ℝ) hp', T'.symmL_continuousLinearMapAt (R := ℝ) hp']
    exact hiso p _ _


namespace OMA

section Bootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


lemma pseudoIso_connection_identity {B : PseudoBilin E}
    {A : E →L[ℝ] E} {D : E →L[ℝ] E →L[ℝ] E}
    {G' H' : E →L[ℝ] PseudoBilin E}
    (hB : ∀ u v, B u v = B v u) (hD : ∀ u v, D u v = D v u)
    (hm : ∀ u v w, G' u v w = H' (A u) (A v) (A w) +
      B (D u v) (A w) + B (A v) (D u w)) (u v w : E) :
    2 * B (D u v) (A w) =
      (G' u v w + G' v u w - G' w u v) -
      (H' (A u) (A v) (A w) + H' (A v) (A u) (A w) - H' (A w) (A u) (A v)) := by
  rw [hm u v w, hm v u w, hm w u v]
  rw [hD v u, hD w u, hD w v, hB (D u w) (A v)]
  ring

set_option synthInstance.maxHeartbeats 200000 in
lemma pseudoIso_metric_derivative {F : E → E} {G H : E → PseudoBilin E}
    {A : E → E →L[ℝ] E} {x : E} {D : E →L[ℝ] E →L[ℝ] E}
    {G' H' : E →L[ℝ] PseudoBilin E}
    (hF : HasFDerivAt F (A x) x) (hA : HasFDerivAt A D x)
    (hG : HasFDerivAt G G' x) (hH : HasFDerivAt H H' (F x))
    (hiso : ∀ v w : E, (fun y => H (F y) (A y v) (A y w)) =ᶠ[𝓝 x]
      (fun y => G y v w)) (u v w : E) :
    G' u v w = H' (A x u) (A x v) (A x w) +
      H (F x) (D u v) (A x w) + H (F x) (A x v) (D u w) := by
  have hAv := hA.clm_apply (hasFDerivAt_const v x)
  have hAw := hA.clm_apply (hasFDerivAt_const w x)
  have hHF : HasFDerivAt (fun y => H (F y)) (H'.comp (A x)) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (g := H) (f := F) x hH hF
  have hHFv := hHF.clm_apply hAv
  have hHFvw := hHFv.clm_apply hAw
  have hl := hHFvw.congr_of_eventuallyEq (hiso v w).symm
  have hg := (hG.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have h := congrArg (fun L : E →L[ℝ] ℝ => L u) (hg.unique hl)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
    add_zero, zero_add, add_comm, add_left_comm, add_assoc] using h

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 1000000 in
noncomputable def pseudoIso_lowerConnection (D : E →L[ℝ] PseudoBilin E) :
    E →L[ℝ] PseudoBilin E :=
  let C : PseudoBilin E →L[ℝ] PseudoBilin E :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let E' : E →L[ℝ] PseudoBilin E := D.flip
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (PseudoBilin E) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (PseudoBilin E) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (E →L[ℝ] PseudoBilin E) :=
    ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := PseudoBilin E) (σ₁₂ := RingHom.id ℝ)
  (2 : ℝ)⁻¹ • (D + E' - C.comp E')

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 1000000 in
lemma pseudoIso_lowerConnection_apply (D : E →L[ℝ] PseudoBilin E) (u v w : E) :
    pseudoIso_lowerConnection D u v w = (2 : ℝ)⁻¹ * (D u v w + D v u w - D w u v) := by
  rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 1000000 in
noncomputable def pseudoIso_connection (G : E → PseudoBilin E) (x : E) :
    E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) (G x).inverse).comp
    (pseudoIso_lowerConnection (fderiv ℝ G x))

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 1000000 in
lemma pseudoIso_connection_apply (G : E → PseudoBilin E) (x u v w : E)
    (e : E ≃L[ℝ] (E →L[ℝ] ℝ)) (he : (e : PseudoBilin E) = G x) :
    G x (pseudoIso_connection G x u v) w = (2 : ℝ)⁻¹ *
      (fderiv ℝ G x u v w + fderiv ℝ G x v u w - fderiv ℝ G x w u v) := by
  have hinv : (G x).inverse = (e.symm : (E →L[ℝ] ℝ) →L[ℝ] E) := by
    rw [← he]
    exact ContinuousLinearMap.inverse_eq
      (ContinuousLinearMap.ext fun a => e.apply_symm_apply a)
      (ContinuousLinearMap.ext fun a => e.symm_apply_apply a)
  change G x ((G x).inverse (pseudoIso_lowerConnection (fderiv ℝ G x) u v)) w = _
  rw [hinv, ← he]
  change (e (e.symm (pseudoIso_lowerConnection (fderiv ℝ G x) u v))) w = _
  rw [e.apply_symm_apply, pseudoIso_lowerConnection_apply]

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 1000000 in
lemma pseudoIso_connection_smooth [CompleteSpace E] {G : E → PseudoBilin E}
    {s : Set E} (hs : IsOpen s) (hG : ContDiffOn ℝ ∞ G s)
    (hbij : ∀ x ∈ s, ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), (e : PseudoBilin E) = G x) :
    ContDiffOn ℝ ∞ (pseudoIso_connection G) s := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (PseudoBilin E) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (PseudoBilin E) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (E →L[ℝ] PseudoBilin E) :=
    ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := PseudoBilin E) (σ₁₂ := RingHom.id ℝ)
  letI : NormedSpace ℝ (E →L[ℝ] PseudoBilin E) :=
    ContinuousLinearMap.toNormedSpace (E := E) (F := PseudoBilin E) (σ₁₂ := RingHom.id ℝ)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ G) s :=
    (hG.fderivWithin (m := ∞) hs.uniqueDiffOn (by simp)).congr fun x hx =>
      (fderivWithin_of_mem_nhds (hs.mem_nhds hx)).symm
  have hI : ContDiffOn ℝ ∞ (fun x => (G x).inverse) s := by
    intro x hx
    obtain ⟨e, he⟩ := hbij x hx
    have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (G x) := he ▸ contDiffAt_map_inverse e
    exact (hi.comp x (hG.contDiffAt (hs.mem_nhds hx))).contDiffWithinAt
  let C : PseudoBilin E →L[ℝ] PseudoBilin E :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let flip : (E →L[ℝ] PseudoBilin E) →L[ℝ] (E →L[ℝ] PseudoBilin E) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hf : ContDiffOn ℝ ∞ (fun x => (fderiv ℝ G x).flip) s :=
    flip.contDiff.comp_contDiffOn hD
  have hLC : ContDiffOn ℝ ∞ (fun x => pseudoIso_lowerConnection (fderiv ℝ G x)) s :=
    ((hD.add hf).sub ((contDiffOn_const (c := C)).clm_comp hf)).const_smul _
  exact ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E).contDiff.comp_contDiffOn hI).clm_comp hLC

noncomputable def pseudoIso_jet (G H : E → PseudoBilin E)
    (p : E × E × (E →L[ℝ] E)) : E →L[ℝ] E →L[ℝ] E :=
  let C := ContinuousLinearMap.compL ℝ E E E
  (C p.2.2).comp (pseudoIso_connection G p.1) -
    (C.flip p.2.2).comp ((pseudoIso_connection H p.2.1).comp p.2.2)

lemma pseudoIso_jet_apply (G H : E → PseudoBilin E) (x y : E) (A : E →L[ℝ] E) (u v : E) :
    pseudoIso_jet G H (x, y, A) u v =
      A (pseudoIso_connection G x u v) - pseudoIso_connection H y (A u) (A v) := rfl

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 1000000 in
lemma pseudoIso_jet_smooth {G H : E → PseudoBilin E} {s t : Set E}
    (hG : ContDiffOn ℝ ∞ (pseudoIso_connection G) s)
    (hH : ContDiffOn ℝ ∞ (pseudoIso_connection H) t) :
    ContDiffOn ℝ ∞ (pseudoIso_jet G H) (s ×ˢ t ×ˢ (univ : Set (E →L[ℝ] E))) := by
  let C := ContinuousLinearMap.compL ℝ E E E
  let U := s ×ˢ t ×ˢ (univ : Set (E →L[ℝ] E))
  have hx : ContDiffOn ℝ ∞ (fun p : E × E × (E →L[ℝ] E) => p.1) U :=
    contDiff_fst.contDiffOn
  have hy : ContDiffOn ℝ ∞ (fun p : E × E × (E →L[ℝ] E) => p.2.1) U := by fun_prop
  have hA : ContDiffOn ℝ ∞ (fun p : E × E × (E →L[ℝ] E) => p.2.2) U := by fun_prop
  have hxs := hG.comp hx (fun _ hp => hp.1)
  have hyt := hH.comp hy (fun _ hp => hp.2.1)
  have hC : ContDiffOn ℝ ∞ (fun p : E × E × (E →L[ℝ] E) => C p.2.2) U :=
    C.contDiff.comp_contDiffOn hA
  have hC' : ContDiffOn ℝ ∞ (fun p : E × E × (E →L[ℝ] E) => C.flip p.2.2) U :=
    C.flip.contDiff.comp_contDiffOn hA
  exact (hC.clm_comp hxs).sub (hC'.clm_comp (hyt.clm_comp hA))

lemma pseudoIso_smooth_jet {s : Set E} (hs : IsOpen s) {F : E → E}
    {A : E → E →L[ℝ] E} {J : E × E × (E →L[ℝ] E) → E →L[ℝ] E →L[ℝ] E}
    {t : Set (E × E × (E →L[ℝ] E))}
    (hF : ContDiffOn ℝ 1 F s) (hA : DifferentiableOn ℝ A s)
    (hderiv : EqOn A (fderivWithin ℝ F s) s)
    (hjet : EqOn (fderivWithin ℝ A s) (fun x => J (x, F x, A x)) s)
    (hJ : ContDiffOn ℝ ∞ J t) (hmap : MapsTo (fun x => (x, F x, A x)) s t) :
    ContDiffOn ℝ ∞ F s := by
  have hu := hs.uniqueDiffOn (𝕜 := ℝ)
  have hdf := hF.differentiableOn (by norm_num)
  have hAc : ContDiffOn ℝ 0 A s := contDiffOn_zero.mpr
    ((hF.continuousOn_fderivWithin hu le_rfl).congr hderiv)
  suffices hh : ∀ k : ℕ, ContDiffOn ℝ (k : ℕ∞ω) F s ∧ ContDiffOn ℝ (k : ℕ∞ω) A s by
    exact contDiffOn_infty.mpr fun k => (hh k).1
  intro k
  induction k with
  | zero => exact ⟨contDiffOn_zero.mpr hF.continuousOn, hAc⟩
  | succ k ih =>
    rw [Nat.cast_succ]
    have hJk : ContDiffOn ℝ (k : ℕ∞ω) J t := hJ.of_le (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top))
    have hAk := (hJk.comp (contDiffOn_id.prodMk (ih.1.prodMk ih.2)) hmap).congr hjet
    refine ⟨(contDiffOn_succ_iff_fderivWithin hu).mpr ⟨hdf, by simp, ?_⟩,
      (contDiffOn_succ_iff_fderivWithin hu).mpr ⟨hA, by simp, hAk⟩⟩
    exact ih.2.congr fun x hx => (hderiv hx).symm

set_option synthInstance.maxHeartbeats 200000 in
lemma pseudoIso_smooth_of_two [CompleteSpace E] {s t : Set E} (hs : IsOpen s) (ht : IsOpen t)
    {F : E → E} {G H : E → PseudoBilin E}
    (hF : ContDiffOn ℝ 2 F s) (hG : ContDiffOn ℝ ∞ G s) (hH : ContDiffOn ℝ ∞ H t)
    (hFt : MapsTo F s t)
    (hGb : ∀ x ∈ s, ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), (e : PseudoBilin E) = G x)
    (hHb : ∀ y ∈ t, ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), (e : PseudoBilin E) = H y)
    (hHs : ∀ y ∈ t, ∀ v w, H y v w = H y w v)
    (hAb : ∀ x ∈ s, Function.Surjective (fderiv ℝ F x))
    (hiso : ∀ x ∈ s, ∀ v w, H (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) = G x v w) :
    ContDiffOn ℝ ∞ F s := by
  let A := fderiv ℝ F
  have hA : ContDiffOn ℝ 1 A s := (hF.fderivWithin hs.uniqueDiffOn (by norm_num)).congr
    fun x hx => (fderivWithin_of_mem_nhds (hs.mem_nhds hx)).symm
  refine pseudoIso_smooth_jet hs (hF.of_le (by norm_num)) (hA.differentiableOn one_ne_zero)
    (fun x hx => (fderivWithin_of_mem_nhds (hs.mem_nhds hx)).symm) ?_
    (pseudoIso_jet_smooth (pseudoIso_connection_smooth hs hG hGb) (pseudoIso_connection_smooth ht hH hHb))
    (fun x hx => ⟨hx, hFt hx, mem_univ _⟩)
  intro x hx
  rw [fderivWithin_of_mem_nhds (hs.mem_nhds hx)]
  let D := fderiv ℝ A x
  have hFx := hF.contDiffAt (hs.mem_nhds hx)
  have hF' := (hFx.differentiableAt (by norm_num)).hasFDerivAt
  have hA' := ((hA.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hG' := ((hG.contDiffAt (hs.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hH' := ((hH.contDiffAt (ht.mem_nhds (hFt hx))).differentiableAt (by norm_num)).hasFDerivAt
  have hmet := pseudoIso_metric_derivative hF' hA' hG' hH' (fun v w =>
    Filter.mem_of_superset (hs.mem_nhds hx) fun y hy => hiso y hy v w)
  have hsym : ∀ u v, D u v = D v u := hFx.isSymmSndFDerivAt (by norm_num [minSmoothness])
  obtain ⟨e, he⟩ := hGb x hx
  obtain ⟨e', he'⟩ := hHb (F x) (hFt hx)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change D u v = pseudoIso_jet G H (x, F x, A x) u v
  rw [pseudoIso_jet_apply]
  apply e'.injective
  change (e' : PseudoBilin E) _ = (e' : PseudoBilin E) _
  rw [he']
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨q, rfl⟩ := hAb x hx w
  have h := pseudoIso_connection_identity (hHs (F x) (hFt hx)) hsym hmet u v q
  simp only [map_sub, ContinuousLinearMap.sub_apply] at ⊢
  rw [hiso x hx, pseudoIso_connection_apply G x u v q e he,
    pseudoIso_connection_apply H (F x) (A x u) (A x v) (A x q) e' he']
  linarith

end Bootstrap

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option synthInstance.maxHeartbeats 200000 in
lemma pseudoIso_metric_equiv [FiniteDimensional ℝ E] {B : PseudoBilin E}
    (hB : ∀ v, (∀ w, B v w = 0) → v = 0) :
    ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), (e : PseudoBilin E) = B := by
  have hinj : Function.Injective B := by
    intro v w h
    apply sub_eq_zero.mp
    apply hB
    intro q
    rw [map_sub, ContinuousLinearMap.sub_apply, h, sub_self]
  have hf : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E).toLinearEquiv.finrank_eq
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf
    (f := B.toLinearMap)).mp hinj
  refine ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩

def PseudoIsoFirstGain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (s t : Set E) (_ : IsOpen s) (_ : IsOpen t)
    (F : E → E) (G H : E → PseudoBilin E),
    ContDiffOn ℝ 1 F s → ContDiffOn ℝ ∞ G s → ContDiffOn ℝ ∞ H t → MapsTo F s t →
    (∀ x ∈ s, ∀ v w, G x v w = G x w v) →
    (∀ y ∈ t, ∀ v w, H y v w = H y w v) →
    (∀ x ∈ s, ∀ v, (∀ w, G x v w = 0) → v = 0) →
    (∀ y ∈ t, ∀ v, (∀ w, H y v w = 0) → v = 0) →
    (∀ x ∈ s, ∀ v w, H (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) = G x v w) →
    ContDiffOn ℝ 2 F s

set_option synthInstance.maxHeartbeats 200000 in
lemma pseudoIso_euclidean {s t : Set E} [FiniteDimensional ℝ E] (firstGain : PseudoIsoFirstGain E) (hs : IsOpen s) (ht : IsOpen t)
    {F : E → E} {G H : E → PseudoBilin E}
    (hF : ContDiffOn ℝ 1 F s) (hG : ContDiffOn ℝ ∞ G s) (hH : ContDiffOn ℝ ∞ H t)
    (hFt : MapsTo F s t)
    (hGs : ∀ x ∈ s, ∀ v w, G x v w = G x w v)
    (hHs : ∀ y ∈ t, ∀ v w, H y v w = H y w v)
    (hGnd : ∀ x ∈ s, ∀ v, (∀ w, G x v w = 0) → v = 0)
    (hHnd : ∀ y ∈ t, ∀ v, (∀ w, H y v w = 0) → v = 0)
    (hiso : ∀ x ∈ s, ∀ v w, H (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) = G x v w) :
    ContDiffOn ℝ ∞ F s := by
  have hAb (x : E) (hx : x ∈ s) : Function.Injective (fderiv ℝ F x) := by
    intro v w he
    apply sub_eq_zero.mp
    apply hGnd x hx
    intro q
    rw [← hiso x hx, map_sub, he, sub_self, map_zero, ContinuousLinearMap.zero_apply]
  have hAs (x : E) (hx : x ∈ s) : Function.Surjective (fderiv ℝ F x) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ F x).toLinearMap)).mp (hAb x hx)
  have hF2 := firstGain s t hs ht F G H hF hG hH hFt hGs hHs hGnd hHnd hiso
  exact pseudoIso_smooth_of_two hs ht hF2 hG hH hFt
    (fun x hx => pseudoIso_metric_equiv (hGnd x hx))
    (fun y hy => pseudoIso_metric_equiv (hHnd y hy)) hHs hAs hiso

end Euclidean

end OMA



section FirstGain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma metric_deriv_symm {G : E → OMA.PseudoBilin E} {s : Set E} (hs : IsOpen s)
    (hG : ContDiffOn ℝ ∞ G s) (hS : ∀ x ∈ s, ∀ u v, G x u v = G x v u)
    {x : E} (hx : x ∈ s) (u v w : E) :
    fderiv ℝ G x u v w = fderiv ℝ G x u w v := by
  have hD := ((hG.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hD.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have h₂ := (hD.clm_apply (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const v x)
  have he : (fun a => G a w v) =ᶠ[𝓝 x] fun a => G a v w :=
    Filter.mem_of_superset (hs.mem_nhds hx) fun a ha => (hS a ha v w).symm
  have h := DFunLike.congr_fun (h₁.congr_of_eventuallyEq he |>.unique h₂) u
  simpa only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_zero,
    zero_apply, map_zero, add_zero, zero_add] using h

private lemma connection_symm {G : E → OMA.PseudoBilin E} {s : Set E} (hs : IsOpen s)
    (hG : ContDiffOn ℝ ∞ G s) (hS : ∀ x ∈ s, ∀ u v, G x u v = G x v u)
    {x : E} (hx : x ∈ s) (e : E ≃L[ℝ] (E →L[ℝ] ℝ)) (he : (e : OMA.PseudoBilin E) = G x) (u v : E) :
    OMA.pseudoIso_connection G x u v = OMA.pseudoIso_connection G x v u := by
  apply e.injective
  apply ContinuousLinearMap.ext
  intro w
  change (e : OMA.PseudoBilin E) (OMA.pseudoIso_connection G x u v) w =
    (e : OMA.PseudoBilin E) (OMA.pseudoIso_connection G x v u) w
  rw [he, OMA.pseudoIso_connection_apply G x u v w e he, OMA.pseudoIso_connection_apply G x v u w e he,
    metric_deriv_symm hs hG hS hx w u v]
  ring

private noncomputable def pullMetric (A : E →L[ℝ] E) : OMA.PseudoBilin E →L[ℝ] OMA.PseudoBilin E :=
  let pre := (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)).flip A
  let flip := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  flip.comp (pre.comp (flip.comp pre))

private lemma pullMetric_apply (A : E →L[ℝ] E) (B : OMA.PseudoBilin E) (u v : E) :
    pullMetric A B u v = B (A u) (A v) := rfl

private noncomputable def postHess (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E E E) A).comp B

private lemma postHess_apply (A : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) (u v : E) :
    postHess A B u v = A (B u v) := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem euclidean_first_gain : OMA.PseudoIsoFirstGain E := by
  intro s t hs ht F G H hF hG hH hFt hGs hHs hGnd hHnd hiso
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (OMA.PseudoBilin E) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (OMA.PseudoBilin E) := ContinuousLinearMap.toNormedSpace
  let A := fderiv ℝ F
  let J := fun x => OMA.pseudoIso_jet G H (x, F x, A x)
  have hg (x : E) (hx : x ∈ s) := OMA.pseudoIso_metric_equiv (hGnd x hx)
  have hh (y : E) (hy : y ∈ t) := OMA.pseudoIso_metric_equiv (hHnd y hy)
  have hA : ContinuousOn A s := (hF.continuousOn_fderivWithin hs.uniqueDiffOn le_rfl).congr
    fun x hx => (fderivWithin_of_mem_nhds (hs.mem_nhds hx)).symm
  have hsjet : ContinuousOn J s :=
    (OMA.pseudoIso_jet_smooth (OMA.pseudoIso_connection_smooth hs hG hg)
      (OMA.pseudoIso_connection_smooth ht hH hh)).continuousOn.comp
      (continuous_id.continuousOn.prodMk (hF.continuousOn.prodMk hA))
      (fun x hx => ⟨hx, hFt hx, mem_univ _⟩)
  have hJs : ∀ x ∈ s, ∀ u v, J x u v = J x v u := by
    intro x hx u v
    obtain ⟨g, hg'⟩ := hg x hx
    obtain ⟨h, hh'⟩ := hh (F x) (hFt hx)
    dsimp [J]
    rw [OMA.pseudoIso_jet_apply, OMA.pseudoIso_jet_apply, connection_symm hs hG hGs hx g hg' u v,
      connection_symm ht hH hHs (hFt hx) h hh' (A x u) (A x v)]
  refine contDiffOn_two_of_central hs hF hsjet hJs ?_
  intro x hx v
  have hAi : Function.Injective (A x) := by
    intro v w h
    apply sub_eq_zero.mp
    apply hGnd x hx
    intro u
    rw [← hiso x hx, map_sub, h, sub_self, map_zero, zero_apply]
  have hAs : Function.Surjective (A x) :=
    (LinearMap.injective_iff_surjective (f := (A x).toLinearMap)).mp hAi
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (A x)
    (LinearMap.ker_eq_bot.mpr hAi) (LinearMap.range_eq_top.mpr hAs)
  let y := F x
  let FX : E → E := fun z => L.symm (F (x+z) - y)
  let GX : E → OMA.PseudoBilin E := fun z => G (x+z)
  let HX : E → OMA.PseudoBilin E := fun z => pullMetric L (H (F (x+z)))
  let JX := postHess L.symm (J x)
  let B := G x
  let shift (z : E) := x + z
  have hshiftC : Continuous shift := continuous_const.add continuous_id
  have hshiftD (z : E) : HasFDerivAt shift (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).const_add x
  have hshift : ∀ᶠ z : E in 𝓝 0, x + z ∈ s :=
    (hshiftC.continuousAt (x := (0 : E))).eventually (by simpa [shift] using hs.mem_nhds hx)
  have hF0 : FX 0 = 0 := by simp [FX, y]
  have hFc : ContDiffAt ℝ 1 FX 0 := by
    have hs' : ContDiffAt ℝ 1 shift 0 := (contDiff_const.add contDiff_id).contDiffAt
    have hFx : ContDiffAt ℝ 1 F (shift 0) := by simpa [shift] using hF.contDiffAt (hs.mem_nhds hx)
    exact L.symm.contDiff.contDiffAt.comp 0 ((hFx.comp 0 hs').sub contDiffAt_const)
  have hFD (z : E) (hz : x + z ∈ s) : HasFDerivAt FX ((L.symm : E →L[ℝ] E).comp (A (x+z))) z := by
    have ha : HasFDerivAt F (A (x+z)) (shift z) :=
      ((hF.contDiffAt (hs.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have hb := ha.comp z (hshiftD z)
    change HasFDerivAt ((L.symm : E →L[ℝ] E) ∘ fun q => (F ∘ shift) q - y) _ z
    simpa only [ContinuousLinearMap.comp_id] using
      (L.symm : E →L[ℝ] E).hasFDerivAt.comp z (hb.sub_const y)
  have hF1 : HasFDerivAt FX (ContinuousLinearMap.id ℝ E) 0 := by
    have h := hFD 0 (by simpa using hx)
    have he : (L.symm : E →L[ℝ] E).comp (A (x+0)) = ContinuousLinearMap.id ℝ E := by
      rw [add_zero]
      apply ContinuousLinearMap.ext
      intro u
      exact L.symm_apply_apply u
    simpa only [he] using h
  have hG0 : GX 0 = B := by simp [GX, B]
  have hH0 : HX 0 = B := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    simp only [HX, add_zero, pullMetric_apply, B]
    exact hiso x hx u w
  have hGD : HasFDerivAt GX (fderiv ℝ G x) 0 := by
    have hg' : HasFDerivAt G (fderiv ℝ G x) (shift 0) := by
      simpa only [shift, add_zero] using
        ((hG.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (G ∘ shift) (fderiv ℝ G x) 0
    exact (hg'.comp 0 (hshiftD 0)).congr_fderiv (ContinuousLinearMap.comp_id _)
  let HD := (pullMetric (L : E →L[ℝ] E)).comp ((fderiv ℝ H y).comp (A x))
  have hHD : HasFDerivAt HX HD 0 := by
    have hH' : HasFDerivAt H (fderiv ℝ H y) (F (shift 0)) := by
      simpa only [shift, add_zero, y] using
        ((hH.contDiffAt (ht.mem_nhds (hFt hx))).differentiableAt (by simp)).hasFDerivAt
    have hF' : HasFDerivAt F (A x) (shift 0) := by
      simpa only [shift, add_zero, A] using
        ((hF.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hFS := hF'.comp 0 (hshiftD 0)
    have hHFS := hH'.comp 0 hFS
    change HasFDerivAt (pullMetric (L : E →L[ℝ] E) ∘ H ∘ F ∘ shift) HD 0
    exact ((pullMetric (L : E →L[ℝ] E)).hasFDerivAt.comp 0 hHFS).congr_fderiv (by
      simp only [ContinuousLinearMap.comp_id, HD, A])
  obtain ⟨e, he⟩ := hg x hx
  obtain ⟨e', he'⟩ := hh y (hFt hx)
  have hJX : ∀ u w, JX u w = JX w u := by
    intro u w
    dsimp only [JX]
    rw [postHess_apply, postHess_apply, hJs x hx]
  have hlin : ∀ z u, 2 * B (JX z u) u = fderiv ℝ G x z u u - HD z u u := by
    intro z u
    have hg' := OMA.pseudoIso_connection_apply G x z u u e he
    have hh' := OMA.pseudoIso_connection_apply H y (L z) (L u) (L u) e' he'
    have hchange : B (JX z u) u = B (OMA.pseudoIso_connection G x z u) u -
        H y (OMA.pseudoIso_connection H y (L z) (L u)) (L u) := by
      dsimp only [JX, J]
      rw [postHess_apply, OMA.pseudoIso_jet_apply, map_sub]
      change B (L.symm (L (OMA.pseudoIso_connection G x z u)) -
        L.symm (OMA.pseudoIso_connection H y (L z) (L u))) u = _
      rw [L.symm_apply_apply, map_sub, sub_apply]
      congr 1
      have h := hiso x hx (L.symm (OMA.pseudoIso_connection H y (L z) (L u))) u
      change H y (L (L.symm (OMA.pseudoIso_connection H y (L z) (L u)))) (L u) = _ at h
      rw [L.apply_symm_apply] at h
      exact h.symm
    rw [hchange]
    change 2 * (G x (OMA.pseudoIso_connection G x z u) u -
      H y (OMA.pseudoIso_connection H y (L z) (L u)) (L u)) =
      fderiv ℝ G x z u u - pullMetric L (fderiv ℝ H y (L z)) u u
    rw [pullMetric_apply, hg', hh']
    simp only [ContinuousLinearEquiv.coe_coe]
    ring
  have hmetric : ∀ᶠ z in 𝓝 0, ∀ u,
      HX z (fderiv ℝ FX z u) (fderiv ℝ FX z u) = GX z u u := by
    filter_upwards [hshift] with z hz
    intro u
    rw [(hFD z hz).fderiv]
    change pullMetric L (H (F (x+z))) (L.symm (A (x+z) u)) (L.symm (A (x+z) u)) = G (x+z) u u
    simp only [pullMetric_apply, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply]
    exact hiso (x+z) hz u u
  have hL := normalized_central_limit hF0 hFc hF1 hG0 hH0 hGD hHD (hGs x hx) e he hJX hlin hmetric v
  have hcont : Continuous L := L.continuous
  have hT := (hcont.tendsto (JX v v)).comp hL
  have hJv : L (JX v v) = J x v v := L.apply_symm_apply _
  rw [hJv] at hT
  refine hT.congr fun τ => ?_
  have heq : x + -(τ • v) = x - τ • v := by abel
  change L (centralDifference FX 0 v τ) = centralDifference F x v τ
  simp only [centralDifference, FX, zero_add, zero_sub, add_zero, sub_self, map_zero, smul_zero,
    sub_zero, map_smul, map_add, L.apply_symm_apply, heq, y]
  module

end FirstGain


theorem OMA.solution : type_of% @OMA.S_mo_433240.main := by
  apply OMA.pseudoIso_reduce
  intro n s t hs ht F G H hF hG hH hFt hGs hHs hGnd hHnd hiso
  exact OMA.pseudoIso_euclidean euclidean_first_gain hs ht hF hG hH hFt
    hGs hHs hGnd hHnd hiso
