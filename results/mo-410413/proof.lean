import OMAStatements.S_mo_410413

open Set Filter
open scoped Topology
open OMA.S_mo_410413

-- Cauchy's mean value theorem relates the quadratic quotient to a nearby slope.
lemma mo410413_ratio {g : ℝ → ℝ} (hg : ∀ s ∈ ray, HasDerivAt g (deriv g s) s)
    {z x : ℝ} (hz : z ∈ ray) (hx : x ∈ ray) (hne : x ≠ z) :
    ∃ c ∈ Ioo (min x z) (max x z),
      (g x - g z) / (x-z)^2 = deriv g c / (2*(c-z)) := by
  have hicc : Icc (min x z) (max x z) ⊆ ray := by
    intro y hy
    exact (lt_min hx hz).trans_le hy.1
  have hioo : Ioo (min x z) (max x z) ⊆ ray :=
    Ioo_subset_Icc_self.trans hicc
  have hsq (y : ℝ) : HasDerivAt (fun t : ℝ => (t - z)^2) (2*(y-z)) y := by
    simpa [Pi.pow_def] using (((hasDerivAt_id y).sub_const z).pow 2)
  have hlt : min x z < max x z := by
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.le]
  obtain ⟨c, hc, heq⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope g (deriv g) hlt
      (fun y hy => (hg y (hicc hy)).continuousAt.continuousWithinAt)
      (fun y hy => hg y (hioo hy))
      (fun t => (t-z)^2) (fun y => 2*(y-z))
      (fun y _ => (hsq y).continuousAt.continuousWithinAt) (fun y _ => hsq y)
  refine ⟨c, hc, ?_⟩
  have hcz : c ≠ z := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hc.2.trans_le (max_eq_right h.le).le).ne
    · exact (hc.1.trans_le' (min_eq_right h.le).ge).ne'
  apply (div_eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hne))
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hcz))).2
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, sub_self, zero_pow (by decide : 2 ≠ 0)] at heq
    linarith
  · rw [min_eq_right h.le, max_eq_left h.le, sub_self, zero_pow (by decide : 2 ≠ 0)] at heq
    linarith

lemma mo410413_continuousAt_of_punctured {u : ℝ → ℝ} {z : ℝ}
    (hu : Tendsto u (𝓝[≠] z) (𝓝 (u z))) : ContinuousAt u z := by
  apply Metric.continuousAt_iff.2
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hu ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  by_cases hzx : x = z
  · simpa [hzx] using hε
  · exact h hzx hx

lemma mo410413_turn {g : ℝ → ℝ} (hg : ∀ s ∈ ray, HasDerivAt g (deriv g s) s)
    (hmono : StrictMonoOn (deriv g) ray)
    {z b : ℝ} (hz : z ∈ ray) (hzero : deriv g z = 0)
    (hb : 0 < b) (hdb : HasDerivAt (deriv g) b z)
    (hcont : ContinuousOn (deriv g) ray) :
    ∃ T D : ℝ → ℝ, ContinuousOn D ray ∧
      (∀ s ∈ ray, 0 < D s ∧ HasDerivAt T (D s) s) ∧
      T z = 0 ∧ (∀ s ∈ ray, g s = g z + (T s)^2) := by
  -- Extend both quotients at the turning point before using the square root.
  let A : ℝ → ℝ := fun s => if s = z then b else deriv g s / (s-z)
  let B : ℝ → ℝ := fun s => if s = z then b/2 else (g s-g z) / (s-z)^2
  have hAn {x : ℝ} (hx : x ≠ z) : A x = deriv g x / (x-z) := if_neg hx
  have hBn {x : ℝ} (hx : x ≠ z) : B x = (g x-g z) / (x-z)^2 := if_neg hx
  have hAz : A z = b := if_pos rfl
  have hBz : B z = b/2 := if_pos rfl
  have hAlim : Tendsto A (𝓝[≠] z) (𝓝 b) := by
    refine hdb.tendsto_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, hzero, sub_zero, hAn hx]
  have hApos (x : ℝ) (hx : x ∈ ray) : 0 < A x := by
    rcases lt_trichotomy x z with h | rfl | h
    · rw [hAn h.ne]
      exact div_pos_of_neg_of_neg ((hmono hx hz h).trans_eq hzero) (sub_neg.2 h)
    · rwa [hAz]
    · rw [hAn h.ne']
      exact div_pos (hzero.symm.trans_lt (hmono hz hx h)) (sub_pos.2 h)
  have hcdata {x c : ℝ} (hx : x ≠ z) (hc : c ∈ Ioo (min x z) (max x z)) :
      c ≠ z ∧ dist c z < dist x z := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases lt_or_gt_of_ne hx with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at hc
      rw [abs_of_neg (sub_neg.2 hc.2), abs_of_neg (sub_neg.2 h)]
      exact ⟨hc.2.ne, by linarith [hc.1]⟩
    · rw [min_eq_right h.le, max_eq_left h.le] at hc
      rw [abs_of_pos (sub_pos.2 hc.1), abs_of_pos (sub_pos.2 h)]
      exact ⟨hc.1.ne', by linarith [hc.2]⟩
  have hBrep {x : ℝ} (hx : x ∈ ray) (h : x ≠ z) :
      ∃ c ∈ ray, c ≠ z ∧ dist c z < dist x z ∧ B x = A c / 2 := by
    obtain ⟨c, hc, heq⟩ := mo410413_ratio hg hz hx h
    obtain ⟨hcz, hdist⟩ := hcdata h hc
    refine ⟨c, (lt_min hx hz).trans hc.1, hcz, hdist, ?_⟩
    rw [hBn h, heq, hAn hcz, div_div, mul_comm 2]
  have hBlim : Tendsto B (𝓝[≠] z) (𝓝 (b/2)) := by
    apply Metric.tendsto_nhdsWithin_nhds.2
    intro ε hε
    obtain ⟨δ, hδ, hcontrol⟩ :=
      Metric.tendsto_nhdsWithin_nhds.1 (hAlim.div_const 2) ε hε
    refine ⟨min δ z, lt_min hδ hz, ?_⟩
    intro x hne hclose
    have hx : x ∈ ray := by
      have hh := hclose.trans_le (min_le_right δ z)
      rw [Real.dist_eq] at hh
      have := (abs_lt.mp hh).1
      change 0 < x
      linarith
    obtain ⟨c, _, hcz, hdist, hrep⟩ := hBrep hx hne
    rw [hrep]
    exact hcontrol hcz (hdist.trans (hclose.trans_le (min_le_left δ z)))
  have hBpos (x : ℝ) (hx : x ∈ ray) : 0 < B x := by
    by_cases h : x = z
    · rw [h, hBz]
      positivity
    · obtain ⟨c, hc, _, _, heq⟩ := hBrep hx h
      rw [heq]
      exact div_pos (hApos c hc) (by norm_num)
  have hlocal {x : ℝ} (h : x ≠ z) : ∀ᶠ y : ℝ in 𝓝 x, y ≠ z :=
    isOpen_compl_singleton.mem_nhds h
  have hAc : ContinuousOn A ray := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    by_cases h : x = z
    · subst x
      exact mo410413_continuousAt_of_punctured (hAz ▸ hAlim)
    · refine ((hcont.continuousAt (isOpen_Ioi.mem_nhds hx)).div
        ((continuousAt_id : ContinuousAt (fun y : ℝ => y) x).sub continuousAt_const)
        (sub_ne_zero.mpr h)).congr ?_
      filter_upwards [hlocal h] with y hy
      exact (hAn hy).symm
  have hBc : ContinuousOn B ray := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    by_cases h : x = z
    · subst x
      exact mo410413_continuousAt_of_punctured (hBz ▸ hBlim)
    · refine
        (((hg x hx).continuousAt.sub (continuousAt_const (y := g z))).div
          (((continuousAt_id : ContinuousAt (fun y : ℝ => y) x).sub continuousAt_const).pow 2)
          (pow_ne_zero _ (sub_ne_zero.mpr h))).congr ?_
      filter_upwards [hlocal h] with y hy
      exact (hBn hy).symm
  let T : ℝ → ℝ := fun s => (s-z)*√(B s)
  let D : ℝ → ℝ := fun s => A s / (2*√(B s))
  have hTz : T z = 0 := by simp [T]
  have hfact (s : ℝ) : g s - g z = (s-z)^2 * B s := by
    by_cases h : s = z
    · simp [h]
    · rw [hBn h]
      field_simp [sub_ne_zero.mpr h]
  have hsqrt (s : ℝ) : √(g s-g z) = |s-z| * √(B s) := by
    rw [hfact, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hTsq {s : ℝ} (hs : s ∈ ray) : (T s)^2 = g s-g z := by
    change ((s-z)*√(B s))^2 = _
    rw [mul_pow, Real.sq_sqrt (hBpos s hs).le, ← hfact]
  have hspos (s : ℝ) (hs : s ∈ ray) : 0 < √(B s) := Real.sqrt_pos.2 (hBpos s hs)
  refine ⟨T, D, hAc.div (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hBc))
    (fun s hs => mul_ne_zero (by norm_num) (hspos s hs).ne'), ?_, hTz, ?_⟩
  · intro s hs
    refine ⟨div_pos (hApos s hs) (mul_pos (by norm_num) (hspos s hs)), ?_⟩
    by_cases h : s = z
    · subst s
      have hrad : ContinuousAt (fun x => √(B x)) z :=
        (Real.continuous_sqrt.continuousAt.comp (hBc.continuousAt (isOpen_Ioi.mem_nhds hz)))
      have ht : HasDerivAt T (√(B z)) z := by
        apply hasDerivAt_iff_tendsto_slope.2
        refine (hrad.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [slope_def_field, hTz, sub_zero]
        change √(B x) = (x-z)*√(B x)/(x-z)
        field_simp [sub_ne_zero.mpr hx]
      have hval : D z = √(B z) := by
        change A z / (2*√(B z)) = _
        rw [hAz, div_eq_iff (mul_ne_zero (by norm_num) (hspos z hz).ne')]
        nlinarith [Real.sq_sqrt (hBpos z hz).le, hBz]
      exact hval ▸ ht
    · have hgne : g s - g z ≠ 0 := by
        rw [hfact]
        exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h)) (hBpos s hs).ne'
      have hdiff : DifferentiableAt ℝ T s := by
        have hd := ((hg s hs).sub_const (g z)).sqrt hgne
        rcases lt_or_gt_of_ne h with h | h
        · apply (hd.neg.congr_of_eventuallyEq ?_).differentiableAt
          filter_upwards [isOpen_Iio.mem_nhds h] with x hx
          change (x-z)*√(B x) = -√(g x-g z)
          rw [hsqrt, abs_of_neg (sub_neg.2 hx)]
          ring
        · apply (hd.congr_of_eventuallyEq ?_).differentiableAt
          filter_upwards [isOpen_Ioi.mem_nhds h] with x hx
          change (x-z)*√(B x) = √(g x-g z)
          rw [hsqrt, abs_of_pos (sub_pos.2 hx)]
      have hd2 : HasDerivAt (fun x => (T x)^2) (2 * T s * deriv T s) s := by
        simpa [Pi.pow_def] using hdiff.hasDerivAt.pow 2
      have heq : 2 * T s * deriv T s = deriv g s := by
        refine (hd2.congr_of_eventuallyEq ?_).unique ((hg s hs).sub_const (g z))
        filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
        exact (hTsq hx).symm
      have hval : deriv T s = D s := by
        change deriv T s = A s / (2*√(B s))
        rw [hAn h]
        change 2 * ((s-z)*√(B s)) * deriv T s = deriv g s at heq
        field_simp [(sub_ne_zero.mpr h), (hspos s hs).ne']
        linear_combination heq
      exact hval ▸ hdiff.hasDerivAt
  · intro s hs
    linarith [hTsq hs]

lemma mo410413_first {g : ℝ → ℝ} (h : ∀ s ∈ ray, positiveSecond g s)
    (s : ℝ) (hs : s ∈ ray) : HasDerivAt g (deriv g s) s := by
  obtain ⟨a, b, ha, hb, hp⟩ := h s hs
  rw [ha.deriv]
  exact ha

lemma mo410413_second {g : ℝ → ℝ} (h : ∀ s ∈ ray, positiveSecond g s)
    (s : ℝ) (hs : s ∈ ray) : ∃ b : ℝ, 0 < b ∧ HasDerivAt (deriv g) b s := by
  obtain ⟨a, b, ha, hb, hp⟩ := h s hs
  exact ⟨b, hp, hb⟩

lemma mo410413_chart {g : ℝ → ℝ} (hg : ∀ s ∈ ray, positiveSecond g s) :
    ∃ T D p : ℝ → ℝ, ContinuousOn D ray ∧
      (∀ s ∈ ray, 0 < D s ∧ HasDerivAt T (D s) s) ∧
      height (T '' ray) p ∧ (∀ s ∈ ray, g s = p (T s)) := by
  have hc : ContinuousOn (deriv g) ray := by
    intro s hs
    obtain ⟨b, hb, hd⟩ := mo410413_second hg s hs
    exact hd.continuousAt.continuousWithinAt
  have hm : StrictMonoOn (deriv g) ray := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hc
    intro s hs
    obtain ⟨b, hb, hd⟩ := mo410413_second hg s (interior_subset hs)
    rwa [hd.deriv]
  by_cases hor : ∃ z ∈ ray, deriv g z = 0
  · obtain ⟨z, hz, hzero⟩ := hor
    obtain ⟨b, hb, hdb⟩ := mo410413_second hg z hz
    obtain ⟨T, D, hcD, hdD, hTz, hT⟩ :=
      mo410413_turn (mo410413_first hg) hm hz hzero hb hdb hc
    exact ⟨T, D, fun t => g z + t^2, hcD, hdD,
      Or.inr (Or.inr ⟨⟨z, hz, hTz⟩, g z, fun _ _ => rfl⟩), hT⟩
  have himg := (isPreconnected_Ioi.image (deriv g) hc).ordConnected
  have hno : 0 ∉ deriv g '' ray := fun ⟨x, hx, heq⟩ => hor ⟨x, hx, heq⟩
  have h1 : (1 : ℝ) ∈ ray := by norm_num [ray]
  by_cases hpos : 0 < deriv g 1
  · have hall (s : ℝ) (hs : s ∈ ray) : 0 < deriv g s := by
      by_contra! h
      exact hno (himg.out (mem_image_of_mem _ hs) (mem_image_of_mem _ h1) ⟨h, hpos.le⟩)
    exact ⟨g, deriv g, id, hc, fun s hs => ⟨hall s hs, mo410413_first hg s hs⟩,
      Or.inl (fun _ _ => rfl), fun _ _ => rfl⟩
  · have hall (s : ℝ) (hs : s ∈ ray) : deriv g s < 0 := by
      by_contra! h
      exact hno (himg.out (mem_image_of_mem _ h1) (mem_image_of_mem _ hs) ⟨le_of_not_gt hpos, h⟩)
    refine ⟨fun s => -g s, fun s => -deriv g s, fun t => -t, hc.neg,
      fun s hs => ⟨neg_pos.mpr (hall s hs), (mo410413_first hg s hs).neg⟩,
      Or.inr (Or.inl (fun _ _ => rfl)), ?_⟩
    intro s hs
    simp

lemma mo410413_homeomorph {T : ℝ → ℝ} (hc : ContinuousOn T ray)
    (hm : StrictMonoOn T ray) :
    ∃ E : OpenPartialHomeomorph ℝ ℝ, E.source = ray ∧ E.target = T '' ray ∧
      (E : ℝ → ℝ) = T := by
  have hopen (U : Set ℝ) (ho : IsOpen U) (hU : U ⊆ ray) : IsOpen (T '' U) := by
    apply isOpen_iff_mem_nhds.2
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨l, u, hxu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (ho.mem_nhds hx)
    obtain ⟨a, hla, hax⟩ := exists_between hxu.1
    obtain ⟨b, hxb, hbu⟩ := exists_between hxu.2
    have hab := hax.trans hxb
    have hI : Icc a b ⊆ U := fun y hy => hsub ⟨hla.trans_le hy.1, hy.2.trans_lt hbu⟩
    have ha := hU (hI ⟨le_rfl, hab.le⟩)
    have hb := hU (hI ⟨hab.le, le_rfl⟩)
    refine Filter.mem_of_superset (Ioo_mem_nhds (hm ha (hU hx) hax) (hm (hU hx) hb hxb)) ?_
    intro y hy
    exact image_mono hI (intermediate_value_Icc hab.le (hc.mono (hI.trans hU)) (Ioo_subset_Icc_self hy))
  have hbij : BijOn T ray (T '' ray) := ⟨mapsTo_image T ray, hm.injOn, surjOn_image T ray⟩
  let E : PartialEquiv ℝ ℝ :=
    { toFun := T
      invFun := Function.invFunOn T ray
      source := ray
      target := T '' ray
      map_source' := hbij.mapsTo
      map_target' := fun {_} hy => Function.invFunOn_mem hy
      left_inv' := hbij.invOn_invFunOn.1
      right_inv' := hbij.invOn_invFunOn.2 }
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict E hc ?_ isOpen_Ioi, rfl, rfl, rfl⟩
  change IsOpenMap (ray.domRestrict T)
  intro U hU
  change IsOpen ((fun x : ray => T x.val) '' U)
  have hsub : Subtype.val '' U ⊆ ray := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  simpa only [image_image] using hopen _ (isOpen_Ioi.isOpenMap_subtype_val _ hU) hsub

lemma mo410413_height_congr {J : Set ℝ} {p q : ℝ → ℝ}
    (hp : height J p) (h : EqOn q p J) : height J q := by
  rcases hp with hp | hp | ⟨hz, m, hp⟩
  · exact Or.inl (fun t ht => (h ht).trans (hp t ht))
  · exact Or.inr (Or.inl (fun t ht => (h ht).trans (hp t ht)))
  · exact Or.inr (Or.inr ⟨hz, m, fun t ht => (h ht).trans (hp t ht)⟩)

lemma mo410413_necessary {f : ℝ → ℝ} {n : ℕ} (h : original f n) : criterion f n := by
  obtain ⟨hinner, h, hh, houter⟩ := h
  let g := profile f 0 ∘ h
  have hg (s : ℝ) (hs : s ∈ ray) : positiveSecond g s := houter 0 (Nat.zero_le n) s hs
  obtain ⟨T, D, p, hcD, hdD, hp, hchart⟩ := mo410413_chart hg
  have hcT : ContinuousOn T ray :=
    fun s hs => (hdD s hs).2.continuousAt.continuousWithinAt
  have hm : StrictMonoOn T ray := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hcT
    intro s hs
    obtain ⟨hpos, hd⟩ := hdD s (interior_subset hs)
    rwa [hd.deriv]
  obtain ⟨E, hEs, hEt, hEf⟩ := mo410413_homeomorph hcT hm
  let J := T '' ray
  let e := E.symm
  let w : ℝ → ℝ := fun t => (D (e t))⁻¹
  let σ := h ∘ e
  have heS : e.source = J := hEt
  have heT : e.target = ray := hEs
  have hJ : Convex ℝ J := (isPreconnected_Ioi.image T hcT).ordConnected.convex
  have he_mem {t : ℝ} (ht : t ∈ J) : e t ∈ ray := by
    rw [← heT]
    exact e.map_source (heS.symm ▸ ht)
  have he_der (t : ℝ) (ht : t ∈ J) : 0 < w t ∧ HasDerivAt e (w t) t := by
    obtain ⟨hpos, hd⟩ := hdD (e t) (he_mem ht)
    refine ⟨inv_pos.mpr hpos, E.hasDerivAt_symm (hEt.symm ▸ ht) hpos.ne' ?_⟩
    rwa [hEf]
  have hwc : ContinuousOn w J := by
    intro t ht
    have hc := (hcD.continuousAt (isOpen_Ioi.mem_nhds (he_mem ht))).comp
      (e.continuousAt (heS.symm ▸ ht))
    exact (hc.inv₀ (hdD _ (he_mem ht)).1.ne').continuousWithinAt
  refine ⟨hinner, J, σ, w, e, hJ, ?_, ?_, ?_, ?_⟩
  · apply hh.comp
    simpa only [heS, heT] using e.bijOn
  · refine mo410413_height_congr hp ?_
    intro t ht
    have heq : T (e t) = t := by
      rw [← hEf]
      exact E.right_inv (hEt.symm ▸ ht)
    change g (e t) = p t
    rw [hchart (e t) (he_mem ht), heq]
  · have h1 : (1 : ℝ) ∈ ray := by norm_num [ray]
    have ht₀ : T 1 ∈ J := mem_image_of_mem T h1
    refine ⟨heS, heT, hwc, he_der, T 1, ht₀, ?_⟩
    intro t ht
    have hsub := hJ.ordConnected.uIcc_subset ht₀ ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (he_der x (hsub hx)).2) (hwc.mono hsub).intervalIntegrable]
    ring
  · intro k hk
    let G := profile f k ∘ h
    let v := deriv G ∘ e
    have hG (s : ℝ) (hs : s ∈ ray) : positiveSecond G s := houter k hk s hs
    refine ⟨v, fun t ht => ?_⟩
    have hd := (he_der t ht).2
    have hdG := (mo410413_first hG (e t) (he_mem ht)).comp t hd
    refine ⟨?_, ?_⟩
    · change HasDerivAt (G ∘ e) (w t * deriv G (e t)) t
      simpa only [mul_comm (w t)] using hdG
    · obtain ⟨b, hb, hdb⟩ := mo410413_second hG (e t) (he_mem ht)
      exact ⟨b * w t, mul_pos hb (he_der t ht).1, hdb.comp t hd⟩

lemma mo410413_sufficient {f : ℝ → ℝ} {n : ℕ} (h : criterion f n) : original f n := by
  obtain ⟨hinner, J, σ, w, e, hJ, hσ, hheight, ⟨hEs, hEt, hwc, hder, hint⟩, houter⟩ := h
  let h := σ ∘ e.symm
  refine ⟨hinner, h, hσ.comp ?_, ?_⟩
  · simpa only [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target,
      hEs, hEt] using e.symm.bijOn
  · intro k hk
    obtain ⟨v, hv⟩ := houter k hk
    have hmem {s : ℝ} (hs : s ∈ ray) : e.symm s ∈ J := by
      rw [← hEs]
      exact e.map_target (hEt.symm ▸ hs)
    have h_inv (s : ℝ) (hs : s ∈ ray) :
        HasDerivAt e.symm (w (e.symm s))⁻¹ s := by
      obtain ⟨hpos, hd⟩ := hder (e.symm s) (hmem hs)
      exact e.hasDerivAt_symm (hEt.symm ▸ hs) hpos.ne' hd
    have hfirst (s : ℝ) (hs : s ∈ ray) :
        HasDerivAt (profile f k ∘ h) (v (e.symm s)) s := by
      have hd := (hv (e.symm s) (hmem hs)).1.comp s (h_inv s hs)
      have heq : w (e.symm s) * v (e.symm s) * (w (e.symm s))⁻¹ = v (e.symm s) := by
        field_simp [(hder (e.symm s) (hmem hs)).1.ne']
      change HasDerivAt ((profile f k ∘ σ) ∘ (e.symm : ℝ → ℝ)) (v (e.symm s)) s
      rw [← heq]
      exact hd
    intro s hs
    obtain ⟨a, ha, had⟩ := (hv (e.symm s) (hmem hs)).2
    have h2 := had.comp s (h_inv s hs)
    refine ⟨_, _, hfirst s hs, h2.congr_of_eventuallyEq ?_,
      mul_pos ha (inv_pos.mpr (hder (e.symm s) (hmem hs)).1)⟩
    filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    exact (hfirst x hx).deriv

theorem OMA.solution : type_of% @OMA.S_mo_410413.main := by
  intro f n
  exact ⟨mo410413_necessary, mo410413_sufficient⟩
