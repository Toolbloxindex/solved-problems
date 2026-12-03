import OMAStatements.S_mo_282440

open scoped ContDiff Topology
open Filter Set OMA.S_mo_282440

namespace ReebObstruction

-- Transport the horizontal plaques of a variable-width strip to the whole plane.
abbrev D := Diffeomorph (modelWithCornersSelf ℝ Plane)
  (modelWithCornersSelf ℝ Plane) Plane Plane ∞

def amplitude (x : ℝ) : ℝ := 1 + x ^ 2

noncomputable def height : ℝ := Real.pi / 2

theorem height_pos : 0 < height := by unfold height; positivity

theorem amplitude_pos (x : ℝ) : 0 < amplitude x := by unfold amplitude; positivity

def strip : Set Plane := {p | p.2 / amplitude p.1 ∈ Ioo (-height) height}

noncomputable def flatten (p : Plane) : Plane := (p.1, amplitude p.1 * Real.arctan p.2)

noncomputable def restore (p : Plane) : Plane := (p.1, Real.tan (p.2 / amplitude p.1))

theorem smoothRatio : ContDiff ℝ ∞ (fun p : Plane => p.2 / amplitude p.1) :=
  contDiff_snd.div (contDiff_const.add (contDiff_fst.pow 2)) (fun p => (amplitude_pos p.1).ne')

theorem strip_open : IsOpen strip := isOpen_Ioo.preimage smoothRatio.continuous

theorem smoothFlatten : ContDiff ℝ ∞ flatten :=
  contDiff_fst.prodMk ((contDiff_const.add (contDiff_fst.pow 2)).mul
    (Real.contDiff_arctan.comp contDiff_snd))

theorem smoothRestore : ContDiffOn ℝ ∞ restore strip := by
  intro p hp
  have ht := (Real.contDiffAt_tan (n := ∞)).2 (Real.cos_pos_of_mem_Ioo hp).ne'
  exact (contDiff_fst.contDiffAt.prodMk
    (ht.comp p smoothRatio.contDiffAt)).contDiffWithinAt

theorem flatten_mem (p : Plane) : flatten p ∈ strip := by
  change amplitude p.1 * _ / amplitude p.1 ∈ Ioo (-height) height
  rw [mul_div_cancel_left₀ _ (amplitude_pos p.1).ne']
  exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

theorem restore_flatten (p : Plane) : restore (flatten p) = p := by
  refine Prod.ext (by rfl) ?_
  change Real.tan (amplitude p.1 * _ / amplitude p.1) = p.2
  rw [mul_div_cancel_left₀ _ (amplitude_pos p.1).ne', Real.tan_arctan]

theorem flatten_restore {p : Plane} (hp : p ∈ strip) : flatten (restore p) = p := by
  refine Prod.ext (by rfl) ?_
  change amplitude p.1 * Real.arctan (Real.tan (p.2 / amplitude p.1)) = p.2
  rw [Real.arctan_tan hp.1 hp.2, mul_div_cancel₀ _ (amplitude_pos p.1).ne']

noncomputable def flattenHomeomorph : OpenPartialHomeomorph Plane Plane where
  toPartialHomeomorph := {
    toPartialEquiv := {
      toFun := flatten
      invFun := restore
      source := univ
      target := strip
      map_source' := fun p _ => flatten_mem p
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => restore_flatten p
      right_inv' := fun _ hp => flatten_restore hp
    }
    continuousOn_toFun := smoothFlatten.continuous.continuousOn
    continuousOn_invFun := smoothRestore.continuousOn
  }
  open_source := isOpen_univ
  open_target := strip_open

def rectangle (a b c d : ℝ) : Set Plane := Ioo a b ×ˢ Ioo c d

theorem rectangle_target (a b c d : ℝ) (hsub : rectangle a b c d ⊆ strip) :
    (flattenHomeomorph.trans
      (OpenPartialHomeomorph.ofSet (rectangle a b c d) (isOpen_Ioo.prod isOpen_Ioo))).target =
      rectangle a b c d := by
  change rectangle a b c d ∩ strip = rectangle a b c d
  exact inter_eq_left.mpr hsub

noncomputable def chart (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hsub : rectangle a b c d ⊆ strip) : PlaqueChart where
  coords := flattenHomeomorph.trans
    (OpenPartialHomeomorph.ofSet (rectangle a b c d) (isOpen_Ioo.prod isOpen_Ioo))
  rectangle := ⟨a, b, c, d, hab, hcd, rectangle_target a b c d hsub⟩
  smoothCoords := smoothFlatten.contDiffOn
  smoothInverse := smoothRestore.mono (by intro z hz; exact hz.2)

theorem chart_target (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hsub : rectangle a b c d ⊆ strip) :
    (chart a b c d hab hcd hsub).coords.target = rectangle a b c d :=
  rectangle_target a b c d hsub

theorem chart_source (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hsub : rectangle a b c d ⊆ strip) (p : Plane) :
    p ∈ (chart a b c d hab hcd hsub).coords.source ↔ flatten p ∈ rectangle a b c d := by
  change (p ∈ univ ∩ flatten ⁻¹' rectangle a b c d) ↔ _
  simp

theorem exists_chart {z : Plane} (hz : z ∈ strip) :
    ∃ (a b c d : ℝ) (hab : a < b) (hcd : c < d)
      (hsub : rectangle a b c d ⊆ strip), z ∈ (chart a b c d hab hcd hsub).coords.target := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp strip_open z hz
  have hsub : rectangle (z.1 - ε) (z.1 + ε) (z.2 - ε) (z.2 + ε) ⊆ strip := by
    intro w hw
    apply hball
    have h1 := hw.1
    have h2 := hw.2
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
      abs_lt, abs_lt]
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
      ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  refine ⟨z.1 - ε, z.1 + ε, z.2 - ε, z.2 + ε, by linarith, by linarith, hsub, ?_⟩
  rw [chart_target]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

noncomputable def foliation : PlaneFoliation where
  charts := { C | ∃ (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hsub : rectangle a b c d ⊆ strip), C = chart a b c d hab hcd hsub }
  covers := by
    intro p
    obtain ⟨a, b, c, d, hab, hcd, hsub, hz⟩ := exists_chart (flatten_mem p)
    refine ⟨chart a b c d hab hcd hsub, ⟨a, b, c, d, hab, hcd, hsub, rfl⟩, ?_⟩
    rw [chart_target] at hz
    exact (chart_source a b c d hab hcd hsub p).2 hz
  compatible := by
    rintro C ⟨a, b, c, d, hab, hcd, hsub, rfl⟩
      E ⟨a', b', c', d', hab', hcd', hsub', rfl⟩ z hz he
    rw [chart_target] at hz
    change restore z ∈ (chart a' b' c' d' hab' hcd' hsub').coords.source at he
    rw [chart_source, flatten_restore (hsub hz)] at he
    have hline : Continuous (fun t : ℝ => (t, z.2)) := continuous_id.prodMk continuous_const
    have hn : ∀ᶠ t in 𝓝 z.1, (t, z.2) ∈ rectangle a b c d ∩ rectangle a' b' c' d' :=
      hline.continuousAt.eventually_mem
        ((isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_Ioo.prod isOpen_Ioo) |>.mem_nhds ⟨hz, he⟩)
    filter_upwards [hn] with t ht
    have htz := flatten_restore (hsub ht.1)
    refine ⟨by rw [chart_target]; exact ht.1, ?_, ?_⟩
    · change restore (t, z.2) ∈ (chart a' b' c' d' hab' hcd' hsub').coords.source
      rw [chart_source, htz]
      exact ht.2
    · change (flatten (restore (t, z.2))).2 = (flatten (restore z)).2
      rw [htz, flatten_restore (hsub hz)]


noncomputable def transformed (e : D) (p : Plane) : Plane := e (restore p)

theorem transformed_smooth (e : D) : ContDiffOn ℝ ∞ (transformed e) strip := by
  intro z hz
  have he : ContDiff ℝ ∞ (e : Plane → Plane) := contMDiff_iff_contDiff.mp e.contMDiff
  exact he.contDiffAt.comp_contDiffWithinAt z (smoothRestore z hz)

def horizontal : Plane := (1, 0)

def vertical : Plane := (0, 1)

noncomputable def tangent (P : Plane → Plane) (z : Plane) : Plane :=
  fderiv ℝ P z horizontal

noncomputable def transverse (P : Plane → Plane) (z : Plane) : Plane :=
  fderiv ℝ P z vertical

noncomputable def acceleration (P : Plane → Plane) (z : Plane) : Plane :=
  tangent (tangent P) z

theorem smooth_tangent {P : Plane → Plane} {z : Plane} (hP : ContDiffAt ℝ ∞ P z) :
    ContDiffAt ℝ ∞ (tangent P) z :=
  (hP.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffAt_const

theorem smooth_transverse {P : Plane → Plane} {z : Plane} (hP : ContDiffAt ℝ ∞ P z) :
    ContDiffAt ℝ ∞ (transverse P) z :=
  (hP.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffAt_const

theorem slice_derivative {P : Plane → Plane} {z : Plane} (hP : ContDiffAt ℝ ∞ P z) :
    HasDerivAt (fun t : ℝ => P (t, z.2)) (tangent P z) z.1 := by
  have hline : HasDerivAt (fun t : ℝ => (t, z.2)) horizontal z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _)
  have hder := hP.differentiableAt (by simp : ∞ ≠ 0)
  exact hder.hasFDerivAt.comp_hasDerivAt z.1 hline

theorem eventually_strip_slice {z : Plane} (hz : z ∈ strip) :
    ∀ᶠ t : ℝ in 𝓝 z.1, (t, z.2) ∈ strip :=
  (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => z.2)).continuousAt.eventually_mem
    (strip_open.mem_nhds hz)

theorem slice_acceleration {P : Plane → Plane} (hP : ContDiffOn ℝ ∞ P strip)
    {z : Plane} (hz : z ∈ strip) :
    HasDerivAt (deriv (fun t : ℝ => P (t, z.2))) (acceleration P z) z.1 := by
  refine (slice_derivative (smooth_tangent (hP.contDiffAt (strip_open.mem_nhds hz)))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_strip_slice hz] with t ht
  exact (slice_derivative (z := (t, z.2)) (hP.contDiffAt (strip_open.mem_nhds ht))).deriv

theorem curvature_nonzero (e : D)
    (he : ∀ L ∈ foliation.leaves, ∀ C ∈ foliation.charts, ∀ z ∈ C.coords.target,
      C.coords.symm z ∈ L →
        nonzeroCurvatureAt (fun t => e (C.coords.symm (t, z.2))) z.1)
    {z : Plane} (hz : z ∈ strip) :
    planarDet (tangent (transformed e) z) (acceleration (transformed e) z) ≠ 0 := by
  obtain ⟨a, b, c, d, hab, hcd, hsub, hc⟩ := exists_chart hz
  let C := chart a b c d hab hcd hsub
  let L : Set Plane := {q | Relation.EqvGen foliation.samePlaque (C.coords.symm z) q}
  have hL : L ∈ foliation.leaves := ⟨C.coords.symm z, rfl⟩
  have hp : C.coords.symm z ∈ L := Relation.EqvGen.refl _
  have hn := (he L hL C ⟨a, b, c, d, hab, hcd, hsub, rfl⟩ z hc hp).2
  change planarDet (deriv (fun t => transformed e (t, z.2)) z.1)
    (iteratedDeriv 2 (fun t => transformed e (t, z.2)) z.1) ≠ 0 at hn
  rw [(slice_derivative ((transformed_smooth e).contDiffAt (strip_open.mem_nhds hz))).deriv,
    show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (slice_acceleration (transformed_smooth e) hz).deriv] at hn
  exact hn

theorem det_formula (v w : Plane) :
    planarDet v w = v.1 * w.2 - w.1 * v.2 := by
  simp [planarDet, Matrix.det_fin_two]

theorem basis_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Plane →L[ℝ] E) (p : Plane) :
    A p = p.1 • A horizontal + p.2 • A vertical := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp [horizontal, vertical]

theorem det_map (A : Plane →L[ℝ] Plane) (v w : Plane) :
    planarDet (A v) (A w) =
      planarDet (A horizontal) (A vertical) * planarDet v w := by
  conv_lhs => rw [basis_expansion A v, basis_expansion A w]
  simp only [det_formula, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem differential_nonsingular (e : D) {z : Plane} (hz : z ∈ strip) :
    planarDet (tangent (transformed e) z) (transverse (transformed e) z) ≠ 0 := by
  let P := transformed e
  let Q : Plane → Plane := fun p => flatten (e.symm p)
  have hQ : ContDiff ℝ ∞ Q :=
    smoothFlatten.comp (contMDiff_iff_contDiff.mp e.symm.contMDiff)
  have hP' := ((transformed_smooth e).contDiffAt (strip_open.mem_nhds hz)).differentiableAt
    (by simp : ∞ ≠ 0)
  have hQ' := (hQ.differentiable (by simp : ∞ ≠ 0)) (P z)
  have hcomp := hQ'.hasFDerivAt.comp z hP'.hasFDerivAt
  have hid : (Q ∘ P) =ᶠ[𝓝 z] id := by
    filter_upwards [strip_open.mem_nhds hz] with p hp
    change flatten (e.symm (e (restore p))) = p
    rw [e.symm_apply_apply, flatten_restore hp]
  have hmap : (fderiv ℝ Q (P z)).comp (fderiv ℝ P z) = ContinuousLinearMap.id ℝ Plane :=
    (hcomp.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id z)
  have hA (v : Plane) : fderiv ℝ Q (P z) (fderiv ℝ P z v) = v :=
    DFunLike.congr_fun hmap v
  intro hzero
  have hd := det_map (fderiv ℝ Q (P z)) (tangent P z) (transverse P z)
  change planarDet (fderiv ℝ Q (P z) (fderiv ℝ P z horizontal))
    (fderiv ℝ Q (P z) (fderiv ℝ P z vertical)) = _ at hd
  rw [hA, hA, show planarDet (tangent P z) (transverse P z) = 0 from hzero] at hd
  norm_num [det_formula, horizontal, vertical] at hd

noncomputable def curvatureRatio (P : Plane → Plane) (z : Plane) : ℝ :=
  planarDet (tangent P z) (acceleration P z) /
    planarDet (tangent P z) (transverse P z)

theorem ratio_nonzero (e : D)
    (he : ∀ L ∈ foliation.leaves, ∀ C ∈ foliation.charts, ∀ z ∈ C.coords.target,
      C.coords.symm z ∈ L →
        nonzeroCurvatureAt (fun t => e (C.coords.symm (t, z.2))) z.1)
    {z : Plane} (hz : z ∈ strip) : curvatureRatio (transformed e) z ≠ 0 :=
  div_ne_zero (curvature_nonzero e he hz) (differential_nonsingular e hz)

theorem ratio_continuous (e : D) : ContinuousOn (curvatureRatio (transformed e)) strip := by
  intro z hz
  have hP := (transformed_smooth e).contDiffAt (strip_open.mem_nhds hz)
  have hv := (smooth_tangent hP).continuousAt
  have hw := (smooth_transverse hP).continuousAt
  have ha := (smooth_tangent (smooth_tangent hP)).continuousAt
  have hd : ContinuousAt (fun p => planarDet (tangent (transformed e) p)
      (transverse (transformed e) p)) z := by
    simp only [det_formula]
    exact (hv.fst.mul hw.snd).sub (hw.fst.mul hv.snd)
  have hn : ContinuousAt (fun p => planarDet (tangent (transformed e) p)
      (acceleration (transformed e) p)) z := by
    simp only [det_formula]
    exact (hv.fst.mul ha.snd).sub (ha.fst.mul hv.snd)
  exact (hn.div hd (differential_nonsingular e hz)).continuousWithinAt


theorem derivative_at_right_max {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hf : HasDerivAt f d b) (hmax : IsMaxOn f (Icc a b) b) : 0 ≤ d := by
  have hsub : Iio b ⊆ ({b} : Set ℝ)ᶜ := fun t ht => by simpa using ne_of_lt ht
  apply ge_of_tendsto (hf.tendsto_slope.mono_left (nhdsWithin_mono _ hsub))
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  rw [slope_def_field, div_eq_mul_inv]
  exact mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr (hmax ⟨ht.1.le, ht.2.le⟩)) (inv_nonpos.mpr (sub_nonpos.mpr ht.2.le))

theorem second_derivative_at_local_max {f g : ℝ → ℝ} {x a : ℝ}
    (hmax : IsLocalMax f x) (hfg : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t)
    (hg : HasDerivAt g a x) : a ≤ 0 := by
  have hzero : g x = 0 := hfg.self_of_nhds.deriv.symm.trans hmax.deriv_eq_zero
  by_contra! hpos
  have hsub : Ioi x ⊆ ({x} : Set ℝ)ᶜ := fun t ht => by simpa using ne_of_gt ht
  have hs : ∀ᶠ t in 𝓝[>] x, 0 < slope g x t :=
    (hg.tendsto_slope.mono_left (nhdsWithin_mono _ hsub)).eventually (Ioi_mem_nhds hpos)
  change ∀ᶠ t in 𝓝 x, f t ≤ f x at hmax
  have hnear :=
    (hfg.filter_mono nhdsWithin_le_nhds).and ((hmax.filter_mono nhdsWithin_le_nhds).and hs)
  obtain ⟨u, hu, hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have hxu : x < u := hu
  let b := (x + u) / 2
  have hxb : x < b := by dsimp [b]; linarith
  have hbu : b < u := by dsimp [b]; linarith
  have hdf (t : ℝ) (ht : t ∈ Icc x b) : HasDerivAt f (g t) t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simpa only [← h] using hfg.self_of_nhds
    · exact (hgood (show t ∈ Ioo x u from ⟨h, ht.2.trans_lt hbu⟩)).1
  obtain ⟨c, hc, hcslope⟩ := exists_deriv_eq_slope f hxb
    (fun t ht => (hdf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdf t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
  have hc' := hgood (show c ∈ Ioo x u from ⟨hc.1, hc.2.trans hbu⟩)
  have hcpos := hc'.2.2
  rw [slope_def_field, hzero, sub_zero] at hcpos
  have hgpos : 0 < g c := (div_pos_iff_of_pos_right (sub_pos.mpr hc.1)).mp hcpos
  have hfb := (hgood (show b ∈ Ioo x u from ⟨hxb, hbu⟩)).2.1
  have hnonpos : (f b - f x) / (b - x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfb) (sub_nonneg.mpr hxb.le)
  rw [hc'.1.deriv] at hcslope
  linarith

theorem projection_identity (ℓ : Plane →L[ℝ] ℝ) (v w a : Plane) :
    ℓ w * planarDet v a = ℓ a * planarDet v w + ℓ v * planarDet w a := by
  simp only [det_formula]
  have h (p : Plane) : ℓ p = p.1 * ℓ horizontal + p.2 * ℓ vertical := by
    simpa only [smul_eq_mul] using basis_expansion ℓ p
  rw [h w, h a, h v]
  ring

theorem transverse_projection_ne_zero (ℓ : Plane →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {v w : Plane} (hd : planarDet v w ≠ 0) (hv : ℓ v = 0) : ℓ w ≠ 0 := by
  intro hw
  apply hℓ
  apply ContinuousLinearMap.ext
  intro p
  have h := projection_identity ℓ v w p
  rw [hv, hw, zero_mul, zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hd

theorem signed_transverse_derivative (ℓ : Plane →L[ℝ] ℝ)
    {P : Plane → Plane} {x r σ : ℝ} (hP : ContDiffAt ℝ ∞ P (x, σ * r)) :
    HasDerivAt (fun t : ℝ => ℓ (P (x, σ * t)))
      (σ * ℓ (transverse P (x, σ * r))) r := by
  have hline : HasDerivAt (fun t : ℝ => (x, σ * t)) (σ • vertical) r := by
    simpa [vertical] using (hasDerivAt_const r x).prodMk ((hasDerivAt_id r).const_mul σ)
  have hder := hP.differentiableAt (by simp : ∞ ≠ 0)
  change HasDerivAt (ℓ ∘ P ∘ fun t : ℝ => (x, σ * t))
    (σ * ℓ (fderiv ℝ P (x, σ * r) vertical)) r
  rw [← smul_eq_mul, ← map_smul, ← map_smul]
  exact ℓ.hasFDerivAt.comp_hasDerivAt r (hder.hasFDerivAt.comp_hasDerivAt r hline)

-- At a supporting maximum, the horizontal derivative vanishes and the horizontal
-- second derivative is nonpositive. The transverse derivative detects the edge orientation.
theorem at_escaping_edge (e : D) (ℓ : Plane →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {x r σ : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hr : 0 < r)
    (hz : (x, σ * r) ∈ strip)
    (hmax : IsMaxOn (fun p : Plane => ℓ (transformed e (p.1, σ * p.2)))
      (Icc (-1 : ℝ) 1 ×ˢ Icc 0 r) (x, r)) :
    σ * curvatureRatio (transformed e) (x, σ * r) ≤ 0 := by
  let z : Plane := (x, σ * r)
  let P := transformed e
  let f : ℝ → ℝ := fun t => ℓ (P (t, z.2))
  let g : ℝ → ℝ := fun t => ℓ (tangent P (t, z.2))
  have hP := (transformed_smooth e).contDiffAt (strip_open.mem_nhds hz)
  have hmaxX : IsMaxOn f (Icc (-1) 1) x := by
    intro t ht
    exact hmax (show (t, r) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 r from ⟨ht, hr.le, le_rfl⟩)
  have hloc := hmaxX.localize.isLocalMax (Icc_mem_nhds hx.1 hx.2)
  have hfg : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t := by
    filter_upwards [eventually_strip_slice hz] with t ht
    exact ℓ.hasFDerivAt.comp_hasDerivAt t
      (slice_derivative (z := (t, z.2)) ((transformed_smooth e).contDiffAt
        (strip_open.mem_nhds ht)))
  have hv : ℓ (tangent P z) = 0 := hfg.self_of_nhds.deriv.symm.trans hloc.deriv_eq_zero
  have hg : HasDerivAt g (ℓ (acceleration P z)) x :=
    ℓ.hasFDerivAt.comp_hasDerivAt x (slice_derivative (smooth_tangent hP))
  have ha : ℓ (acceleration P z) ≤ 0 := second_derivative_at_local_max hloc hfg hg
  have hy := signed_transverse_derivative ℓ (P := P) (x := x) (r := r) (σ := σ) hP
  have hmaxY : IsMaxOn (fun t : ℝ => ℓ (P (x, σ * t))) (Icc 0 r) r := by
    intro t ht
    exact hmax (show (x, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 r from ⟨⟨hx.1.le, hx.2.le⟩, ht⟩)
  have hw : 0 ≤ σ * ℓ (transverse P z) := derivative_at_right_max hr hy hmaxY
  have hd := differential_nonsingular e hz
  have hwne := transverse_projection_ne_zero ℓ hℓ hd hv
  have hprod : ℓ (transverse P z) * curvatureRatio P z = ℓ (acceleration P z) := by
    rw [curvatureRatio, ← mul_div_assoc, div_eq_iff hd]
    simpa only [hv, zero_mul, add_zero] using
      projection_identity ℓ (tangent P z) (transverse P z) (acceleration P z)
  by_contra! hpos
  have hpos' : 0 < σ * curvatureRatio P z := hpos
  have hwpos : 0 < σ * ℓ (transverse P z) := lt_of_le_of_ne hw (by
    exact (mul_ne_zero (left_ne_zero_of_mul (ne_of_gt hpos')) hwne).symm)
  have hgpos := mul_pos hwpos hpos'
  have heq : (σ * ℓ (transverse P z)) * (σ * curvatureRatio P z) =
      σ ^ 2 * ℓ (acceleration P z) := by
    calc
      _ = σ ^ 2 * (ℓ (transverse P z) * curvatureRatio P z) := by ring
      _ = _ := by rw [hprod]
  rw [heq] at hgpos
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) ha)) hgpos


def core : Set Plane := univ ×ˢ Ioo (-height) height

theorem one_le_amplitude (x : ℝ) : 1 ≤ amplitude x := by
  unfold amplitude
  linarith only [sq_nonneg x]

theorem mem_strip_of_abs {x y : ℝ} (h : |y| < height * amplitude x) :
    (x, y) ∈ strip := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  change -(height) < y / amplitude x ∧ y / amplitude x < height
  rw [lt_div_iff₀ (amplitude_pos x), div_lt_iff₀ (amplitude_pos x), neg_mul]
  exact ⟨hl, hu⟩

theorem core_subset_strip : core ⊆ strip := by
  rintro ⟨x, y⟩ h
  have hy : y ∈ Ioo (-height) height := h.2
  apply mem_strip_of_abs
  calc
    |y| < height := abs_lt.mpr hy
    _ ≤ height * amplitude x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_amplitude x) height_pos.le

theorem core_convex : Convex ℝ core :=
  convex_univ.prod (convex_Ioo _ _)

def otherEdges : Set Plane :=
  (({(-1 : ℝ)} ×ˢ Icc (-height) height) ∪ ({(1 : ℝ)} ×ˢ Icc (-height) height)) ∪
    (Icc (-1 : ℝ) 1 ×ˢ {0})

theorem otherEdges_compact : IsCompact otherEdges :=
  ((isCompact_singleton.prod isCompact_Icc).union
    (isCompact_singleton.prod isCompact_Icc)).union
      (isCompact_Icc.prod isCompact_singleton)

theorem otherEdges_subset : otherEdges ⊆ strip := by
  rintro ⟨x, y⟩ (⟨⟨hx, hy⟩ | ⟨hx, hy⟩⟩ | ⟨_, hy⟩)
  · have hx' : x = -1 := hx
    subst x
    apply mem_strip_of_abs
    have h := abs_le.mpr hy
    norm_num [amplitude] at *
    linarith only [h, height_pos]
  · have hx' : x = 1 := hx
    subst x
    apply mem_strip_of_abs
    have h := abs_le.mpr hy
    norm_num [amplitude] at *
    linarith only [h, height_pos]
  · have hy' : y = 0 := hy
    subst y
    apply mem_strip_of_abs
    simpa only [abs_zero] using mul_pos height_pos (amplitude_pos x)

theorem compact_norm_bound {K : Set Plane} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ p ∈ K, ‖p‖ < B := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_ball (0 : Plane)
  refine ⟨B, fun p hp => ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right] using hB hp

theorem large_image (e : D) (B σ : ℝ) (hσ : |σ| = 1) :
    ∃ t : ℝ, 0 < t ∧ B < ‖e (0, σ * t)‖ := by
  obtain ⟨K, hK⟩ := compact_norm_bound
    ((isCompact_closedBall (0 : Plane) B).image e.symm.continuous)
  let t := max K 0 + 1
  have ht : 0 < t := by dsimp [t]; linarith only [le_max_right K 0]
  have hKt : K < t := by dsimp [t]; linarith only [le_max_left K 0]
  refine ⟨t, ht, ?_⟩
  by_contra! h
  have hp : (0, σ * t) ∈ e.symm '' Metric.closedBall (0 : Plane) B := by
    refine ⟨e (0, σ * t), ?_, e.symm_apply_apply _⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using h
  have hnorm : ‖((0 : ℝ), σ * t)‖ = t := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, abs_mul, hσ,
      one_mul, abs_of_pos ht, max_eq_right ht.le]
  exact (not_lt_of_ge hKt.le) (hnorm ▸ hK _ hp)

theorem separating_functional (p : Plane) {B : ℝ} (hp : B < ‖p‖) :
    ∃ ℓ : Plane →L[ℝ] ℝ, ℓ ≠ 0 ∧ B < ℓ p ∧ ∀ q : Plane, ℓ q ≤ ‖q‖ := by
  have pick (ℓ : Plane →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hbound : ∀ q : Plane, |ℓ q| ≤ ‖q‖)
      (hp : B < |ℓ p|) :
      ∃ L : Plane →L[ℝ] ℝ, L ≠ 0 ∧ B < L p ∧ ∀ q : Plane, L q ≤ ‖q‖ := by
    by_cases h : 0 ≤ ℓ p
    · exact ⟨ℓ, hℓ, by simpa only [abs_of_nonneg h] using hp,
        fun q => (le_abs_self _).trans (hbound q)⟩
    · refine ⟨-ℓ, neg_ne_zero.mpr hℓ, ?_, ?_⟩
      · change B < -ℓ p
        simpa only [abs_of_neg (lt_of_not_ge h)] using hp
      · intro q
        exact (neg_le_abs _).trans (hbound q)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hp
  rcases hp with hp | hp
  · refine pick (ContinuousLinearMap.fst ℝ ℝ ℝ) ?_ (fun q => ?_) hp
    · intro h
      have hh := DFunLike.congr_fun h horizontal
      change (1 : ℝ) = 0 at hh
      norm_num at hh
    · rw [Prod.norm_def, Real.norm_eq_abs]
      exact le_max_left _ _
  · refine pick (ContinuousLinearMap.snd ℝ ℝ ℝ) ?_ (fun q => ?_) hp
    · intro h
      have hh := DFunLike.congr_fun h vertical
      change (1 : ℝ) = 0 at hh
      norm_num at hh
    · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_max_right _ _

-- The images of three sides stay bounded as the fourth approaches the strip boundary.
theorem find_escaping_edge (e : D) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ z ∈ core, σ * curvatureRatio (transformed e) z ≤ 0 := by
  have hs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  let P := transformed e
  have hP := (transformed_smooth e).continuousOn
  obtain ⟨B, hB⟩ := compact_norm_bound
    (otherEdges_compact.image_of_continuousOn (hP.mono otherEdges_subset))
  obtain ⟨t, ht, hlarge⟩ := large_image e B σ hs
  let r := Real.arctan t
  have hr : 0 < r := Real.arctan_pos.mpr ht
  have hrh : r < height := Real.arctan_lt_pi_div_two _
  have horigin : restore (0, σ * r) = (0, σ * t) := by
    refine Prod.ext (by rfl) ?_
    change Real.tan (σ * r / amplitude 0) = σ * t
    rcases hσ with h | h <;> simp [h, amplitude, r, Real.tan_neg, Real.tan_arctan]
  have hlarge' : B < ‖P (0, σ * r)‖ := by
    change B < ‖e (restore (0, σ * r))‖
    rwa [horigin]
  obtain ⟨ℓ, hℓ, hpeak, hℓbound⟩ := separating_functional _ hlarge'
  let R : Set Plane := Icc (-1 : ℝ) 1 ×ˢ Icc 0 r
  let S : Plane → Plane := fun p => (p.1, σ * p.2)
  have hS : Continuous S := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hmap : MapsTo S R core := by
    intro p hp
    have hy : p.2 ∈ Icc 0 r := hp.2
    have habs : |σ * p.2| < height := by
      rw [abs_mul, hs, one_mul, abs_of_nonneg hy.1]
      exact hy.2.trans_lt hrh
    exact ⟨mem_univ _, abs_lt.mp habs⟩
  have hcenter : ((0 : ℝ), r) ∈ R := ⟨⟨by norm_num, by norm_num⟩, hr.le, le_rfl⟩
  have hcompact : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun p => ℓ (P (S p))) R :=
    ℓ.continuous.comp_continuousOn
      (hP.comp hS.continuousOn (fun p hp => core_subset_strip (hmap hp)))
  obtain ⟨m, hm, hmax⟩ := hcompact.exists_isMaxOn ⟨_, hcenter⟩ hcont
  have hmcore : S m ∈ core := hmap hm
  have havoid : S m ∉ otherEdges := by
    intro h
    have hb := hB (P (S m)) (mem_image_of_mem P h)
    have hmb := hℓbound (P (S m))
    have hcmp := hmax hcenter
    change ℓ (P (0, σ * r)) ≤ ℓ (P (S m)) at hcmp
    linarith only [hb, hmb, hcmp, hpeak]
  have hy : σ * m.2 ∈ Icc (-height) height := ⟨hmcore.2.1.le, hmcore.2.2.le⟩
  have hmx : m.1 ∈ Icc (-1 : ℝ) 1 := hm.1
  have hleft : -1 < m.1 := by
    refine lt_of_le_of_ne hmx.1 (fun h => havoid ?_)
    exact Or.inl (Or.inl ⟨h.symm, hy⟩)
  have hright : m.1 < 1 := by
    refine lt_of_le_of_ne hmx.2 (fun h => havoid ?_)
    exact Or.inl (Or.inr ⟨h, hy⟩)
  have hbottom : 0 < m.2 := by
    have hm' : m.2 ∈ Icc 0 r := hm.2
    refine lt_of_le_of_ne hm'.1 (fun h => havoid ?_)
    exact Or.inr ⟨hmx, by change σ * m.2 = 0; rw [← h, mul_zero]⟩
  have htop : m.2 = r := by
    by_contra hne
    have hmr := lt_of_le_of_ne (show m.2 ≤ r from hm.2.2) hne
    have hloc : IsLocalMax (fun p : Plane => ℓ (P (S p))) m :=
      hmax.localize.isLocalMax
        (prod_mem_nhds (Icc_mem_nhds hleft hright) (Icc_mem_nhds hbottom hmr))
    have hz := core_subset_strip hmcore
    have hd := differential_nonsingular e hz
    have hsm := (transformed_smooth e).contDiffAt (strip_open.mem_nhds hz)
    have hxloc : IsLocalMax (fun s : ℝ => ℓ (P (s, σ * m.2))) m.1 := by
      change ∀ᶠ q in 𝓝 m, ℓ (P (S q)) ≤ ℓ (P (S m)) at hloc
      exact ((continuous_id.prodMk
        (continuous_const : Continuous fun _ : ℝ => m.2)).continuousAt.tendsto.eventually hloc)
    have hv := (ℓ.hasFDerivAt.comp_hasDerivAt m.1 (slice_derivative (z := S m) hsm)).deriv
    have hzero : ℓ (tangent P (S m)) = 0 := hv.symm.trans hxloc.deriv_eq_zero
    have hw := transverse_projection_ne_zero ℓ hℓ hd hzero
    have hyloc : IsLocalMax (fun s : ℝ => ℓ (P (m.1, σ * s))) m.2 := by
      change ∀ᶠ q in 𝓝 m, ℓ (P (S q)) ≤ ℓ (P (S m)) at hloc
      exact ((continuous_const.prodMk
        (continuous_id : Continuous fun s : ℝ => s)).continuousAt.tendsto.eventually hloc)
    have hdy := signed_transverse_derivative ℓ (P := P) (x := m.1) (r := m.2) (σ := σ) hsm
    have hsne : σ ≠ 0 := by intro h; simp [h] at hs
    exact (mul_ne_zero hsne hw) (hdy.deriv.symm.trans hyloc.deriv_eq_zero)
  have hmEq : m = (m.1, r) := Prod.ext (by rfl) htop
  rw [hmEq] at hmax hmcore
  exact ⟨(m.1, σ * r), hmcore, at_escaping_edge e ℓ hℓ ⟨hleft, hright⟩ hr
    (core_subset_strip hmcore) hmax⟩

end ReebObstruction

open ReebObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282440.main) := by
  intro h
  obtain ⟨e, he⟩ := h foliation
  obtain ⟨u, hu, htop⟩ := find_escaping_edge e 1 (Or.inl rfl)
  obtain ⟨v, hv, hbottom⟩ := find_escaping_edge e (-1) (Or.inr rfl)
  have htop' : curvatureRatio (transformed e) u ≤ 0 := by
    simpa only [one_mul] using htop
  have hbottom' : 0 ≤ curvatureRatio (transformed e) v := by
    simpa only [neg_mul, one_mul, neg_nonpos] using hbottom
  have hzero := core_convex.isPreconnected.intermediate_value hu hv
    ((ratio_continuous e).mono core_subset_strip)
    (show (0 : ℝ) ∈ Icc (curvatureRatio (transformed e) u)
      (curvatureRatio (transformed e) v) from ⟨htop', hbottom'⟩)
  obtain ⟨z, hz, heq⟩ := hzero
  exact ratio_nonzero e he (core_subset_strip hz) heq
